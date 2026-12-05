module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Matroid.Catalan
public import Papers.arxiv_2110_11549.Identities

import Mathlib.Data.List.Lex
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalan Schubert Matroids, Path Spaces, Cyclic Shifts, and Return Compositions

Formalization of `(a, b)`-Catalan Schubert matroids `catalanSchubert`, repaired Ardila
isomorphism `catalanSchubertOneOneIsoDelete`, path spaces (`freePathSet`, `catalanPathSet`,
`catalanBarPathSet`), cyclic shifts (`Lemmas 5.2--5.3`), cyclic periods, `GammaSet`, and
return compositions `pathComp` (`arXiv:2110.11549`, `main.tex:250-257, 976-1267`).
-/

public section
open Finset
namespace Papers.arxiv_2110_11549
open scoped Matroid

section CatalanSchubert

/-- The `n`-fold run-pair list `[(a, b), ..., (a, b)]`. -/
def catalanBlocks (n a b : ℕ) : List (ℕ × ℕ) := List.replicate n (a, b)
theorem catalanBlocks_def (n a b : ℕ) : catalanBlocks n a b = List.replicate n (a, b) := by rfl
@[simp, grind =] theorem catalanBlocks_length (n a b : ℕ) :
    (catalanBlocks n a b).length = n := by simp [catalanBlocks_def]
@[simp, grind =] theorem blocksLen_catalanBlocks (n a b : ℕ) :
    blocksLen (catalanBlocks n a b) = n * (a + b) := by
  rw [catalanBlocks_def, blocksLen_replicate]

/-- The `(a, b)`-Catalan Schubert matroid $\mathbf{C}_n^{a,b}$ (`main.tex:250`). -/
def catalanSchubert (n a b : ℕ) : Matroid (Fin (blocksLen (catalanBlocks n a b))) :=
  blocksSchubert (catalanBlocks n a b)
theorem catalanSchubert_def (n a b : ℕ) :
    catalanSchubert n a b = blocksSchubert (catalanBlocks n a b) := by rfl
@[simp, grind =] theorem catalanSchubert_E (n a b : ℕ) :
    (catalanSchubert n a b).E = Set.univ := by
  rw [catalanSchubert_def, blocksSchubert_def, schubertMatroid_E]

@[simp] theorem uSeq_catalanBlocks (n a b j : ℕ) :
    uSeq (catalanBlocks n a b) j = if j < n then min a ((n - 1 - j) * b) else 0 := by
  rw [uSeq_def, catalanBlocks_def]
  by_cases h : j < n <;> simp [h, List.drop_replicate, Nat.sub_sub, Nat.add_comm]
@[simp] theorem vSeq_catalanBlocks (n a b j : ℕ) :
    vSeq (catalanBlocks n a b) j = if j < n then min b (j * a) else 0 := by
  rw [vSeq_def, catalanBlocks_def]
  by_cases h : j < n; · simp [h, List.take_replicate, Nat.min_eq_left h.le]
  · simp [h]

theorem connected_catalanSchubert {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (catalanSchubert n a b).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [catalanSchubert_def, catalanBlocks_def, List.replicate_succ, blocksSchubert_eq]
  refine connected_lowerSchubertMatroid_of_zero_notMem_of_last_mem (by simp; omega)
    (blocksSet_head_zero_notMem (by omega)) (blocksSet_last_mem (fun q hq ↦ ?_) fun _ ↦ by omega)
  rcases List.mem_replicate.mp (List.mem_of_getLast? hq) with ⟨_, rfl⟩; omega

theorem basePolytopeDim_catalanSchubert {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (catalanSchubert n a b).basePolytopeDim = n * (a + b) - 1 := by
  have := connected_catalanSchubert hn ha hb
  rw [Matroid.basePolytopeDim_eq_card_sub_one_of_connected, catalanSchubert_E,
    Set.ncard_univ, Nat.card_fin, blocksLen_catalanBlocks]

private lemma blocksMembership_rep11 (n k : ℕ) (hk : k < n * 2) :
    blocksMembership (List.replicate n (1, 1)) k = decide (k % 2 = 1) := by
  induction n generalizing k with | zero => omega | succ n ih =>
  rw [List.replicate_succ, blocksMembership_cons]; rcases k with _ | _ | k <;> [simp; simp; skip]
  simp only [show ¬ k + 2 < 1 by omega, show ¬ k + 2 < 2 by omega, ↓reduceIte,
    show k + 2 - (1 + 1) = k by omega, ih k (by omega)]; exact decide_eq_decide.mpr (by omega)

theorem mem_blocksSet_catalanBlocks_one_one {n : ℕ} (i : Fin (blocksLen (catalanBlocks n 1 1))) :
    i ∈ blocksSet (catalanBlocks n 1 1) ↔ i.1 % 2 = 1 := by
  have hk : i.1 < n * 2 := lt_of_lt_of_eq i.isLt (blocksLen_catalanBlocks n 1 1)
  rw [mem_blocksSet_iff]; change blocksMembership (catalanBlocks n 1 1) i.1 = true ↔ i.1 % 2 = 1
  simp only [catalanBlocks_def, blocksMembership_rep11 n i.1 hk, decide_eq_true_eq]

theorem not_nonempty_iso_catalanSchubert_catalanMatroid (n : ℕ) :
    ¬ Nonempty ((catalanSchubert n 1 1).Iso (Matroid.catalanMatroid (n + 1))) := by
  rintro ⟨e⟩; have h := Nat.card_congr e.toEquiv
  rw [catalanSchubert_E, Matroid.catalanMatroid_ground, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_univ, Set.ncard_univ, Nat.card_fin, Nat.card_fin, blocksLen_catalanBlocks] at h
  omega

private lemma card_odd_lt (n m : ℕ) (hm : m ≤ n * 2) :
    ((blocksSet (catalanBlocks n 1 1)).filter fun x ↦ x.1 < m).card = m / 2 :=
  (card_bij (fun x _ ↦ x.1 / 2)
    (fun x hx ↦ mem_range.mpr (by
      have := (mem_blocksSet_catalanBlocks_one_one x).mp (mem_filter.mp hx).1
      have := (mem_filter.mp hx).2; omega))
    (fun x hx y hy _ ↦ Fin.ext (by
      have := (mem_blocksSet_catalanBlocks_one_one x).mp (mem_filter.mp hx).1
      have := (mem_blocksSet_catalanBlocks_one_one y).mp (mem_filter.mp hy).1; omega))
    (fun k hk ↦ ⟨⟨2 * k + 1, by have := mem_range.mp hk; rw [blocksLen_catalanBlocks]; omega⟩,
      mem_filter.mpr ⟨(mem_blocksSet_catalanBlocks_one_one _).mpr (by dsimp; omega),
        by have := mem_range.mp hk; dsimp; omega⟩, by dsimp; omega⟩)).trans (card_range _)

private lemma isColoop_del_loop {α : Type*} {M : Matroid α} {c l : α}
    (hc : M.IsColoop c) (hl : M.IsLoop l) : (M ＼ ({l} : Set α)).IsColoop c := by
  rw [Matroid.delete_isColoop_iff]
  refine ⟨fun h ↦ ((Matroid.isColoop_iff_notMem_closure_compl hc.mem_ground).mp hc)
      (M.closure_subset_closure (Set.sdiff_subset_sdiff_left Set.sdiff_subset) h),
    hc.mem_ground, Set.mem_singleton_iff.not.mpr fun h ↦ hl.not_isColoop (h ▸ hc)⟩

private lemma ehrhart_del_coloop_loop {α : Type*} {M : Matroid α} {c l : α}
    (hc : M.IsColoop c) (hl : M.IsLoop l) :
    (∀ t, (M ＼ ({c, l} : Set α)).ehrhartCount t = M.ehrhartCount t) ∧
      ((M ＼ ({c, l} : Set α)).IsEhrhartPositive ↔ M.IsEhrhartPositive) := by
  have hcl : ({c, l} : Set α) = {l} ∪ {c} := by ext; simp
  have hcd := isColoop_del_loop hc hl
  exact ⟨fun t ↦ by rw [hcl, ← Matroid.delete_delete,
      Matroid.ehrhartCount_delete_coloop hcd t, Matroid.ehrhartCount_delete_loop hl t], by
    rw [hcl, ← Matroid.delete_delete, Matroid.isEhrhartPositive_delete_coloop_iff hcd,
      Matroid.isEhrhartPositive_delete_loop_iff hl]⟩

private noncomputable def isoOfForallBase {α β : Type*} {M : Matroid α} {N : Matroid β}
    (f : M.E ≃ N.E)
    (hbase : ∀ B : Set M.E, M.IsBase (Subtype.val '' B) ↔ N.IsBase (Subtype.val '' (f '' B))) :
    M.Iso N := by
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_; simp only [Matroid.indep_iff]
  refine ⟨fun ⟨B, hB, hIB⟩ ↦ ⟨Subtype.val '' (f '' (Subtype.val ⁻¹' B)), (hbase _).mp ?_, ?_⟩,
    fun ⟨B, hB, hIB⟩ ↦ ⟨Subtype.val '' (f.symm '' (Subtype.val ⁻¹' B)), ?_, ?_⟩⟩
  · rwa [Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hB.subset_ground)]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hIB ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · have h := (hbase (f.symm '' (Subtype.val ⁻¹' B))).mpr
    rw [f.image_symm_image,
      Set.image_preimage_eq_iff.mpr (by have := hB.subset_ground; rwa [Subtype.range_coe])] at h
    exact h hB
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, ⟨f x, hIB ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩, rfl⟩

/-- Repaired Ardila isomorphism
$\mathbf{C}_n^{1,1} \cong \mathbf{C}_{n+1} \setminus \{0, 2n+1\}$ (`main.tex:252`). -/
noncomputable def catalanSchubertOneOneIsoDelete (n : ℕ) :
    (catalanSchubert n 1 1).Iso ((Matroid.catalanMatroid (n + 1)) ＼
      ({⟨0, by omega⟩, ⟨2 * (n + 1) - 1, by omega⟩} : Set (Fin (2 * (n + 1))))) := by
  let e₀ : Fin (2 * (n + 1)) := ⟨0, by omega⟩
  let eL : Fin (2 * (n + 1)) := ⟨2 * (n + 1) - 1, by omega⟩
  let N := (Matroid.catalanMatroid (n + 1)) ＼ ({e₀, eL} : Set (Fin (2 * (n + 1))))
  have hlen := blocksLen_catalanBlocks n 1 1
  let emb : Fin (blocksLen (catalanBlocks n 1 1)) ↪ Fin (2 * (n + 1)) :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
  let φ : (catalanSchubert n 1 1).E ≃ N.E :=
    { toFun := fun i ↦ ⟨emb i.1, ⟨trivial, fun h ↦ h.elim
        (fun h0 ↦ by
          have := congrArg Fin.val h0
          change i.1.1 + 1 = 0 at this; omega)
        (fun hL ↦ by
          have := congrArg Fin.val hL
          have hi := lt_of_lt_of_eq i.1.isLt hlen
          change i.1.1 + 1 = 2 * (n + 1) - 1 at this; omega)⟩⟩
      invFun := fun j ↦ ⟨⟨j.1.1 - 1, by
        have hj := j.1.isLt
        have h0 : j.1.1 ≠ 0 := fun h ↦ j.2.2 (Or.inl (Fin.ext h))
        have hL : j.1.1 ≠ 2 * (n + 1) - 1 := fun h ↦ j.2.2 (Or.inr (Fin.ext h))
        omega⟩, by simp⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext (by change _ + 1 - 1 = _; omega))
      right_inv := fun j ↦ Subtype.ext (Fin.ext (by
        have h0 : j.1.1 ≠ 0 := fun h ↦ j.2.2 (Or.inl (Fin.ext h))
        change (j.1.1 - 1) + 1 = j.1.1; omega)) }
  refine isoOfForallBase φ fun B ↦ ?_
  let A := (Set.toFinite (Subtype.val '' B)).toFinset
  have hA : (A : Set _) = Subtype.val '' B := (Set.toFinite _).coe_toFinset
  have hB_coe : Subtype.val '' (φ '' B) = ((A.map emb : Finset _) : Set _) := by
    ext y; simp only [Set.mem_image, coe_map, hA]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩, hy ▸ rfl⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨φ x, ⟨x, hx, rfl⟩, hy ▸ rfl⟩⟩
  have hc := Matroid.catalanMatroid_isColoop_zero (Nat.succ_pos n)
  have hl := Matroid.catalanMatroid_isLoop_last (Nat.succ_pos n)
  have hcd := isColoop_del_loop hc hl
  obtain ⟨B₀, hB₀⟩ := (Matroid.catalanMatroid (n + 1)).exists_isBase
  have hco : (Matroid.catalanMatroid (n + 1)).Coindep {eL} :=
    Matroid.coindep_iff_subset_compl_isBase.mpr ⟨B₀, hB₀,
      Set.singleton_subset_iff.mpr ⟨hl.mem_ground, hl.notMem_of_indep hB₀.indep⟩⟩
  have hnot : ∀ x : Fin (2 * (n + 1)), x.1 = 0 ∨ x.1 = 2 * n + 1 → x ∉ A.map emb := fun x hx h ↦ by
    obtain ⟨i, _, hi⟩ := mem_map.mp h; have hv := congrArg Fin.val hi
    have hi_lt := lt_of_lt_of_eq i.isLt hlen; change i.1 + 1 = x.1 at hv; omega
  have he₀A : e₀ ∉ A.map emb := hnot e₀ (Or.inl rfl)
  have heLA : eL ∉ A.map emb := hnot eL (Or.inr (by dsimp [eL]; omega))
  have hN : N.IsBase ((A.map emb : Finset _) : Set _) ↔ (Matroid.catalanMatroid (n + 1)).IsBase
      ((insert e₀ (A.map emb) : Finset _) : Set _) := by
    rw [show N = (Matroid.catalanMatroid (n + 1)) ＼ ({eL} ∪ {e₀}) by
        dsimp [N]; congr 1; ext; simp [or_comm], ← Matroid.delete_delete,
      ← Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hcd),
      hcd.isNonloop.indep.contract_isBase_iff, Set.union_singleton, Set.disjoint_singleton_right,
      and_iff_left (mod_cast he₀A), hco.delete_isBase_iff, Set.disjoint_singleton_right,
      and_iff_left fun h ↦ h.elim (fun e ↦ by
        have : eL.1 = e₀.1 := congrArg Fin.val e; dsimp [eL, e₀] at this; omega) (mod_cast heLA),
      coe_insert]
  have hfilt : ∀ k, 1 ≤ k → ((insert e₀ (A.map emb)).filter fun x ↦ x.1 < k).card =
      1 + (A.filter fun i ↦ i.1 < k - 1).card := fun k hk ↦ by
    have h0 : e₀ ∉ (A.map emb).filter fun x ↦ x.1 < k := fun h ↦ he₀A (mem_filter.mp h).1
    rw [filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [e₀]; omega) h,
      card_insert_of_notMem h0, filter_map, card_map, Nat.add_comm]
    congr 2; ext i; simp only [mem_filter, Function.comp_def]
    refine and_congr_right fun _ ↦ ?_
    change i.1 + 1 < k ↔ i.1 < k - 1; omega
  have hSc : (blocksSet (catalanBlocks n 1 1)).card = n := by
    have h := card_odd_lt n (n * 2) le_rfl
    rw [filter_true_of_mem fun x _ ↦ by have := x.isLt; omega] at h; omega
  have fl (T : Finset (Fin (blocksLen (catalanBlocks n 1 1)))) x :
      T.filter (· ≤ x) = T.filter fun i ↦ i.1 < x.1 + 1 := by
    ext i; simp only [mem_filter, Fin.le_iff_val_le_val, Nat.lt_succ_iff]
  rw [← hA, hB_coe, hN, catalanSchubert_def, blocksSchubert_def, schubertMatroid_isBase_iff,
    galeLe_iff_card_filter_le, Matroid.catalanMatroid_isBase_iff_prefix, hSc,
    card_insert_of_notMem he₀A, card_map]
  refine ⟨fun ⟨_, hg⟩ ↦ ⟨by omega, fun k hk ↦ ?_⟩, fun ⟨_, hp⟩ ↦ ⟨by omega, fun x ↦ ?_⟩⟩
  · rcases eq_or_ne k 0 with rfl | _; · omega
    rw [hfilt k (by omega)]; rcases eq_or_ne k 1 with rfl | _; · simp
    rcases eq_or_ne k (2 * (n + 1)) with rfl | _
    · rw [filter_true_of_mem fun i _ ↦ by have := i.isLt; omega]; omega
    · have hx := hg ⟨k - 2, by omega⟩
      rw [fl, fl, show k - 2 + 1 = k - 1 by omega, card_odd_lt n (k - 1) (by omega)] at hx; omega
  · have hk := hp (x.1 + 2) (by have := x.isLt; omega)
    rw [hfilt (x.1 + 2) (by omega), show x.1 + 2 - 1 = x.1 + 1 by omega] at hk
    rw [fl, fl, card_odd_lt n (x.1 + 1) (by have := x.isLt; omega)]; omega

theorem ehrhartCount_catalanSchubert_one_one (n t : ℕ) :
    (catalanSchubert n 1 1).ehrhartCount t = (Matroid.catalanMatroid (n + 1)).ehrhartCount t := by
  rw [(catalanSchubertOneOneIsoDelete n).ehrhartCount_eq t]
  exact (ehrhart_del_coloop_loop (Matroid.catalanMatroid_isColoop_zero (Nat.succ_pos n))
    (Matroid.catalanMatroid_isLoop_last (Nat.succ_pos n))).1 t

theorem isEhrhartPositive_catalanSchubert_one_one_iff (n : ℕ) :
    (catalanSchubert n 1 1).IsEhrhartPositive ↔
      (Matroid.catalanMatroid (n + 1)).IsEhrhartPositive := by
  rw [(catalanSchubertOneOneIsoDelete n).isEhrhartPositive_iff]
  exact (ehrhart_del_coloop_loop (Matroid.catalanMatroid_isColoop_zero (Nat.succ_pos n))
    (Matroid.catalanMatroid_isLoop_last (Nat.succ_pos n))).2

end CatalanSchubert

section PathSpaces

/-- Nonnegativity of all prefix sums $\mathbf{c} \ge 0$ (`main.tex:1058`). -/
def IsNonnegPath {n : ℕ} (c : Fin n → ℤ) : Prop :=
  ∀ j : Fin n, 0 ≤ ∑ i ∈ univ.filter (· ≤ j), c i
theorem isNonnegPath_def {n : ℕ} (c : Fin n → ℤ) :
    IsNonnegPath c ↔ ∀ j : Fin n, 0 ≤ ∑ i ∈ univ.filter (· ≤ j), c i := by rfl
@[simp, grind =] theorem isNonnegPath_iff {n : ℕ} {c : Fin n → ℤ} :
    IsNonnegPath c ↔ ∀ j : Fin n, 0 ≤ ∑ i ∈ univ.filter (· ≤ j), c i := by rfl
instance instDecidablePredIsNonnegPath {n : ℕ} : DecidablePred (IsNonnegPath (n := n)) :=
  fun c ↦ decidable_of_iff' _ (isNonnegPath_def c)

/-- Sum of the first `m` coordinates of `c : Fin n → ℤ`. -/
def pathPrefix {n : ℕ} (c : Fin n → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun i : Fin n ↦ i.1 < m), c i
theorem pathPrefix_def {n : ℕ} (c : Fin n → ℤ) (m : ℕ) :
    pathPrefix c m = ∑ i ∈ univ.filter (fun i : Fin n ↦ i.1 < m), c i := by rfl
@[simp, grind =] theorem pathPrefix_zero {n : ℕ} (c : Fin n → ℤ) : pathPrefix c 0 = 0 := by
  simp [pathPrefix_def]
theorem pathPrefix_length {n : ℕ} (c : Fin n → ℤ) : pathPrefix c n = ∑ i : Fin n, c i := by
  rw [pathPrefix_def, filter_true_of_mem fun i _ ↦ i.isLt]
theorem pathPrefix_succ_of_lt {n : ℕ} (c : Fin n → ℤ) {m : ℕ} (hm : m < n) :
    pathPrefix c (m + 1) = pathPrefix c m + c ⟨m, hm⟩ := by
  rw [pathPrefix_def, pathPrefix_def, show univ.filter (fun i : Fin n ↦ i.1 < m + 1) =
    insert ⟨m, hm⟩ (univ.filter fun i : Fin n ↦ i.1 < m) by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
    sum_insert (by simp), add_comm]
theorem isNonnegPath_iff_pathPrefix {n : ℕ} {c : Fin n → ℤ} :
    IsNonnegPath c ↔ ∀ m ≤ n, 0 ≤ pathPrefix c m := by
  have hf (j : Fin n) : pathPrefix c (j.1 + 1) = ∑ i ∈ univ.filter (· ≤ j), c i := by
    rw [pathPrefix_def]; congr 2; ext i; exact Nat.lt_succ_iff.trans Fin.le_iff_val_le_val.symm
  rw [isNonnegPath_iff]; refine ⟨fun h m hm ↦ ?_, fun h j ↦ hf j ▸ h (j.1 + 1) (by omega)⟩
  rcases eq_or_ne m 0 with rfl | _; · simp
  simpa [← hf, show m - 1 + 1 = m by omega] using h ⟨m - 1, by omega⟩

/-- The free path set $\mathcal{F}_n^{a,b}$ (`\eqref{pfc}`, `main.tex:1054`). -/
def freePathSet (n a b t : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Icc (-(b : ℤ) * t) ((a : ℤ) * t)).filter fun c ↦ ∑ i, c i = 0
@[simp, grind =] theorem mem_freePathSet_iff {n a b t : ℕ} {c : Fin n → ℤ} :
    c ∈ freePathSet n a b t ↔
      ∑ i, c i = 0 ∧ ∀ j : Fin n, -(b : ℤ) * t ≤ c j ∧ c j ≤ (a : ℤ) * t := by
  simp [freePathSet, Fintype.mem_piFinset, and_comm]

/-- The Catalan path set $\mathcal{C}_n^{a,b}$ (`\eqref{pc}`, `main.tex:1058`). -/
def catalanPathSet (n a b t : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun j : Fin n ↦ Icc (-(t : ℤ) * ((min b (j.1 * a) : ℕ) : ℤ))
    ((t : ℤ) * ((min a ((n - 1 - j.1) * b) : ℕ) : ℤ))).filter
    fun c ↦ ∑ i, c i = 0 ∧ IsNonnegPath c
@[simp, grind =] theorem mem_catalanPathSet_iff {n a b t : ℕ} {c : Fin n → ℤ} :
    c ∈ catalanPathSet n a b t ↔ ∑ i, c i = 0 ∧ IsNonnegPath c ∧
      ∀ j : Fin n, -(t : ℤ) * ((min b (j.1 * a) : ℕ) : ℤ) ≤ c j ∧
        c j ≤ (t : ℤ) * ((min a ((n - 1 - j.1) * b) : ℕ) : ℤ) := by
  rw [catalanPathSet, mem_filter, Fintype.mem_piFinset]; simp only [mem_Icc]; tauto
theorem mem_catalanPathSet_iff_uSeq_vSeq {n a b t : ℕ} {c : Fin n → ℤ} :
    c ∈ catalanPathSet n a b t ↔ ∑ i, c i = 0 ∧ IsNonnegPath c ∧
      ∀ j : Fin n, -(t : ℤ) * (vSeq (catalanBlocks n a b) j.1 : ℤ) ≤ c j ∧
        c j ≤ (t : ℤ) * (uSeq (catalanBlocks n a b) j.1 : ℤ) := by
  rw [mem_catalanPathSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  simp [uSeq_catalanBlocks, vSeq_catalanBlocks, j.isLt]

/-- The strict-return Catalan path set $\overline{\mathcal{C}}_n^{a,b}$ (`\eqref{barpc}`). -/
def catalanBarPathSet (n a b t : ℕ) : Finset (Fin n → ℤ) :=
  (catalanPathSet n a b t).filter fun c ↦ ∀ h : 1 ≤ n, c ⟨n - 1, by omega⟩ ≠ 0
@[simp, grind =] theorem mem_catalanBarPathSet_iff {n a b t : ℕ} {c : Fin n → ℤ} :
    c ∈ catalanBarPathSet n a b t ↔
      c ∈ catalanPathSet n a b t ∧ ∀ h : 1 ≤ n, c ⟨n - 1, by omega⟩ ≠ 0 := by
  rw [catalanBarPathSet, mem_filter]
theorem mem_catalanBarPathSet_iff_of_pos {n a b t : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ} :
    c ∈ catalanBarPathSet n a b t ↔ c ∈ catalanPathSet n a b t ∧ c ⟨n - 1, by omega⟩ ≠ 0 :=
  mem_catalanBarPathSet_iff.trans (and_congr_right fun _ ↦ ⟨fun h ↦ h hn, fun h _ ↦ h⟩)

/-- Product weight $\prod_{j=1}^n F(a, b, c_j, t)$ (`main.tex:1051`). -/
def catalanPathWeight (a b t : ℕ) {n : ℕ} (c : Fin n → ℤ) : ℕ := ∏ j : Fin n, fCount a b (c j) t
theorem catalanPathWeight_def (a b t : ℕ) {n : ℕ} (c : Fin n → ℤ) :
    catalanPathWeight a b t c = ∏ j : Fin n, fCount a b (c j) t := by rfl

theorem fCount_mul_eq_sum_freePathSet (n a b t : ℕ) :
    fCount (n * a) (n * b) 0 t = ∑ c ∈ freePathSet n a b t, catalanPathWeight a b t c := by
  rw [fCount_def]
  let eI := finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_add n a b)).toEquiv
  let e := (eI.symm.arrowCongr (Equiv.refl (Fin (t + 1)))).trans (Equiv.curry _ _ _)
  let T := univ.filter fun y : Fin n → Fin (a + b) → Fin (t + 1) ↦
    ∑ j, ∑ i, (y j i : ℤ) = (n : ℤ) * ((b : ℤ) * t)
  have hST : (univ.filter fun x : Fin (n * a + n * b) → Fin (t + 1) ↦
      ∑ k, (x k : ℤ) = (n * b : ℕ) * (t : ℤ) + 0).card = T.card := card_equiv e fun x ↦ by
    simp [T, e, ← eI.sum_comp, Fintype.sum_prod_type, Nat.cast_mul, mul_assoc]
  let cOf : (Fin n → Fin (a + b) → Fin (t + 1)) → (Fin n → ℤ) :=
    fun y j ↦ (∑ i, (y j i : ℤ)) - (b : ℤ) * t
  have hcOf : ∀ y ∈ T, cOf y ∈ freePathSet n a b t := fun y hy ↦ mem_freePathSet_iff.mpr
    ⟨by simp [cOf, (mem_filter.mp hy).2], fun j ↦
      ⟨by have : (0 : ℤ) ≤ ∑ i, (y j i : ℤ) := sum_nonneg fun _ _ ↦ by positivity
          dsimp [cOf]; linarith,
       by have hle : ∑ i, (y j i : ℤ) ≤ ∑ _ : Fin (a + b), (t : ℤ) :=
            sum_le_sum fun i _ ↦ by exact_mod_cast Nat.lt_succ_iff.mp (y j i).isLt
          simp only [sum_const, card_fin, nsmul_eq_mul, Nat.cast_add] at hle
          dsimp [cOf]; linarith⟩⟩
  rw [hST, card_eq_sum_card_fiberwise hcOf]; refine sum_congr rfl fun c hc ↦ ?_
  have hfib : T.filter (fun y ↦ cOf y = c) = Fintype.piFinset fun j : Fin n ↦
      univ.filter fun z : Fin (a + b) → Fin (t + 1) ↦ ∑ i, (z i : ℤ) = (b : ℤ) * t + c j := by
    ext y; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, T, cOf]
    refine ⟨fun ⟨_, hy⟩ j ↦ by linarith [congrFun hy j],
      fun h ↦ ⟨?_, funext fun j ↦ by linarith [h j]⟩⟩
    rw [sum_congr rfl fun j _ ↦ h j, sum_add_distrib, sum_const, card_fin, nsmul_eq_mul,
      (mem_freePathSet_iff.mp hc).1, add_zero]
  rw [hfib, Fintype.card_piFinset, catalanPathWeight_def]
  exact prod_congr rfl fun j _ ↦ (fCount_def a b (c j) t).symm

end PathSpaces

section CyclicShifts

/-- Paper operator $R^k(\mathbf{c})_i = c_{(i + k) \bmod n}$ (`main.tex:1091`). -/
def cyclicShiftR {n : ℕ} (k : ℕ) (c : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ if h : 1 ≤ n then c ⟨(i.1 + k) % n, Nat.mod_lt _ h⟩ else 0
/-- Paper operator $L^k(\mathbf{c}) = R^{n - k \bmod n}(\mathbf{c})$ (`main.tex:1084`). -/
def cyclicShiftL {n : ℕ} (k : ℕ) (c : Fin n → ℤ) : Fin n → ℤ := cyclicShiftR (n - k % n) c
theorem cyclicShiftR_apply_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (c : Fin n → ℤ) (i : Fin n) :
    cyclicShiftR k c i = c ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩ := by simp [cyclicShiftR, hn]
theorem cyclicShiftL_def {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    cyclicShiftL k c = cyclicShiftR (n - k % n) c := by rfl
@[simp, grind =] theorem cyclicShiftR_zero {n : ℕ} (c : Fin n → ℤ) : cyclicShiftR 0 c = c := by
  funext i; rw [cyclicShiftR_apply_of_pos (Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ i))]
  exact congrArg c (Fin.ext (Nat.mod_eq_of_lt i.isLt))
theorem cyclicShiftR_mod {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    cyclicShiftR (k % n) c = cyclicShiftR k c := by
  funext i; by_cases hn : 1 ≤ n <;> simp [cyclicShiftR, hn, Nat.add_mod]
@[simp] theorem cyclicShiftR_n {n : ℕ} (c : Fin n → ℤ) : cyclicShiftR n c = c := by
  rw [← cyclicShiftR_mod, Nat.mod_self, cyclicShiftR_zero]
theorem cyclicShiftR_add {n : ℕ} (j k : ℕ) (c : Fin n → ℤ) :
    cyclicShiftR (j + k) c = cyclicShiftR j (cyclicShiftR k c) := by
  funext i; by_cases hn : 1 ≤ n <;> simp only [cyclicShiftR, hn, ↓reduceDIte]
  exact congrArg c (Fin.ext (by dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]))
@[simp, grind =] theorem cyclicShiftL_zero {n : ℕ} (c : Fin n → ℤ) :
    cyclicShiftL 0 c = c := by simp [cyclicShiftL]
theorem cyclicShiftL_mod {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    cyclicShiftL (k % n) c = cyclicShiftL k c := by simp [cyclicShiftL]
@[simp] theorem cyclicShiftL_n {n : ℕ} (c : Fin n → ℤ) :
    cyclicShiftL n c = c := by simp [cyclicShiftL]
theorem cyclicShiftL_sub {n k : ℕ} (hk : k ≤ n) (c : Fin n → ℤ) :
    cyclicShiftL (n - k) c = cyclicShiftR k c := by
  rcases eq_or_lt_of_le hk with rfl | _; · simp
  rcases eq_or_ne k 0 with rfl | _; · simp
  rw [cyclicShiftL, Nat.mod_eq_of_lt (by omega), show n - (n - k) = k by omega]
theorem cyclicShiftR_sub {n k : ℕ} (hk : k ≤ n) (c : Fin n → ℤ) :
    cyclicShiftR (n - k) c = cyclicShiftL k c := by
  simpa [show n - (n - k) = k by omega] using
    (cyclicShiftL_sub (n := n) (k := n - k) (by omega) c).symm
@[simp] theorem cyclicShiftL_cyclicShiftR {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    cyclicShiftL k (cyclicShiftR k c) = c := by
  rcases eq_or_ne n 0 with rfl | hn; · funext i; exact i.elim0
  rw [cyclicShiftL, ← cyclicShiftR_mod k, ← cyclicShiftR_add,
    Nat.sub_add_cancel (Nat.mod_lt k (Nat.pos_of_ne_zero hn)).le, cyclicShiftR_n]
@[simp] theorem cyclicShiftR_cyclicShiftL {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    cyclicShiftR k (cyclicShiftL k c) = c := by
  rcases eq_or_ne n 0 with rfl | hn; · funext i; exact i.elim0
  rw [cyclicShiftL, ← cyclicShiftR_mod k, ← cyclicShiftR_add,
    Nat.add_sub_cancel' (Nat.mod_lt k (Nat.pos_of_ne_zero hn)).le, cyclicShiftR_n]
theorem cyclicShiftL_cyclicShiftR_of_le {n m j : ℕ} (hm : m ≤ j) (c : Fin n → ℤ) :
    cyclicShiftL m (cyclicShiftR j c) = cyclicShiftR (j - m) c := by
  conv_lhs => rw [show j = m + (j - m) by omega, cyclicShiftR_add, cyclicShiftL_cyclicShiftR]
theorem cyclicShiftR_eq_iff_cyclicShiftL_eq {n : ℕ} (k : ℕ) (c c' : Fin n → ℤ) :
    cyclicShiftR k c = c' ↔ cyclicShiftL k c' = c :=
  ⟨fun h ↦ h ▸ cyclicShiftL_cyclicShiftR k c, fun h ↦ h ▸ cyclicShiftR_cyclicShiftL k c'⟩

private def rotEquiv {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + (n - k % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext <| Int.ofNat.inj <| by
    simpa [cyclicShiftL, cyclicShiftR_apply_of_pos hn] using
      congrFun (cyclicShiftR_cyclicShiftL k fun j : Fin n ↦ (j.1 : ℤ)) i
  right_inv i := Fin.ext <| Int.ofNat.inj <| by
    simpa [cyclicShiftL, cyclicShiftR_apply_of_pos hn] using
      congrFun (cyclicShiftL_cyclicShiftR k fun j : Fin n ↦ (j.1 : ℤ)) i

@[simp] theorem sum_cyclicShiftR {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    ∑ i, cyclicShiftR k c i = ∑ i, c i := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simp only [cyclicShiftR_apply_of_pos (Nat.pos_of_ne_zero hn)]
  exact (rotEquiv (Nat.pos_of_ne_zero hn) k).sum_comp c
@[simp] theorem sum_cyclicShiftL {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    ∑ i, cyclicShiftL k c i = ∑ i, c i := sum_cyclicShiftR _ c
theorem mem_freePathSet_cyclicShiftR {n a b t k : ℕ} {c : Fin n → ℤ} :
    cyclicShiftR k c ∈ freePathSet n a b t ↔ c ∈ freePathSet n a b t := by
  rcases eq_or_ne n 0 with rfl | hn0; · rw [Subsingleton.elim (cyclicShiftR k c) c]
  have hn := Nat.pos_of_ne_zero hn0; simp only [mem_freePathSet_iff, sum_cyclicShiftR]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h ((rotEquiv hn k).symm j)
    rwa [cyclicShiftR_apply_of_pos hn, show (⟨(((rotEquiv hn k).symm j).1 + k) % n,
      Nat.mod_lt _ hn⟩ : Fin n) = j from (rotEquiv hn k).apply_symm_apply j] at hj
  · rw [cyclicShiftR_apply_of_pos hn]; exact h (rotEquiv hn k j)
theorem mem_freePathSet_cyclicShiftL {n a b t k : ℕ} {c : Fin n → ℤ} :
    cyclicShiftL k c ∈ freePathSet n a b t ↔ c ∈ freePathSet n a b t := mem_freePathSet_cyclicShiftR
@[simp] theorem catalanPathWeight_cyclicShiftR (a b t : ℕ) {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    catalanPathWeight a b t (cyclicShiftR k c) = catalanPathWeight a b t c := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [catalanPathWeight_def]
  simp only [catalanPathWeight_def, cyclicShiftR_apply_of_pos (Nat.pos_of_ne_zero hn)]
  exact (rotEquiv (Nat.pos_of_ne_zero hn) k).prod_comp fun j ↦ fCount a b (c j) t
@[simp] theorem catalanPathWeight_cyclicShiftL (a b t : ℕ) {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    catalanPathWeight a b t (cyclicShiftL k c) = catalanPathWeight a b t c :=
  catalanPathWeight_cyclicShiftR a b t _ c

/-- Cyclic shift equivalence class `{R^0(c), ..., R^{n-1}(c)}` (`main.tex:1138`). -/
def cyclicOrbit {n : ℕ} (c : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  (Finset.range n).image fun k ↦ cyclicShiftR k c
theorem cyclicOrbit_def {n : ℕ} (c : Fin n → ℤ) :
    cyclicOrbit c = (Finset.range n).image fun k ↦ cyclicShiftR k c := by rfl
theorem mem_cyclicOrbit_iff {n : ℕ} (hn : 1 ≤ n) {c c' : Fin n → ℤ} :
    c' ∈ cyclicOrbit c ↔ ∃ k, cyclicShiftR k c = c' := by
  rw [cyclicOrbit_def, mem_image]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k % n, mem_range.mpr (Nat.mod_lt k hn), by rwa [cyclicShiftR_mod]⟩⟩
theorem self_mem_cyclicOrbit {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℤ) : c ∈ cyclicOrbit c :=
  (mem_cyclicOrbit_iff hn).mpr ⟨0, cyclicShiftR_zero c⟩
theorem cyclicOrbit_eq_of_mem {n : ℕ} {c c' : Fin n → ℤ} (h : c' ∈ cyclicOrbit c) :
    cyclicOrbit c' = cyclicOrbit c := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp [cyclicOrbit_def]
  have hn := Nat.pos_of_ne_zero hn0; obtain ⟨k, rfl⟩ := (mem_cyclicOrbit_iff hn).mp h
  ext d; simp only [mem_cyclicOrbit_iff hn]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j + k, by rwa [cyclicShiftR_add]⟩, fun ⟨j, hj⟩ ↦ ⟨j + (n - k % n), by
    rw [cyclicShiftR_add, cyclicShiftR_sub (Nat.mod_lt k hn).le, cyclicShiftL_mod,
      cyclicShiftL_cyclicShiftR, hj]⟩⟩

theorem pathPrefix_cyclicShiftR {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ} (hsum : ∑ i, c i = 0)
    (k : ℕ) {m : ℕ} (hm : m ≤ n) :
    pathPrefix (cyclicShiftR k c) m = pathPrefix c ((k + m) % n) - pathPrefix c (k % n) := by
  induction m with | zero => simp | succ m ih =>
  rw [pathPrefix_succ_of_lt _ hm, ih (Nat.le_of_succ_le hm), cyclicShiftR_apply_of_pos hn]
  have hr : (k + m) % n < n := Nat.mod_lt _ hn
  rw [show c ⟨(m + k) % n, Nat.mod_lt _ hn⟩ = c ⟨(k + m) % n, hr⟩ from
    congrArg c (Fin.ext (by dsimp; rw [Nat.add_comm]))]
  have hstep : pathPrefix c ((k + (m + 1)) % n) =
      pathPrefix c ((k + m) % n) + c ⟨(k + m) % n, hr⟩ := by
    rw [← pathPrefix_succ_of_lt c hr]
    by_cases h1 : (k + m) % n + 1 < n
    · rw [← Nat.add_assoc, Nat.add_mod (k + m) 1 n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt h1]
    · have hm0 : (k + (m + 1)) % n = 0 := by
        rcases eq_or_lt_of_le hn with rfl | hgt; · exact Nat.mod_one _
        rw [← Nat.add_assoc, Nat.add_mod (k + m) 1 n, Nat.mod_eq_of_lt hgt,
          show (k + m) % n + 1 = n by omega, Nat.mod_self]
      rw [hm0, pathPrefix_zero, show (k + m) % n + 1 = n by omega, pathPrefix_length, hsum]
  linarith

theorem isNonnegPath_cyclicShiftR_iff {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ} (hsum : ∑ i, c i = 0)
    {k : ℕ} (hk : k < n) :
    IsNonnegPath (cyclicShiftR k c) ↔ ∀ j < n, pathPrefix c k ≤ pathPrefix c j := by
  rw [isNonnegPath_iff_pathPrefix]; refine ⟨fun h j hj ↦ ?_, fun h m hm ↦ ?_⟩
  · have h0 := h ((j + n - k) % n) (Nat.mod_lt _ hn).le
    rw [pathPrefix_cyclicShiftR hn hsum k (Nat.mod_lt _ hn).le,
      show (k + (j + n - k) % n) % n = j by
        rw [Nat.add_comm, Nat.mod_add_mod, show j + n - k + k = j + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj], Nat.mod_eq_of_lt hk] at h0; linarith
  · rw [pathPrefix_cyclicShiftR hn hsum k hm, Nat.mod_eq_of_lt hk]
    linarith [h ((k + m) % n) (Nat.mod_lt _ hn)]

/-- **Lemma 5.2** (`Lemma \ref{eqclass}`, `main.tex:1139-1145`). -/
theorem exists_isNonnegPath_mem_cyclicOrbit {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ}
    (hsum : ∑ i, c i = 0) : ∃ c' ∈ cyclicOrbit c, IsNonnegPath c' := by
  have hne : ((range n).image (pathPrefix c)).Nonempty :=
    image_nonempty.mpr (nonempty_range_iff.mpr (by omega))
  obtain ⟨k, hk_mem, hk_eq⟩ := mem_image.mp (min'_mem _ hne)
  refine ⟨cyclicShiftR k c, (mem_cyclicOrbit_iff hn).mpr ⟨k, rfl⟩,
    (isNonnegPath_cyclicShiftR_iff hn hsum (mem_range.mp hk_mem)).mpr fun j hj ↦ ?_⟩
  rw [hk_eq]; exact min'_le _ _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)

/-- Rightmost-minimum left shift (`main.tex:1431-1435`). -/
theorem exists_least_cyclicShiftL_isNonnegPath {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ}
    (hsum : ∑ i, c i = 0) (hneg : ¬ IsNonnegPath c) :
    ∃ k, 1 ≤ k ∧ k < n ∧ (∀ j < n, pathPrefix c k ≤ pathPrefix c j) ∧
      (∀ j, k < j → j < n → pathPrefix c k < pathPrefix c j) ∧
      IsNonnegPath (cyclicShiftL (n - k) c) ∧ 0 < cyclicShiftL (n - k) c ⟨0, by omega⟩ ∧
      ∀ m, 1 ≤ m → m < n - k → ¬ IsNonnegPath (cyclicShiftL m c) := by
  set S := (range n).filter fun k ↦ ∀ j < n, pathPrefix c k ≤ pathPrefix c j
  have hS : S.Nonempty := by
    obtain ⟨c', hc', hnn⟩ := exists_isNonnegPath_mem_cyclicOrbit hn hsum
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hc'
    exact ⟨k, mem_filter.mpr ⟨hk, (isNonnegPath_cyclicShiftR_iff hn hsum (mem_range.mp hk)).mp hnn⟩⟩
  let k := S.max' hS; have hk_mem := max'_mem S hS
  have hk_lt : k < n := mem_range.mp (mem_filter.mp hk_mem).1
  have hk_min : ∀ j < n, pathPrefix c k ≤ pathPrefix c j := (mem_filter.mp hk_mem).2
  have hk_neg : pathPrefix c k < 0 := by
    by_contra hge; refine hneg (isNonnegPath_iff_pathPrefix.mpr fun m hm ↦ ?_)
    rcases eq_or_lt_of_le hm with rfl | hlt; · rw [pathPrefix_length, hsum]
    linarith [hk_min m hlt]
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have := pathPrefix_zero c; rw [show k = 0 by omega] at hk_neg; linarith
  have hk_str : ∀ j, k < j → j < n → pathPrefix c k < pathPrefix c j := fun j hkj hjn ↦
    lt_of_le_of_ne (hk_min j hjn) fun heq ↦ hkj.not_ge <| le_max' S j <|
      mem_filter.mpr ⟨mem_range.mpr hjn, fun i hi ↦ heq ▸ hk_min i hi⟩
  have hsh := cyclicShiftL_sub hk_lt.le c
  refine ⟨k, hk_pos, hk_lt, hk_min, hk_str, hsh ▸
    (isNonnegPath_cyclicShiftR_iff hn hsum hk_lt).mpr hk_min, ?_, fun m hm1 hmlt hnn ↦ ?_⟩
  · rw [hsh, cyclicShiftR_apply_of_pos hn]; simp only [Nat.zero_add, Nat.mod_eq_of_lt hk_lt]
    have h1 := pathPrefix_succ_of_lt c hk_lt
    by_cases hk1 : k + 1 < n; · linarith [hk_str (k + 1) (by omega) hk1]
    rw [show k + 1 = n by omega, pathPrefix_length, hsum] at h1; linarith
  · rw [← cyclicShiftR_sub (by omega : m ≤ n)] at hnn
    exact (hk_str (n - m) (by omega) (by omega)).not_ge
      ((isNonnegPath_cyclicShiftR_iff hn hsum (by omega : n - m < n)).mp hnn k hk_lt)

theorem card_filter_cyclicShiftR_eq_of_least_shiftL {n T m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {c c'' : Fin n → ℤ} (hneg : ¬ IsNonnegPath c)
    (hleast : ∀ m, 1 ≤ m → m < m₀ → ¬ IsNonnegPath (cyclicShiftL m c))
    (hnn₀ : IsNonnegPath c'') (hnnT : IsNonnegPath (cyclicShiftR T c'')) :
    ((range T).filter fun j ↦ cyclicShiftR j c'' = c).card =
      ((range T).filter fun r ↦ cyclicShiftR r c'' = cyclicShiftL m₀ c).card := by
  have hge : ∀ d, IsNonnegPath d → ∀ k < m₀, cyclicShiftR k d ≠ c := fun d hd k hkm hkd ↦ by
    rcases eq_or_ne k 0 with rfl | _; · rw [cyclicShiftR_zero] at hkd; exact hneg (hkd ▸ hd)
    exact hleast k (by omega) hkm
      ((by rw [← hkd, cyclicShiftL_cyclicShiftR] : cyclicShiftL k c = d) ▸ hd)
  refine card_bij (fun j _ ↦ j - m₀) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ _ ↦ ?_) fun r hr ↦ ?_
  · obtain ⟨hjT, hjEq⟩ := mem_filter.mp hj
    have hjm : m₀ ≤ j := by_contra fun hlt ↦ hge c'' hnn₀ j (by omega) hjEq
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hjT; omega),
      by rw [← cyclicShiftL_cyclicShiftR_of_le hjm, hjEq]⟩
  · have : m₀ ≤ j₁ := by_contra fun hlt ↦ hge c'' hnn₀ j₁ (by omega) (mem_filter.mp hj₁).2
    have : m₀ ≤ j₂ := by_contra fun hlt ↦ hge c'' hnn₀ j₂ (by omega) (mem_filter.mp hj₂).2; omega
  · obtain ⟨hrT, hrEq⟩ := mem_filter.mp hr; have := mem_range.mp hrT
    have hj_eq : cyclicShiftR (r + m₀) c'' = c := by
      rw [Nat.add_comm, cyclicShiftR_add, hrEq, cyclicShiftR_cyclicShiftL]
    have hrm_lt : r + m₀ < T := by_contra fun hgeT ↦ hge (cyclicShiftR T c'') hnnT (r + m₀ - T)
      (by omega) (by rw [← cyclicShiftR_add, show r + m₀ - T + T = r + m₀ by omega, hj_eq])
    exact ⟨r + m₀, mem_filter.mpr ⟨mem_range.mpr hrm_lt, hj_eq⟩, by omega⟩

theorem rightmost_min_shift_last_eq_zero_counterexample :
    let c : Fin 3 → ℤ := ![-1, 0, 1]
    c ∈ freePathSet 3 1 1 1 ∧ ¬ IsNonnegPath c ∧ pathPrefix c 2 = -1 ∧
      (∀ j < 3, pathPrefix c 2 ≤ pathPrefix c j) ∧
      cyclicShiftL (3 - 2) c ∈ catalanPathSet 3 1 1 1 ∧
      cyclicShiftL (3 - 2) c ∉ catalanBarPathSet 3 1 1 1 := by decide

/-- **Lemma 5.3** (`Lemma \ref{fjf}`, `main.tex:1150-1194`). -/
theorem freePathSet_filter_isNonnegPath (n a b t : ℕ) :
    (freePathSet n a b t).filter IsNonnegPath = catalanPathSet n a b t := by
  ext c; simp only [mem_filter, mem_freePathSet_iff, mem_catalanPathSet_iff]
  refine ⟨fun ⟨⟨hsum, hfree⟩, hnn⟩ ↦ ⟨hsum, hnn, fun j ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hsum, hnn, hbounds⟩ ↦ ⟨⟨hsum, fun j ↦ ⟨?_, ?_⟩⟩, hnn⟩⟩
  · have hp := isNonnegPath_iff_pathPrefix.mp hnn (j.1 + 1) (by omega)
    rw [pathPrefix_succ_of_lt c j.isLt] at hp
    have hlt : pathPrefix c j.1 ≤ (j.1 : ℤ) * ((a : ℤ) * t) := by
      rw [pathPrefix_def, show univ.filter (fun i : Fin n ↦ i.1 < j.1) = Iio j by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]]
      exact (sum_le_sum fun i _ ↦ (hfree i).2).trans_eq (by simp)
    have h2 : -(t : ℤ) * (j.1 * a : ℕ) ≤ c j := by push_cast; linarith
    rcases min_cases b (j.1 * a) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith [(hfree j).1]
  · have hp0 := isNonnegPath_iff_pathPrefix.mp hnn j.1 j.isLt.le
    have hsp := sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i.1 < j.1 + 1) c
    rw [← pathPrefix_def, pathPrefix_succ_of_lt c j.isLt, hsum,
      show univ.filter (fun i : Fin n ↦ ¬ i.1 < j.1 + 1) = Ioi j by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_Ioi, Fin.lt_def]; omega] at hsp
    have hgt : -((n - 1 - j.1 : ℕ) : ℤ) * ((b : ℤ) * t) ≤ ∑ i ∈ Ioi j, c i := by
      have := sum_le_sum (s := Ioi j) fun i _ ↦ (hfree i).1
      rw [sum_const, Fin.card_Ioi, nsmul_eq_mul] at this; linarith
    have h2 : c j ≤ (t : ℤ) * ((n - 1 - j.1) * b : ℕ) := by push_cast; linarith
    rcases min_cases a ((n - 1 - j.1) * b) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
      linarith [(hfree j).2]
  · have hle : ((min b (j.1 * a) : ℕ) : ℤ) ≤ b := by exact_mod_cast Nat.min_le_left _ _
    linarith [(hbounds j).1, Int.mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℤ) ≤ t)]
  · have hle : ((min a ((n - 1 - j.1) * b) : ℕ) : ℤ) ≤ a := by exact_mod_cast Nat.min_le_left _ _
    linarith [(hbounds j).2, Int.mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℤ) ≤ t)]

theorem catalanPathSet_subset_freePathSet (n a b t : ℕ) :
    catalanPathSet n a b t ⊆ freePathSet n a b t := by
  rw [← freePathSet_filter_isNonnegPath]; exact filter_subset _ _
theorem catalanBarPathSet_subset_catalanPathSet (n a b t : ℕ) :
    catalanBarPathSet n a b t ⊆ catalanPathSet n a b t := filter_subset _ _
theorem freePathSet_eq_biUnion_cyclicOrbit {n : ℕ} (hn : 1 ≤ n) (a b t : ℕ) :
    freePathSet n a b t = (catalanPathSet n a b t).biUnion cyclicOrbit := by
  ext c; simp only [mem_biUnion]; refine ⟨fun hc ↦ ?_, fun ⟨c₀, hc₀, hco⟩ ↦ ?_⟩
  · obtain ⟨c₀, hc₀_orb, hnn₀⟩ :=
      exists_isNonnegPath_mem_cyclicOrbit hn (mem_freePathSet_iff.mp hc).1
    obtain ⟨k, rfl⟩ := (mem_cyclicOrbit_iff hn).mp hc₀_orb
    refine ⟨cyclicShiftR k c, ?_,
      (cyclicOrbit_eq_of_mem hc₀_orb).symm ▸ self_mem_cyclicOrbit hn c⟩
    rw [← freePathSet_filter_isNonnegPath, mem_filter]
    exact ⟨mem_freePathSet_cyclicShiftR.mpr hc, hnn₀⟩
  · obtain ⟨k, rfl⟩ := (mem_cyclicOrbit_iff hn).mp hco
    exact mem_freePathSet_cyclicShiftR.mpr (catalanPathSet_subset_freePathSet n a b t hc₀)

end CyclicShifts

section CompositionsAndReturn

/-- Positive-part composition of `n` (`main.tex:254`). -/
def IsComp (n : ℕ) (σ : List ℕ) : Prop := (∀ x ∈ σ, 1 ≤ x) ∧ σ.sum = n
@[simp, grind =] theorem isComp_iff {n : ℕ} {σ : List ℕ} :
    IsComp n σ ↔ (∀ x ∈ σ, 1 ≤ x) ∧ σ.sum = n := by rfl

/-- Multi-part composition of `n` with all parts `≥ 2` (`main.tex:256`). -/
def IsGammaComp (n : ℕ) (σ : List ℕ) : Prop := 2 ≤ σ.length ∧ (∀ x ∈ σ, 2 ≤ x) ∧ σ.sum = n
@[simp, grind =] theorem isGammaComp_iff {n : ℕ} {σ : List ℕ} :
    IsGammaComp n σ ↔ 2 ≤ σ.length ∧ (∀ x ∈ σ, 2 ≤ x) ∧ σ.sum = n := by rfl
theorem IsGammaComp.isComp {n : ℕ} {σ : List ℕ} (h : IsGammaComp n σ) : IsComp n σ :=
  isComp_iff.mpr ⟨fun x hx ↦ le_trans (by omega) ((isGammaComp_iff.mp h).2.1 x hx),
    (isGammaComp_iff.mp h).2.2⟩
theorem IsGammaComp.ne_nil {n : ℕ} {σ : List ℕ} (h : IsGammaComp n σ) : σ ≠ [] := by
  have := (isGammaComp_iff.mp h).1; rintro rfl; simp at this

/-- Cyclic equivalence $\sigma \sim \tau$ on compositions (`main.tex:255`). -/
def CompCyclicEquiv (σ τ : List ℕ) : Prop := ∃ k, σ.rotate k = τ
theorem compCyclicEquiv_def (σ τ : List ℕ) : CompCyclicEquiv σ τ ↔ ∃ k, σ.rotate k = τ := by rfl
theorem CompCyclicEquiv.refl (σ : List ℕ) : CompCyclicEquiv σ σ := ⟨0, List.rotate_zero σ⟩
theorem CompCyclicEquiv.length_eq {σ τ : List ℕ} (h : CompCyclicEquiv σ τ) :
    σ.length = τ.length := by
  obtain ⟨k, rfl⟩ := (compCyclicEquiv_def σ τ).mp h; exact (List.length_rotate σ k).symm
theorem CompCyclicEquiv.sum_eq {σ τ : List ℕ} (h : CompCyclicEquiv σ τ) : σ.sum = τ.sum := by
  obtain ⟨k, rfl⟩ := (compCyclicEquiv_def σ τ).mp h; exact (List.rotate_perm σ k).sum_eq.symm
theorem CompCyclicEquiv.symm {σ τ : List ℕ} (h : CompCyclicEquiv σ τ) : CompCyclicEquiv τ σ := by
  rw [compCyclicEquiv_def] at h ⊢; obtain ⟨k, rfl⟩ := h
  rcases eq_or_ne σ.length 0 with h0 | hne
  · rw [List.length_eq_zero_iff.mp h0]; exact ⟨0, rfl⟩
  · exact ⟨σ.length - k % σ.length, by rw [← List.rotate_mod σ k, List.rotate_rotate,
      Nat.add_sub_cancel' (Nat.mod_lt k (Nat.pos_of_ne_zero hne)).le, List.rotate_length]⟩
theorem CompCyclicEquiv.trans {σ τ υ : List ℕ} (h₁ : CompCyclicEquiv σ τ)
    (h₂ : CompCyclicEquiv τ υ) : CompCyclicEquiv σ υ := by
  rw [compCyclicEquiv_def] at h₁ h₂ ⊢; obtain ⟨k₁, rfl⟩ := h₁; obtain ⟨k₂, rfl⟩ := h₂
  exact ⟨k₁ + k₂, (List.rotate_rotate σ k₁ k₂).symm⟩
theorem CompCyclicEquiv.isGammaComp_iff {n : ℕ} {σ τ : List ℕ} (h : CompCyclicEquiv σ τ) :
    IsGammaComp n σ ↔ IsGammaComp n τ := by
  obtain ⟨k, rfl⟩ := (compCyclicEquiv_def σ τ).mp h
  simp [Papers.arxiv_2110_11549.isGammaComp_iff, (List.rotate_perm σ k).sum_eq]

/-- Cyclic rotation orbit of `σ : List ℕ`. -/
def compOrbit (σ : List ℕ) : Finset (List ℕ) := (Finset.range σ.length).image σ.rotate
theorem compOrbit_def (σ : List ℕ) :
    compOrbit σ = (Finset.range σ.length).image σ.rotate := by rfl
theorem mem_compOrbit_iff {σ τ : List ℕ} (hσ : σ ≠ []) :
    τ ∈ compOrbit σ ↔ CompCyclicEquiv σ τ := by
  rw [compOrbit_def, compCyclicEquiv_def, mem_image]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k % σ.length,
    mem_range.mpr (Nat.mod_lt k (List.length_pos_iff.mpr hσ)), by rwa [List.rotate_mod]⟩⟩
theorem self_mem_compOrbit {σ : List ℕ} (hσ : σ ≠ []) : σ ∈ compOrbit σ :=
  (mem_compOrbit_iff hσ).mpr (CompCyclicEquiv.refl σ)
theorem compOrbit_eq_of_compCyclicEquiv {σ τ : List ℕ} (h : CompCyclicEquiv σ τ) :
    compOrbit σ = compOrbit τ := by
  by_cases hσ : σ = []
  · subst hσ; obtain ⟨k, rfl⟩ := (compCyclicEquiv_def _ _).mp h; simp [compOrbit_def]
  have hτ : τ ≠ [] := fun h0 ↦ hσ (List.length_eq_zero_iff.mp (h.length_eq.trans (by simp [h0])))
  ext υ; rw [mem_compOrbit_iff hσ, mem_compOrbit_iff hτ]; exact ⟨h.symm.trans, h.trans⟩

/-- Cyclic equivalence class size $d(\sigma)$ (`main.tex:257`). -/
def compOrbitCard (σ : List ℕ) : ℕ := (compOrbit σ).card
theorem compOrbitCard_def (σ : List ℕ) : compOrbitCard σ = (compOrbit σ).card := by rfl

/-- Least cyclic period $p(\sigma)$ (`main.tex:1206`). -/
def compLeastPeriod (σ : List ℕ) : ℕ :=
  if h : σ = [] then 0 else ((Icc 1 σ.length).filter fun p ↦ σ.rotate p = σ).min'
    ⟨σ.length, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨List.length_pos_iff.mpr h, le_rfl⟩, List.rotate_length σ⟩⟩
private lemma compLeastPeriod_mem {σ : List ℕ} (hσ : σ ≠ []) :
    compLeastPeriod σ ∈ (Icc 1 σ.length).filter fun p ↦ σ.rotate p = σ := by
  simp only [compLeastPeriod, hσ, ↓reduceDIte]; exact min'_mem _ _
theorem compLeastPeriod_pos {σ : List ℕ} (hσ : σ ≠ []) : 1 ≤ compLeastPeriod σ :=
  (mem_Icc.mp (mem_filter.mp (compLeastPeriod_mem hσ)).1).1
theorem compLeastPeriod_le_length (σ : List ℕ) : compLeastPeriod σ ≤ σ.length := by
  by_cases hσ : σ = []; · simp [compLeastPeriod, hσ]
  exact (mem_Icc.mp (mem_filter.mp (compLeastPeriod_mem hσ)).1).2
theorem rotate_compLeastPeriod (σ : List ℕ) : σ.rotate (compLeastPeriod σ) = σ := by
  by_cases hσ : σ = []; · simp [hσ]
  exact (mem_filter.mp (compLeastPeriod_mem hσ)).2
private lemma rotate_mul_compLeastPeriod (σ : List ℕ) (q : ℕ) :
    σ.rotate (compLeastPeriod σ * q) = σ := by
  induction q with | zero => simp | succ q ih =>
  rw [Nat.mul_succ, ← List.rotate_rotate, ih, rotate_compLeastPeriod]
theorem rotate_eq_self_iff_dvd {σ : List ℕ} (hσ : σ ≠ []) (k : ℕ) :
    σ.rotate k = σ ↔ compLeastPeriod σ ∣ k := by
  have hp_pos := compLeastPeriod_pos hσ
  refine ⟨fun hk ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ rotate_mul_compLeastPeriod σ q⟩
  have hmod : σ.rotate (k % compLeastPeriod σ) = σ := by
    conv_rhs => rw [← hk, ← Nat.div_add_mod k (compLeastPeriod σ),
      ← List.rotate_rotate, rotate_mul_compLeastPeriod]
  by_contra hnd; have hr_pos := Nat.pos_of_ne_zero fun h0 ↦ hnd (Nat.dvd_of_mod_eq_zero h0)
  have hle : compLeastPeriod σ ≤ k % compLeastPeriod σ := by
    conv_lhs => simp only [compLeastPeriod, hσ, ↓reduceDIte]
    exact min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hr_pos, (Nat.mod_lt k hp_pos).le.trans (compLeastPeriod_le_length σ)⟩, hmod⟩)
  have := Nat.mod_lt k hp_pos; omega
theorem compLeastPeriod_dvd_length (σ : List ℕ) : compLeastPeriod σ ∣ σ.length := by
  by_cases hσ : σ = []; · simp [compLeastPeriod, hσ]
  exact (rotate_eq_self_iff_dvd hσ σ.length).mp (List.rotate_length σ)

theorem compLeastPeriod_eq_compOrbitCard (σ : List ℕ) : compLeastPeriod σ = compOrbitCard σ := by
  by_cases hσ : σ = []; · simp [compLeastPeriod, compOrbitCard_def, compOrbit_def, hσ]
  have hp_pos := compLeastPeriod_pos hσ
  have horb : compOrbit σ = (range (compLeastPeriod σ)).image σ.rotate := by
    refine Subset.antisymm (fun τ hτ ↦ ?_)
      (image_subset_image (range_mono (compLeastPeriod_le_length σ)))
    obtain ⟨k, _, rfl⟩ := mem_image.mp hτ
    refine mem_image.mpr ⟨k % compLeastPeriod σ, mem_range.mpr (Nat.mod_lt k hp_pos), ?_⟩
    conv_rhs => rw [← Nat.div_add_mod k (compLeastPeriod σ),
      ← List.rotate_rotate, rotate_mul_compLeastPeriod]
  have hinj : Set.InjOn σ.rotate (range (compLeastPeriod σ)) := by
    have haux (i j : ℕ) (hij : i ≤ j) (hjp : j < compLeastPeriod σ)
        (heq : σ.rotate i = σ.rotate j) : i = j := by
      have hp_len := compLeastPeriod_le_length σ
      have hrot := congrArg (fun l ↦ l.rotate (σ.length - i)) heq
      rw [List.rotate_rotate, show i + (σ.length - i) = σ.length by omega, List.rotate_length,
        List.rotate_rotate, show j + (σ.length - i) = σ.length + (j - i) by omega,
        ← List.rotate_rotate, List.rotate_length] at hrot
      have := Nat.eq_zero_of_dvd_of_lt ((rotate_eq_self_iff_dvd hσ (j - i)).mp hrot.symm)
        (by omega); omega
    intro i hi j hj heq; rcases le_total i j with h | h
    · exact haux i j h (mem_range.mp (mem_coe.mp hj)) heq
    · exact (haux j i h (mem_range.mp (mem_coe.mp hi)) heq.symm).symm
  rw [compOrbitCard_def, horb, card_image_of_injOn hinj, card_range]

/-- Period sum $T(\sigma) = \sigma_1 + \cdots + \sigma_{p(\sigma)}$ (`\eqref{1208}`). -/
def compPeriodSum (σ : List ℕ) : ℕ := (σ.take (compLeastPeriod σ)).sum
theorem compPeriodSum_def (σ : List ℕ) :
    compPeriodSum σ = (σ.take (compLeastPeriod σ)).sum := by rfl

theorem compPeriodSum_mul_length (σ : List ℕ) :
    compPeriodSum σ * σ.length = σ.sum * compOrbitCard σ := by
  by_cases hσ : σ = []; · simp [compPeriodSum_def, hσ]
  obtain ⟨q, hlen⟩ := compLeastPeriod_dvd_length σ
  have hblk : ∀ r ≤ q, (σ.take (compLeastPeriod σ * r)).sum = compPeriodSum σ * r := fun r ↦ by
    induction r with | zero => intro _; simp | succ r ih =>
    intro hr; have hpr : compLeastPeriod σ * r ≤ σ.length := hlen ▸ Nat.mul_le_mul_left _ (by omega)
    have hrot := (List.rotate_eq_drop_append_take hpr).symm.trans (rotate_mul_compLeastPeriod σ r)
    have hdl : compLeastPeriod σ ≤ (σ.drop (compLeastPeriod σ * r)).length := by
      rw [List.length_drop, hlen, ← Nat.mul_sub_left_distrib]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hdt : (σ.drop (compLeastPeriod σ * r)).take (compLeastPeriod σ) =
        σ.take (compLeastPeriod σ) := by
      have h := congrArg (List.take (compLeastPeriod σ)) hrot
      rwa [List.take_append_of_le_length hdl] at h
    rw [Nat.mul_succ, List.take_add, List.sum_append, ih (by omega), hdt, ← compPeriodSum_def]; ring
  have htot := hblk q le_rfl; rw [← hlen, List.take_length] at htot
  rw [htot, ← compLeastPeriod_eq_compOrbitCard, hlen]; ring
theorem compPeriodSum_eq_div {σ : List ℕ} (hσ : σ ≠ []) :
    compPeriodSum σ = σ.sum * compOrbitCard σ / σ.length := by
  rw [← compPeriodSum_mul_length, Nat.mul_div_cancel _ (List.length_pos_iff.mpr hσ)]

private def gammaCompFinset (n : ℕ) : Finset (List ℕ) :=
  (Icc 2 n).biUnion fun len ↦
    ((Fintype.piFinset fun _ : Fin len ↦ Icc 2 n).image List.ofFn).filter fun σ ↦ σ.sum = n
private lemma mem_gammaCompFinset_iff {n : ℕ} {σ : List ℕ} :
    σ ∈ gammaCompFinset n ↔ IsGammaComp n σ := by
  rw [gammaCompFinset, isGammaComp_iff, mem_biUnion]
  refine ⟨fun ⟨len, hlen, hmem⟩ ↦ ?_, fun ⟨hlen2, hall2, hsum⟩ ↦ ?_⟩
  · obtain ⟨himg, hsum⟩ := mem_filter.mp hmem; obtain ⟨f, hf, rfl⟩ := mem_image.mp himg
    refine ⟨by simp [(mem_Icc.mp hlen).1], fun x hx ↦ ?_, hsum⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (mem_Icc.mp (Fintype.mem_piFinset.mp hf i)).1
  · have hls : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → l.length ≤ l.sum := fun l hl ↦ by
      induction l with | nil => simp | cons a _ ih =>
      have := hl a List.mem_cons_self
      have := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx); simp; omega
    exact ⟨σ.length, mem_Icc.mpr ⟨hlen2, hsum ▸ hls σ hall2⟩,
      mem_filter.mpr ⟨mem_image.mpr ⟨fun i ↦ σ[i.1],
        Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr ⟨hall2 _ (List.getElem_mem i.isLt),
          hsum ▸ List.le_sum_of_mem (List.getElem_mem i.isLt)⟩, List.ofFn_getElem⟩, hsum⟩⟩

/-- Canonical lexicographically minimal transversal $\Gamma_n$ (`main.tex:256, 984`). -/
def GammaSet (n : ℕ) : Finset (List ℕ) :=
  (gammaCompFinset n).filter fun σ ↦ ∀ τ ∈ compOrbit σ, σ ≤ τ
@[simp, grind =] theorem mem_GammaSet_iff {n : ℕ} {σ : List ℕ} :
    σ ∈ GammaSet n ↔ IsGammaComp n σ ∧ ∀ τ ∈ compOrbit σ, σ ≤ τ := by
  rw [GammaSet, mem_filter, mem_gammaCompFinset_iff]
theorem existsUnique_mem_GammaSet_of_isGammaComp {n : ℕ} {σ : List ℕ} (hσ : IsGammaComp n σ) :
    ∃! τ, τ ∈ GammaSet n ∧ CompCyclicEquiv σ τ := by
  have hne : (compOrbit σ).Nonempty := ⟨σ, self_mem_compOrbit hσ.ne_nil⟩
  let τ₀ := (compOrbit σ).min' hne; have hτ₀ := min'_mem _ hne
  have heq₀ := (mem_compOrbit_iff hσ.ne_nil).mp hτ₀
  refine ⟨τ₀, ⟨mem_GammaSet_iff.mpr ⟨heq₀.isGammaComp_iff.mp hσ, fun u hu ↦ ?_⟩, heq₀⟩,
    fun τ ⟨hτG, heq⟩ ↦ le_antisymm
      ((mem_GammaSet_iff.mp hτG).2 τ₀ ((compOrbit_eq_of_compCyclicEquiv heq) ▸ hτ₀))
      (min'_le _ τ ((mem_compOrbit_iff hσ.ne_nil).mpr heq))⟩
  rw [(compOrbit_eq_of_compCyclicEquiv heq₀).symm] at hu; exact min'_le _ u hu
theorem eq_of_mem_GammaSet_of_compCyclicEquiv {n : ℕ} {σ τ : List ℕ}
    (hσ : σ ∈ GammaSet n) (hτ : τ ∈ GammaSet n) (heq : CompCyclicEquiv σ τ) : σ = τ :=
  (existsUnique_mem_GammaSet_of_isGammaComp (mem_GammaSet_iff.mp hσ).1).unique
    ⟨hσ, CompCyclicEquiv.refl σ⟩ ⟨hτ, heq⟩

private lemma fin_val_eq {n : ℕ} (c : Fin n → ℤ) {i j : ℕ} (hi : i < n) (hj : j < n) (h : i = j) :
    c ⟨i, hi⟩ = c ⟨j, hj⟩ := by subst h; rfl

private def concatPathEmb (m : ℕ) (τ : List ℕ) :
    ((Fin m → ℤ) × (Fin τ.sum → ℤ)) ↪ (Fin (m :: τ).sum → ℤ) where
  toFun p := Fin.append p.1 p.2 ∘ Fin.cast List.sum_cons
  inj' p₁ p₂ h := by
    have hc : Fin.append p₁.1 p₁.2 = Fin.append p₂.1 p₂.2 := funext fun k ↦
      congrFun h (Fin.cast List.sum_cons.symm k)
    exact Prod.ext
      (funext fun i ↦ (Fin.append_left p₁.1 p₁.2 i).symm.trans
        ((congrFun hc (Fin.castAdd τ.sum i)).trans (Fin.append_left p₂.1 p₂.2 i)))
      (funext fun j ↦ (Fin.append_right p₁.1 p₁.2 j).symm.trans
        ((congrFun hc (Fin.natAdd m j)).trans (Fin.append_right p₂.1 p₂.2 j)))

/-- Concatenated strict-return Catalan path set $\overline{\mathcal{C}}_\sigma^{a,b}$
(`main.tex:1067, 1128`). -/
def catalanBarCompPathSet (a b t : ℕ) : (σ : List ℕ) → Finset (Fin σ.sum → ℤ)
  | [] => {0}
  | m :: τ => (catalanBarPathSet m a b t ×ˢ catalanBarCompPathSet a b t τ).map (concatPathEmb m τ)

theorem mem_catalanBarCompPathSet_cons_iff {m a b t : ℕ} {τ : List ℕ}
    {c : Fin (m :: τ).sum → ℤ} :
    c ∈ catalanBarCompPathSet a b t (m :: τ) ↔
      (fun i : Fin m ↦ c ⟨i.1, by simp; omega⟩) ∈ catalanBarPathSet m a b t ∧
        (fun j : Fin τ.sum ↦ c ⟨m + j.1, by simp⟩) ∈ catalanBarCompPathSet a b t τ := by
  rw [catalanBarCompPathSet, mem_map]
  refine ⟨fun ⟨p, hp, heq⟩ ↦ ?_, fun ⟨hc1, hc2⟩ ↦ ⟨(_, _), mem_product.mpr ⟨hc1, hc2⟩, ?_⟩⟩
  · obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have hc : Fin.append p.1 p.2 = c ∘ Fin.cast List.sum_cons.symm := funext fun k ↦
      congrFun heq (Fin.cast List.sum_cons.symm k)
    exact ⟨(funext fun i ↦ (Fin.append_left p.1 p.2 i).symm.trans
        (congrFun hc (Fin.castAdd τ.sum i))).symm ▸ hp1,
      (funext fun j ↦ (Fin.append_right p.1 p.2 j).symm.trans
        (congrFun hc (Fin.natAdd m j))).symm ▸ hp2⟩
  · ext k; change Fin.append _ _ (Fin.cast List.sum_cons k) = c k
    have hk : ∀ i : Fin (m + τ.sum), Fin.append (fun i : Fin m ↦ c ⟨i.1, by simp; omega⟩)
        (fun j : Fin τ.sum ↦ c ⟨m + j.1, by simp⟩) i = c ⟨i.1, by simp [i.isLt]⟩ :=
      Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _ j)
    exact (hk (Fin.cast List.sum_cons k)).trans (congrArg c (Fin.ext rfl))

theorem catalanBarCompPathSet_singleton (n a b t : ℕ) :
    (catalanBarCompPathSet a b t [n]).map ⟨fun c ↦ c ∘ Fin.cast List.sum_singleton.symm,
      fun _ _ hc ↦ funext fun i ↦ congrFun hc (Fin.cast List.sum_singleton i)⟩ =
      catalanBarPathSet n a b t := by
  ext c; simp only [mem_map]
  refine ⟨fun ⟨d, hd, hdc⟩ ↦ ?_, fun hc ↦ ⟨c ∘ Fin.cast List.sum_singleton, ?_, rfl⟩⟩
  · have h := (mem_catalanBarCompPathSet_cons_iff.mp hd).1
    rwa [show (fun i : Fin n ↦ d ⟨i.1, _⟩) = c from funext fun i ↦ congrFun hdc i] at h
  · exact mem_catalanBarCompPathSet_cons_iff.mpr
      ⟨by rwa [show (fun i : Fin n ↦ (c ∘ Fin.cast List.sum_singleton) ⟨i.1, by simp⟩) = c
            from rfl],
        mem_singleton.mpr (funext fun x ↦ x.elim0)⟩

theorem sum_catalanBarCompPathSet_weight (a b t : ℕ) (σ : List ℕ) :
    ∑ c ∈ catalanBarCompPathSet a b t σ, catalanPathWeight a b t c =
      (σ.map fun m ↦ ∑ c ∈ catalanBarPathSet m a b t, catalanPathWeight a b t c).prod := by
  induction σ with
  | nil => change ∑ c ∈ ({0} : Finset (Fin 0 → ℤ)), catalanPathWeight a b t c = 1
           rw [sum_singleton, catalanPathWeight_def, Fintype.prod_empty]
  | cons m τ ih =>
      rw [catalanBarCompPathSet, sum_map, List.map_cons, List.prod_cons, ← ih, sum_mul_sum,
        ← sum_product']
      refine sum_congr rfl fun p _ ↦ ?_
      rw [catalanPathWeight_def, catalanPathWeight_def, catalanPathWeight_def,
        ← (finCongr List.sum_cons.symm).prod_comp]
      have h1 (x : Fin (m + τ.sum)) :
          concatPathEmb m τ p (finCongr List.sum_cons.symm x) = Fin.append p.1 p.2 x := by
        change Fin.append p.1 p.2 (Fin.cast List.sum_cons (Fin.cast List.sum_cons.symm x)) = _; simp
      simp_rw [h1, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private lemma pathPrefix_slice {n s k : ℕ} (hsk : s + k ≤ n) (c : Fin n → ℤ) :
    ∀ r ≤ k, pathPrefix (fun j : Fin k ↦ c ⟨s + j.1, by omega⟩) r =
      pathPrefix c (s + r) - pathPrefix c s := fun r hr ↦ by
  induction r with | zero => simp | succ r ih =>
  rw [pathPrefix_succ_of_lt _ hr, ih (Nat.le_of_succ_le hr),
    show s + (r + 1) = (s + r) + 1 by omega, pathPrefix_succ_of_lt c (by omega)]; ring

private lemma slice_mem_catalanBarPathSet_iff {n a b t s k : ℕ} (hk : 1 ≤ k) (hsk : s + k ≤ n)
    {c : Fin n → ℤ} (hc : c ∈ freePathSet n a b t) (hnn : IsNonnegPath c)
    (hs0 : pathPrefix c s = 0) :
    (fun j : Fin k ↦ c ⟨s + j.1, by omega⟩) ∈ catalanBarPathSet k a b t ↔
      pathPrefix c (s + k) = 0 ∧ ∀ h : s + k - 1 < n, c ⟨s + k - 1, h⟩ ≠ 0 := by
  rw [mem_catalanBarPathSet_iff_of_pos hk, ← freePathSet_filter_isNonnegPath, mem_filter]
  have hp := fun r hr ↦ (pathPrefix_slice hsk c r hr).trans (by rw [hs0, sub_zero])
  refine ⟨fun ⟨⟨hf, _⟩, hne⟩ ↦ ⟨by simpa [← pathPrefix_length, hp k le_rfl] using
      (mem_freePathSet_iff.mp hf).1,
      fun h ↦ by
        have hEq : (⟨s + k - 1, h⟩ : Fin n) = ⟨s + (k - 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hEq]; exact hne⟩,
    fun ⟨hsk0, hne⟩ ↦ ⟨⟨mem_freePathSet_iff.mpr ⟨by rw [← pathPrefix_length, hp k le_rfl, hsk0],
        fun _ ↦ (mem_freePathSet_iff.mp hc).2 _⟩, isNonnegPath_iff_pathPrefix.mpr fun r hr ↦ by
      rw [hp r hr]; exact isNonnegPath_iff_pathPrefix.mp hnn (s + r) (by omega)⟩, by
        have hEq : (⟨s + (⟨k - 1, by omega⟩ : Fin k).1, by dsimp; omega⟩ : Fin n) =
            ⟨s + k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        change c ⟨s + (⟨k - 1, _⟩ : Fin k).1, _⟩ ≠ 0
        rw [hEq]; exact hne (by omega)⟩⟩

private lemma catalanBarPathSet_append {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (a b t : ℕ)
    {c : Fin (m + k) → ℤ}
    (hc1 : (fun i : Fin m ↦ c ⟨i.1, by omega⟩) ∈ catalanBarPathSet m a b t)
    (hc2 : (fun j : Fin k ↦ c ⟨m + j.1, by omega⟩) ∈ catalanBarPathSet k a b t) :
    c ∈ catalanBarPathSet (m + k) a b t := by
  obtain ⟨hcat1, _⟩ := (mem_catalanBarPathSet_iff_of_pos hm).mp hc1
  obtain ⟨hcat2, hlast2⟩ := (mem_catalanBarPathSet_iff_of_pos hk).mp hc2
  have hcf1 := catalanPathSet_subset_freePathSet m a b t hcat1
  have hcf2 := catalanPathSet_subset_freePathSet k a b t hcat2
  have hp1 : ∀ r ≤ m, pathPrefix (fun i : Fin m ↦ c ⟨i.1, by omega⟩) r = pathPrefix c r := by
    intro r hr; induction r with | zero => simp | succ r ih =>
    rw [pathPrefix_succ_of_lt _ hr, ih (Nat.le_of_succ_le hr), pathPrefix_succ_of_lt c (by omega)]
  have hm0 : pathPrefix c m = 0 := by
    have := (mem_catalanPathSet_iff.mp hcat1).1; rwa [← pathPrefix_length, hp1 m le_rfl] at this
  rw [mem_catalanBarPathSet_iff_of_pos (by omega), ← freePathSet_filter_isNonnegPath, mem_filter]
  refine ⟨⟨mem_freePathSet_iff.mpr ⟨?_, fun j ↦ ?_⟩, isNonnegPath_iff_pathPrefix.mpr fun r hr ↦ ?_⟩,
    by
      have hEq : (⟨m + k - 1, by omega⟩ : Fin (m + k)) = ⟨m + (k - 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hEq]; exact hlast2⟩
  · rw [Fin.sum_univ_add]; exact (add_zero (0 : ℤ)) ▸ congrArg₂ (· + ·)
      (mem_freePathSet_iff.mp hcf1).1 (mem_freePathSet_iff.mp hcf2).1
  · by_cases hjm : j.1 < m
    · exact (mem_freePathSet_iff.mp hcf1).2 ⟨j.1, hjm⟩
    · have h2 := (mem_freePathSet_iff.mp hcf2).2 ⟨j.1 - m, by omega⟩
      rwa [show (⟨m + (j.1 - m), by omega⟩ : Fin (m + k)) = j from Fin.ext (by dsimp; omega)] at h2
  · by_cases hrm : r ≤ m
    · rw [← hp1 r hrm]
      exact isNonnegPath_iff_pathPrefix.mp (mem_catalanPathSet_iff.mp hcat1).2.1 r hrm
    · have h2 :=
        isNonnegPath_iff_pathPrefix.mp (mem_catalanPathSet_iff.mp hcat2).2.1 (r - m) (by omega)
      rwa [pathPrefix_slice (s := m) (k := k) le_rfl c (r - m) (by omega),
        show m + (r - m) = r by omega, hm0, sub_zero] at h2

theorem catalanBarCompPathSet_subset_catalanBarPathSet (a b t : ℕ) {σ : List ℕ} (hσ0 : 1 ≤ σ.sum)
    (hσ1 : ∀ x ∈ σ, 1 ≤ x) :
    catalanBarCompPathSet a b t σ ⊆ catalanBarPathSet σ.sum a b t := by
  induction σ with | nil => simp at hσ0 | cons m τ ih =>
  intro c hc; obtain ⟨hc1, hc2⟩ := mem_catalanBarCompPathSet_cons_iff.mp hc
  have hm1 := hσ1 m List.mem_cons_self
  have hcast : ∀ {p q : ℕ} (e : p = q) {d : Fin p → ℤ},
      d ∈ catalanBarPathSet p a b t ↔ (d ∘ Fin.cast e.symm) ∈ catalanBarPathSet q a b t :=
    fun e d ↦ by subst e; exact Iff.rfl
  rcases τ with _ | ⟨y, rest⟩
  · exact (hcast (List.sum_singleton : [m].sum = m)).mpr hc1
  · have hpos : 1 ≤ (y :: rest).sum := by have := hσ1 y (by simp); rw [List.sum_cons]; omega
    have hc2b := ih hpos (fun z hz ↦ hσ1 z (List.mem_cons_of_mem m hz)) hc2
    exact (hcast List.sum_cons).mpr (catalanBarPathSet_append hm1 hpos a b t
      (c := c ∘ Fin.cast List.sum_cons)
      (by convert hc1; exact congrArg c (Fin.ext rfl))
      (by convert hc2b; exact congrArg c (Fin.ext rfl)))

private def IsReturnChain {n : ℕ} (c : Fin n → ℤ) : ℕ → List ℕ → Prop
  | s, [] => s = n
  | s, m :: τ => 1 ≤ m ∧ s + m ≤ n ∧ pathPrefix c (s + m) = 0 ∧
      (∀ h : s + m - 1 < n, c ⟨s + m - 1, h⟩ ≠ 0) ∧ IsReturnChain c (s + m) τ

private lemma slice_mem_catalanBarCompPathSet_iff {n a b t : ℕ} {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) : ∀ (τ : List ℕ) (s : ℕ) (hs : s + τ.sum = n),
      (∀ x ∈ τ, 1 ≤ x) → pathPrefix c s = 0 →
      ((fun j : Fin τ.sum ↦ c ⟨s + j.1, by omega⟩) ∈ catalanBarCompPathSet a b t τ ↔
        IsReturnChain c s τ) := by
  intro τ; induction τ with
  | nil => intro s hs _ _; simp only [List.sum_nil] at hs
           simp only [IsReturnChain, catalanBarCompPathSet, mem_singleton]
           exact ⟨fun _ ↦ by omega, fun _ ↦ funext fun x ↦ x.elim0⟩
  | cons m τ ih =>
      intro s hs hτ1 hs0; have hm1 := hτ1 m List.mem_cons_self
      have hτ' : ∀ x ∈ τ, 1 ≤ x := fun x hx ↦ hτ1 x (List.mem_cons_of_mem m hx)
      have hc_cat := (mem_catalanBarPathSet_iff.mp hc).1
      have hsum : s + m + τ.sum = n := by simp only [List.sum_cons] at hs; omega
      have hb1 := slice_mem_catalanBarPathSet_iff (s := s) (k := m) hm1 (by omega : s + m ≤ n)
        (catalanPathSet_subset_freePathSet n a b t hc_cat)
        (mem_catalanPathSet_iff.mp hc_cat).2.1 hs0
      rw [mem_catalanBarCompPathSet_cons_iff]
      have h2_eq : (fun j : Fin τ.sum ↦ (fun k : Fin (m :: τ).sum ↦ c ⟨s + k.1, by omega⟩)
          ⟨m + j.1, by simp⟩) = fun j : Fin τ.sum ↦ c ⟨(s + m) + j.1, by omega⟩ :=
        funext fun j ↦ congrArg c (Fin.ext (by dsimp; omega))
      rw [show (fun i : Fin m ↦ (fun j : Fin (m :: τ).sum ↦ c ⟨s + j.1, by omega⟩)
          ⟨i.1, by simp; omega⟩) = fun i : Fin m ↦ c ⟨s + i.1, by omega⟩ from rfl, h2_eq, hb1]
      simp only [IsReturnChain]
      exact ⟨fun ⟨⟨hm0, hne⟩, hc2⟩ ↦ ⟨hm1, by omega, hm0, hne, (ih (s + m) hsum hτ' hm0).mp hc2⟩,
        fun ⟨_, _, hm0, hne, hrc⟩ ↦ ⟨⟨hm0, hne⟩, (ih (s + m) hsum hτ' hm0).mpr hrc⟩⟩

private def nextReturnSet {n : ℕ} (c : Fin n → ℤ) (s : ℕ) : Finset ℕ :=
  (Ioc s n).filter fun l ↦ pathPrefix c l = 0 ∧ ∀ h : l - 1 < n, c ⟨l - 1, h⟩ ≠ 0
private def pathCompFrom {n : ℕ} (c : Fin n → ℤ) (s : ℕ) : List ℕ :=
  if h : (nextReturnSet c s).Nonempty then
    let l := (nextReturnSet c s).min' h
    have _hl := mem_Ioc.mp (mem_filter.mp (min'_mem _ h)).1
    (l - s) :: pathCompFrom c l
  else []
termination_by n - s
decreasing_by omega

/-- The return composition $\pi(\mathbf{c})$ (`\eqref{picdf}`, `main.tex:1221`). -/
def pathComp {n : ℕ} (c : Fin n → ℤ) : List ℕ := pathCompFrom c 0

/-- Consecutive block-merging relation from `π` to `σ` (`main.tex:1383-1385`). -/
def IsBlockMerge (π : List ℕ) : List ℕ → Prop
  | [] => π = []
  | x :: σ => ∃ k, 1 ≤ k ∧ k ≤ π.length ∧ (π.take k).sum = x ∧ IsBlockMerge (π.drop k) σ
theorem isBlockMerge_nil_iff (π : List ℕ) : IsBlockMerge π [] ↔ π = [] := by rfl
@[simp] theorem isBlockMerge_nil_nil : IsBlockMerge [] [] := by rfl
@[simp] theorem not_isBlockMerge_cons_nil (a : ℕ) (π : List ℕ) : ¬ IsBlockMerge (a :: π) [] := by
  simp [isBlockMerge_nil_iff]
theorem isBlockMerge_cons_iff (π : List ℕ) (x : ℕ) (σ : List ℕ) :
    IsBlockMerge π (x :: σ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ π.length ∧ (π.take k).sum = x ∧ IsBlockMerge (π.drop k) σ := by rfl
theorem isBlockMerge_refl (π : List ℕ) : IsBlockMerge π π := by
  induction π with | nil => exact isBlockMerge_nil_nil | cons _ _ ih =>
  exact ⟨1, le_rfl, by simp, by simp, by simpa using ih⟩

private lemma pathCompFrom_spec {n a b t : ℕ} {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) :
    ∀ d s, n - s = d → s ≤ n → pathPrefix c s = 0 →
      (∀ x ∈ pathCompFrom c s, 2 ≤ x) ∧ (pathCompFrom c s).sum = n - s ∧
        ∀ σ, (∀ x ∈ σ, 1 ≤ x) → (IsReturnChain c s σ ↔ IsBlockMerge (pathCompFrom c s) σ) := by
  intro d; induction d using Nat.strongRecOn with | ind d ih =>
  intro s rfl hsn hs0; rcases eq_or_lt_of_le hsn with rfl | hslt
  · have hp0 : pathCompFrom c s = [] := by rw [pathCompFrom.eq_def]; simp [nextReturnSet]
    rw [hp0]; refine ⟨by simp, by simp, fun σ hσ ↦ ?_⟩
    cases σ with | nil => simp [IsReturnChain] | cons x _ =>
      have := hσ x List.mem_cons_self; simp [IsReturnChain, isBlockMerge_cons_iff]; omega
  · obtain ⟨hc_cat, hc_last⟩ := (mem_catalanBarPathSet_iff_of_pos (by omega)).mp hc
    have hne : (nextReturnSet c s).Nonempty := ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hslt, le_rfl⟩,
      by rw [pathPrefix_length, (mem_catalanPathSet_iff.mp hc_cat).1], fun _ ↦ hc_last⟩⟩
    set l := (nextReturnSet c s).min' hne
    obtain ⟨hl_ioc, hl0, hl_ne⟩ := mem_filter.mp (min'_mem _ hne : l ∈ _)
    obtain ⟨hsl, hln⟩ := mem_Ioc.mp hl_ioc
    have hpc_eq : pathCompFrom c s = (l - s) :: pathCompFrom c l := by
      rw [pathCompFrom.eq_def]; simp only [hne, ↓reduceDIte]; rfl
    have hl2 : 2 ≤ l - s := by
      by_contra hlt2; have hls : l = s + 1 := by omega
      have hp := pathPrefix_succ_of_lt c (by omega : s < n)
      rw [← hls, hl0, hs0, zero_add] at hp
      exact hl_ne (by omega) (by rw [fin_val_eq c (by omega) (by omega) (by omega)]; exact hp.symm)
    obtain ⟨ih2, ihsum, ihm⟩ := ih (n - l) (by omega) l rfl hln hl0
    rw [hpc_eq]; refine ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hl2) (ih2 x),
      by rw [List.sum_cons, ihsum]; omega, fun σ hσ ↦ ?_⟩
    cases σ with
    | nil => simp only [IsReturnChain, not_isBlockMerge_cons_nil, iff_false]; omega
    | cons x rest =>
        have hx1 := hσ x List.mem_cons_self
        have hr1 : ∀ y ∈ rest, 1 ≤ y := fun y hy ↦ hσ y (List.mem_cons_of_mem x hy)
        refine ⟨fun ⟨_, hsx, hsx0, hsx_ne, hrc⟩ ↦ ?_, fun hbm ↦ ?_⟩
        · have hl_le : l ≤ s + x :=
            min'_le _ _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hsx⟩, hsx0, hsx_ne⟩)
          rcases eq_or_lt_of_le hl_le with hEq | hlt_lx
          · exact ⟨1, le_rfl, by simp, by simp; omega, by simpa using (ihm rest hr1).mp (hEq ▸ hrc)⟩
          · have hrc' : IsReturnChain c l ((s + x - l) :: rest) :=
              ⟨by omega, by omega, by rwa [show l + (s + x - l) = s + x by omega],
                fun h ↦ by
                  have hEq : (⟨l + (s + x - l) - 1, h⟩ : Fin n) = ⟨s + x - 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hEq]; exact hsx_ne (by omega),
                by simpa [show l + (s + x - l) = s + x by omega] using hrc⟩
            obtain ⟨k', _, hk'le, hk's, hk'bm⟩ := (isBlockMerge_cons_iff _ _ _).mp <|
              (ihm ((s + x - l) :: rest) fun y hy ↦
                (List.mem_cons.mp hy).elim (fun _ ↦ by omega) (hr1 y)).mp hrc'
            exact ⟨k' + 1, by omega, by simp [hk'le],
              by simp only [List.take_succ_cons, List.sum_cons, hk's]; omega, by simpa using hk'bm⟩
        · obtain ⟨k, hk1, hkle, hksum, hkbm⟩ := (isBlockMerge_cons_iff _ _ _).mp hbm
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          simp only [List.take_succ_cons, List.sum_cons, List.drop_succ_cons] at hksum hkbm
          rcases eq_or_ne k' 0 with rfl | hk'0
          · simp only [List.take_zero, List.sum_nil, add_zero, List.drop_zero] at hksum hkbm
            have hsxl : s + x = l := by omega
            exact ⟨hx1, by omega, hsxl ▸ hl0,
              fun h ↦ by
                have hEq : (⟨s + x - 1, h⟩ : Fin n) = ⟨l - 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hEq]; exact hl_ne (by omega),
              hsxl ▸ (ihm rest hr1).mpr hkbm⟩
          · set u := ((pathCompFrom c l).take k').sum with hu_def
            have hu1 : 1 ≤ u := by
              obtain ⟨a₀, l₀, hl₀⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
                (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk'0) (Nat.le_of_succ_le_succ hkle)))
              obtain ⟨t₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'0
              rw [hu_def, hl₀, List.take_succ_cons, List.sum_cons]
              have := ih2 a₀ (hl₀ ▸ List.mem_cons_self); omega
            obtain ⟨_, hlu, hlu0, hlu_ne, hrc⟩ := (ihm (u :: rest) fun y hy ↦
              (List.mem_cons.mp hy).elim (· ▸ hu1) (hr1 y)).mpr
              ⟨k', by omega, by simpa using hkle, rfl, hkbm⟩
            have hsx_eq : s + x = l + u := by omega
            exact ⟨hx1, by omega, hsx_eq ▸ hlu0,
              fun h ↦ by
                have hEq : (⟨s + x - 1, h⟩ : Fin n) = ⟨l + u - 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hEq]; exact hlu_ne (by omega),
              hsx_eq ▸ hrc⟩

theorem two_le_of_mem_pathComp {n a b t : ℕ} {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) {x : ℕ} (hx : x ∈ pathComp c) : 2 ≤ x :=
  (pathCompFrom_spec hc n 0 (Nat.sub_zero n) (Nat.zero_le n) (pathPrefix_zero c)).1 x hx
theorem sum_pathComp {n a b t : ℕ} {c : Fin n → ℤ} (hc : c ∈ catalanBarPathSet n a b t) :
    (pathComp c).sum = n := by
  rw [pathComp]
  simpa using (pathCompFrom_spec hc n 0 (Nat.sub_zero n) (Nat.zero_le n) (pathPrefix_zero c)).2.1
theorem isComp_pathComp {n a b t : ℕ} {c : Fin n → ℤ} (hc : c ∈ catalanBarPathSet n a b t) :
    IsComp n (pathComp c) :=
  isComp_iff.mpr ⟨fun _ hx ↦ le_trans (by omega) (two_le_of_mem_pathComp hc hx), sum_pathComp hc⟩
theorem mem_catalanBarCompPathSet_iff_isBlockMerge {n a b t : ℕ} {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) {σ : List ℕ} (hσ : IsComp n σ) :
    (c ∘ Fin.cast (isComp_iff.mp hσ).2) ∈ catalanBarCompPathSet a b t σ ↔
      IsBlockMerge (pathComp c) σ := by
  have hsum : 0 + σ.sum = n := (Nat.zero_add _).trans (isComp_iff.mp hσ).2
  have h0 := slice_mem_catalanBarCompPathSet_iff hc σ 0 hsum
    (isComp_iff.mp hσ).1 (pathPrefix_zero c)
  have h1 : (fun j : Fin σ.sum ↦ c ⟨0 + j.1, by omega⟩) = c ∘ Fin.cast (isComp_iff.mp hσ).2 :=
    funext fun j ↦ congrArg c (Fin.ext (Nat.zero_add j.1))
  rw [h1] at h0; exact h0.trans <| by
    rw [pathComp]
    exact (pathCompFrom_spec hc n 0 (Nat.sub_zero n) (Nat.zero_le n) (pathPrefix_zero c)).2.2
      σ (isComp_iff.mp hσ).1
theorem self_mem_catalanBarCompPathSet_pathComp {n a b t : ℕ} {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) :
    (c ∘ Fin.cast (sum_pathComp hc)) ∈ catalanBarCompPathSet a b t (pathComp c) :=
  (mem_catalanBarCompPathSet_iff_isBlockMerge hc (isComp_pathComp hc)).mpr (isBlockMerge_refl _)

end CompositionsAndReturn

end Papers.arxiv_2110_11549
