module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.CharacterizationDA

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Program Compression and Collapse for `DA_k` (`arXiv:2101.07495`, Section 5.3)

Under standard Lean axioms, this module formalizes Section 5.3 ("Collapse") of
Grosshans–Mckenzie–Segoufin (`arXiv:2101.07495`):

* `execWord`: the word `EP(w) ∈ M*` of instruction evaluations of a program `P` on input `w`.
* `subprogram` and `IsSubprogram`: subprograms `P[I]` obtained by keeping instructions at an index
  subset `I ⊆ Fin P.toList.length` (forming a `List.Sublist` of `P.toList`).
* **Lemma 5.7 (`\label{lem:Hierarchy-Program_compression_unambiguous_monomial}`,
  `program_compression_unambiguous_monomial`)**: for every finite alphabet `α`, finite monoid `M`,
  and `k : ℕ`, any program `P` over `M` of range `n` and language `K ∈ SUM_k` over `M` admits an
  index subset `I` of size `O(n^{\max\{k, 1\}})` such that every intermediate index subset
  `I ⊆ I'` preserves membership `execWord P x ∈ K ↔ execWord (subprogram P I') x ∈ K`.
* **Proposition 5.6 (`\label{ptn:Collapse}`, `prop_collapse`)**: for every `k : ℕ` and every finite
  monoid `M ∈ DA_k` (`daParamVariety k`), every program `P` over `M` is equivalent on all inputs of
  length `n` to a subprogram of `P` of length `O(n^{\max\{k, 1\}})`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 1. Execution Words `EP(w)` and Index Subprograms `P[I]` -/

/-- The execution word `EP(w) : List M` produced by evaluating each instruction of `P` on `x`
(Section 5.3, p. 26). -/
@[expose]
def execWord {ι α M : Type*} (P : MonoidProgram ι α M) (x : ι → α) : List M :=
  P.toList.map fun I ↦ I.eval x

theorem eval_eq_execWord_prod {ι α M : Type*} [Monoid M] (P : MonoidProgram ι α M) (x : ι → α) :
    P.eval x = (execWord P x).prod :=
  MonoidProgram.eval_eq_prod P x

/-- Whether `Q` is a subprogram of `P` (its instruction sequence is a subsequence of `P.toList`). -/
@[expose]
def IsSubprogram {ι α M : Type*} (Q P : MonoidProgram ι α M) : Prop :=
  List.Sublist Q.toList P.toList

private def subIdx (l : ℕ) (I : Finset (Fin l)) : List (Fin l) :=
  (List.finRange l).filter (· ∈ I)

private def subList {ι α M : Type*} (L : List (Instruction ι α M)) (I : Finset (Fin L.length)) :
    List (Instruction ι α M) :=
  (subIdx L.length I).map fun j ↦ L[j.val]'j.isLt

/-- The subprogram `P[I]` obtained from `P` by keeping only instructions whose indices belong to
`I ⊆ Fin P.toList.length` (Section 5.3, p. 26). -/
noncomputable def subprogram {ι α M : Type*} (P : MonoidProgram ι α M)
    (I : Finset (Fin P.toList.length)) : MonoidProgram ι α M :=
  FreeMonoid.ofList (subList P.toList I)

private lemma mem_subIdx_iff {l : ℕ} {I : Finset (Fin l)} {j : Fin l} :
    j ∈ subIdx l I ↔ j ∈ I := by
  classical
  dsimp [subIdx]
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨List.mem_finRange j, h⟩⟩

private lemma subIdx_nodup (l : ℕ) (I : Finset (Fin l)) : (subIdx l I).Nodup := by
  classical
  exact (List.nodup_finRange l).filter _

private lemma subIdx_pairwise_lt (l : ℕ) (I : Finset (Fin l)) :
    (subIdx l I).Pairwise (· < ·) := by
  classical
  have hfr : (List.finRange l).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp [hab]
  exact hfr.filter _

private lemma subIdx_length_le_card (l : ℕ) (I : Finset (Fin l)) :
    (subIdx l I).length ≤ I.card := by
  classical
  have hsub : (subIdx l I).toFinset ⊆ I := fun j hj ↦
    mem_subIdx_iff.mp (List.mem_toFinset.mp hj)
  rw [← List.toFinset_card_of_nodup (subIdx_nodup l I)]
  exact Finset.card_le_card hsub

private lemma subIdx_univ (l : ℕ) : subIdx l Finset.univ = List.finRange l := by
  classical
  dsimp [subIdx]
  exact List.filter_eq_self.mpr fun _ _ ↦ decide_eq_true (Finset.mem_univ _)

private lemma subList_univ {ι α M : Type*} (L : List (Instruction ι α M)) :
    subList L Finset.univ = L := by
  dsimp [subList]
  rw [subIdx_univ]
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

@[simp]
theorem subprogram_univ {ι α M : Type*} (P : MonoidProgram ι α M) :
    subprogram P Finset.univ = P := by
  dsimp [subprogram]
  rw [subList_univ, FreeMonoid.ofList_toList]

theorem subprogram_isSubprogram {ι α M : Type*} (P : MonoidProgram ι α M)
    (I : Finset (Fin P.toList.length)) : IsSubprogram (subprogram P I) P := by
  change List.Sublist (subList P.toList I) P.toList
  have h1 : List.Sublist (subIdx P.toList.length I) (List.finRange P.toList.length) :=
    List.filter_sublist
  have h2 := h1.map (fun j : Fin P.toList.length ↦ P.toList[j.val]'j.isLt)
  have h3 : (List.finRange P.toList.length).map
      (fun j : Fin P.toList.length ↦ P.toList[j.val]'j.isLt) = P.toList := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  rwa [h3] at h2

theorem subprogram_length_le_card {ι α M : Type*} (P : MonoidProgram ι α M)
    (I : Finset (Fin P.toList.length)) : (subprogram P I).toList.length ≤ I.card := by
  change (subList P.toList I).length ≤ I.card
  rw [subList, List.length_map]
  exact subIdx_length_le_card P.toList.length I

/-! ### 2. Splitting `subIdx` Around an Index `i ∈ I'` -/

private def evalList {ι α M : Type*} (L : List (Instruction ι α M)) (x : ι → α) : List M :=
  L.map fun I ↦ I.eval x

private lemma execWord_subprogram {ι α M : Type*} (P : MonoidProgram ι α M)
    (I : Finset (Fin P.toList.length)) (x : ι → α) :
    execWord (subprogram P I) x = evalList (subList P.toList I) x :=
  rfl

private def projLeft {l : ℕ} (i : Fin l) (I' : Finset (Fin l)) :
    Finset (Fin (min i.val l)) :=
  Finset.univ.filter fun j ↦ (⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩ : Fin l) ∈ I'

private def projRight {l : ℕ} (i : Fin l) (I' : Finset (Fin l)) :
    Finset (Fin (l - (i.val + 1))) :=
  Finset.univ.filter fun j ↦ (⟨i.val + 1 + j.val, by omega⟩ : Fin l) ∈ I'

private def liftLeft {l : ℕ} (i : Fin l)
    (J₁ : Finset (Fin (min i.val l))) : Finset (Fin l) :=
  J₁.image fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩

private def liftRight {l : ℕ} (i : Fin l)
    (J₂ : Finset (Fin (l - (i.val + 1)))) : Finset (Fin l) :=
  J₂.image fun j ↦ ⟨i.val + 1 + j.val, by omega⟩

private lemma liftLeft_subset_iff {l : ℕ} (i : Fin l)
    (J₁ : Finset (Fin (min i.val l))) (I' : Finset (Fin l)) :
    liftLeft i J₁ ⊆ I' → J₁ ⊆ projLeft i I' := by
  intro hsub j hj
  dsimp [projLeft]
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ j, hsub ?_⟩
  exact Finset.mem_image.mpr ⟨j, hj, rfl⟩

private lemma liftRight_subset_iff {l : ℕ} (i : Fin l)
    (J₂ : Finset (Fin (l - (i.val + 1)))) (I' : Finset (Fin l)) :
    liftRight i J₂ ⊆ I' → J₂ ⊆ projRight i I' := by
  intro hsub j hj
  dsimp [projRight]
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ j, hsub ?_⟩
  exact Finset.mem_image.mpr ⟨j, hj, rfl⟩

private lemma subList_cast_len {ι α M : Type*} (L' : List (Instruction ι α M))
    {m : ℕ} (hm : L'.length = m) (J : Finset (Fin m)) :
    subList L' (hm.symm ▸ J) =
      (subIdx m J).map fun j ↦ L'[j.val]'(by omega) := by
  subst hm; rfl

private lemma card_cast_finset {a b : ℕ} (h : a = b) (J : Finset (Fin a)) :
    (h ▸ J).card = J.card := by
  subst h; rfl

private lemma subset_cast_finset {a b : ℕ} (h : a = b)
    (J₁ : Finset (Fin a)) (J₂ : Finset (Fin b)) :
    J₁ ⊆ (h.symm ▸ J₂) ↔ (h ▸ J₁) ⊆ J₂ := by
  subst h; exact Iff.rfl

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: l₁, b :: l₂, hp₁, hp₂, hmem => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with h | ha₂
      · exact h
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with h | hb₁
        · exact h.symm
        · exact absurd (lt_trans (hp₁.1 b hb₁) (hp₂.1 a ha₂)) (lt_irrefl a)
    subst hab
    refine congrArg (a :: ·)
      (list_eq_of_pairwise_lt hp₁.2 hp₂.2 fun x ↦ ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩)
    · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx₁)) with rfl | hx₂
      · exact absurd (hp₁.1 x hx₁) (lt_irrefl x)
      · exact hx₂
    · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx₂)) with rfl | hx₁
      · exact absurd (hp₂.1 x hx₂) (lt_irrefl x)
      · exact hx₁

private lemma finRange_split_at {l : ℕ} (i : Fin l) :
    List.finRange l =
      (List.finRange (min i.val l)).map
        (fun j ↦ (⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩ : Fin l)) ++
      [i] ++
      (List.finRange (l - (i.val + 1))).map
        (fun j ↦ (⟨i.val + 1 + j.val, by omega⟩ : Fin l)) := by
  apply List.ext_getElem
  · simp; omega
  · intro r _ _
    rw [List.getElem_finRange]
    by_cases h₁ : r < i.val
    · rw [List.getElem_append_left
          (by simp only [List.length_append, List.length_map, List.length_finRange,
                List.length_singleton]; omega),
        List.getElem_append_left
          (by simp only [List.length_map, List.length_finRange, Fin.is_le', inf_of_le_left]
              exact h₁),
        List.getElem_map, List.getElem_finRange]
      rfl
    · by_cases h₂ : r = i.val
      · subst h₂
        rw [List.getElem_append_left (by simp),
          List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map,
          List.getElem_finRange]
        ext
        simp
        omega

private lemma subList_split_at {ι α M : Type*} (L : List (Instruction ι α M))
    (i : Fin L.length) {I' : Finset (Fin L.length)} (hi : i ∈ I') :
    let hL₁ : (L.take i.val).length = min i.val L.length := List.length_take
    let hL₂ : (L.drop (i.val + 1)).length = L.length - (i.val + 1) := List.length_drop
    subList L I' =
      subList (L.take i.val) (hL₁.symm ▸ projLeft i I') ++
        [L[i.val]'i.isLt] ++
        subList (L.drop (i.val + 1)) (hL₂.symm ▸ projRight i I') := by
  dsimp only
  have hL₁ : (L.take i.val).length = min i.val L.length := List.length_take
  have hL₂ : (L.drop (i.val + 1)).length = L.length - (i.val + 1) := List.length_drop
  have hidx_eq : subIdx L.length I' =
      (subIdx (min i.val L.length) (projLeft i I')).map
        (fun j ↦ (⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩ : Fin L.length)) ++
      [i] ++
      (subIdx (L.length - (i.val + 1)) (projRight i I')).map
        (fun j ↦ (⟨i.val + 1 + j.val, by omega⟩ : Fin L.length)) := by
    dsimp [subIdx]
    conv_lhs => rw [finRange_split_at i]
    rw [List.filter_append, List.filter_append, List.filter_map, List.filter_map]
    have hmid : List.filter (fun x ↦ decide (x ∈ I')) [i] = [i] := by
      simp [hi]
    have hflt₁ :
        List.filter ((fun x ↦ decide (x ∈ I')) ∘
          fun j : Fin (min i.val L.length) ↦
            (⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩ : Fin L.length))
          (List.finRange (min i.val L.length)) =
        List.filter (fun x ↦ decide (x ∈ projLeft i I')) (List.finRange (min i.val L.length)) :=
      congrArg (List.filter · _) (funext fun j ↦ by simp [projLeft])
    have hflt₂ :
        List.filter ((fun x ↦ decide (x ∈ I')) ∘
          fun j : Fin (L.length - (i.val + 1)) ↦ (⟨i.val + 1 + j.val, by omega⟩ : Fin L.length))
          (List.finRange (L.length - (i.val + 1))) =
        List.filter (fun x ↦ decide (x ∈ projRight i I'))
          (List.finRange (L.length - (i.val + 1))) :=
      congrArg (List.filter · _) (funext fun j ↦ by simp [projRight])
    rw [hmid, hflt₁, hflt₂]
  rw [subList_cast_len (L.take i.val) hL₁ (projLeft i I'),
    subList_cast_len (L.drop (i.val + 1)) hL₂ (projRight i I')]
  dsimp [subList]
  rw [hidx_eq, List.map_append, List.map_append, List.map_map, List.map_singleton, List.map_map]
  have hmap₁ :
      List.map ((fun j : Fin L.length ↦ L[j.val]'j.isLt) ∘
        fun j : Fin (min i.val L.length) ↦
          (⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩ : Fin L.length))
        (subIdx (min i.val L.length) (projLeft i I')) =
      List.map (fun j : Fin (min i.val L.length) ↦ (L.take i.val)[j.val]'(by omega))
        (subIdx (min i.val L.length) (projLeft i I')) :=
    congrArg (List.map · _) (funext fun _ ↦ List.getElem_take.symm)
  have hmap₂ :
      List.map ((fun j : Fin L.length ↦ L[j.val]'j.isLt) ∘
        fun j : Fin (L.length - (i.val + 1)) ↦ (⟨i.val + 1 + j.val, by omega⟩ : Fin L.length))
        (subIdx (L.length - (i.val + 1)) (projRight i I')) =
      List.map (fun j : Fin (L.length - (i.val + 1)) ↦ (L.drop (i.val + 1))[j.val]'(by omega))
        (subIdx (L.length - (i.val + 1)) (projRight i I')) :=
    congrArg (List.map · _) (funext fun _ ↦ List.getElem_drop.symm)
  rw [hmap₁, hmap₂]

private lemma subList_split_of_eval_append {ι α M : Type*} (L : List (Instruction ι α M))
    (I' : Finset (Fin L.length)) (x : ι → α) {u₁ u₂ : List M} {γ : M}
    (hEq : evalList (subList L I') x = u₁ ++ [γ] ++ u₂) :
    ∃ (i : Fin L.length), i ∈ I' ∧ (L[i.val]'i.isLt).eval x = γ ∧
      u₁ = evalList (subList (L.take i.val)
        (List.length_take.symm ▸ projLeft i I')) x ∧
      u₂ = evalList (subList (L.drop (i.val + 1))
        (List.length_drop.symm ▸ projRight i I')) x := by
  have hlen_idx : (subIdx L.length I').length = u₁.length + 1 + u₂.length := by
    have := congrArg List.length hEq
    simp only [evalList, subList, List.length_map, List.length_append,
      List.length_singleton] at this
    omega
  let k_pos := u₁.length
  have hk_lt : k_pos < (subIdx L.length I').length := by omega
  let i : Fin L.length := (subIdx L.length I')[k_pos]'hk_lt
  have hi_mem : i ∈ I' := mem_subIdx_iff.mp (List.getElem_mem hk_lt)
  have hsp := subList_split_at L i hi_mem
  have hev_sp : evalList (subList L I') x =
      evalList (subList (L.take i.val) (List.length_take.symm ▸ projLeft i I')) x ++
        [(L[i.val]'i.isLt).eval x] ++
        evalList (subList (L.drop (i.val + 1)) (List.length_drop.symm ▸ projRight i I')) x := by
    dsimp [evalList]
    rw [hsp, List.map_append, List.map_append, List.map_singleton]
  have hleft_len :
      (evalList (subList (L.take i.val) (List.length_take.symm ▸ projLeft i I')) x).length =
        u₁.length := by
    have hidx_sp : subIdx L.length I' =
        (subIdx (min i.val L.length) (projLeft i I')).map
          (fun j ↦ (⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩ : Fin L.length)) ++
        [i] ++
        (subIdx (L.length - (i.val + 1)) (projRight i I')).map
          (fun j ↦ (⟨i.val + 1 + j.val, by omega⟩ : Fin L.length)) := by
      dsimp [subIdx]
      conv_lhs => rw [finRange_split_at i]
      rw [List.filter_append, List.filter_append, List.filter_map, List.filter_map]
      have hmid : List.filter (fun x ↦ decide (x ∈ I')) [i] = [i] := by simp [hi_mem]
      have hflt₁ :
          List.filter ((fun x ↦ decide (x ∈ I')) ∘
            fun j : Fin (min i.val L.length) ↦
              (⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩ : Fin L.length))
            (List.finRange (min i.val L.length)) =
          List.filter (fun x ↦ decide (x ∈ projLeft i I')) (List.finRange (min i.val L.length)) :=
        congrArg (List.filter · _) (funext fun j ↦ by simp [projLeft])
      have hflt₂ :
          List.filter ((fun x ↦ decide (x ∈ I')) ∘
            fun j : Fin (L.length - (i.val + 1)) ↦ (⟨i.val + 1 + j.val, by omega⟩ : Fin L.length))
            (List.finRange (L.length - (i.val + 1))) =
          List.filter (fun x ↦ decide (x ∈ projRight i I'))
            (List.finRange (L.length - (i.val + 1))) :=
        congrArg (List.filter · _) (funext fun j ↦ by simp [projRight])
      rw [hmid, hflt₁, hflt₂]
    let r_pos := (subIdx (min i.val L.length) (projLeft i I')).length
    have hr_lt : r_pos < (subIdx L.length I').length := by
      have hlen_sp := congrArg List.length hidx_sp
      simp only [List.length_append, List.length_map, List.length_singleton] at hlen_sp
      omega
    have hget_r : (subIdx L.length I')[r_pos]'hr_lt = i := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hr_lt, hidx_sp,
        List.getElem?_append_left (by simp [r_pos]),
        List.getElem?_append_right (by simp [r_pos])]
      simp [r_pos]
    have hnodup := subIdx_nodup L.length I'
    have hr_eq_k : r_pos = k_pos :=
      (List.Nodup.getElem_inj_iff hnodup).mp (hget_r.trans rfl)
    have hlen_eval : (evalList (subList (L.take i.val)
        (List.length_take.symm ▸ projLeft i I')) x).length = r_pos := by
      dsimp [evalList]
      rw [subList_cast_len (L.take i.val) List.length_take (projLeft i I'),
        List.length_map, List.length_map]
    exact hlen_eval.trans hr_eq_k
  have h12 := (hEq.symm.trans hev_sp)
  rw [List.append_assoc, List.append_assoc] at h12
  obtain ⟨hu₁_eq, hrest_eq⟩ := List.append_inj h12 hleft_len.symm
  simp only [List.singleton_append, List.cons.injEq] at hrest_eq
  exact ⟨i, hi_mem, hrest_eq.1.symm, hu₁_eq, hrest_eq.2⟩

/-! ### 3. Base Cases `k = 0`, `k = 1` and Inductive Step `k ≥ 2` (Lemma 5.7) -/

private def firstMatchIdx {n : ℕ} {α M : Type*} [DecidableEq M]
    (L : List (Instruction (Fin n) α M))
    (p : Fin n) (a : α) (m : M) : Option (Fin L.length) :=
  ((List.finRange L.length).filter fun j ↦
    (L[j.val]'j.isLt).var = p ∧ (L[j.val]'j.isLt).select a = m).head?

private def lastMatchIdx {n : ℕ} {α M : Type*} [DecidableEq M]
    (L : List (Instruction (Fin n) α M))
    (p : Fin n) (a : α) (m : M) : Option (Fin L.length) :=
  ((List.finRange L.length).filter fun j ↦
    (L[j.val]'j.isLt).var = p ∧ (L[j.val]'j.isLt).select a = m).getLast?

private lemma firstMatchIdx_spec {n : ℕ} {α M : Type*} [DecidableEq M]
    (L : List (Instruction (Fin n) α M))
    {j : Fin L.length} {p : Fin n} {a : α} {m : M}
    (hp : (L[j.val]'j.isLt).var = p) (hm : (L[j.val]'j.isLt).select a = m) :
    ∃ j₀ : Fin L.length, firstMatchIdx L p a m = some j₀ ∧ j₀ ≤ j ∧
      (L[j₀.val]'j₀.isLt).var = p ∧ (L[j₀.val]'j₀.isLt).select a = m := by
  let flt := (List.finRange L.length).filter fun i : Fin L.length ↦
    (L[i.val]'i.isLt).var = p ∧ (L[i.val]'i.isLt).select a = m
  have hj_mem : j ∈ flt :=
    List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ⟨hp, hm⟩⟩
  have hne : flt ≠ [] := List.ne_nil_of_mem hj_mem
  let j₀ := flt.head hne
  have hj₀_head : firstMatchIdx L p a m = some j₀ := List.head?_eq_some_head hne
  have hj₀_mem : j₀ ∈ flt := List.head_mem hne
  have hj₀_prop : (L[j₀.val]'j₀.isLt).var = p ∧ (L[j₀.val]'j₀.isLt).select a = m :=
    of_decide_eq_true (List.mem_filter.mp hj₀_mem).2
  have hpw : flt.Pairwise (· < ·) := by
    have hfr : (List.finRange L.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a₁ b₁ _ _ hab; simp [hab]
    exact hfr.filter _
  have hle : j₀ ≤ j := by
    have hcons := List.cons_head_tail hne
    rw [← hcons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp (hcons ▸ hj_mem) with rfl | htail
    · exact le_rfl
    · exact le_of_lt (hpw.1 j htail)
  exact ⟨j₀, hj₀_head, hle, hj₀_prop.1, hj₀_prop.2⟩

private lemma lastMatchIdx_spec {n : ℕ} {α M : Type*} [DecidableEq M]
    (L : List (Instruction (Fin n) α M))
    {j : Fin L.length} {p : Fin n} {a : α} {m : M}
    (hp : (L[j.val]'j.isLt).var = p) (hm : (L[j.val]'j.isLt).select a = m) :
    ∃ j₀ : Fin L.length, lastMatchIdx L p a m = some j₀ ∧ j ≤ j₀ ∧
      (L[j₀.val]'j₀.isLt).var = p ∧ (L[j₀.val]'j₀.isLt).select a = m := by
  let flt := (List.finRange L.length).filter fun i : Fin L.length ↦
    (L[i.val]'i.isLt).var = p ∧ (L[i.val]'i.isLt).select a = m
  have hj_mem : j ∈ flt :=
    List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ⟨hp, hm⟩⟩
  have hne : flt ≠ [] := List.ne_nil_of_mem hj_mem
  let j₀ := flt.getLast hne
  have hj₀_last : lastMatchIdx L p a m = some j₀ := List.getLast?_eq_some_getLast hne
  have hj₀_mem : j₀ ∈ flt := List.getLast_mem hne
  have hj₀_prop : (L[j₀.val]'j₀.isLt).var = p ∧ (L[j₀.val]'j₀.isLt).select a = m :=
    of_decide_eq_true (List.mem_filter.mp hj₀_mem).2
  have hpw : flt.Pairwise (· < ·) := by
    have hfr : (List.finRange L.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a₁ b₁ _ _ hab; simp [hab]
    exact hfr.filter _
  have hle : j ≤ j₀ := by
    by_contra hgt
    have hlt : j₀ < j := lt_of_not_ge hgt
    have hdrop := List.dropLast_append_getLast hne
    rw [← hdrop] at hj_mem hpw
    rcases List.mem_append.mp hj_mem with hdl | hsing
    · have hpw_app := List.pairwise_append.mp hpw
      exact lt_asymm hlt (hpw_app.2.2 j hdl j₀ (List.mem_singleton_self j₀))
    · rw [List.mem_singleton] at hsing
      change j = j₀ at hsing
      exact lt_irrefl j₀ (hsing ▸ hlt)
  exact ⟨j₀, hj₀_last, hle, hj₀_prop.1, hj₀_prop.2⟩

private noncomputable def extremeIndices {n : ℕ} {α M : Type*} [Finite α] [Finite M]
    [DecidableEq M] (L : List (Instruction (Fin n) α M)) : Finset (Fin L.length) :=
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  (Finset.univ : Finset (Fin n × α × M)).biUnion fun ⟨p, a, m⟩ ↦
    (match firstMatchIdx L p a m with | some j => {j} | none => ∅) ∪
    (match lastMatchIdx L p a m with | some j => {j} | none => ∅)

private lemma extremeIndices_card_le {n : ℕ} {α M : Type*} [Finite α] [Finite M] [DecidableEq M]
    (L : List (Instruction (Fin n) α M)) :
    let _ : Fintype α := Fintype.ofFinite α
    let _ : Fintype M := Fintype.ofFinite M
    (extremeIndices L).card ≤ 2 * Fintype.card α * Fintype.card M * n := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [extremeIndices]
  calc
    _ ≤ ∑ x : Fin n × α × M,
        ((match firstMatchIdx L x.1 x.2.1 x.2.2 with | some j => ({j} : Finset _) | none => ∅) ∪
         (match lastMatchIdx L x.1 x.2.1 x.2.2 with
          | some j => ({j} : Finset _) | none => ∅)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin n × α × M, 2 := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have h1 : (match firstMatchIdx L x.1 x.2.1 x.2.2 with
          | some j => ({j} : Finset _) | none => ∅).card ≤ 1 := by
        cases firstMatchIdx L x.1 x.2.1 x.2.2 <;> simp
      have h2 : (match lastMatchIdx L x.1 x.2.1 x.2.2 with
          | some j => ({j} : Finset _) | none => ∅).card ≤ 1 := by
        cases lastMatchIdx L x.1 x.2.1 x.2.2 <;> simp
      exact le_trans (Finset.card_union_le _ _) (by omega)
    _ = 2 * Fintype.card α * Fintype.card M * n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
      ring

private lemma mem_extremeIndices_first {n : ℕ} {α M : Type*} [Finite α] [Finite M] [DecidableEq M]
    (L : List (Instruction (Fin n) α M)) {j₀ : Fin L.length} {p : Fin n} {a : α} {m : M}
    (hf : firstMatchIdx L p a m = some j₀) : j₀ ∈ extremeIndices L := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [extremeIndices]
  rw [Finset.mem_biUnion]
  refine ⟨(p, a, m), Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
  rw [hf]
  exact Finset.mem_singleton_self j₀

private lemma mem_extremeIndices_last {n : ℕ} {α M : Type*} [Finite α] [Finite M] [DecidableEq M]
    (L : List (Instruction (Fin n) α M)) {j₀ : Fin L.length} {p : Fin n} {a : α} {m : M}
    (hl : lastMatchIdx L p a m = some j₀) : j₀ ∈ extremeIndices L := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [extremeIndices]
  rw [Finset.mem_biUnion]
  refine ⟨(p, a, m), Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
  rw [hl]
  exact Finset.mem_singleton_self j₀

private lemma compress_sum_zero {n : ℕ} {α M : Type} [Finite α] [Finite M] [DecidableEq M]
    (L : List (Instruction (Fin n) α M)) {K : _root_.Language M} (hK : IsSUM M 0 K) :
    ∀ {I' : Finset (Fin L.length)}, extremeIndices L ⊆ I' →
      ∀ x : Fin n → α, evalList L x ∈ K ↔ evalList (subList L I') x ∈ K := by
  obtain ⟨A, rfl⟩ := isSUM_zero_iff.mp hK
  intro I' hI' x
  change (∀ m ∈ evalList L x, m ∈ A) ↔ ∀ m ∈ evalList (subList L I') x, m ∈ A
  constructor
  · intro hall m hm
    dsimp [evalList, subList] at hm
    rw [List.mem_map] at hm
    rcases hm with ⟨_, hmem_inst, rfl⟩
    rw [List.mem_map] at hmem_inst
    rcases hmem_inst with ⟨j, _, rfl⟩
    exact hall _ (List.mem_map_of_mem (List.getElem_mem j.isLt))
  · intro hsub m hm
    dsimp [evalList] at hm
    rw [List.mem_map] at hm
    rcases hm with ⟨inst, hinst, rfl⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hinst
    let j : Fin L.length := ⟨idx, hidx_lt⟩
    obtain ⟨j₀, hj₀_eq, _, hvar₀, hsel₀⟩ :=
      firstMatchIdx_spec L (j := j) rfl (a := x (L[idx]'hidx_lt).var) rfl
    have hj₀_I' : j₀ ∈ I' := hI' (mem_extremeIndices_first L hj₀_eq)
    have hev₀ : (L[j₀.val]'j₀.isLt).eval x = (L[idx]'hidx_lt).eval x := by
      dsimp [Instruction.eval]
      rw [hvar₀, hsel₀]
    rw [← hev₀]
    apply hsub
    dsimp [evalList, subList]
    exact List.mem_map_of_mem (List.mem_map_of_mem (mem_subIdx_iff.mpr hj₀_I'))

private lemma compress_sum_one_left {n : ℕ} {α M : Type} [Finite α] [Finite M] [DecidableEq M]
    (L : List (Instruction (Fin n) α M)) {A₁ A₂ : Set M} {γ : M}
    (hno₁ : ∀ w ∈ starSetLang A₁, γ ∉ w) {I' : Finset (Fin L.length)}
    (hI' : extremeIndices L ⊆ I') (x : Fin n → α) :
    evalList L x ∈ markedConcat (starSetLang A₁) γ (starSetLang A₂) ↔
      evalList (subList L I') x ∈ markedConcat (starSetLang A₁) γ (starSetLang A₂) := by
  have hγ_not_A₁ : γ ∉ A₁ := fun hγ ↦
    hno₁ [γ] (fun _ hy ↦ (List.mem_singleton.mp hy) ▸ hγ) (List.mem_singleton_self γ)
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
    have hlen_u₁ : u₁.length < L.length := by
      have := congrArg List.length hEq; simp [evalList] at this; omega
    let idx : Fin L.length := ⟨u₁.length, hlen_u₁⟩
    have hev_idx : (L[idx.val]'idx.isLt).eval x = γ := by
      have hget := congrArg (fun w : List M ↦ w[u₁.length]?) hEq
      have hL_get : (evalList L x)[u₁.length]? = some ((L[idx.val]'idx.isLt).eval x) := by
        rw [List.getElem?_eq_getElem (by rw [evalList, List.length_map]; exact hlen_u₁)]
        simp [evalList, idx]
      have hR_get : (u₁ ++ [γ] ++ u₂)[u₁.length]? = some γ := by
        rw [List.getElem?_eq_getElem (by simp),
          List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
        simp
      rw [hL_get, hR_get] at hget
      exact Option.some.inj hget
    obtain ⟨j₀, hj₀_eq, hj₀_le, hvar₀, hsel₀⟩ :=
      firstMatchIdx_spec L (j := idx) rfl (a := x (L[idx.val]'idx.isLt).var) hev_idx
    have hj₀_eq_idx : j₀ = idx := by
      by_contra hne
      have hlt : j₀.val < u₁.length := lt_of_le_of_ne hj₀_le (Fin.val_ne_of_ne hne)
      have hmem_u₁ : (L[j₀.val]'j₀.isLt).eval x ∈ u₁ := by
        have hval : (L[j₀.val]'j₀.isLt).eval x = u₁[j₀.val]'hlt := by
          apply Option.some.inj
          have h1 : (evalList L x)[j₀.val]? = (u₁ ++ [γ] ++ u₂)[j₀.val]? := by rw [hEq]
          rw [List.getElem?_eq_getElem (by simp [evalList]),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at h1
          simpa [evalList] using h1
        rw [hval]
        exact List.getElem_mem hlt
      have hev₀ : (L[j₀.val]'j₀.isLt).eval x = γ := by
        dsimp [Instruction.eval]; rw [hvar₀, hsel₀]
      exact hγ_not_A₁ (hev₀ ▸ hu₁ _ hmem_u₁)
    subst hj₀_eq_idx
    have hj₀_I' : idx ∈ I' := hI' (mem_extremeIndices_first L hj₀_eq)
    have hsp := subList_split_at L idx hj₀_I'
    have hev_sp : evalList (subList L I') x =
        evalList (subList (L.take idx.val) (List.length_take.symm ▸ projLeft idx I')) x ++
          [γ] ++
          evalList (subList (L.drop (idx.val + 1))
            (List.length_drop.symm ▸ projRight idx I')) x := by
      dsimp [evalList]
      rw [hsp, List.map_append, List.map_append, List.map_singleton, hev_idx]
    have hu₁_take : evalList (L.take idx.val) x = u₁ := by
      have h1 : (evalList L x).take idx.val = (u₁ ++ [γ] ++ u₂).take u₁.length := by
        rw [hEq]
      rw [List.append_assoc, List.take_left] at h1
      dsimp [evalList] at h1 ⊢
      rwa [← List.map_take] at h1
    have hu₂_drop : evalList (L.drop (idx.val + 1)) x = u₂ := by
      have h1 : (evalList L x).drop (idx.val + 1) =
          ((u₁ ++ [γ]) ++ u₂).drop (u₁ ++ [γ]).length := by
        rw [hEq]; dsimp [idx]; simp
      rw [List.drop_left] at h1
      dsimp [evalList] at h1 ⊢
      rwa [← List.map_drop] at h1
    refine ⟨_, ?_, _, ?_, hev_sp⟩
    · intro m hm
      dsimp [evalList, subList] at hm
      rcases List.mem_map.mp hm with ⟨_, hinst, rfl⟩
      rcases List.mem_map.mp hinst with ⟨r, _, rfl⟩
      apply hu₁
      rw [← hu₁_take]
      exact List.mem_map_of_mem (List.getElem_mem r.isLt)
    · intro m hm
      dsimp [evalList, subList] at hm
      rcases List.mem_map.mp hm with ⟨_, hinst, rfl⟩
      rcases List.mem_map.mp hinst with ⟨r, _, rfl⟩
      apply hu₂
      rw [← hu₂_drop]
      exact List.mem_map_of_mem (List.getElem_mem r.isLt)
  · rintro ⟨w₁, hw₁, w₂, hw₂, hEq⟩
    obtain ⟨i, _, hi_ev, hw₁_eq, hw₂_eq⟩ := subList_split_of_eval_append L I' x hEq
    refine ⟨evalList (L.take i.val) x, ?_, evalList (L.drop (i.val + 1)) x, ?_, ?_⟩
    · intro m hm
      by_contra hm_not
      dsimp [evalList] at hm
      rcases List.mem_map.mp hm with ⟨inst, hinst, rfl⟩
      obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hinst
      have hr_i : r < i.val := by rw [List.length_take] at hr_lt; omega
      have hr_L : r < L.length := lt_trans hr_i i.isLt
      have hget_t : (L.take i.val)[r]'hr_lt = L[r]'hr_L := List.getElem_take
      rw [hget_t] at hm_not
      obtain ⟨j₀, hj₀_eq, hj₀_le, hvar₀, hsel₀⟩ :=
        firstMatchIdx_spec L (j := ⟨r, hr_L⟩) rfl (a := x (L[r]'hr_L).var) rfl
      have hj₀_lt_i : j₀.val < i.val := lt_of_le_of_lt hj₀_le hr_i
      have hj₀_I' : j₀ ∈ I' := hI' (mem_extremeIndices_first L hj₀_eq)
      have hmem_w₁ : (L[j₀.val]'j₀.isLt).eval x ∈ w₁ := by
        rw [hw₁_eq]
        dsimp [evalList]
        have hmin_eq : min i.val L.length = i.val := Nat.min_eq_left (le_of_lt i.isLt)
        let j_left : Fin (min i.val L.length) := ⟨j₀.val, by rw [hmin_eq]; exact hj₀_lt_i⟩
        have hj_proj : j_left ∈ projLeft i I' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_I'⟩
        rw [subList_cast_len (L.take i.val) List.length_take (projLeft i I'), List.map_map]
        have h1 := List.mem_map_of_mem
          (f := fun q : Fin (min i.val L.length) ↦
            ((L.take i.val)[q.val]'(by rw [List.length_take]; exact q.isLt)).eval x)
          (mem_subIdx_iff.mpr hj_proj)
        simpa [Function.comp_def, j_left, List.getElem_take] using h1
      have hev₀ : (L[j₀.val]'j₀.isLt).eval x = (L[r]'hr_L).eval x := by
        dsimp [Instruction.eval]; rw [hvar₀, hsel₀]
      exact hm_not (hev₀ ▸ hw₁ _ hmem_w₁)
    · intro m hm
      by_contra hm_not
      dsimp [evalList] at hm
      rcases List.mem_map.mp hm with ⟨inst, hinst, rfl⟩
      obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hinst
      have hr_L : i.val + 1 + r < L.length := by rw [List.length_drop] at hr_lt; omega
      have hget_d : (L.drop (i.val + 1))[r]'hr_lt = L[i.val + 1 + r]'hr_L := List.getElem_drop
      rw [hget_d] at hm_not
      obtain ⟨j₀, hj₀_eq, hj₀_ge, hvar₀, hsel₀⟩ :=
        lastMatchIdx_spec L (j := ⟨i.val + 1 + r, hr_L⟩) rfl
          (a := x (L[i.val + 1 + r]'hr_L).var) rfl
      have hi_lt_j₀ : i.val < j₀.val := by
        have hge_val : i.val + 1 + r ≤ j₀.val := hj₀_ge
        omega
      have hj₀_I' : j₀ ∈ I' := hI' (mem_extremeIndices_last L hj₀_eq)
      have hmem_w₂ : (L[j₀.val]'j₀.isLt).eval x ∈ w₂ := by
        rw [hw₂_eq]
        dsimp [evalList]
        let j_right : Fin (L.length - (i.val + 1)) :=
          ⟨j₀.val - (i.val + 1), by have := j₀.isLt; omega⟩
        have hj_eq : i.val + 1 + j_right.val = j₀.val := by dsimp [j_right]; omega
        have hj_proj : j_right ∈ projRight i I' := by
          dsimp [projRight]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hfin : (⟨i.val + 1 + j_right.val, by omega⟩ : Fin L.length) = j₀ :=
            Fin.ext hj_eq
          rwa [hfin]
        rw [subList_cast_len (L.drop (i.val + 1)) List.length_drop (projRight i I'), List.map_map]
        have h1 := List.mem_map_of_mem
          (f := fun q : Fin (L.length - (i.val + 1)) ↦
            ((L.drop (i.val + 1))[q.val]'(by rw [List.length_drop]; exact q.isLt)).eval x)
          (mem_subIdx_iff.mpr hj_proj)
        simpa [Function.comp_def, j_right, List.getElem_drop, hj_eq] using h1
      have hev₀ : (L[j₀.val]'j₀.isLt).eval x = (L[i.val + 1 + r]'hr_L).eval x := by
        dsimp [Instruction.eval]; rw [hvar₀, hsel₀]
      exact hm_not (hev₀ ▸ hw₂ _ hmem_w₂)
    · have hsplitL : L = L.take i.val ++ [L[i.val]'i.isLt] ++ L.drop (i.val + 1) := by
        conv_lhs => rw [← List.take_append_drop i.val L,
          List.drop_eq_getElem_cons i.isLt]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      dsimp [evalList]
      conv_lhs => rw [hsplitL]
      rw [List.map_append, List.map_append, List.map_singleton, hi_ev]

private lemma compress_sum_one {n : ℕ} {α M : Type} [Finite α] [Finite M] [DecidableEq M]
    (L : List (Instruction (Fin n) α M)) {K : _root_.Language M} (hK : IsSUM M 1 K) :
    ∀ {I' : Finset (Fin L.length)}, extremeIndices L ⊆ I' →
      ∀ x : Fin n → α, evalList L x ∈ K ↔ evalList (subList L I') x ∈ K := by
  rcases isSUM_succ_iff.mp hK with h0 | ⟨i₁, i₂, L₁, L₂, γ, hi_sum, h₁, h₂, hno, rfl⟩
  · exact compress_sum_zero L h0
  · have hi₁0 : i₁ = 0 := by omega
    have hi₂0 : i₂ = 0 := by omega
    subst hi₁0; subst hi₂0
    obtain ⟨A₁, rfl⟩ := isSUM_zero_iff.mp h₁
    obtain ⟨A₂, rfl⟩ := isSUM_zero_iff.mp h₂
    intro I' hI' x
    rcases hno with hno₁ | hno₂
    · exact compress_sum_one_left L hno₁ hI' x
    · have hext_rev : ∀ j ∈ extremeIndices L.reverse,
          (⟨L.length - 1 - j.val, by have := j.isLt; simp at this; omega⟩ : Fin L.length) ∈
            extremeIndices L := by
        let _ : Fintype α := Fintype.ofFinite α
        let _ : Fintype M := Fintype.ofFinite M
        intro j hj
        dsimp [extremeIndices] at hj ⊢
        rw [Finset.mem_biUnion] at hj ⊢
        rcases hj with ⟨⟨p, a, m⟩, _, hju⟩
        refine ⟨(p, a, m), Finset.mem_univ _, ?_⟩
        have hflt_rev : ∀ q : Fin L.reverse.length,
            ((L.reverse[q.val]'q.isLt).var = p ∧ (L.reverse[q.val]'q.isLt).select a = m) ↔
            ((L[L.length - 1 - q.val]'(by have := q.isLt; simp at this; omega)).var = p ∧
              (L[L.length - 1 - q.val]'(by have := q.isLt; simp at this; omega)).select a = m) := by
          intro q; simp [List.getElem_reverse]
        rcases Finset.mem_union.mp hju with h1 | h2
        · cases hf : firstMatchIdx L.reverse p a m with
          | none => rw [hf] at h1; cases h1
          | some j₀ =>
            rw [hf, Finset.mem_singleton] at h1
            subst j
            have hj₀_mem : j₀ ∈ (List.finRange L.reverse.length).filter (fun q ↦
                (L.reverse[q.val]'q.isLt).var = p ∧ (L.reverse[q.val]'q.isLt).select a = m) := by
              dsimp [firstMatchIdx] at hf
              exact List.mem_of_head? hf
            have hj₀_prop := (hflt_rev j₀).mp (of_decide_eq_true (List.mem_filter.mp hj₀_mem).2)
            let j_orig : Fin L.length :=
              ⟨L.length - 1 - j₀.val, by have := j₀.isLt; simp at this; omega⟩
            obtain ⟨j_last, hlast_eq, hge_last, hvp, hsp⟩ :=
              lastMatchIdx_spec L (j := j_orig) hj₀_prop.1 hj₀_prop.2
            have hjeq : j_orig = j_last := by
              by_contra hne
              have hlt : j_orig < j_last := lt_of_le_of_ne hge_last hne
              let q_earlier : Fin L.reverse.length :=
                ⟨L.length - 1 - j_last.val, by simp; omega⟩
              have hq_prop : (L.reverse[q_earlier.val]'q_earlier.isLt).var = p ∧
                  (L.reverse[q_earlier.val]'q_earlier.isLt).select a = m := by
                rw [hflt_rev]
                have hsub_inv : L.length - 1 - q_earlier.val = j_last.val := by
                  dsimp [q_earlier]; have := j_last.isLt; omega
                simpa [hsub_inv] using And.intro hvp hsp
              obtain ⟨q₀, hq₀_eq, hq₀_le, _, _⟩ :=
                firstMatchIdx_spec L.reverse (j := q_earlier) hq_prop.1 hq_prop.2
              have hq₀_j₀ : q₀ = j₀ := Option.some.inj (hq₀_eq.symm.trans hf)
              subst q₀
              have : j₀.val ≤ L.length - 1 - j_last.val := hq₀_le
              have := j₀.isLt; simp at this
              have : L.length - 1 - j₀.val < j_last.val := hlt
              omega
            change j_orig ∈ _
            rw [hjeq]
            exact Finset.mem_union_right _ (by rw [hlast_eq]; exact Finset.mem_singleton_self _)
        · cases hl : lastMatchIdx L.reverse p a m with
          | none => rw [hl] at h2; cases h2
          | some j₀ =>
            rw [hl, Finset.mem_singleton] at h2
            subst j
            have hj₀_mem : j₀ ∈ (List.finRange L.reverse.length).filter (fun q ↦
                (L.reverse[q.val]'q.isLt).var = p ∧ (L.reverse[q.val]'q.isLt).select a = m) := by
              dsimp [lastMatchIdx] at hl
              exact List.mem_of_getLast? hl
            have hj₀_prop := (hflt_rev j₀).mp (of_decide_eq_true (List.mem_filter.mp hj₀_mem).2)
            let j_orig : Fin L.length :=
              ⟨L.length - 1 - j₀.val, by have := j₀.isLt; simp at this; omega⟩
            obtain ⟨j_first, hfirst_eq, hle_first, hvp, hsp⟩ :=
              firstMatchIdx_spec L (j := j_orig) hj₀_prop.1 hj₀_prop.2
            have hjeq : j_first = j_orig := by
              by_contra hne
              have hlt : j_first < j_orig := lt_of_le_of_ne hle_first hne
              let q_later : Fin L.reverse.length :=
                ⟨L.length - 1 - j_first.val, by simp; omega⟩
              have hq_prop : (L.reverse[q_later.val]'q_later.isLt).var = p ∧
                  (L.reverse[q_later.val]'q_later.isLt).select a = m := by
                rw [hflt_rev]
                have hsub_inv : L.length - 1 - q_later.val = j_first.val := by
                  dsimp [q_later]; have := j_first.isLt; omega
                simpa [hsub_inv] using And.intro hvp hsp
              obtain ⟨q₀, hq₀_eq, hq₀_ge, _, _⟩ :=
                lastMatchIdx_spec L.reverse (j := q_later) hq_prop.1 hq_prop.2
              have hq₀_j₀ : q₀ = j₀ := Option.some.inj (hq₀_eq.symm.trans hl)
              subst q₀
              have : L.length - 1 - j_first.val ≤ j₀.val := hq₀_ge
              have := j₀.isLt; simp at this
              have : j_first.val < L.length - 1 - j₀.val := hlt
              omega
            change j_orig ∈ _
            rw [← hjeq]
            exact Finset.mem_union_left _ (by rw [hfirst_eq]; exact Finset.mem_singleton_self _)
      let I'_rev : Finset (Fin L.reverse.length) :=
        Finset.univ.filter fun j ↦
          (⟨L.length - 1 - j.val, by have := j.isLt; simp at this; omega⟩ : Fin L.length) ∈ I'
      have hsub_rev : extremeIndices L.reverse ⊆ I'_rev := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hI' (hext_rev j hj)⟩
      have hsubList_rev : (subList L I').reverse = subList L.reverse I'_rev := by
        have hidx_rev : (subIdx L.length I').reverse.map
            (fun q : Fin L.length ↦ (⟨L.length - 1 - q.val, by simp; omega⟩ :
              Fin L.reverse.length)) =
            subIdx L.reverse.length I'_rev := by
          apply list_eq_of_pairwise_lt
          · rw [List.pairwise_map, List.pairwise_reverse]
            refine (subIdx_pairwise_lt L.length I').imp ?_
            intro a b hab
            change L.length - 1 - b.val < L.length - 1 - a.val
            have := b.isLt
            have hlt_ab : a.val < b.val := hab
            omega
          · exact subIdx_pairwise_lt L.reverse.length I'_rev
          · intro q
            rw [List.mem_map, mem_subIdx_iff]
            dsimp [I'_rev]
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, List.mem_reverse, mem_subIdx_iff]
            constructor
            · rintro ⟨a, ha, rfl⟩
              have hinv : L.length - 1 - (L.length - 1 - a.val) = a.val := by
                have := a.isLt; omega
              convert ha
            · intro hq
              refine ⟨⟨L.length - 1 - q.val, by have := q.isLt; simp at this; omega⟩, hq, ?_⟩
              ext; dsimp; have := q.isLt; simp at this; omega
        dsimp [subList]
        rw [← hidx_rev, ← List.map_reverse, List.map_map]
        congr 1
        funext q
        dsimp [Function.comp_def]
        rw [List.getElem_reverse]
        congr 1
        have := q.isLt; omega
      have hmem_rev : ∀ W : List M, W ∈ markedConcat (starSetLang A₁) γ (starSetLang A₂) ↔
          W.reverse ∈ markedConcat (starSetLang A₂) γ (starSetLang A₁) := fun W ↦ by
        constructor
        · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
          exact ⟨u₂.reverse, fun z hz ↦ hu₂ z (List.mem_reverse.mp hz),
            u₁.reverse, fun z hz ↦ hu₁ z (List.mem_reverse.mp hz),
            by simp [List.append_assoc]⟩
        · rintro ⟨v₁, hv₁, v₂, hv₂, hEq⟩
          have h1 := congrArg List.reverse hEq
          simp only [List.reverse_reverse, List.reverse_append, List.reverse_singleton,
            List.append_assoc] at h1
          exact ⟨v₂.reverse, fun z hz ↦ hv₂ z (List.mem_reverse.mp hz),
            v₁.reverse, fun z hz ↦ hv₁ z (List.mem_reverse.mp hz),
            by simpa [List.append_assoc] using h1⟩
      rw [hmem_rev (evalList L x), hmem_rev (evalList (subList L I') x)]
      have hev_rev₁ : (evalList L x).reverse = evalList L.reverse x := by
        dsimp [evalList]; rw [← List.map_reverse]
      have hev_rev₂ : (evalList (subList L I') x).reverse = evalList (subList L.reverse I'_rev) x :=
        by dsimp [evalList]; rw [← List.map_reverse, hsubList_rev]
      rw [hev_rev₁, hev_rev₂]
      exact compress_sum_one_left L.reverse hno₂ hsub_rev x

private lemma compress_list_all {α M : Type} [Finite α] [Finite M] :
    ∀ (k : ℕ), ∃ C : ℕ, ∀ (n : ℕ) (L : List (Instruction (Fin n) α M))
      {K : _root_.Language M}, IsSUM M k K →
      ∃ I : Finset (Fin L.length),
        I.card ≤ C * n ^ max k 1 ∧
        ∀ {I' : Finset (Fin L.length)}, I ⊆ I' →
          ∀ x : Fin n → α, evalList L x ∈ K ↔ evalList (subList L I') x ∈ K := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  let cA := Fintype.card α
  let cM := Fintype.card M
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k''
    · -- `k = 0`
      refine ⟨2 * cA * cM, fun n L K hK ↦ ⟨extremeIndices L, ?_,
        fun hI' ↦ compress_sum_zero L hK hI'⟩⟩
      simpa [cA, cM] using extremeIndices_card_le L
    · -- `k = 1`
      refine ⟨2 * cA * cM, fun n L K hK ↦ ⟨extremeIndices L, ?_,
        fun hI' ↦ compress_sum_one L hK hI'⟩⟩
      simpa [cA, cM] using extremeIndices_card_le L
    · -- `k = k'' + 2 ≥ 2`
      let C_of : Fin (k'' + 2) → ℕ := fun r ↦ Classical.choose (ih r.val r.isLt)
      have hC_of : ∀ r : Fin (k'' + 2), ∀ (n : ℕ) (L : List (Instruction (Fin n) α M))
          {K : _root_.Language M}, IsSUM M r.val K →
          ∃ I : Finset (Fin L.length),
            I.card ≤ C_of r * n ^ max r.val 1 ∧
            ∀ {I' : Finset (Fin L.length)}, I ⊆ I' →
              ∀ x : Fin n → α, evalList L x ∈ K ↔ evalList (subList L I') x ∈ K :=
        fun r ↦ Classical.choose_spec (ih r.val r.isLt)
      let C_sup := Finset.univ.sup C_of
      let C_new := C_sup + cA * (1 + 2 * C_sup)
      refine ⟨C_new, fun n L K hK ↦ ?_⟩
      rcases isSUM_succ_iff.mp hK with hprev | ⟨i₁, i₂, K₁, K₂, γ, hi_sum, h₁, h₂, hno, rfl⟩
      · obtain ⟨I, hI_card, hI_iff⟩ := hC_of ⟨k'' + 1, Nat.lt_succ_self _⟩ n L hprev
        refine ⟨I, ?_, hI_iff⟩
        have hC_le : C_of ⟨k'' + 1, Nat.lt_succ_self _⟩ ≤ C_new :=
          le_trans (Finset.le_sup (Finset.mem_univ _)) (Nat.le_add_right _ _)
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hL_nil : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun inst _ ↦
            Fin.elim0 inst.var
          subst hL_nil
          have : I.card = 0 := Nat.eq_zero_of_le_zero (by simpa using Finset.card_le_univ I)
          simp [this]
        · calc
            I.card ≤ C_of ⟨k'' + 1, Nat.lt_succ_self _⟩ * n ^ max (k'' + 1) 1 := hI_card
            _ ≤ C_new * n ^ max (k'' + 2) 1 :=
              Nat.mul_le_mul hC_le (Nat.pow_le_pow_right hn (by omega))
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hL_nil : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun inst _ ↦
            Fin.elim0 inst.var
          subst hL_nil
          refine ⟨∅, by simp, fun {I'} _ x ↦ ?_⟩
          have hsub_nil : subList ([] : List (Instruction (Fin 0) α M)) I' = [] := rfl
          rw [hsub_nil]
        · -- Helper for `.concat_left` at level `k'' + 2`:
          have hleft_step : ∀ (Lr : List (Instruction (Fin n) α M))
              {M₁ M₂ : _root_.Language M} {r₁ r₂ : ℕ} (hr_sum : r₁ + r₂ = k'' + 1),
              IsSUM M r₁ M₁ → IsSUM M r₂ M₂ → (∀ w ∈ M₁, γ ∉ w) →
              ∃ I : Finset (Fin Lr.length),
                I.card ≤ cA * (1 + 2 * C_sup) * n ^ (k'' + 2) ∧
                ∀ {I' : Finset (Fin Lr.length)}, I ⊆ I' →
                  ∀ x : Fin n → α,
                    evalList Lr x ∈ markedConcat M₁ γ M₂ ↔
                      evalList (subList Lr I') x ∈ markedConcat M₁ γ M₂ := by
            intro Lr M₁ M₂ r₁ r₂ hr_sum hM₁ hM₂ hnoM₁
            let I_γ : Finset (Fin Lr.length) :=
              (Finset.univ : Finset (Fin n × α)).biUnion fun pa ↦
                match firstMatchIdx Lr pa.1 pa.2 γ with
                | some j => {j}
                | none => ∅
            have hI_γ_card : I_γ.card ≤ cA * n := by
              have h1 : I_γ.card ≤ ∑ pa : Fin n × α,
                  (match firstMatchIdx Lr pa.1 pa.2 γ with
                    | some j => ({j} : Finset _) | none => ∅).card := Finset.card_biUnion_le
              have h2 : ∑ pa : Fin n × α,
                  (match firstMatchIdx Lr pa.1 pa.2 γ with
                    | some j => ({j} : Finset _) | none => ∅).card ≤
                  ∑ _ : Fin n × α, 1 :=
                Finset.sum_le_sum fun pa _ ↦ by
                  cases firstMatchIdx Lr pa.1 pa.2 γ <;> simp
              have h3 : (∑ _ : Fin n × α, 1) = cA * n := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                  Fintype.card_fin, smul_eq_mul]
                dsimp [cA]; ring
              exact le_trans h1 (h3 ▸ h2)
            let r₁_fin : Fin (k'' + 2) := ⟨r₁, by omega⟩
            let r₂_fin : Fin (k'' + 2) := ⟨r₂, by omega⟩
            let J₁_of : Fin Lr.length → Finset (Fin Lr.length) := fun i ↦
              let h1 := hC_of r₁_fin n (Lr.take i.val) hM₁
              liftLeft i (List.length_take (i := i.val) (l := Lr) ▸ Classical.choose h1)
            let J₂_of : Fin Lr.length → Finset (Fin Lr.length) := fun i ↦
              let h2 := hC_of r₂_fin n (Lr.drop (i.val + 1)) hM₂
              liftRight i (List.length_drop (i := i.val + 1) (l := Lr) ▸ Classical.choose h2)
            let I_tot : Finset (Fin Lr.length) :=
              I_γ ∪ I_γ.biUnion (fun i ↦ J₁_of i ∪ J₂_of i)
            have hpow₁ : n ^ max r₁ 1 ≤ n ^ (k'' + 1) :=
              Nat.pow_le_pow_right hn (by omega)
            have hpow₂ : n ^ max r₂ 1 ≤ n ^ (k'' + 1) :=
              Nat.pow_le_pow_right hn (by omega)
            have hJ₁_card : ∀ i : Fin Lr.length, (J₁_of i).card ≤ C_sup * n ^ (k'' + 1) :=
              fun i ↦ by
                dsimp [J₁_of, liftLeft]
                refine le_trans Finset.card_image_le ?_
                rw [card_cast_finset]
                have hspec := (Classical.choose_spec (hC_of r₁_fin n (Lr.take i.val) hM₁)).1
                have hC_le : C_of r₁_fin ≤ C_sup := Finset.le_sup (Finset.mem_univ _)
                exact le_trans hspec (Nat.mul_le_mul hC_le hpow₁)
            have hJ₂_card : ∀ i : Fin Lr.length, (J₂_of i).card ≤ C_sup * n ^ (k'' + 1) :=
              fun i ↦ by
                dsimp [J₂_of, liftRight]
                refine le_trans Finset.card_image_le ?_
                rw [card_cast_finset]
                have hspec := (Classical.choose_spec (hC_of r₂_fin n (Lr.drop (i.val + 1)) hM₂)).1
                have hC_le : C_of r₂_fin ≤ C_sup := Finset.le_sup (Finset.mem_univ _)
                exact le_trans hspec (Nat.mul_le_mul hC_le hpow₂)
            have hItot_card : I_tot.card ≤ cA * (1 + 2 * C_sup) * n ^ (k'' + 2) := by
              have hbi : (I_γ.biUnion (fun i ↦ J₁_of i ∪ J₂_of i)).card ≤
                  I_γ.card * (2 * C_sup * n ^ (k'' + 1)) := by
                calc
                  _ ≤ ∑ i ∈ I_γ, (J₁_of i ∪ J₂_of i).card := Finset.card_biUnion_le
                  _ ≤ ∑ _ ∈ I_γ, (2 * C_sup * n ^ (k'' + 1)) := Finset.sum_le_sum fun i _ ↦ by
                    have h_un := Finset.card_union_le (J₁_of i) (J₂_of i)
                    have h1 := hJ₁_card i
                    have h2 := hJ₂_card i
                    rw [Nat.two_mul, Nat.add_mul]
                    omega
                  _ = I_γ.card * (2 * C_sup * n ^ (k'' + 1)) := by simp
              have hn_le_pow : n ≤ n ^ (k'' + 2) := by
                simpa using Nat.pow_le_pow_right hn (show 1 ≤ k'' + 2 by omega)
              calc
                I_tot.card ≤ I_γ.card + (I_γ.biUnion (fun i ↦ J₁_of i ∪ J₂_of i)).card :=
                  Finset.card_union_le _ _
                _ ≤ cA * n + cA * n * (2 * C_sup * n ^ (k'' + 1)) :=
                  Nat.add_le_add hI_γ_card
                    (le_trans hbi (Nat.mul_le_mul_right _ hI_γ_card))
                _ = cA * n + cA * (2 * C_sup) * n ^ (k'' + 2) := by
                  rw [pow_succ']; ring
                _ ≤ cA * n ^ (k'' + 2) + cA * (2 * C_sup) * n ^ (k'' + 2) :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left cA hn_le_pow) _
                _ = cA * (1 + 2 * C_sup) * n ^ (k'' + 2) := by ring
            refine ⟨I_tot, hItot_card, fun {I'} hI' x ↦ ?_⟩
            have hI_γ_sub : I_γ ⊆ I' := Finset.Subset.trans Finset.subset_union_left hI'
            constructor
            · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
              have hlen_u₁ : u₁.length < Lr.length := by
                have := congrArg List.length hEq; simp [evalList] at this; omega
              let idx : Fin Lr.length := ⟨u₁.length, hlen_u₁⟩
              have hev_idx : (Lr[idx.val]'idx.isLt).eval x = γ := by
                have hget := congrArg (fun w : List M ↦ w[u₁.length]?) hEq
                rw [List.getElem?_eq_getElem (by rw [evalList, List.length_map]; exact hlen_u₁),
                  List.getElem?_eq_getElem (by simp),
                  List.getElem_append_left (by simp), List.getElem_append_right le_rfl] at hget
                simpa [evalList, idx] using hget
              obtain ⟨j₀, hj₀_eq, hj₀_le, hvar₀, hsel₀⟩ :=
                firstMatchIdx_spec Lr (j := idx) rfl (a := x (Lr[idx.val]'idx.isLt).var) hev_idx
              have hj₀_eq_idx : j₀ = idx := by
                by_contra hne
                have hlt : j₀.val < u₁.length := lt_of_le_of_ne hj₀_le (Fin.val_ne_of_ne hne)
                have hval : (Lr[j₀.val]'j₀.isLt).eval x = u₁[j₀.val]'hlt := by
                  apply Option.some.inj
                  have h1 : (evalList Lr x)[j₀.val]? = (u₁ ++ [γ] ++ u₂)[j₀.val]? := by rw [hEq]
                  rw [List.getElem?_eq_getElem (by simp [evalList]),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at h1
                  simpa [evalList] using h1
                have hev₀ : (Lr[j₀.val]'j₀.isLt).eval x = γ := by
                  dsimp [Instruction.eval]; rw [hvar₀, hsel₀]
                exact hnoM₁ u₁ hu₁ (hev₀ ▸ hval ▸ List.getElem_mem hlt)
              subst hj₀_eq_idx
              have hj₀_Iγ : idx ∈ I_γ := by
                dsimp [I_γ]; rw [Finset.mem_biUnion]
                exact ⟨((Lr[idx.val]'idx.isLt).var, x (Lr[idx.val]'idx.isLt).var),
                  Finset.mem_univ _, by rw [hj₀_eq]; exact Finset.mem_singleton_self idx⟩
              have hj₀_I' : idx ∈ I' := hI_γ_sub hj₀_Iγ
              have hsp := subList_split_at Lr idx hj₀_I'
              have hev_sp : evalList (subList Lr I') x =
                  evalList (subList (Lr.take idx.val)
                    (List.length_take.symm ▸ projLeft idx I')) x ++
                  [γ] ++
                  evalList (subList (Lr.drop (idx.val + 1))
                    (List.length_drop.symm ▸ projRight idx I')) x := by
                dsimp [evalList]
                rw [hsp, List.map_append, List.map_append, List.map_singleton, hev_idx]
              have hu₁_take : evalList (Lr.take idx.val) x = u₁ := by
                have h1 : (evalList Lr x).take idx.val = (u₁ ++ [γ] ++ u₂).take u₁.length := by
                  rw [hEq]
                rw [List.append_assoc, List.take_left] at h1
                dsimp [evalList] at h1 ⊢; rwa [← List.map_take] at h1
              have hu₂_drop : evalList (Lr.drop (idx.val + 1)) x = u₂ := by
                have h1 : (evalList Lr x).drop (idx.val + 1) =
                    ((u₁ ++ [γ]) ++ u₂).drop (u₁ ++ [γ]).length := by rw [hEq]; dsimp [idx]; simp
                rw [List.drop_left] at h1
                dsimp [evalList] at h1 ⊢; rwa [← List.map_drop] at h1
              have hJ₁_sub : J₁_of idx ⊆ I' := fun q hq ↦
                hI' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨idx, hj₀_Iγ, Finset.mem_union_left _ hq⟩))
              have hJ₂_sub : J₂_of idx ⊆ I' := fun q hq ↦
                hI' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨idx, hj₀_Iγ, Finset.mem_union_right _ hq⟩))
              have hproj₁ := liftLeft_subset_iff idx _ I' hJ₁_sub
              have hproj₂ := liftRight_subset_iff idx _ I' hJ₂_sub
              refine ⟨_, ?_, _, ?_, hev_sp⟩
              · exact ((Classical.choose_spec (hC_of r₁_fin n (Lr.take idx.val) hM₁)).2
                  ((subset_cast_finset _ _ _).mpr hproj₁) x).mp (hu₁_take.symm ▸ hu₁)
              · exact ((Classical.choose_spec (hC_of r₂_fin n (Lr.drop (idx.val + 1)) hM₂)).2
                  ((subset_cast_finset _ _ _).mpr hproj₂) x).mp (hu₂_drop.symm ▸ hu₂)
            · rintro ⟨w₁, hw₁, w₂, hw₂, hEq⟩
              obtain ⟨i, _, hi_ev, hw₁_eq, hw₂_eq⟩ := subList_split_of_eval_append Lr I' x hEq
              obtain ⟨j₀, hj₀_eq, hj₀_le, hvar₀, hsel₀⟩ :=
                firstMatchIdx_spec Lr (j := i) rfl (a := x (Lr[i.val]'i.isLt).var) hi_ev
              have hj₀_Iγ : j₀ ∈ I_γ := by
                dsimp [I_γ]; rw [Finset.mem_biUnion]
                exact ⟨((Lr[i.val]'i.isLt).var, x (Lr[i.val]'i.isLt).var),
                  Finset.mem_univ _, by rw [hj₀_eq]; exact Finset.mem_singleton_self j₀⟩
              have hj₀_I' : j₀ ∈ I' := hI_γ_sub hj₀_Iγ
              have hi_eq_j₀ : i = j₀ := by
                by_contra hne
                have hj₀_lt_i : j₀.val < i.val :=
                  lt_of_le_of_ne hj₀_le (Fin.val_ne_of_ne (Ne.symm hne))
                have hmem_w₁ : (Lr[j₀.val]'j₀.isLt).eval x ∈ w₁ := by
                  rw [hw₁_eq]; dsimp [evalList]
                  have hmin_eq : min i.val Lr.length = i.val := Nat.min_eq_left (le_of_lt i.isLt)
                  let j_left : Fin (min i.val Lr.length) :=
                    ⟨j₀.val, by rw [hmin_eq]; exact hj₀_lt_i⟩
                  have hj_proj : j_left ∈ projLeft i I' :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_I'⟩
                  rw [subList_cast_len (Lr.take i.val) List.length_take (projLeft i I'),
                    List.map_map]
                  have h1 := List.mem_map_of_mem
                    (f := fun q : Fin (min i.val Lr.length) ↦
                      ((Lr.take i.val)[q.val]'(by rw [List.length_take]; exact q.isLt)).eval x)
                    (mem_subIdx_iff.mpr hj_proj)
                  simpa [Function.comp_def, j_left, List.getElem_take] using h1
                have hev₀ : (Lr[j₀.val]'j₀.isLt).eval x = γ := by
                  dsimp [Instruction.eval]; rw [hvar₀, hsel₀]
                exact hnoM₁ w₁ hw₁ (hev₀ ▸ hmem_w₁)
              subst hi_eq_j₀
              have hJ₁_sub : J₁_of i ⊆ I' := fun q hq ↦
                hI' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨i, hj₀_Iγ, Finset.mem_union_left _ hq⟩))
              have hJ₂_sub : J₂_of i ⊆ I' := fun q hq ↦
                hI' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨i, hj₀_Iγ, Finset.mem_union_right _ hq⟩))
              have hproj₁ := liftLeft_subset_iff i _ I' hJ₁_sub
              have hproj₂ := liftRight_subset_iff i _ I' hJ₂_sub
              refine ⟨evalList (Lr.take i.val) x, ?_, evalList (Lr.drop (i.val + 1)) x, ?_, ?_⟩
              · exact ((Classical.choose_spec (hC_of r₁_fin n (Lr.take i.val) hM₁)).2
                  ((subset_cast_finset _ _ _).mpr hproj₁) x).mpr (hw₁_eq ▸ hw₁)
              · exact ((Classical.choose_spec (hC_of r₂_fin n (Lr.drop (i.val + 1)) hM₂)).2
                  ((subset_cast_finset _ _ _).mpr hproj₂) x).mpr (hw₂_eq ▸ hw₂)
              · have hsplitL : Lr = Lr.take i.val ++ [Lr[i.val]'i.isLt] ++ Lr.drop (i.val + 1) := by
                  conv_lhs => rw [← List.take_append_drop i.val Lr,
                    List.drop_eq_getElem_cons i.isLt]
                  simp only [List.cons_append, List.nil_append, List.append_assoc]
                dsimp [evalList]
                conv_lhs => rw [hsplitL]
                rw [List.map_append, List.map_append, List.map_singleton, hi_ev]
          rcases hno with hno₁ | hno₂
          · obtain ⟨I, hI_card, hI_iff⟩ := hleft_step L hi_sum h₁ h₂ hno₁
            refine ⟨I, ?_, hI_iff⟩
            have hmax : max (k'' + 2) 1 = k'' + 2 := by omega
            rw [hmax]
            exact le_trans hI_card (Nat.mul_le_mul_right _ (Nat.le_add_left _ C_sup))
          · -- Symmetric right-unambiguous case via `L.reverse`
            let revLang : _root_.Language M → _root_.Language M := fun A ↦ {w | w.reverse ∈ A}
            have hrev_isSUM : ∀ {r : ℕ} {A : _root_.Language M},
                IsSUM M r A → IsSUM M r (revLang A) := by
              intro r A hA
              induction hA with
              | base S =>
                have hEq : revLang (starSetLang S) = starSetLang S := by
                  ext w; change (∀ z ∈ w.reverse, z ∈ S) ↔ ∀ z ∈ w, z ∈ S; simp
                rw [hEq]; exact .base S
              | step _ ihs => exact .step ihs
              | @concat_left a b A₁ A₂ c _ _ hnoA ihA₁ ihA₂ =>
                have hEq : revLang (markedConcat A₁ c A₂) =
                    markedConcat (revLang A₂) c (revLang A₁) := by
                  ext w
                  change (∃ u₁ ∈ A₁, ∃ u₂ ∈ A₂, w.reverse = u₁ ++ [c] ++ u₂) ↔
                    ∃ v₁ ∈ revLang A₂, ∃ v₂ ∈ revLang A₁, w = v₁ ++ [c] ++ v₂
                  constructor
                  · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
                    refine ⟨u₂.reverse, by change u₂.reverse.reverse ∈ A₂; simpa using hu₂,
                      u₁.reverse, by change u₁.reverse.reverse ∈ A₁; simpa using hu₁, ?_⟩
                    have := congrArg List.reverse hEq; simpa [List.append_assoc] using this
                  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
                    exact ⟨v₂.reverse, hv₂, v₁.reverse, hv₁, by simp [List.append_assoc]⟩
                rw [hEq, show a + b + 1 = b + a + 1 by omega]
                exact .concat_right c ihA₂ ihA₁ fun w hw hcw ↦
                  hnoA w.reverse hw (List.mem_reverse.mpr hcw)
              | @concat_right a b A₁ A₂ c _ _ hnoA ihA₁ ihA₂ =>
                have hEq : revLang (markedConcat A₁ c A₂) =
                    markedConcat (revLang A₂) c (revLang A₁) := by
                  ext w
                  change (∃ u₁ ∈ A₁, ∃ u₂ ∈ A₂, w.reverse = u₁ ++ [c] ++ u₂) ↔
                    ∃ v₁ ∈ revLang A₂, ∃ v₂ ∈ revLang A₁, w = v₁ ++ [c] ++ v₂
                  constructor
                  · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
                    refine ⟨u₂.reverse, by change u₂.reverse.reverse ∈ A₂; simpa using hu₂,
                      u₁.reverse, by change u₁.reverse.reverse ∈ A₁; simpa using hu₁, ?_⟩
                    have := congrArg List.reverse hEq; simpa [List.append_assoc] using this
                  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
                    exact ⟨v₂.reverse, hv₂, v₁.reverse, hv₁, by simp [List.append_assoc]⟩
                rw [hEq, show a + b + 1 = b + a + 1 by omega]
                exact .concat_left c ihA₂ ihA₁ fun w hw hcw ↦
                  hnoA w.reverse hw (List.mem_reverse.mpr hcw)
            obtain ⟨I_rev, hI_rev_card, hI_rev_iff⟩ :=
              hleft_step L.reverse (show i₂ + i₁ = k'' + 1 by omega)
                (hrev_isSUM h₂) (hrev_isSUM h₁)
                (fun w hw hγw ↦ hno₂ w.reverse hw (List.mem_reverse.mpr hγw))
            let I : Finset (Fin L.length) :=
              I_rev.image fun j ↦ ⟨L.length - 1 - j.val, by have := j.isLt; simp at this; omega⟩
            refine ⟨I, ?_, fun {I'} hI' x ↦ ?_⟩
            · have hmax : max (k'' + 2) 1 = k'' + 2 := by omega
              rw [hmax]
              exact le_trans Finset.card_image_le
                (le_trans hI_rev_card (Nat.mul_le_mul_right _ (Nat.le_add_left _ C_sup)))
            · let I'_rev : Finset (Fin L.reverse.length) :=
                Finset.univ.filter fun j ↦
                  (⟨L.length - 1 - j.val, by have := j.isLt; simp at this; omega⟩ :
                    Fin L.length) ∈ I'
              have hsub_rev : I_rev ⊆ I'_rev := fun j hj ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ j,
                  hI' (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩
              have hsubList_rev : (subList L I').reverse = subList L.reverse I'_rev := by
                have hidx_rev : (subIdx L.length I').reverse.map
                    (fun q : Fin L.length ↦ (⟨L.length - 1 - q.val, by simp; omega⟩ :
                      Fin L.reverse.length)) =
                    subIdx L.reverse.length I'_rev := by
                  apply list_eq_of_pairwise_lt
                  · rw [List.pairwise_map, List.pairwise_reverse]
                    refine (subIdx_pairwise_lt L.length I').imp ?_
                    intro a b hab
                    change L.length - 1 - b.val < L.length - 1 - a.val
                    have := b.isLt
                    have hlt_ab : a.val < b.val := hab
                    omega
                  · exact subIdx_pairwise_lt L.reverse.length I'_rev
                  · intro q
                    rw [List.mem_map, mem_subIdx_iff]
                    dsimp [I'_rev]; rw [Finset.mem_filter]
                    simp only [Finset.mem_univ, true_and, List.mem_reverse, mem_subIdx_iff]
                    constructor
                    · rintro ⟨a, ha, rfl⟩
                      have hinv : L.length - 1 - (L.length - 1 - a.val) = a.val := by
                        have := a.isLt; omega
                      convert ha
                    · intro hq
                      refine ⟨⟨L.length - 1 - q.val, by have := q.isLt; simp at this; omega⟩,
                        hq, ?_⟩
                      ext; dsimp; have := q.isLt; simp at this; omega
                dsimp [subList]
                rw [← hidx_rev, ← List.map_reverse, List.map_map]
                congr 1; funext q; dsimp [Function.comp_def]
                rw [List.getElem_reverse]; congr 1; have := q.isLt; omega
              have hmem_rev : ∀ W : List M, W ∈ markedConcat K₁ γ K₂ ↔
                  W.reverse ∈ markedConcat (revLang K₂) γ (revLang K₁) := fun W ↦ by
                constructor
                · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
                  exact ⟨u₂.reverse, by change u₂.reverse.reverse ∈ K₂; simpa using hu₂,
                    u₁.reverse, by change u₁.reverse.reverse ∈ K₁; simpa using hu₁,
                    by simp [List.append_assoc]⟩
                · rintro ⟨v₁, hv₁, v₂, hv₂, hEq⟩
                  have h1 := congrArg List.reverse hEq
                  simp only [List.reverse_reverse, List.reverse_append, List.reverse_singleton,
                    List.append_assoc] at h1
                  exact ⟨v₂.reverse, hv₂, v₁.reverse, hv₁, by simpa [List.append_assoc] using h1⟩
              rw [hmem_rev (evalList L x), hmem_rev (evalList (subList L I') x)]
              have hev_rev₁ : (evalList L x).reverse = evalList L.reverse x := by
                dsimp [evalList]; rw [← List.map_reverse]
              have hev_rev₂ :
                  (evalList (subList L I') x).reverse = evalList (subList L.reverse I'_rev) x := by
                dsimp [evalList]; rw [← List.map_reverse, hsubList_rev]
              rw [hev_rev₁, hev_rev₂]
              exact hI_rev_iff hsub_rev x

/-- **Lemma 5.7 (`\label{lem:Hierarchy-Program_compression_unambiguous_monomial}`, Section 5.3,
p. 26)**: for every finite alphabet `α`, finite monoid `M`, and `k : ℕ`, there exists a constant
`C : ℕ` such that for every `n : ℕ`, every program `P : MonoidProgram (Fin n) α M`, and every
language `K : _root_.Language M` in `SUM_k` (`IsSUM M k K`), there exists an index subset
`I : Finset (Fin P.toList.length)` such that `subprogram P I` has length at most
`C * n ^ max k 1`, is a subprogram of `P`, and for every `I' : Finset (Fin P.toList.length)` with
`I ⊆ I'` and every input `x : Fin n → α`,
`execWord P x ∈ K ↔ execWord (subprogram P I') x ∈ K`. -/
theorem program_compression_unambiguous_monomial (α M : Type) [Finite α] [Finite M]
    (k : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (P : MonoidProgram (Fin n) α M) {K : _root_.Language M},
      IsSUM M k K →
      ∃ I : Finset (Fin P.toList.length),
        (subprogram P I).toList.length ≤ C * n ^ max k 1 ∧
        IsSubprogram (subprogram P I) P ∧
        ∀ {I' : Finset (Fin P.toList.length)}, I ⊆ I' →
          ∀ x : Fin n → α, execWord P x ∈ K ↔ execWord (subprogram P I') x ∈ K := by
  obtain ⟨C, hC⟩ := compress_list_all (α := α) (M := M) k
  refine ⟨C, fun n P K hK ↦ ?_⟩
  obtain ⟨I, hI_card, hI_iff⟩ := hC n P.toList hK
  exact ⟨I, le_trans (subprogram_length_le_card P I) hI_card, subprogram_isSubprogram P I,
    fun hI' x ↦ hI_iff hI' x⟩

/-! ### 4. Lifting Compression to `SUL_k` and Proposition 5.6 (`\label{ptn:Collapse}`) -/

private lemma compress_isSUL {α M : Type} [Finite α] [Finite M] {k : ℕ}
    {K : _root_.Language M} (hK : IsSUL M k K) :
    ∃ C : ℕ, ∀ (n : ℕ) (P : MonoidProgram (Fin n) α M),
      ∃ I : Finset (Fin P.toList.length),
        I.card ≤ C * n ^ max k 1 ∧
        ∀ {I' : Finset (Fin P.toList.length)}, I ⊆ I' →
          ∀ x : Fin n → α, execWord P x ∈ K ↔ execWord (subprogram P I') x ∈ K := by
  classical
  obtain ⟨C₀, hC₀⟩ := compress_list_all (α := α) (M := M) k
  induction hK with
  | of_sum h =>
    exact ⟨C₀, fun n P ↦ hC₀ n P.toList h⟩
  | compl _ ih =>
    rcases ih with ⟨C₁, hC₁⟩
    refine ⟨C₁, fun n P ↦ ?_⟩
    obtain ⟨I, hcard, hiff⟩ := hC₁ n P
    exact ⟨I, hcard, fun hI' x ↦ not_congr (hiff hI' x)⟩
  | @add A B _ _ ihA ihB =>
    rcases ihA with ⟨CA, hCA⟩
    rcases ihB with ⟨CB, hCB⟩
    refine ⟨CA + CB, fun n P ↦ ?_⟩
    obtain ⟨IA, hcardA, hiffA⟩ := hCA n P
    obtain ⟨IB, hcardB, hiffB⟩ := hCB n P
    refine ⟨IA ∪ IB, ?_, fun {I'} hI' x ↦ ?_⟩
    · calc
        (IA ∪ IB).card ≤ IA.card + IB.card := Finset.card_union_le IA IB
        _ ≤ CA * n ^ max k 1 + CB * n ^ max k 1 := Nat.add_le_add hcardA hcardB
        _ = (CA + CB) * n ^ max k 1 := (Nat.add_mul CA CB _).symm
    · have hsubA : IA ⊆ I' := Finset.Subset.trans Finset.subset_union_left hI'
      have hsubB : IB ⊆ I' := Finset.Subset.trans Finset.subset_union_right hI'
      exact (_root_.Language.mem_add A B _).trans
        ((or_congr (hiffA hsubA x) (hiffB hsubB x)).trans
          (_root_.Language.mem_add A B _).symm)
  | @inf A B _ _ ihA ihB =>
    rcases ihA with ⟨CA, hCA⟩
    rcases ihB with ⟨CB, hCB⟩
    refine ⟨CA + CB, fun n P ↦ ?_⟩
    obtain ⟨IA, hcardA, hiffA⟩ := hCA n P
    obtain ⟨IB, hcardB, hiffB⟩ := hCB n P
    refine ⟨IA ∪ IB, ?_, fun {I'} hI' x ↦ ?_⟩
    · calc
        (IA ∪ IB).card ≤ IA.card + IB.card := Finset.card_union_le IA IB
        _ ≤ CA * n ^ max k 1 + CB * n ^ max k 1 := Nat.add_le_add hcardA hcardB
        _ = (CA + CB) * n ^ max k 1 := (Nat.add_mul CA CB _).symm
    · have hsubA : IA ⊆ I' := Finset.Subset.trans Finset.subset_union_left hI'
      have hsubB : IB ⊆ I' := Finset.Subset.trans Finset.subset_union_right hI'
      exact and_congr (hiffA hsubA x) (hiffB hsubB x)

/-- **Proposition 5.6 (`\label{ptn:Collapse}`, Section 5.3, p. 26)**: let `k : ℕ` and let `M` be a
finite monoid in `daParamVariety k` (`DA_k`). For every finite alphabet `α`, there exists a
constant `C : ℕ` such that for every `n : ℕ` and every program `P : MonoidProgram (Fin n) α M`,
there exists a subprogram `Q` of `P` (`Q = subprogram P I` for some `I ⊆ Fin P.toList.length`, so
`IsSubprogram Q P`) of length at most `C * n ^ max k 1` that evaluates identically to `P` on every
input `x : Fin n → α` (and hence decides the exact same languages as `P` for every acceptance set
`F ⊆ M`). -/
theorem prop_collapse {k : ℕ} {M : Type} [Monoid M] [Finite M]
    (hM : (daParamVariety k).Contains M) (α : Type) [Finite α] :
    ∃ C : ℕ, ∀ (n : ℕ) (P : MonoidProgram (Fin n) α M),
      ∃ Q : MonoidProgram (Fin n) α M,
        IsSubprogram Q P ∧
        Q.toList.length ≤ C * n ^ max k 1 ∧
        ∀ x : Fin n → α, Q.eval x = P.eval x := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let φ_prod : FreeMonoid M →* M := FreeMonoid.lift id
  have hφ_prod : ∀ w : List M, φ_prod (FreeMonoid.ofList w) = w.prod := fun w ↦ by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have h1 : FreeMonoid.ofList (a :: w) = FreeMonoid.of a * FreeMonoid.ofList w := rfl
      rw [h1, map_mul, FreeMonoid.lift_eval_of, id, ih, List.prod_cons]
  let Lm (m : M) : _root_.Language M := (φ_prod ∘ FreeMonoid.ofList) ⁻¹' {m}
  have hLm_sul : ∀ m : M, IsSUL M k (Lm m) :=
    fun m ↦ isSUL_of_recognizes_daParamVariety hM φ_prod {m}
  have hcomp_m : ∀ m : M, ∃ C_m : ℕ, ∀ (n : ℕ) (P : MonoidProgram (Fin n) α M),
      ∃ I : Finset (Fin P.toList.length),
        I.card ≤ C_m * n ^ max k 1 ∧
        ∀ {I' : Finset (Fin P.toList.length)}, I ⊆ I' →
          ∀ x : Fin n → α, execWord P x ∈ Lm m ↔ execWord (subprogram P I') x ∈ Lm m :=
    fun m ↦ compress_isSUL (hLm_sul m)
  let Cm : M → ℕ := fun m ↦ Classical.choose (hcomp_m m)
  have hCm_spec : ∀ (m : M) (n : ℕ) (P : MonoidProgram (Fin n) α M),
      ∃ I : Finset (Fin P.toList.length),
        I.card ≤ Cm m * n ^ max k 1 ∧
        ∀ {I' : Finset (Fin P.toList.length)}, I ⊆ I' →
          ∀ x : Fin n → α, execWord P x ∈ Lm m ↔ execWord (subprogram P I') x ∈ Lm m :=
    fun m ↦ Classical.choose_spec (hcomp_m m)
  refine ⟨∑ m : M, Cm m, fun n P ↦ ?_⟩
  let Im : M → Finset (Fin P.toList.length) := fun m ↦ Classical.choose (hCm_spec m n P)
  have hIm : ∀ m : M,
      (Im m).card ≤ Cm m * n ^ max k 1 ∧
      ∀ {I' : Finset (Fin P.toList.length)}, Im m ⊆ I' →
        ∀ x : Fin n → α, execWord P x ∈ Lm m ↔ execWord (subprogram P I') x ∈ Lm m :=
    fun m ↦ Classical.choose_spec (hCm_spec m n P)
  let I_all : Finset (Fin P.toList.length) := Finset.univ.biUnion Im
  refine ⟨subprogram P I_all, subprogram_isSubprogram P I_all, ?_, fun x ↦ ?_⟩
  · calc
      (subprogram P I_all).toList.length ≤ I_all.card := subprogram_length_le_card P I_all
      _ ≤ ∑ m : M, (Im m).card := Finset.card_biUnion_le
      _ ≤ ∑ m : M, Cm m * n ^ max k 1 := Finset.sum_le_sum fun m _ ↦ (hIm m).1
      _ = (∑ m : M, Cm m) * n ^ max k 1 := (Finset.sum_mul Finset.univ Cm _).symm
  · let m₀ := P.eval x
    have hmemP : execWord P x ∈ Lm m₀ := by
      change φ_prod (FreeMonoid.ofList (execWord P x)) = m₀
      rw [hφ_prod, ← eval_eq_execWord_prod]
    have hsub_m₀ : Im m₀ ⊆ I_all := fun j hj ↦
      Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ m₀, hj⟩
    have hmemQ : execWord (subprogram P I_all) x ∈ Lm m₀ := ((hIm m₀).2 hsub_m₀ x).mp hmemP
    change (subprogram P I_all).eval x = m₀
    rw [eval_eq_execWord_prod, ← hφ_prod]
    exact hmemQ

/-- Corollary of Proposition 5.6 (`\label{ptn:Collapse}`): every language recognized by
arbitrary-length programs over a finite monoid `M ∈ daParamVariety k` (`DA_k`) belongs to
`ProgLengthBound α (daParamVariety k) (· ^ max k 1)` (and in particular to `ProgVariety α DA`). -/
theorem mem_progLengthBound_of_daParamVariety {k : ℕ} {M : Type} [Monoid M] [Finite M]
    (hM : (daParamVariety k).Contains M) {α : Type} [Finite α] {L : _root_.Language α}
    (hdec : ∀ n : ℕ, ∃ (P : MonoidProgram (Fin n) α M) (F : Set M), P.Decides F (L.slice n)) :
    L ∈ ProgLengthBound α (daParamVariety k) (· ^ max k 1) := by
  obtain ⟨C, hC⟩ := prop_collapse hM α
  refine ⟨M, inferInstance, inferInstance, hM, C, 0, fun n ↦ ?_⟩
  obtain ⟨P, F, hPF⟩ := hdec n
  obtain ⟨Q, _, hQlen, hQev⟩ := hC n P
  exact ⟨Q, F, fun x ↦ (hPF x).trans (by rw [hQev x]), by simpa using hQlen⟩

end Papers.arxiv_2101_07495
