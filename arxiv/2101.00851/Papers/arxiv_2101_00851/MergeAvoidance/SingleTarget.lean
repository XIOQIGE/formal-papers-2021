module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jefferson E. Simoes, Eduardo Ferreira,
   Daniel S. Menasche, Carlos A. V. Campos, "Blockchain Privacy Through Merge Avoidance and
   Mixing Services: a Hardness and an Impossibility Result", arXiv:2101.00851,
   https://arxiv.org/abs/2101.00851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-!
# Single-Target Merge Avoidance and Polynomial-Time Greedy Algorithm

Formalization of Section 2 (Definition 2.2 and the polynomial-time greedy algorithm for change
transactions) of Simoes, Ferreira, Menasche, and Campos, *"Blockchain Privacy Through Merge
Avoidance and Mixing Services: a Hardness and an Impossibility Result"* (`arXiv:2101.00851`,
`main.tex:614-626`).

## Main definitions

* `Papers.arxiv_2101_00851.SingleTargetInstance`: an instance with input values `inputs`
  (`s₁, ..., s_ℓ`) and a single target output value `target` (`v`).
* `Papers.arxiv_2101_00851.SingleTargetInstance.IsFeasible`,
  `Papers.arxiv_2101_00851.SingleTargetInstance.IsOptimal`: feasibility (`∑ i ∈ K, sᵢ ≥ v`) and
  minimum-cardinality optimality (`main.tex:617-623`).
* `Papers.arxiv_2101_00851.greedyCount`,
  `Papers.arxiv_2101_00851.greedyIndices`,
  `Papers.arxiv_2101_00851.greedyFinset`: the descending-order greedy algorithm (`main.tex:625`).
* `Papers.arxiv_2101_00851.SingleTargetDecisionInstance`,
  `Papers.arxiv_2101_00851.encSingleTargetDecision`,
  `Papers.arxiv_2101_00851.SingleTargetMergeAvoidance`: decision version and binary encoding.

## Main results

* `Papers.arxiv_2101_00851.greedyFinset_isOptimal`: whenever `x.target ≤ x.inputs.sum`, the
  greedy algorithm selects an optimal subset `K` of minimum cardinality `greedyCount x`.
* `Papers.arxiv_2101_00851.computableInPolyTime_greedyCount`,
  `Papers.arxiv_2101_00851.computableInPolyTime_greedyIndices`: the greedy algorithm runs in
  polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`).
* `Papers.arxiv_2101_00851.singleTargetMergeAvoidance_mem_P`: the decision version of
  single-target merge avoidance belongs to `Cslib.Complexity.P` (`main.tex:625`).
-/

public section

namespace Papers.arxiv_2101_00851

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

/-- An instance of single-target merge avoidance (`main.tex:617-623`, Definition 2.2): `ℓ` input
value nodes `inputs` (`sᵢ`) and a single target output value `target` (`v`). -/
@[ext]
structure SingleTargetInstance where
  /-- Input value node amounts `s₁, ..., s_ℓ`. -/
  inputs : List ℕ
  /-- Target output value `v`. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `SingleTargetInstance` as `(inputs, target)`. -/
@[expose]
def encSingleTarget : SingleTargetInstance ↪ List Bool :=
  (⟨fun x ↦ (x.inputs, x.target), fun x y h ↦ by cases x; cases y; simp_all⟩ :
      SingleTargetInstance ↪ List ℕ × ℕ).trans
    (encPair (encList encNat) encNat)

namespace SingleTargetInstance

/-- Positivity condition (`main.tex:618`): every input value node carries a positive integer. -/
def IsPositive (x : SingleTargetInstance) : Prop :=
  ∀ s ∈ x.inputs, 0 < s

/-- A subset `K ⊆ {0, ..., ℓ - 1}` meets the target output value (`main.tex:620`). -/
def IsFeasible (x : SingleTargetInstance) (K : Finset (Fin x.inputs.length)) : Prop :=
  x.target ≤ ∑ i ∈ K, x.inputs[i]

/-- A subset `K` is optimal if it meets the target with minimum cardinality (`main.tex:620`). -/
def IsOptimal (x : SingleTargetInstance) (K : Finset (Fin x.inputs.length)) : Prop :=
  x.IsFeasible K ∧ ∀ K' : Finset (Fin x.inputs.length), x.IsFeasible K' → K.card ≤ K'.card

/-- A feasible subset exists if and only if `x.target ≤ x.inputs.sum`. -/
theorem exists_feasible_iff (x : SingleTargetInstance) :
    (∃ K : Finset (Fin x.inputs.length), x.IsFeasible K) ↔ x.target ≤ x.inputs.sum := by
  constructor
  · rintro ⟨K, hK⟩
    calc
      x.target ≤ ∑ i ∈ K, x.inputs[i] := hK
      _ ≤ ∑ i : Fin x.inputs.length, x.inputs[i] :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = x.inputs.sum := Fin.sum_univ_getElem x.inputs
  · intro hle
    refine ⟨Finset.univ, ?_⟩
    unfold IsFeasible
    exact (Fin.sum_univ_getElem x.inputs).symm ▸ hle

end SingleTargetInstance

/-! ### Greedy Algorithm (`main.tex:625`) -/

/-- Sort input values in non-increasing order. -/
def sortedInputsDesc (l : List ℕ) : List ℕ :=
  l.insertionSort fun a b ↦ b ≤ a

/-- Sort `(value, index)` pairs in non-increasing order of value. -/
def sortedIndexedDesc (l : List ℕ) : List (ℕ × ℕ) :=
  l.zipIdx.insertionSort fun p q ↦ q.1 ≤ p.1

/-- Minimum prefix length of the descending-sorted inputs whose sum meets `x.target`
(`main.tex:625`). -/
def greedyCount (x : SingleTargetInstance) : ℕ :=
  let ys := sortedInputsDesc x.inputs
  (List.range (ys.length + 1)).findIdx fun k ↦ decide (x.target ≤ (ys.take k).sum)

/-- Indices of the input value nodes selected by the greedy algorithm (`main.tex:625`). -/
def greedyIndices (x : SingleTargetInstance) : List ℕ :=
  ((sortedIndexedDesc x.inputs).take (greedyCount x)).map Prod.snd

/-- The finite set of input indices selected by the greedy algorithm (`main.tex:625`). -/
def greedyFinset (x : SingleTargetInstance) : Finset (Fin x.inputs.length) :=
  Finset.univ.filter fun i ↦ i.val ∈ greedyIndices x

private theorem sortedInputsDesc_perm (l : List ℕ) : (sortedInputsDesc l).Perm l :=
  List.perm_insertionSort _ l

private theorem sortedInputsDesc_pairwise (l : List ℕ) :
    (sortedInputsDesc l).Pairwise fun a b ↦ b ≤ a := by
  simpa only [sortedInputsDesc] using
    List.pairwise_insertionSort (r := fun a b : ℕ ↦ b ≤ a) l

private theorem sortedIndexedDesc_perm (l : List ℕ) : (sortedIndexedDesc l).Perm l.zipIdx :=
  List.perm_insertionSort _ l.zipIdx

private theorem sortedIndexedDesc_map_fst (l : List ℕ) :
    (sortedIndexedDesc l).map Prod.fst = sortedInputsDesc l := by
  have hzip_fst : l.zipIdx.map Prod.fst = l := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  have hperm1 : ((sortedIndexedDesc l).map Prod.fst).Perm l := by
    have h := (sortedIndexedDesc_perm l).map Prod.fst
    rwa [hzip_fst] at h
  have hperm : ((sortedIndexedDesc l).map Prod.fst).Perm (sortedInputsDesc l) :=
    hperm1.trans (sortedInputsDesc_perm l).symm
  have hp1 : ((sortedIndexedDesc l).map Prod.fst).Pairwise fun a b ↦ b ≤ a := by
    rw [List.pairwise_map]
    simpa only [sortedIndexedDesc] using
      List.pairwise_insertionSort (r := fun p q : ℕ × ℕ ↦ q.1 ≤ p.1) l.zipIdx
  have hp2 : (sortedInputsDesc l).Pairwise fun a b ↦ b ≤ a := sortedInputsDesc_pairwise l
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1) hp1 hp2

private theorem sum_le_sum_take_of_sublist_pairwise {l : List ℕ}
    (hp : l.Pairwise fun a b ↦ b ≤ a) :
    ∀ {t : List ℕ}, t <+ l → t.sum ≤ (l.take t.length).sum := by
  induction l with
  | nil =>
    intro t ht
    rw [List.sublist_nil.mp ht]
    simp
  | cons a l' ih =>
    intro t ht
    rw [List.pairwise_cons] at hp
    cases ht with
    | cons_cons _ ht' =>
      simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
      exact Nat.add_le_add_left (ih hp.2 ht') a
    | cons _ ht' =>
      cases t with
      | nil => simp
      | cons b t' =>
        simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
        have hb_mem : b ∈ l' := ht'.subset List.mem_cons_self
        have hba : b ≤ a := hp.1 b hb_mem
        have ht'_sub : t' <+ l' := (List.sublist_cons_self b t').trans ht'
        exact Nat.add_le_add hba (ih hp.2 ht'_sub)

/-- The sum of any `K` elements of `x.inputs` is bounded above by the sum of the `K.card`
largest elements. -/
theorem sum_finset_le_sum_take_sortedDesc (x : SingleTargetInstance)
    (K : Finset (Fin x.inputs.length)) :
    ∑ i ∈ K, x.inputs[i] ≤ ((sortedInputsDesc x.inputs).take K.card).sum := by
  classical
  let idx := (List.finRange x.inputs.length).filter fun i ↦ decide (i ∈ K)
  let t := idx.map fun i ↦ x.inputs[i]
  have hnodup : idx.Nodup := (List.nodup_finRange x.inputs.length).filter _
  have htoFinset : idx.toFinset = K := by
    ext i
    simp [idx]
  have ht_len : t.length = K.card := by
    rw [List.length_map, ← List.toFinset_card_of_nodup hnodup, htoFinset]
  have ht_sum : t.sum = ∑ i ∈ K, x.inputs[i] := by
    rw [← List.sum_toFinset _ hnodup, htoFinset]
  have ht_sub : t <+ x.inputs := by
    have hmap : (List.finRange x.inputs.length).map (fun i : Fin x.inputs.length ↦ x.inputs[i]) =
        x.inputs := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    have hsub : idx <+ List.finRange x.inputs.length := List.filter_sublist
    simpa only [hmap, t] using hsub.map (fun i : Fin x.inputs.length ↦ x.inputs[i])
  have hsubperm : t <+~ sortedInputsDesc x.inputs :=
    ht_sub.subperm.trans (sortedInputsDesc_perm x.inputs).symm.subperm
  obtain ⟨t', ht'_perm, ht'_sub⟩ := hsubperm
  have hle := sum_le_sum_take_of_sublist_pairwise (sortedInputsDesc_pairwise x.inputs) ht'_sub
  rw [← ht_sum, ← ht'_perm.sum_eq, ← ht_len, ← ht'_perm.length_eq]
  exact hle

private theorem greedyCount_spec (x : SingleTargetInstance) (hfeas : x.target ≤ x.inputs.sum) :
    greedyCount x ≤ x.inputs.length ∧
      x.target ≤ ((sortedInputsDesc x.inputs).take (greedyCount x)).sum ∧
      ∀ m < greedyCount x, ((sortedInputsDesc x.inputs).take m).sum < x.target := by
  set ys := sortedInputsDesc x.inputs with hys_def
  have hlen_ys : ys.length = x.inputs.length := (sortedInputsDesc_perm x.inputs).length_eq
  have hsum_ys : ys.sum = x.inputs.sum := (sortedInputsDesc_perm x.inputs).sum_eq
  let p : ℕ → Bool := fun k ↦ decide (x.target ≤ (ys.take k).sum)
  have hgc : greedyCount x = (List.range (ys.length + 1)).findIdx p := rfl
  have hex : ∃ k ∈ List.range (ys.length + 1), p k = true := by
    refine ⟨ys.length, List.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    simp [p, hsum_ys, hfeas]
  have hlt_range : (List.range (ys.length + 1)).findIdx p < (List.range (ys.length + 1)).length :=
    List.findIdx_lt_length.mpr hex
  have hle_len : greedyCount x ≤ x.inputs.length := by
    rw [hgc]
    rw [List.length_range] at hlt_range
    omega
  have hsat : p ((List.range (ys.length + 1))[(List.range (ys.length + 1)).findIdx p]'hlt_range) =
      true :=
    List.findIdx_getElem (p := p) (xs := List.range (ys.length + 1)) (w := hlt_range)
  simp only [List.getElem_range, ← hgc, p, decide_eq_true_eq] at hsat
  refine ⟨hle_len, hsat, fun m hm ↦ ?_⟩
  have hm' : m < (List.range (ys.length + 1)).findIdx p := hgc ▸ hm
  have hnot := List.not_of_lt_findIdx (p := p) (xs := List.range (ys.length + 1))
    (i := m) (h := hm')
  simp only [List.getElem_range, p, decide_eq_false_iff_not, not_le] at hnot
  exact hnot

private theorem greedyFinset_card_and_sum (x : SingleTargetInstance)
    (hfeas : x.target ≤ x.inputs.sum) :
    (greedyFinset x).card = greedyCount x ∧
      ∑ i ∈ greedyFinset x, x.inputs[i] =
        ((sortedInputsDesc x.inputs).take (greedyCount x)).sum := by
  have hle := (greedyCount_spec x hfeas).1
  set pref := (sortedIndexedDesc x.inputs).take (greedyCount x) with hpref_def
  have hperm_all := sortedIndexedDesc_perm x.inputs
  have hlen_all : (sortedIndexedDesc x.inputs).length = x.inputs.length := by
    rw [hperm_all.length_eq, List.length_zipIdx]
  have hpref_len : pref.length = greedyCount x := by
    rw [hpref_def, List.length_take, hlen_all, Nat.min_eq_left hle]
  have hmem_zip : ∀ p ∈ pref, p.2 < x.inputs.length ∧ x.inputs[p.2]? = some p.1 := by
    intro p hp
    have hp_all : p ∈ x.inputs.zipIdx :=
      hperm_all.subset (List.mem_of_mem_take hp)
    obtain ⟨hlt, heq⟩ := List.mem_zipIdx hp_all
    refine ⟨by omega, ?_⟩
    simp [heq]
  have hnodup_all : ((sortedIndexedDesc x.inputs).map Prod.snd).Nodup := by
    have hperm_snd := hperm_all.map Prod.snd
    have hzip_snd : x.inputs.zipIdx.map Prod.snd = List.range x.inputs.length := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    rw [hzip_snd] at hperm_snd
    exact hperm_snd.nodup_iff.mpr List.nodup_range
  have hnodup_snd : (pref.map Prod.snd).Nodup :=
    hnodup_all.sublist ((List.take_sublist _ _).map Prod.snd)
  have hpref_nodup : pref.Nodup := List.Nodup.of_map Prod.snd hnodup_snd
  have hmem_iff : ∀ i : Fin x.inputs.length,
      i ∈ greedyFinset x ↔ i.val ∈ pref.map Prod.snd := by
    intro i
    simp [greedyFinset, greedyIndices, hpref_def]
  have hinj : ∀ p ∈ pref, ∀ q ∈ pref, p.2 = q.2 → p = q := by
    intro p hp q hq heq
    have hp' := hmem_zip p hp
    have hq' := hmem_zip q hq
    ext
    · have h1 := hp'.2
      have h2 := hq'.2
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · exact heq
  let f : Fin pref.length → Fin x.inputs.length :=
    fun j ↦ ⟨(pref[j]).2, (hmem_zip pref[j] (List.getElem_mem j.isLt)).1⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hj
    have hval : (pref[j₁]).2 = (pref[j₂]).2 := congrArg Fin.val hj
    have hpair : pref[j₁] = pref[j₂] :=
      hinj _ (List.getElem_mem j₁.isLt) _ (List.getElem_mem j₂.isLt) hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hpref_nodup).mp hpair)
  have hf_img : Finset.univ.image f = greedyFinset x := by
    ext i
    rw [Finset.mem_image, hmem_iff]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact List.mem_map.mpr ⟨pref[j], List.getElem_mem j.isLt, rfl⟩
    · intro hi
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext hpeq⟩
  constructor
  · rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
      hpref_len]
  · rw [← hf_img, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
    have hterm : ∀ j : Fin pref.length, x.inputs[f j] = (pref[j]).1 := by
      intro j
      have hopt := (hmem_zip pref[j] (List.getElem_mem j.isLt)).2
      have hlt := (hmem_zip pref[j] (List.getElem_mem j.isLt)).1
      rw [List.getElem?_eq_getElem hlt] at hopt
      exact Option.some.inj hopt
    simp_rw [hterm]
    have hsum_pref : ∑ j : Fin pref.length, (pref[j]).1 = (pref.map Prod.fst).sum := by
      rw [← Fin.sum_univ_getElem (pref.map Prod.fst)]
      refine Finset.sum_bij (fun j _ ↦ ⟨j.val, by simp⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨⟨k.val, by simpa using k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ by simp)
    rw [hsum_pref, hpref_def, List.map_take, sortedIndexedDesc_map_fst]

/-- **Optimality of the greedy algorithm for single-target merge avoidance (`main.tex:625`)**:
whenever a feasible subset exists (`x.target ≤ x.inputs.sum`), `greedyFinset x` meets the target
with minimum cardinality, equal to `greedyCount x`. -/
theorem greedyFinset_isOptimal (x : SingleTargetInstance) (hfeas : x.target ≤ x.inputs.sum) :
    x.IsOptimal (greedyFinset x) ∧ (greedyFinset x).card = greedyCount x := by
  obtain ⟨_, hsat, hmin⟩ := greedyCount_spec x hfeas
  obtain ⟨hcard, hsum⟩ := greedyFinset_card_and_sum x hfeas
  refine ⟨⟨?_, ?_⟩, hcard⟩
  · unfold SingleTargetInstance.IsFeasible
    rw [hsum]
    exact hsat
  · intro K' hK'
    rw [hcard]
    by_contra hlt
    have hcard_lt : K'.card < greedyCount x := Nat.lt_of_not_ge hlt
    have h1 : x.target ≤ ((sortedInputsDesc x.inputs).take K'.card).sum :=
      hK'.trans (sum_finset_le_sum_take_sortedDesc x K')
    have h2 : ((sortedInputsDesc x.inputs).take K'.card).sum < x.target := hmin K'.card hcard_lt
    omega

/-! ### Polynomial-Time Complexity (`main.tex:625`) -/

/-- `sortedInputsDesc` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sortedInputsDesc :
    ComputableInPolyTime sortedInputsDesc (encList encNat) (encList encNat) := by
  unfold sortedInputsDesc
  refine ComputableInPolyTime.insertionSortWithInput ComputableInPolyTime.id' ?_
  exact ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.snd _ _)
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

/-- `sortedIndexedDesc` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sortedIndexedDesc :
    ComputableInPolyTime sortedIndexedDesc (encList encNat)
      (encList (encPair encNat encUnary)) := by
  unfold sortedIndexedDesc
  refine ComputableInPolyTime.insertionSortWithInput
    (ComputableInPolyTime.zipIdx encNat) ?_
  have hleft : ComputableInPolyTime
      (fun p : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) ↦ p.2.1)
      (encCapturedComparison (encList encNat) (encPair encNat encUnary)) encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hright : ComputableInPolyTime
      (fun p : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) ↦ p.1.2.1)
      (encCapturedComparison (encList encNat) (encPair encNat encUnary)) encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.binary_le' hleft hright

private theorem computableInPolyTime_singleTarget_inputs :
    ComputableInPolyTime SingleTargetInstance.inputs encSingleTarget (encList encNat) :=
  (ComputableInPolyTime.fst (encList encNat) encNat).comp
    (ComputableInPolyTime.of_eq (f := fun x : SingleTargetInstance ↦ (x.inputs, x.target))
      (encIn := encSingleTarget) (encOut := encPair (encList encNat) encNat) fun _ ↦ rfl)

private theorem computableInPolyTime_singleTarget_target :
    ComputableInPolyTime SingleTargetInstance.target encSingleTarget encNat :=
  (ComputableInPolyTime.snd (encList encNat) encNat).comp
    (ComputableInPolyTime.of_eq (f := fun x : SingleTargetInstance ↦ (x.inputs, x.target))
      (encIn := encSingleTarget) (encOut := encPair (encList encNat) encNat) fun _ ↦ rfl)

/-- `greedyCount` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem computableInPolyTime_greedyCount_unary :
    ComputableInPolyTime greedyCount encSingleTarget encUnary := by
  unfold greedyCount
  have hys : ComputableInPolyTime (fun x : SingleTargetInstance ↦ sortedInputsDesc x.inputs)
      encSingleTarget (encList encNat) :=
    computableInPolyTime_sortedInputsDesc.comp computableInPolyTime_singleTarget_inputs
  have hrange : ComputableInPolyTime
      (fun x : SingleTargetInstance ↦ List.range ((sortedInputsDesc x.inputs).length + 1))
      encSingleTarget (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.length_list encNat).comp hys)
        (ComputableInPolyTime.const 1))
  have hpred : ComputableInPolyTime
      (fun p : SingleTargetInstance × ℕ ↦
        decide (p.1.target ≤ ((sortedInputsDesc p.1.inputs).take p.2).sum))
      (encPair encSingleTarget encUnary) encBool := by
    have htarg : ComputableInPolyTime (fun p : SingleTargetInstance × ℕ ↦ p.1.target)
        (encPair encSingleTarget encUnary) encNat :=
      computableInPolyTime_singleTarget_target.comp (ComputableInPolyTime.fst _ _)
    have htake : ComputableInPolyTime
        (fun p : SingleTargetInstance × ℕ ↦ (sortedInputsDesc p.1.inputs).take p.2)
        (encPair encSingleTarget encUnary) (encList encNat) :=
      ComputableInPolyTime.listTakeWithInput
        (hys.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.binary_le' htarg (ComputableInPolyTime.binary_sum.comp htake)
  exact ComputableInPolyTime.findIdxWithInput hrange hpred

/-- `greedyCount` is computable in polynomial time (output in binary). -/
@[fun_prop]
theorem computableInPolyTime_greedyCount :
    ComputableInPolyTime greedyCount encSingleTarget encNat :=
  ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_greedyCount_unary

/-- `greedyIndices` (returning the optimal subset of input indices) is computable in polynomial
time (`main.tex:625`). -/
@[fun_prop]
theorem computableInPolyTime_greedyIndices :
    ComputableInPolyTime greedyIndices encSingleTarget (encList encUnary) := by
  unfold greedyIndices
  have hsorted : ComputableInPolyTime
      (fun x : SingleTargetInstance ↦ sortedIndexedDesc x.inputs)
      encSingleTarget (encList (encPair encNat encUnary)) :=
    computableInPolyTime_sortedIndexedDesc.comp computableInPolyTime_singleTarget_inputs
  have htake : ComputableInPolyTime
      (fun x : SingleTargetInstance ↦ (sortedIndexedDesc x.inputs).take (greedyCount x))
      encSingleTarget (encList (encPair encNat encUnary)) :=
    ComputableInPolyTime.listTakeWithInput hsorted computableInPolyTime_greedyCount_unary
  exact (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encUnary)).comp htake

/-- Decision instance for single-target merge avoidance: input values `inputs`, target value
`target`, and cardinality bound `bound`. -/
@[ext]
structure SingleTargetDecisionInstance where
  /-- Input value node amounts `s₁, ..., s_ℓ`. -/
  inputs : List ℕ
  /-- Target output value `v`. -/
  target : ℕ
  /-- Upper bound on the number of selected input nodes `|K|`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Underlying single-target optimization instance. -/
@[expose]
def SingleTargetDecisionInstance.toInstance
    (x : SingleTargetDecisionInstance) : SingleTargetInstance :=
  ⟨x.inputs, x.target⟩

/-- Binary encoding of `SingleTargetDecisionInstance` as `(inputs, (target, bound))`. -/
@[expose]
def encSingleTargetDecision : SingleTargetDecisionInstance ↪ List Bool :=
  (⟨fun x ↦ (x.inputs, (x.target, x.bound)),
      fun x y h ↦ by cases x; cases y; simp_all⟩ :
      SingleTargetDecisionInstance ↪ List ℕ × (ℕ × ℕ)).trans
    (encPair (encList encNat) (encPair encNat encNat))

/-- Decision version of single-target merge avoidance (`main.tex:617-625`): instances `(s, v, k)`
admitting a subset `K ⊆ {0, ..., ℓ - 1}` of cardinality at most `k` with `∑ i ∈ K, sᵢ ≥ v`. -/
@[expose]
def SingleTargetMergeAvoidance : Set SingleTargetDecisionInstance :=
  { x | ∃ K : Finset (Fin x.inputs.length), x.toInstance.IsFeasible K ∧ K.card ≤ x.bound }

/-- **Polynomial-time solvability of single-target merge avoidance (`main.tex:625`)**: the
decision problem `SingleTargetMergeAvoidance` belongs to `Cslib.Complexity.P`. -/
theorem singleTargetMergeAvoidance_mem_P :
    SingleTargetMergeAvoidance ∈ P encSingleTargetDecision := by
  let dec : SingleTargetDecisionInstance → Bool := fun x ↦
    decide (x.target ≤ x.inputs.sum) && decide (greedyCount x.toInstance ≤ x.bound)
  have htuple : ComputableInPolyTime
      (fun x : SingleTargetDecisionInstance ↦ (x.inputs, (x.target, x.bound)))
      encSingleTargetDecision (encPair (encList encNat) (encPair encNat encNat)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hin : ComputableInPolyTime SingleTargetDecisionInstance.inputs
      encSingleTargetDecision (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp htuple
  have htarg : ComputableInPolyTime SingleTargetDecisionInstance.target
      encSingleTargetDecision encNat :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htuple)
  have hbound : ComputableInPolyTime SingleTargetDecisionInstance.bound
      encSingleTargetDecision encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htuple)
  have htoInst : ComputableInPolyTime SingleTargetDecisionInstance.toInstance
      encSingleTargetDecision encSingleTarget :=
    ComputableInPolyTime.of_enc_eq (hin.prod htarg) fun _ ↦ rfl
  have hdec : ComputableInPolyTime dec encSingleTargetDecision encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_le' htarg (ComputableInPolyTime.binary_sum.comp hin))
      (ComputableInPolyTime.binary_le' (computableInPolyTime_greedyCount.comp htoInst) hbound)
  refine ⟨dec, hdec, fun x ↦ ?_⟩
  simp only [SingleTargetMergeAvoidance, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨K, hK, hle⟩
    have hfeas : x.target ≤ x.inputs.sum :=
      (x.toInstance.exists_feasible_iff).mp ⟨K, hK⟩
    obtain ⟨⟨_, hopt⟩, hcard⟩ := greedyFinset_isOptimal x.toInstance hfeas
    exact ⟨hfeas, (hcard ▸ hopt K hK).trans hle⟩
  · rintro ⟨hfeas, hle⟩
    obtain ⟨⟨hK, _⟩, hcard⟩ := greedyFinset_isOptimal x.toInstance hfeas
    exact ⟨greedyFinset x.toInstance, hK, hcard ▸ hle⟩

/-! ### Non-Degenerate Witness -/

/-- Non-degenerate witness for single-target merge avoidance: for inputs `[2, 5, 1, 4]` and
target `8`, the greedy algorithm selects `2` inputs (`5` and `4`, sum `9 ≥ 8`), which is optimal.
-/
theorem singleTarget_greedy_witness :
    let x : SingleTargetInstance := ⟨[2, 5, 1, 4], 8⟩
    x.IsPositive ∧ x.IsOptimal (greedyFinset x) ∧ greedyCount x = 2 := by
  dsimp only
  refine ⟨by simp [SingleTargetInstance.IsPositive], ?_, ?_⟩
  · exact (greedyFinset_isOptimal ⟨[2, 5, 1, 4], 8⟩ (by decide)).1
  · have hsort : sortedInputsDesc [2, 5, 1, 4] = [5, 4, 2, 1] := by
      have hperm : (sortedInputsDesc [2, 5, 1, 4]).Perm [5, 4, 2, 1] :=
        (sortedInputsDesc_perm [2, 5, 1, 4]).trans (by decide)
      have hp1 := sortedInputsDesc_pairwise [2, 5, 1, 4]
      have hp2 : ([5, 4, 2, 1] : List ℕ).Pairwise fun a b ↦ b ≤ a := by decide
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1) hp1 hp2
    unfold greedyCount
    dsimp only
    rw [hsort]
    decide

end Papers.arxiv_2101_00851
