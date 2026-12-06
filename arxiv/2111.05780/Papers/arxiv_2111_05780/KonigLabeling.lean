module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Perm

import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.List.GetD

/-!
# König's Common System of Representatives and Polynomial-Time Partition Labeling

This module formalizes Section 2 (Theorems 1–2 and the illustrative example, `main.tex:151-185`)
of Biniaz, Maheshwari, and Smid (`arXiv:2111.05780`):

* `IsEquipartition`: a partition of a finite set `S` into `n` pairwise disjoint subsets of common
  size `k`.
* `konig_common_system_of_representatives` (Theorem 1, König 1916): any two
  equipartitions of `S` into `n` subsets of size `k ≥ 1` admit a common system of representatives
  `r : Fin n → α` and permutation `π : Equiv.Perm (Fin n)` with `r i ∈ A i ∩ B (π i)`.
* `konig_example_system` and `labeling_example_valid` (Example, `main.tex:161-185`): concrete
  verification for `k = 3`, `n = 4`, `S = {1, …, 12}`.
* `exists_common_partition_labeling` (Theorem 2, combinatorial form):
  existence of a `k`-labeling assigning `k` distinct labels to every part of both partitions.
* `commonPartitionLabeling`, `computableInPolyTime_commonPartitionLabeling`, and
  `commonPartitionLabeling_correct` (Theorem 2, polynomial-time algorithmic form): an explicit
  polynomial-time algorithm via `Cslib.Complexity.Graph.perfectMatching` certified in
  `Turing.MultiTapeTM.ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2111_05780

/-! ### Equipartitions and Theorem 1 (König, 1916) -/

/-- A family `P : Fin n → Finset α` is an `(n, k)`-equipartition of `S` if its parts are pairwise
disjoint, cover `S`, and each have cardinality `k`. -/
structure IsEquipartition {α : Type*} (S : Finset α) (n k : ℕ)
    (P : Fin n → Finset α) : Prop where
  /-- Distinct parts are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j => Disjoint (P i) (P j)
  /-- Every part is contained in `S`. -/
  subset : ∀ i : Fin n, P i ⊆ S
  /-- Every element of `S` belongs to some part. -/
  cover : ∀ x ∈ S, ∃ i : Fin n, x ∈ P i
  /-- Every part has cardinality `k`. -/
  card_eq : ∀ i : Fin n, (P i).card = k

theorem IsEquipartition.card_total {α : Type*} {S : Finset α} {n k : ℕ}
    {P : Fin n → Finset α} (hP : IsEquipartition S n k P) : S.card = n * k := by
  classical
  have hEq : S = Finset.univ.biUnion P := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨hP.cover x, fun ⟨i, hi⟩ => hP.subset i hi⟩
  rw [hEq, Finset.card_biUnion (fun i _ j _ hij => hP.pairwiseDisjoint hij)]
  simp [hP.card_eq]

/-- **Theorem 1 (`\label{Konig-thr}`, König 1916)**: Given two partitions `A₁, …, Aₙ` and
`B₁, …, Bₙ` of a finite set `S` into `n` subsets of common size `k ≥ 1`, there exist
representatives `r₁, …, rₙ ∈ S` and a permutation `π` of `Fin n` such that
`r i ∈ A i` and `r i ∈ B (π i)` for all `i`. -/
theorem konig_common_system_of_representatives {α : Type*} {S : Finset α} {n k : ℕ}
    (hk : 1 ≤ k) {A B : Fin n → Finset α}
    (hA : IsEquipartition S n k A) (hB : IsEquipartition S n k B) :
    ∃ (r : Fin n → α) (π : Equiv.Perm (Fin n)),
      ∀ i : Fin n, r i ∈ A i ∧ r i ∈ B (π i) := by
  classical
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j => (A i ∩ B j).Nonempty
  have hHall : ∀ I : Finset (Fin n), I.card ≤ (I.biUnion t).card := by
    intro I
    have hsub : I.biUnion A ⊆ (I.biUnion t).biUnion B := by
      intro x hx
      obtain ⟨i, hiI, hxi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j, hxj⟩ := hB.cover x (hA.subset i hxi)
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_biUnion.mpr ⟨i, hiI, ?_⟩, hxj⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, ⟨x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_biUnion (fun i _ j _ hij => hA.pairwiseDisjoint hij),
      Finset.card_biUnion (fun i _ j _ hij => hB.pairwiseDisjoint hij)] at hcard_le
    simp only [hA.card_eq, hB.card_eq, Finset.sum_const, smul_eq_mul] at hcard_le
    exact Nat.le_of_mul_le_mul_right hcard_le (by omega)
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hnonempty : ∀ i : Fin n, (A i ∩ B (π i)).Nonempty := fun i =>
    (Finset.mem_filter.mp (hfmem i)).2
  refine ⟨fun i => (hnonempty i).choose, π, fun i => ?_⟩
  exact Finset.mem_inter.mp (hnonempty i).choose_spec

/-! ### Theorem 2: combinatorial existence -/

/-- **Theorem 2 (`\label{labeling-thr}`, existence part)**: Given two `(n, k)`-equipartitions
`A` and `B` of a finite set `S` (`k ≥ 1`), there exists a labeling `label : α → Fin k` so that
every part `A i` and every part `B j` contains all `k` distinct labels (each exactly once). -/
theorem exists_common_partition_labeling {α : Type*} {S : Finset α} {n k : ℕ}
    (hk : 1 ≤ k) {A B : Fin n → Finset α}
    (hA : IsEquipartition S n k A) (hB : IsEquipartition S n k B) :
    ∃ label : α → Fin k,
      (∀ i : Fin n, ∀ c : Fin k, ∃! x, x ∈ A i ∧ label x = c) ∧
      (∀ j : Fin n, ∀ c : Fin k, ∃! x, x ∈ B j ∧ label x = c) := by
  classical
  induction k generalizing S A B with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro i c
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hA.card_eq i)
        refine ⟨x, ⟨hx ▸ Finset.mem_singleton_self x, (Fin.eq_zero c).symm⟩, ?_⟩
        rintro y ⟨hy, _⟩
        rw [hx, Finset.mem_singleton] at hy
        exact hy
      · intro j c
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hB.card_eq j)
        refine ⟨x, ⟨hx ▸ Finset.mem_singleton_self x, (Fin.eq_zero c).symm⟩, ?_⟩
        rintro y ⟨hy, _⟩
        rw [hx, Finset.mem_singleton] at hy
        exact hy
    obtain ⟨r, π, hr⟩ := konig_common_system_of_representatives (Nat.succ_pos k) hA hB
    have hr_inj : Function.Injective r := by
      intro i₁ i₂ hEq
      by_contra hne
      exact Finset.disjoint_left.mp (hA.pairwiseDisjoint hne) (hr i₁).1 (hEq ▸ (hr i₂).1)
    let R : Finset α := Finset.univ.image r
    let S' : Finset α := S \ R
    let A' : Fin n → Finset α := fun i => (A i).erase (r i)
    let B' : Fin n → Finset α := fun j => (B j).erase (r (π.symm j))
    have hA'_eq : ∀ i, A' i = A i \ R := by
      intro i
      ext x
      simp only [A', R, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hne, hxi⟩
        refine ⟨hxi, ?_⟩
        rintro ⟨i', rfl⟩
        have hEq : i' = i := by
          by_contra hneq
          exact Finset.disjoint_left.mp (hA.pairwiseDisjoint hneq) (hr i').1 hxi
        exact hne (by rw [hEq])
      · rintro ⟨hxi, hnR⟩
        exact ⟨fun hEq => hnR ⟨i, hEq.symm⟩, hxi⟩
    have hB'_eq : ∀ j, B' j = B j \ R := by
      intro j
      ext x
      simp only [B', R, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hne, hxj⟩
        refine ⟨hxj, ?_⟩
        rintro ⟨i', rfl⟩
        have hEq : π i' = j := by
          by_contra hneq
          exact Finset.disjoint_left.mp (hB.pairwiseDisjoint hneq) (hr i').2 hxj
        exact hne (by rw [← hEq, Equiv.symm_apply_apply])
      · rintro ⟨hxj, hnR⟩
        exact ⟨fun hEq => hnR ⟨π.symm j, hEq.symm⟩, hxj⟩
    have hA' : IsEquipartition S' n k A' :=
      { pairwiseDisjoint := fun i₁ i₂ hne =>
          (hA.pairwiseDisjoint hne).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        subset := fun i => by rw [hA'_eq]; exact Finset.sdiff_subset_sdiff (hA.subset i) subset_rfl
        cover := fun x hx => by
          obtain ⟨hxS, hxR⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨i, hxi⟩ := hA.cover x hxS
          exact ⟨i, (hA'_eq i).symm ▸ Finset.mem_sdiff.mpr ⟨hxi, hxR⟩⟩
        card_eq := fun i => by
          rw [Finset.card_erase_of_mem (hr i).1, hA.card_eq i]
          simp }
    have hB' : IsEquipartition S' n k B' :=
      { pairwiseDisjoint := fun j₁ j₂ hne =>
          (hB.pairwiseDisjoint hne).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        subset := fun j => by rw [hB'_eq]; exact Finset.sdiff_subset_sdiff (hB.subset j) subset_rfl
        cover := fun x hx => by
          obtain ⟨hxS, hxR⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨j, hxj⟩ := hB.cover x hxS
          exact ⟨j, (hB'_eq j).symm ▸ Finset.mem_sdiff.mpr ⟨hxj, hxR⟩⟩
        card_eq := fun j => by
          have hmem : r (π.symm j) ∈ B j := by simpa using (hr (π.symm j)).2
          rw [Finset.card_erase_of_mem hmem, hB.card_eq j]
          simp }
    obtain ⟨label', hlabA', hlabB'⟩ := ih hkpos hA' hB'
    let label : α → Fin (k + 1) := fun x =>
      if x ∈ R then Fin.last k else (label' x).castSucc
    refine ⟨label, ?_, ?_⟩
    · intro i c
      refine Fin.lastCases ?_ ?_ c
      · refine ⟨r i, ⟨(hr i).1, by simp [label, R]⟩, ?_⟩
        rintro x ⟨hxi, hlabx⟩
        have hxR : x ∈ R := by
          by_contra hxR
          simp only [label, hxR, ↓reduceIte] at hlabx
          exact Fin.castSucc_ne_last _ hlabx
        obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hxR
        have hEq : i' = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hA.pairwiseDisjoint hne) (hr i').1 hxi
        rw [hEq]
      · intro c'
        obtain ⟨x, ⟨hxA', hxEq⟩, huniq⟩ := hlabA' i c'
        have hx_sdiff : x ∈ A i \ R := (hA'_eq i) ▸ hxA'
        obtain ⟨hxi, hxR⟩ := Finset.mem_sdiff.mp hx_sdiff
        refine ⟨x, ⟨hxi, by simp [label, hxR, hxEq]⟩, ?_⟩
        rintro y ⟨hyi, hyl⟩
        have hyR : y ∉ R := by
          intro hyR
          simp only [label, hyR, ↓reduceIte] at hyl
          exact Fin.castSucc_ne_last _ hyl.symm
        simp only [label, hyR, ↓reduceIte] at hyl
        exact huniq y ⟨(hA'_eq i).symm ▸ Finset.mem_sdiff.mpr ⟨hyi, hyR⟩,
          Fin.castSucc_injective k hyl⟩
    · intro j c
      refine Fin.lastCases ?_ ?_ c
      · have hmem : r (π.symm j) ∈ B j := by simpa using (hr (π.symm j)).2
        refine ⟨r (π.symm j), ⟨hmem, by simp [label, R]⟩, ?_⟩
        rintro x ⟨hxj, hlabx⟩
        have hxR : x ∈ R := by
          by_contra hxR
          simp only [label, hxR, ↓reduceIte] at hlabx
          exact Fin.castSucc_ne_last _ hlabx
        obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hxR
        have hEq : π i' = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hB.pairwiseDisjoint hne) (hr i').2 hxj
        rw [← hEq, Equiv.symm_apply_apply]
      · intro c'
        obtain ⟨x, ⟨hxB', hxEq⟩, huniq⟩ := hlabB' j c'
        have hx_sdiff : x ∈ B j \ R := (hB'_eq j) ▸ hxB'
        obtain ⟨hxj, hxR⟩ := Finset.mem_sdiff.mp hx_sdiff
        refine ⟨x, ⟨hxj, by simp [label, hxR, hxEq]⟩, ?_⟩
        rintro y ⟨hyj, hyl⟩
        have hyR : y ∉ R := by
          intro hyR
          simp only [label, hyR, ↓reduceIte] at hyl
          exact Fin.castSucc_ne_last _ hyl.symm
        simp only [label, hyR, ↓reduceIte] at hyl
        exact huniq y ⟨(hB'_eq j).symm ▸ Finset.mem_sdiff.mpr ⟨hyj, hyR⟩,
          Fin.castSucc_injective k hyl⟩

/-- Corollary of Theorem 2: the labeling is injective on every part `A i` and every part `B j`. -/
theorem exists_common_partition_labeling_injOn {α : Type*} {S : Finset α} {n k : ℕ}
    (hk : 1 ≤ k) {A B : Fin n → Finset α}
    (hA : IsEquipartition S n k A) (hB : IsEquipartition S n k B) :
    ∃ label : α → Fin k,
      (∀ i : Fin n, Set.InjOn label (A i : Set α)) ∧
      (∀ j : Fin n, Set.InjOn label (B j : Set α)) := by
  obtain ⟨label, hA', hB'⟩ := exists_common_partition_labeling hk hA hB
  refine ⟨label, fun i x hx y hy hxy => ?_, fun j x hx y hy hxy => ?_⟩
  · obtain ⟨z, _, hz⟩ := hA' i (label x)
    exact (hz x ⟨hx, rfl⟩).trans (hz y ⟨hy, hxy.symm⟩).symm
  · obtain ⟨z, _, hz⟩ := hB' j (label x)
    exact (hz x ⟨hx, rfl⟩).trans (hz y ⟨hy, hxy.symm⟩).symm

/-! ### Concrete Example (`main.tex:161-185`, $k = 3, n = 4, S = \{1, \dots, 12\}$) -/

/-- The first partition `A₁, A₂, A₃, A₄` in the Section 2 example (`main.tex:163`). -/
def examplePartA : Fin 4 → Finset ℕ
  | 0 => {1, 2, 3}
  | 1 => {4, 5, 6}
  | 2 => {7, 8, 9}
  | 3 => {10, 11, 12}

/-- The second partition `B₁, B₂, B₃, B₄` in the Section 2 example (`main.tex:164`). -/
def examplePartB : Fin 4 → Finset ℕ
  | 0 => {4, 9, 12}
  | 1 => {2, 8, 11}
  | 2 => {1, 3, 5}
  | 3 => {6, 7, 10}

/-- Verification of the Section 2 example (`main.tex:161-168`): `r = (1, 6, 8, 12)` and
`π = (3, 4, 2, 1)` (0-indexed `(2, 3, 1, 0)`) form a common system of representatives. -/
theorem konig_example_system :
    let S : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12}
    let r : Fin 4 → ℕ := ![1, 6, 8, 12]
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective ![2, 3, 1, 0] (by decide)
    IsEquipartition S 4 3 examplePartA ∧
    IsEquipartition S 4 3 examplePartB ∧
    ∀ i : Fin 4, r i ∈ examplePartA i ∧ r i ∈ examplePartB (π i) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [examplePartA]
  · intro i; fin_cases i <;> decide
  · intro x hx
    fin_cases hx
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [examplePartB]
  · intro i; fin_cases i <;> decide
  · intro x hx
    fin_cases hx
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-- Verification of the 3-labeling in `main.tex:184-185`:
`l₁ = {1, 6, 8, 12}`, `l₂ = {2, 5, 9, 10}`, `l₃ = {3, 4, 7, 11}`. -/
theorem labeling_example_valid :
    let label : ℕ → Fin 3 := fun x =>
      if x ∈ ({1, 6, 8, 12} : Finset ℕ) then 0
      else if x ∈ ({2, 5, 9, 10} : Finset ℕ) then 1
      else 2
    (∀ i : Fin 4, ∀ c : Fin 3, ∃! x, x ∈ examplePartA i ∧ label x = c) ∧
    (∀ j : Fin 4, ∀ c : Fin 3, ∃! x, x ∈ examplePartB j ∧ label x = c) := by
  constructor <;> intro i c <;> fin_cases i <;> fin_cases c <;>
    simp only [examplePartA, examplePartB, Finset.mem_insert, Finset.mem_singleton] <;>
    (first
      | refine ⟨1, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨2, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨3, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨4, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨5, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨6, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨7, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨8, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨9, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨10, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨11, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩
      | refine ⟨12, by decide, by rintro x ⟨rfl | rfl | rfl, h⟩ <;> simp_all⟩)

/-! ### Polynomial-time algorithm for Theorem 2 -/

section PolyTimeLabeling

open Turing.MultiTapeTM Cslib Cslib.Complexity

/-- Framed encoding for a pair of list-represented partitions `(A, B)`. -/
abbrev encPartitionPair : List (List ℕ) × List (List ℕ) ↪ List Bool :=
  encPair (encList (encList encNat)) (encList (encList encNat))

/-- Framed encoding for a list of `(element, label)` pairs. -/
abbrev encLabeling : List (ℕ × ℕ) ↪ List Bool :=
  encList (encPair encNat encNat)

/-- List-level `(n, k)`-equipartition predicate matching `IsEquipartition` on finite `ℕ` sets:
`A` and `B` each have `n` nonempty lists of length `k`, every element of `A.flatten` appears
uniquely across `A` and uniquely across `B` (so `A.flatten` and `B.flatten` have the same
elements). -/
def IsListEquipartitionPair (n k : ℕ) (A B : List (List ℕ)) : Prop :=
  A.length = n ∧ B.length = n ∧
  (∀ l ∈ A, l.length = k) ∧ (∀ l ∈ B, l.length = k) ∧
  A.flatten.Nodup ∧ B.flatten.Nodup ∧
  ∀ x, x ∈ A.flatten ↔ x ∈ B.flatten

/-- Unfolding characterization of `IsListEquipartitionPair`. -/
theorem isListEquipartitionPair_iff {n k : ℕ} {A B : List (List ℕ)} :
    IsListEquipartitionPair n k A B ↔
      A.length = n ∧ B.length = n ∧
      (∀ l ∈ A, l.length = k) ∧ (∀ l ∈ B, l.length = k) ∧
      A.flatten.Nodup ∧ B.flatten.Nodup ∧
      ∀ x, x ∈ A.flatten ↔ x ∈ B.flatten := Iff.rfl

/-- Bipartite intersection graph `G` with `2n` vertices `0, …, n - 1` (for `A`) and
`n, …, 2n - 1` (for `B`), with an edge `(i, n + j)` whenever `A[i] ∩ B[j] ≠ ∅`. -/
@[expose] def intersectionGraph (A B : List (List ℕ)) : Graph :=
  let n := A.length
  let verts := List.range (2 * n)
  let edges :=
    (List.range n).flatMap fun i =>
      ((List.range n).filter fun j =>
        (A.getD i []).any fun x => (B.getD j []).contains x).map fun j => (i, n + j)
  ⟨verts, edges⟩

/-- Normalize a matched edge `(u, v)` of `intersectionGraph A B` so the `A`-index `< n` comes
first and the `B`-index `< n` comes second. -/
@[expose] def orientBipartiteEdge (n : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  if e.1 < n then (e.1, e.2 - n) else (e.2, e.1 - n)

/-- Pick the first common element of `A[i]` and `B[j]` for each matched edge `(i, j)`. -/
@[expose] def matchedRepresentatives (A B : List (List ℕ))
    (edges : List (ℕ × ℕ)) : List ℕ :=
  let n := A.length
  edges.map fun e =>
    let p := orientBipartiteEdge n e
    ((A.getD p.1 []).filter fun x => (B.getD p.2 []).contains x).headD 0

/-- State for one round of iterative peeling: `(curA, curB, acc, round)`. -/
abbrev PeelState := ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ

/-- Encoding of `PeelState`. -/
abbrev encPeelState : PeelState ↪ List Bool :=
  encPair (encPair encPartitionPair encLabeling) encNat

/-- One peeling round: find a perfect matching in `intersectionGraph curA curB`, extract one
representative per matched pair, record `(x, round)` in `acc`, and remove those representatives
from `curA` and `curB`. -/
@[expose] def peelRound (st : PeelState) : PeelState :=
  let curA := st.1.1.1
  let curB := st.1.1.2
  let acc := st.1.2
  let round := st.2
  let edges := (intersectionGraph curA curB).perfectMatching.getD []
  let picked := matchedRepresentatives curA curB edges
  let nextA := curA.map fun l => l.filter fun x => !picked.contains x
  let nextB := curB.map fun l => l.filter fun x => !picked.contains x
  let nextAcc := acc ++ picked.map fun x => (x, round)
  (((nextA, nextB), nextAcc), round + 1)

/-- **Polynomial-time labeling algorithm for Theorem 2**: runs `k`
peeling rounds (where `k = (A.headD []).length`) using polynomial-time perfect matching
`Cslib.Complexity.Graph.perfectMatching` and returns the list of `(element, label)` pairs. -/
@[expose] def commonPartitionLabeling
    (p : List (List ℕ) × List (List ℕ)) : List (ℕ × ℕ) :=
  let k := (p.1.headD []).length
  (peelRound^[k] ((p, []), 0)).1.2

private theorem computableInPolyTime_intersectionGraph :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => intersectionGraph p.1 p.2)
      encPartitionPair encGraph := by
  unfold intersectionGraph encPartitionPair
  have hverts : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) => List.range (2 * p.1.length))
      (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat) := by
    have hr : ComputableInPolyTime
        (fun p : List (List ℕ) × List (List ℕ) => List.range (2 * p.1.length))
        (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encUnary) := by
      fun_prop
    have hc : ComputableInPolyTime (fun l : List ℕ => l.map fun i => i)
        (encList encUnary) (encList encNat) := by fun_prop
    simpa only [Function.comp_def, List.map_id'] using hc.comp hr
  have hedges : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) =>
        (List.range p.1.length).flatMap fun i =>
          ((List.range p.1.length).filter fun j =>
            (p.1.getD i []).any fun x => (p.2.getD j []).contains x).map
            fun j => (i, p.1.length + j))
      (encPair (encList (encList encNat)) (encList (encList encNat)))
      (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop)
    have hfilt : ComputableInPolyTime
        (fun q : (List (List ℕ) × List (List ℕ)) × ℕ =>
          (List.range q.1.1.length).filter fun j =>
            (q.1.1.getD q.2 []).any fun x => (q.1.2.getD j []).contains x)
        (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encUnary)
        (encList encUnary) := by
      apply ComputableInPolyTime.filterWithInput (by fun_prop)
      have hAi : ComputableInPolyTime
          (fun r : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => r.1.1.1.getD r.1.2 [])
          (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
            encUnary) encUnary) (encList encNat) :=
        ComputableInPolyTime.listGetDWithInput
          (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
            (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          ([] : List ℕ)
      have hBj : ComputableInPolyTime
          (fun r : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => r.1.1.2.getD r.2 [])
          (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
            encUnary) encUnary) (encList encNat) :=
        ComputableInPolyTime.listGetDWithInput
          (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
            (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
          ([] : List ℕ)
      apply ComputableInPolyTime.anyWithInput hAi
      exact ComputableInPolyTime.contains (hBj.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    apply ComputableInPolyTime.mapWithInput hfilt
    fun_prop
  exact encGraph_mk_polyTime hverts hedges

private theorem computableInPolyTime_matchedRepresentatives :
    ComputableInPolyTime
      (fun q : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) =>
        matchedRepresentatives q.1.1 q.1.2 q.2)
      (encPair encPartitionPair Graph.encMatching) (encList encNat) := by
  unfold matchedRepresentatives orientBipartiteEdge encPartitionPair Graph.encMatching
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
  let encR := encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
    (encList (encPair encNat encNat))) (encPair encNat encNat)
  have hlen : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        r.1.1.1.length) encR encNat := by
    have hu : ComputableInPolyTime
        (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          r.1.1.1.length) encR encUnary := by fun_prop
    exact ComputableInPolyTime.unary_to_binary.comp hu
  have he1 : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) => r.2.1)
      encR encNat := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have he2 : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) => r.2.2)
      encR encNat := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hcond : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (r.2.1 < r.1.1.1.length)) encR encBool :=
    ComputableInPolyTime.binary_lt' he1 hlen
  have hpi : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        if r.2.1 < r.1.1.1.length then r.2.1 else r.2.2) encR encNat :=
    (ComputableInPolyTime.ite' hcond he1 he2).of_enc_eq fun r => by simp
  have hpj : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        if r.2.1 < r.1.1.1.length then r.2.2 - r.1.1.1.length else r.2.1 - r.1.1.1.length)
      encR encNat :=
    (ComputableInPolyTime.ite' hcond
      (ComputableInPolyTime.binary_sub' he2 hlen)
      (ComputableInPolyTime.binary_sub' he1 hlen)).of_enc_eq fun r => by simp
  have hAi : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        r.1.1.1.getD (if r.2.1 < r.1.1.1.length then r.2.1 else r.2.2) [])
      encR (encList encNat) :=
    ComputableInPolyTime.listGetD_binary ([] : List ℕ) (by fun_prop) hpi
  have hBj : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        r.1.1.2.getD
          (if r.2.1 < r.1.1.1.length then r.2.2 - r.1.1.1.length else r.2.1 - r.1.1.1.length) [])
      encR (encList encNat) :=
    ComputableInPolyTime.listGetD_binary ([] : List ℕ) (by fun_prop) hpj
  have hfilt : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        (r.1.1.1.getD (if r.2.1 < r.1.1.1.length then r.2.1 else r.2.2) []).filter fun x =>
          (r.1.1.2.getD
            (if r.2.1 < r.1.1.1.length then r.2.2 - r.1.1.1.length else r.2.1 - r.1.1.1.length)
            []).contains x)
      encR (encList encNat) := by
    apply ComputableInPolyTime.filterWithInput hAi
    exact ComputableInPolyTime.contains (hBj.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hhead : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        ((r.1.1.1.getD (if r.2.1 < r.1.1.1.length then r.2.1 else r.2.2) []).filter fun x =>
          (r.1.1.2.getD
            (if r.2.1 < r.1.1.1.length then r.2.2 - r.1.1.1.length else r.2.1 - r.1.1.1.length)
            []).contains x).headD 0)
      encR encNat :=
    (ComputableInPolyTime.headD 0).comp hfilt
  exact hhead.of_enc_eq fun r => by
    dsimp only
    split_ifs <;> rfl

private theorem computableInPolyTime_peelRound :
    ComputableInPolyTime peelRound encPeelState encPeelState := by
  have hedges : ComputableInPolyTime
      (fun st : PeelState => (intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])
      encPeelState Graph.encMatching := by
    have hg : ComputableInPolyTime (fun st : PeelState => intersectionGraph st.1.1.1 st.1.1.2)
        encPeelState encGraph :=
      computableInPolyTime_intersectionGraph.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact (Graph.computableInPolyTime_perfectMatching.comp hg).optionGetDWithInput
      (ComputableInPolyTime.const [])
  have hpicked : ComputableInPolyTime
      (fun st : PeelState =>
        matchedRepresentatives st.1.1.1 st.1.1.2
          ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD []))
      encPeelState (encList encNat) :=
    computableInPolyTime_matchedRepresentatives.comp
      (ComputableInPolyTime.pair
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) hedges)
  have hfilterParts : ∀ (sel : PeelState → List (List ℕ)),
      ComputableInPolyTime sel encPeelState (encList (encList encNat)) →
      ComputableInPolyTime
        (fun st : PeelState =>
          (sel st).map fun l => l.filter fun x =>
            !(matchedRepresentatives st.1.1.1 st.1.1.2
              ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])).contains x)
        encPeelState (encList (encList encNat)) := by
    intro sel hsel
    apply ComputableInPolyTime.mapWithInput hsel
    apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        (hpicked.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _))
  have hnextA := hfilterParts (fun st => st.1.1.1)
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _))
  have hnextB := hfilterParts (fun st => st.1.1.2)
    (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _))
  have hlabeled : ComputableInPolyTime
      (fun st : PeelState =>
        (matchedRepresentatives st.1.1.1 st.1.1.2
          ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])).map
          fun x => (x, st.2))
      encPeelState encLabeling := by
    apply ComputableInPolyTime.mapWithInput hpicked
    exact ComputableInPolyTime.pair (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hnextAcc : ComputableInPolyTime
      (fun st : PeelState =>
        st.1.2 ++ (matchedRepresentatives st.1.1.1 st.1.1.2
          ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])).map
          fun x => (x, st.2))
      encPeelState encLabeling :=
    ComputableInPolyTime.listAppend'
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) hlabeled
  have hnextRound : ComputableInPolyTime (fun st : PeelState => st.2 + 1)
      encPeelState encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 1)
  have hAB : ComputableInPolyTime
      (fun st : PeelState =>
        (st.1.1.1.map fun l => l.filter fun x =>
            !(matchedRepresentatives st.1.1.1 st.1.1.2
              ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])).contains x,
         st.1.1.2.map fun l => l.filter fun x =>
            !(matchedRepresentatives st.1.1.1 st.1.1.2
              ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])).contains x))
      encPeelState encPartitionPair :=
    ComputableInPolyTime.pair hnextA hnextB
  have hABAcc : ComputableInPolyTime
      (fun st : PeelState =>
        ((st.1.1.1.map fun l => l.filter fun x =>
            !(matchedRepresentatives st.1.1.1 st.1.1.2
              ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])).contains x,
          st.1.1.2.map fun l => l.filter fun x =>
            !(matchedRepresentatives st.1.1.1 st.1.1.2
              ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])).contains x),
         st.1.2 ++ (matchedRepresentatives st.1.1.1 st.1.1.2
           ((intersectionGraph st.1.1.1 st.1.1.2).perfectMatching.getD [])).map
           fun x => (x, st.2)))
      encPeelState (encPair encPartitionPair encLabeling) :=
    ComputableInPolyTime.pair hAB hnextAcc
  unfold peelRound
  exact ComputableInPolyTime.pair hABAcc hnextRound

private theorem length_encList_filter_le {α : Type*} (enc : α ↪ List Bool) (l : List α)
    (p : α → Bool) : (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons]
    split_ifs
    · rw [length_encList, length_encList] at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [length_encList, length_encList] at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem length_encList_map_filter_le (L : List (List ℕ)) (p : ℕ → Bool) :
    (encList (encList encNat) (L.map fun l => l.filter p)).length ≤
      (encList (encList encNat) L).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, length_encList, length_encList]
    rw [length_encList, length_encList] at ih
    simp only [List.map_cons, List.sum_cons]
    have h1 := length_encList_filter_le encNat a p
    omega

private theorem length_encNat_le_of_mem_nested (L : List (List ℕ)) {x : ℕ}
    (hx : x ∈ L.flatten) : (encNat x).length ≤ (encList (encList encNat) L).length := by
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
  have h1 : (encNat x).length ≤ (encList encNat l).length := by
    have hsum := sum_length_le_length_encList encNat l
    exact (List.le_sum_of_mem (List.mem_map_of_mem hxl)).trans hsum
  have h2 : (encList encNat l).length ≤ (encList (encList encNat) L).length := by
    have hsum := sum_length_le_length_encList (encList encNat) L
    exact (List.le_sum_of_mem (List.mem_map_of_mem hl)).trans hsum
  exact h1.trans h2

private theorem peelRound_invariant (p : List (List ℕ) × List (List ℕ)) (i : ℕ) :
    let st := peelRound^[i] ((p, []), 0)
    (encList (encList encNat) st.1.1.1).length ≤ (encList (encList encNat) p.1).length ∧
    (encList (encList encNat) st.1.1.2).length ≤ (encList (encList encNat) p.2).length ∧
    st.1.1.1.length = p.1.length ∧
    (∀ x ∈ st.1.1.1.flatten, x ∈ p.1.flatten) ∧
    st.1.2.length ≤ i * (p.1.length * p.1.length) ∧
    (∀ e ∈ st.1.2, (e.1 = 0 ∨ e.1 ∈ p.1.flatten) ∧ e.2 < i) ∧
    st.2 = i := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := peelRound^[i] ((p, []), 0)
    obtain ⟨hA_len, hB_len, hAlen, hAsub, hacc_len, hacc_mem, hround⟩ := ih
    dsimp only [peelRound]
    set G := intersectionGraph st.1.1.1 st.1.1.2
    set edges := G.perfectMatching.getD []
    set picked := matchedRepresentatives st.1.1.1 st.1.1.2 edges
    have hedges_len : edges.length ≤ p.1.length * p.1.length := by
      have hsub : edges.length ≤ G.edges.length := by
        rcases hpm : G.perfectMatching with _ | es
        · simp [edges, hpm]
        · simp only [edges, hpm, Option.getD_some]
          obtain ⟨rfl, _⟩ := Graph.perfectMatching_spec hpm
          have hnd : G.maximumMatching.Nodup := by
            rw [Graph.maximumMatching, Graph.edgesAtPositions,
              List.nodup_map_iff_inj_on (Graph.nodup_maximumMatchingPositions G)]
            intro a ha b hb hEq
            exact Graph.eq_of_getD_edgeList (Graph.maximumMatchingPositions_lt ha)
              (Graph.maximumMatchingPositions_lt hb) (Or.inl hEq)
          have hsub_fin : G.maximumMatching.toFinset ⊆ G.edges.toFinset := fun e he =>
            List.mem_toFinset.mpr (Graph.of_mem_maximumMatching (List.mem_toFinset.mp he)).1
          calc G.maximumMatching.length
              = G.maximumMatching.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
            _ ≤ G.edges.toFinset.card := Finset.card_le_card hsub_fin
            _ ≤ G.edges.length := List.toFinset_card_le G.edges
      have hG_edges_le : G.edges.length ≤ p.1.length * p.1.length := by
        have hlen_flat : ∀ (L : List ℕ),
            (L.flatMap fun i =>
              ((List.range st.1.1.1.length).filter fun j =>
                (st.1.1.1.getD i []).any fun x => (st.1.1.2.getD j []).contains x).map
                fun j => (i, st.1.1.1.length + j)).length ≤ L.length * st.1.1.1.length := by
          intro L
          induction L with
          | nil => simp
          | cons a t ih_L =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
            have hfl : ((List.range st.1.1.1.length).filter fun j =>
                (st.1.1.1.getD a []).any fun x => (st.1.1.2.getD j []).contains x).length ≤
                st.1.1.1.length :=
              (List.length_filter_le _ _).trans (by simp)
            nlinarith
        have h := hlen_flat (List.range st.1.1.1.length)
        simpa [G, intersectionGraph, hAlen] using h
      exact hsub.trans hG_edges_le
    have hpicked_len : picked.length ≤ p.1.length * p.1.length := by
      simpa [picked, matchedRepresentatives] using hedges_len
    have hpicked_mem : ∀ x ∈ picked, x = 0 ∨ x ∈ p.1.flatten := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      dsimp only
      generalize hl :
        ((st.1.1.1.getD (orientBipartiteEdge st.1.1.1.length e).1 []).filter fun y =>
          (st.1.1.2.getD (orientBipartiteEdge st.1.1.1.length e).2 []).contains y) = l
      cases l with
      | nil => exact Or.inl rfl
      | cons y ys =>
        right
        simp only [List.headD_cons]
        apply hAsub
        have hy_l : y ∈ (st.1.1.1.getD (orientBipartiteEdge st.1.1.1.length e).1 []).filter
            fun z => (st.1.1.2.getD (orientBipartiteEdge st.1.1.1.length e).2 []).contains z :=
          hl.symm ▸ List.mem_cons_self
        have hy_getD : y ∈ st.1.1.1.getD (orientBipartiteEdge st.1.1.1.length e).1 [] :=
          (List.mem_filter.mp hy_l).1
        set idx := (orientBipartiteEdge st.1.1.1.length e).1
        by_cases hlt : idx < st.1.1.1.length
        · rw [List.getD_eq_getElem _ _ hlt] at hy_getD
          exact List.mem_flatten.mpr ⟨st.1.1.1[idx], List.getElem_mem hlt, hy_getD⟩
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hy_getD
          simp at hy_getD
    refine ⟨(length_encList_map_filter_le _ _).trans hA_len,
      (length_encList_map_filter_le _ _).trans hB_len, by simp [hAlen], ?_, ?_, ?_, by omega⟩
    · intro x hx
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      exact hAsub x (List.mem_flatten.mpr ⟨l₀, hl₀, (List.mem_filter.mp hxl).1⟩)
    · simp only [List.length_append, List.length_map]
      nlinarith
    · intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2⟩ := hacc_mem e he
        exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact ⟨hpicked_mem x hx, by omega⟩

private theorem peelRound_enc_bound (p : List (List ℕ) × List (List ℕ)) (i : ℕ)
    (hi : i ≤ (p.1.headD []).length) :
    (encPeelState (peelRound^[i] ((p, []), 0))).length ≤
      20 * ((encPartitionPair p).length + 1) ^ 4 := by
  set L := (encPartitionPair p).length
  have hL_p1 : (encList (encList encNat) p.1).length ≤ L := by
    simp only [L, length_encPair]; omega
  have hL_p2 : (encList (encList encNat) p.2).length ≤ L := by
    simp only [L, length_encPair]; omega
  have hp1_len : p.1.length ≤ L :=
    (length_le_length_encList _ p.1).trans hL_p1
  have hk_le : (p.1.headD []).length ≤ L := by
    cases hp1 : p.1 with
    | nil => simp
    | cons hd tl =>
      have hhd_le : (encList encNat hd).length ≤
          (encList (encList encNat) (hd :: tl)).length := by
        simp [length_encList]; omega
      exact (length_le_length_encList encNat hd).trans (hhd_le.trans (hp1 ▸ hL_p1))
  have hi_le : i ≤ L := hi.trans hk_le
  obtain ⟨hA_len, hB_len, _, _, hacc_len, hacc_mem, hround⟩ := peelRound_invariant p i
  set st := peelRound^[i] ((p, []), 0)
  have hnat_bound : ∀ m : ℕ, m ≤ L → (encNat m).length ≤ L + 1 := fun m hm =>
    (length_encNat_le_self m).trans (by omega)
  have hacc_enc : (encLabeling st.1.2).length ≤ 6 * L ^ 4 + 9 * L ^ 3 := by
    rw [encLabeling, length_encList]
    have hterm : ∀ e ∈ st.1.2, 2 * (encPair encNat encNat e).length + 1 ≤ 6 * L + 9 := by
      intro e he
      obtain ⟨h1, h2⟩ := hacc_mem e he
      have he1 : (encNat e.1).length ≤ L + 1 := by
        rcases h1 with he0 | hmem
        · rw [he0]
          exact hnat_bound 0 (Nat.zero_le L)
        · exact (length_encNat_le_of_mem_nested p.1 hmem).trans (hL_p1.trans (Nat.le_succ L))
      have he2 : (encNat e.2).length ≤ L + 1 := hnat_bound e.2 (by omega)
      simp only [length_encPair]
      omega
    have hsum_le : ∀ (l : List (ℕ × ℕ)),
        (∀ e ∈ l, 2 * (encPair encNat encNat e).length + 1 ≤ 6 * L + 9) →
        (l.map fun e => 2 * (encPair encNat encNat e).length + 1).sum ≤
          (l.map fun _ => 6 * L + 9).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih_l =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hl a List.mem_cons_self
        have h2 := ih_l (fun e he => hl e (List.mem_cons_of_mem _ he))
        omega
    calc (st.1.2.map fun e => 2 * (encPair encNat encNat e).length + 1).sum
        ≤ (st.1.2.map fun _ => 6 * L + 9).sum := hsum_le st.1.2 hterm
      _ = st.1.2.length * (6 * L + 9) := by simp [List.sum_replicate]
      _ ≤ (i * (p.1.length * p.1.length)) * (6 * L + 9) := Nat.mul_le_mul_right _ hacc_len
      _ ≤ (L * (L * L)) * (6 * L + 9) := by gcongr
      _ = 6 * L ^ 4 + 9 * L ^ 3 := by ring
  have hround_enc : (encNat st.2).length ≤ L + 1 := hnat_bound st.2 (by omega)
  have h1 : (encList (encList encNat) st.1.1.1).length ≤ L := hA_len.trans hL_p1
  have h2 : (encList (encList encNat) st.1.1.2).length ≤ L := hB_len.trans hL_p2
  have hpow4 : 20 * (L + 1) ^ 4 =
      20 * L ^ 4 + 80 * L ^ 3 + 120 * L ^ 2 + 80 * L + 20 := by ring
  have hst_len : (encPeelState st).length =
      2 * (2 * (2 * (encList (encList encNat) st.1.1.1).length + 1 +
        (encList (encList encNat) st.1.1.2).length) + 1 + (encLabeling st.1.2).length) +
      1 + (encNat st.2).length := by
    simp only [encPeelState, encPartitionPair, length_encPair]
  change (encPeelState st).length ≤ 20 * (L + 1) ^ 4
  omega

/-- **Theorem 2 (`\label{labeling-thr}`, polynomial-time computability)**:
`commonPartitionLabeling` runs in deterministic polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_commonPartitionLabeling :
    ComputableInPolyTime commonPartitionLabeling encPartitionPair encLabeling := by
  have hk : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) => (p.1.headD []).length)
      encPartitionPair encUnary := by
    unfold encPartitionPair
    exact (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.headD ([] : List ℕ)).comp (ComputableInPolyTime.fst _ _))
  have hinit0 : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) => (p, ([] : List (ℕ × ℕ))))
      encPartitionPair (encPair encPartitionPair encLabeling) :=
    ComputableInPolyTime.pair ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encOut := encLabeling) [])
  have hinit : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) => ((p, ([] : List (ℕ × ℕ))), (0 : ℕ)))
      encPartitionPair encPeelState :=
    ComputableInPolyTime.pair hinit0 (ComputableInPolyTime.const (encOut := encNat) 0)
  let B : List (List ℕ) × List (List ℕ) → ℕ := fun p =>
    20 * ((encPartitionPair p).length + 1) ^ 4
  have hB : PolyBounded (fun p => (encPartitionPair p).length) B :=
    PolyBounded.of_forall_le 20 4 (fun _ => le_rfl)
  have hiter : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) =>
        peelRound^[(p.1.headD []).length] ((p, []), 0))
      encPartitionPair encPeelState :=
    ComputableInPolyTime.iterate hk hinit computableInPolyTime_peelRound hB peelRound_enc_bound
  have hproj : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) =>
        (peelRound^[(p.1.headD []).length] ((p, []), 0)).1.2)
      encPartitionPair encLabeling :=
    (ComputableInPolyTime.snd encPartitionPair encLabeling).comp
      ((ComputableInPolyTime.fst (encPair encPartitionPair encLabeling) encNat).comp hiter)
  exact hproj

/-- Correctness of one peeling round on valid `(n, k + 1)`-equipartitions: `peelRound` finds a
perfect matching, picks exactly one representative from each part of `curA` and `curB`, labels
them with `round`, and leaves valid `(n, k)`-equipartitions. -/
private theorem peelRound_correct {n k : ℕ} {curA curB : List (List ℕ)}
    {acc : List (ℕ × ℕ)} {round : ℕ} (hAB : IsListEquipartitionPair n (k + 1) curA curB) :
    let st' := peelRound (((curA, curB), acc), round)
    IsListEquipartitionPair n k st'.1.1.1 st'.1.1.2 ∧
    ∃ picked : List ℕ,
      st'.1.1.1 = (curA.map fun l => l.filter fun x => !picked.contains x) ∧
      st'.1.1.2 = (curB.map fun l => l.filter fun x => !picked.contains x) ∧
      st'.1.2 = acc ++ picked.map (·, round) ∧
      picked.Nodup ∧
      (∀ l ∈ curA, (l.filter (· ∈ picked)).length = 1) ∧
      (∀ l ∈ curB, (l.filter (· ∈ picked)).length = 1) ∧
      (∀ x ∈ picked, x ∈ curA.flatten) ∧
      (∀ x ∈ st'.1.1.1.flatten, x ∉ picked) := by
  classical
  obtain ⟨hAlen, hBlen, hAcard, hBcard, hAnodup, hBnodup, hABmem⟩ := hAB
  set G := intersectionGraph curA curB
  have hG_verts : G.vertices = List.range (2 * n) := by simp [G, intersectionGraph, hAlen]
  -- Convert `curA, curB` to `Finset` equipartitions to obtain a perfect matching via König.
  let S : Finset ℕ := curA.flatten.toFinset
  let fA : Fin n → Finset ℕ := fun i => (curA[i.1]'(hAlen.symm ▸ i.2)).toFinset
  let fB : Fin n → Finset ℕ := fun j => (curB[j.1]'(hBlen.symm ▸ j.2)).toFinset
  have hNodup_part : ∀ (L : List (List ℕ)), L.flatten.Nodup →
      (∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
        ∀ x, x ∈ L[i] → x ∉ L[j]) ∧
      ∀ l ∈ L, l.Nodup := by
    intro L hnd
    have hpw := List.nodup_flatten.mp hnd
    refine ⟨fun i j hi hj hne x hxi hxj => ?_, hpw.1⟩
    have hdisj := List.pairwise_iff_getElem.mp hpw.2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj i j hi hj hlt hxi hxj
    · exact hdisj j i hj hi hgt hxj hxi
  obtain ⟨hA_disj, hA_lnodup⟩ := hNodup_part curA hAnodup
  obtain ⟨hB_disj, hB_lnodup⟩ := hNodup_part curB hBnodup
  have hfA : IsEquipartition S n (k + 1) fA :=
    { pairwiseDisjoint := fun i j hij => Finset.disjoint_left.mpr fun x hxi hxj =>
        hA_disj i.1 j.1 (hAlen.symm ▸ i.2) (hAlen.symm ▸ j.2) (Fin.val_ne_of_ne hij) x
          (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)
      subset := fun i x hx => List.mem_toFinset.mpr
        (List.mem_flatten.mpr ⟨_, List.getElem_mem _, List.mem_toFinset.mp hx⟩)
      cover := fun x hx => by
        obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hx)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        exact ⟨⟨i, hAlen ▸ hi⟩, List.mem_toFinset.mpr hxl⟩
      card_eq := fun i => by
        dsimp only [fA]
        rw [List.toFinset_card_of_nodup (hA_lnodup _ (List.getElem_mem _)),
          hAcard _ (List.getElem_mem _)] }
  have hfB : IsEquipartition S n (k + 1) fB :=
    { pairwiseDisjoint := fun i j hij => Finset.disjoint_left.mpr fun x hxi hxj =>
        hB_disj i.1 j.1 (hBlen.symm ▸ i.2) (hBlen.symm ▸ j.2) (Fin.val_ne_of_ne hij) x
          (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)
      subset := fun j x hx => List.mem_toFinset.mpr ((hABmem x).mpr
        (List.mem_flatten.mpr ⟨_, List.getElem_mem _, List.mem_toFinset.mp hx⟩))
      cover := fun x hx => by
        obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp ((hABmem x).mp (List.mem_toFinset.mp hx))
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
        exact ⟨⟨j, hBlen ▸ hj⟩, List.mem_toFinset.mpr hxl⟩
      card_eq := fun j => by
        dsimp only [fB]
        rw [List.toFinset_card_of_nodup (hB_lnodup _ (List.getElem_mem _)),
          hBcard _ (List.getElem_mem _)] }
  obtain ⟨rep, π, hrep⟩ := konig_common_system_of_representatives (Nat.succ_pos k) hfA hfB
  -- Show `G.induced` has a perfect matching, so `G.perfectMatching = some edges`.
  have hEdge_iff : ∀ u v : ℕ, (u, v) ∈ G.edges ↔
      u < n ∧ n ≤ v ∧ v < 2 * n ∧
        ∃ x, x ∈ curA.getD u [] ∧ x ∈ curB.getD (v - n) [] := by
    intro u v
    simp only [G, intersectionGraph, hAlen, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, List.any_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, x, hxi, hxj⟩, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hi, Nat.le_add_right n j, by omega, x, hxi, by simpa using hxj⟩
    · rintro ⟨hu, hnv, hv, x, hxu, hxv⟩
      exact ⟨u, hu, v - n, ⟨by omega, x, hxu, hxv⟩, by ext <;> dsimp; omega⟩
  have hexPM : ∃ M : G.induced.Subgraph, M.IsPerfectMatching := by
    let M : G.induced.Subgraph :=
      { verts := Set.univ
        Adj := fun a b =>
          (∃ i : Fin n, a.1 = i.1 ∧ b.1 = n + (π i).1) ∨
          (∃ i : Fin n, b.1 = i.1 ∧ a.1 = n + (π i).1)
        adj_sub := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
          · rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
            have hi2 : i.1 < n := i.2
            have hpi2 : (π i).1 < n := (π i).2
            refine ⟨by dsimp; omega, Or.inl ((hEdge_iff i.1 (n + (π i).1)).mpr
              ⟨hi2, Nat.le_add_right _ _, by omega, rep i, ?_, ?_⟩)⟩
            · rw [List.getD_eq_getElem _ _ (hAlen.symm ▸ i.2)]
              exact List.mem_toFinset.mp (hrep i).1
            · rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (hBlen.symm ▸ (π i).2)]
              exact List.mem_toFinset.mp (hrep i).2
          · rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
            have hi2 : i.1 < n := i.2
            have hpi2 : (π i).1 < n := (π i).2
            refine ⟨by dsimp; omega, Or.inr ((hEdge_iff i.1 (n + (π i).1)).mpr
              ⟨hi2, Nat.le_add_right _ _, by omega, rep i, ?_, ?_⟩)⟩
            · rw [List.getD_eq_getElem _ _ (hAlen.symm ▸ i.2)]
              exact List.mem_toFinset.mp (hrep i).1
            · rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (hBlen.symm ▸ (π i).2)]
              exact List.mem_toFinset.mp (hrep i).2
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩ }
    refine ⟨M, ?_, fun _ => Set.mem_univ _⟩
    intro a _
    have ha : a.1 < 2 * n := List.mem_range.mp (hG_verts ▸ a.2)
    by_cases hlt : a.1 < n
    · let i : Fin n := ⟨a.1, hlt⟩
      let b : {v // v ∈ G.vertices} :=
        ⟨n + (π i).1, by rw [hG_verts, List.mem_range]; have := (π i).2; omega⟩
      refine ⟨b, Or.inl ⟨i, rfl, rfl⟩, ?_⟩
      rintro c (⟨i', hi', hc⟩ | ⟨i', _, hc⟩)
      · have : i' = i := Fin.ext hi'.symm
        subst this; exact Subtype.ext hc
      · omega
    · let j : Fin n := ⟨a.1 - n, by omega⟩
      let i : Fin n := π.symm j
      let b : {v // v ∈ G.vertices} :=
        ⟨i.1, by rw [hG_verts, List.mem_range]; have := i.2; omega⟩
      refine ⟨b, Or.inr ⟨i, rfl, ?_⟩, ?_⟩
      · simp only [i, Equiv.apply_symm_apply]; dsimp [j]; omega
      rintro c (⟨i', hi', _⟩ | ⟨i', hc, ha'⟩)
      · have := i'.2; omega
      · have hpi : π i' = j := Fin.ext (by dsimp [j]; omega)
        have hi' : i' = i := by dsimp only [i]; rw [← hpi, Equiv.symm_apply_apply]
        exact Subtype.ext (hc.trans (congrArg Fin.val hi'))
  have hpm_ne_none : G.perfectMatching ≠ none := by
    rw [ne_eq, Graph.perfectMatching_eq_none_iff]
    exact not_not.mpr hexPM
  obtain ⟨edges, hedges_eq⟩ := Option.ne_none_iff_exists'.mp hpm_ne_none
  obtain ⟨rfl, hPM⟩ := Graph.perfectMatching_spec hedges_eq
  -- Every vertex `0, …, 2n - 1` is matched by a unique edge in `G.maximumMatching`.
  have hEdges_mem : ∀ e ∈ G.maximumMatching,
      e.1 < n ∧ n ≤ e.2 ∧ e.2 < 2 * n ∧
        ∃ x, x ∈ curA.getD e.1 [] ∧ x ∈ curB.getD (e.2 - n) [] := fun e he =>
    (hEdge_iff e.1 e.2).mp (Graph.of_mem_maximumMatching he).1
  have hpos_eq : Graph.positions G.maximumMatchingSubgraph = G.maximumMatchingPositions.toFinset :=
    Graph.positions_matchingOfPositions fun _ hi =>
      Graph.maximumMatchingPositions_lt (List.mem_toFinset.mp hi)
  have hMatch_unique : ∀ v : ℕ, v < 2 * n →
      ∃! e, e ∈ G.maximumMatching ∧ (e.1 = v ∨ e.2 = v) := by
    intro v hv
    have hv_mem : v ∈ G.vertices := by rw [hG_verts, List.mem_range]; exact hv
    obtain ⟨i, ⟨hilt, hinc, hipos⟩, huniq_pos⟩ :=
      Graph.cover_positions hPM.1 v hv_mem (hPM.2 ⟨v, hv_mem⟩)
    rw [hpos_eq, List.mem_toFinset] at hipos
    let e := G.edgeList.getD i (0, 0)
    have he_mem : e ∈ G.maximumMatching := List.mem_map.mpr ⟨i, hipos, rfl⟩
    have hve : e.1 = v ∨ e.2 = v := by
      simpa [e, Graph.incident, Bool.or_eq_true, decide_eq_true_eq] using hinc
    refine ⟨e, ⟨he_mem, hve⟩, ?_⟩
    rintro e' ⟨he', hve'⟩
    obtain ⟨j, hjpos, rfl⟩ := List.mem_map.mp he'
    have hjlt := Graph.maximumMatchingPositions_lt hjpos
    have hjinc : Graph.incident (G.edgeList.getD j (0, 0)) v = true := by
      simpa [Graph.incident, Bool.or_eq_true, decide_eq_true_eq] using hve'
    have hjeq : j = i := huniq_pos j ⟨hjlt, hjinc, hpos_eq.symm ▸ List.mem_toFinset.mpr hjpos⟩
    rw [hjeq]
  have hEdges_nodup : G.maximumMatching.Nodup := by
    rw [Graph.maximumMatching, Graph.edgesAtPositions,
      List.nodup_map_iff_inj_on (Graph.nodup_maximumMatchingPositions G)]
    intro i hi j hj hEq
    exact Graph.eq_of_getD_edgeList (Graph.maximumMatchingPositions_lt hi)
      (Graph.maximumMatchingPositions_lt hj) (Or.inl hEq)
  -- Analyze `picked`.
  set picked := matchedRepresentatives curA curB G.maximumMatching
  have hpick_of_edge : ∀ e ∈ G.maximumMatching,
      let x := ((curA.getD (orientBipartiteEdge curA.length e).1 []).filter fun y =>
        (curB.getD (orientBipartiteEdge curA.length e).2 []).contains y).headD 0
      x ∈ curA.getD e.1 [] ∧ x ∈ curB.getD (e.2 - n) [] := by
    intro e he
    obtain ⟨h1, h2, h3, y, hyA, hyB⟩ := hEdges_mem e he
    have hor : orientBipartiteEdge curA.length e = (e.1, e.2 - n) := by
      simp [orientBipartiteEdge, hAlen, h1]
    dsimp only
    rw [hor]
    set l := (curA.getD e.1 []).filter fun z => (curB.getD (e.2 - n) []).contains z
    have hyl : y ∈ l := List.mem_filter.mpr ⟨hyA, by simpa [List.contains_iff_mem] using hyB⟩
    cases hl : l with
    | nil => simp [hl] at hyl
    | cons z zs =>
      simp only [List.headD_cons]
      have hz := List.mem_filter.mp (hl ▸ List.mem_cons_self)
      exact ⟨hz.1, by simpa [List.contains_iff_mem] using hz.2⟩
  have hpicked_sub : ∀ x ∈ picked, x ∈ curA.flatten := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have h1 := (hpick_of_edge e he).1
    have hlt := (hEdges_mem e he).1
    rw [List.getD_eq_getElem _ _ (hAlen.symm ▸ hlt)] at h1
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, h1⟩
  have hpicked_nodup : picked.Nodup := by
    dsimp only [picked, matchedRepresentatives]
    rw [List.nodup_map_iff_inj_on hEdges_nodup]
    intro e₁ he₁ e₂ he₂ hEq
    have h1 := (hpick_of_edge e₁ he₁).1
    have h2 := (hpick_of_edge e₂ he₂).1
    have hlt1 := (hEdges_mem e₁ he₁).1
    have hlt2 := (hEdges_mem e₂ he₂).1
    rw [List.getD_eq_getElem _ _ (hAlen.symm ▸ hlt1)] at h1
    rw [List.getD_eq_getElem _ _ (hAlen.symm ▸ hlt2)] at h2
    have hfst : e₁.1 = e₂.1 := by
      by_contra hne
      exact hA_disj e₁.1 e₂.1 (hAlen.symm ▸ hlt1) (hAlen.symm ▸ hlt2) hne _ h1 (hEq ▸ h2)
    obtain ⟨e, _, huniq⟩ := hMatch_unique e₁.1 (by omega)
    exact (huniq e₁ ⟨he₁, Or.inl rfl⟩).trans (huniq e₂ ⟨he₂, Or.inl hfst.symm⟩).symm
  have hA_hit : ∀ i (hi : i < curA.length),
      ∃! x, x ∈ curA[i] ∧ x ∈ picked := by
    intro i hi
    obtain ⟨e, ⟨he, hve⟩, huniq⟩ := hMatch_unique i (by omega)
    have he1 : e.1 = i := by
      have := hEdges_mem e he
      rcases hve with h | h <;> omega
    let x := ((curA.getD (orientBipartiteEdge curA.length e).1 []).filter fun y =>
      (curB.getD (orientBipartiteEdge curA.length e).2 []).contains y).headD 0
    have hxA : x ∈ curA[i] := by
      have h := (hpick_of_edge e he).1
      rw [he1, List.getD_eq_getElem _ _ hi] at h
      exact h
    have hxP : x ∈ picked := List.mem_map_of_mem he
    refine ⟨x, ⟨hxA, hxP⟩, ?_⟩
    rintro y ⟨hyA, hyP⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hyP
    have hy' := (hpick_of_edge e' he').1
    have hlt' := (hEdges_mem e' he').1
    rw [List.getD_eq_getElem _ _ (hAlen.symm ▸ hlt')] at hy'
    have he'1 : e'.1 = i := by
      by_contra hne
      exact hA_disj e'.1 i (hAlen.symm ▸ hlt') hi hne _ hy' hyA
    have heq : e' = e := (huniq e' ⟨he', Or.inl he'1⟩).trans (huniq e ⟨he, hve⟩).symm
    subst heq; rfl
  have hB_hit : ∀ j (hj : j < curB.length),
      ∃! x, x ∈ curB[j] ∧ x ∈ picked := by
    intro j hj
    obtain ⟨e, ⟨he, hve⟩, huniq⟩ := hMatch_unique (n + j) (by omega)
    have he2 : e.2 = n + j := by
      have := hEdges_mem e he
      rcases hve with h | h <;> omega
    let x := ((curA.getD (orientBipartiteEdge curA.length e).1 []).filter fun y =>
      (curB.getD (orientBipartiteEdge curA.length e).2 []).contains y).headD 0
    have hxB : x ∈ curB[j] := by
      have h := (hpick_of_edge e he).2
      rw [he2, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hj] at h
      exact h
    have hxP : x ∈ picked := List.mem_map_of_mem he
    refine ⟨x, ⟨hxB, hxP⟩, ?_⟩
    rintro y ⟨hyB, hyP⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hyP
    have hy' := (hpick_of_edge e' he').2
    have h2' := (hEdges_mem e' he').2
    rw [List.getD_eq_getElem _ _ (show e'.2 - n < curB.length by omega)] at hy'
    have he'2 : e'.2 - n = j := by
      by_contra hne
      exact hB_disj (e'.2 - n) j (by omega) hj hne _ hy' hyB
    have heq : e' = e :=
      (huniq e' ⟨he', Or.inr (by omega)⟩).trans (huniq e ⟨he, hve⟩).symm
    subst heq; rfl
  have hfilter_len_one : ∀ (l : List ℕ), l.Nodup → (∃! x, x ∈ l ∧ x ∈ picked) →
      (l.filter (· ∈ picked)).length = 1 ∧
      (l.filter (!picked.contains ·)).length + 1 = l.length := by
    intro l hnd ⟨x, ⟨hxl, hxP⟩, huniq⟩
    have hfilt_eq : ∀ y, y ∈ l.filter (fun z => decide (z ∈ picked)) ↔ y = x := by
      intro y
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => huniq y h, fun h => h ▸ ⟨hxl, hxP⟩⟩
    have hnd_f : (l.filter (fun z => decide (z ∈ picked))).Nodup := hnd.filter _
    have hlen1 : (l.filter (fun z => decide (z ∈ picked))).length = 1 := by
      rw [← List.toFinset_card_of_nodup hnd_f]
      have hfin : (l.filter (fun z => decide (z ∈ picked))).toFinset = {x} := by
        ext y
        rw [List.mem_toFinset, Finset.mem_singleton]
        exact hfilt_eq y
      rw [hfin, Finset.card_singleton]
    have hcomp : (l.filter (fun z => !picked.contains z)).length +
        (l.filter (fun z => picked.contains z)).length = l.length := by
      clear hnd hxl hxP huniq hfilt_eq hnd_f hlen1
      induction l with
      | nil => simp
      | cons a t ih_l =>
        rw [List.filter_cons, List.filter_cons]
        cases hpa : picked.contains a <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
    have heq_f : l.filter (fun z => picked.contains z) =
        l.filter (fun z => decide (z ∈ picked)) :=
      List.filter_congr fun z _ => by simp
    rw [heq_f, hlen1] at hcomp
    exact ⟨hlen1, hcomp⟩
  have hA_filt_all : ∀ l ∈ curA,
      (l.filter (· ∈ picked)).length = 1 ∧ (l.filter (!picked.contains ·)).length = k := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨h1, h2⟩ := hfilter_len_one curA[i] (hA_lnodup _ hl) (hA_hit i hi)
    have hlen := hAcard _ hl
    exact ⟨h1, by omega⟩
  have hB_filt_all : ∀ l ∈ curB,
      (l.filter (· ∈ picked)).length = 1 ∧ (l.filter (!picked.contains ·)).length = k := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨h1, h2⟩ := hfilter_len_one curB[j] (hB_lnodup _ hl) (hB_hit j hj)
    have hlen := hBcard _ hl
    exact ⟨h1, by omega⟩
  have hnodup_filter_flatten : ∀ (L : List (List ℕ)), L.flatten.Nodup →
      (L.map fun l => l.filter fun x => !picked.contains x).flatten.Nodup := by
    intro L hnd
    have hsub : (L.map fun l => l.filter fun x => !picked.contains x).flatten =
        L.flatten.filter fun x => !picked.contains x := by
      induction L with
      | nil => simp
      | cons a t ih => simp [List.filter_append]
    rw [hsub]
    exact hnd.filter _
  dsimp only [peelRound]
  rw [show intersectionGraph curA curB = G from rfl, hedges_eq, Option.getD_some]
  refine ⟨⟨by simp [hAlen], by simp [hBlen], ?_, ?_,
    hnodup_filter_flatten curA hAnodup, hnodup_filter_flatten curB hBnodup, ?_⟩,
    picked, rfl, rfl, rfl, hpicked_nodup, fun l hl => (hA_filt_all l hl).1,
    fun l hl => (hB_filt_all l hl).1, hpicked_sub, ?_⟩
  · intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    exact (hA_filt_all l₀ hl₀).2
  · intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    exact (hB_filt_all l₀ hl₀).2
  · intro x
    constructor
    · intro hx
      obtain ⟨l', hl', hxl'⟩ := List.mem_flatten.mp hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨hxl, hxP⟩ := List.mem_filter.mp hxl'
      obtain ⟨m, hm, hxm⟩ :=
        List.mem_flatten.mp ((hABmem x).mp (List.mem_flatten.mpr ⟨l, hl, hxl⟩))
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hm, List.mem_filter.mpr ⟨hxm, hxP⟩⟩
    · intro hx
      obtain ⟨l', hl', hxl'⟩ := List.mem_flatten.mp hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨hxl, hxP⟩ := List.mem_filter.mp hxl'
      obtain ⟨m, hm, hxm⟩ :=
        List.mem_flatten.mp ((hABmem x).mpr (List.mem_flatten.mpr ⟨l, hl, hxl⟩))
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hm, List.mem_filter.mpr ⟨hxm, hxP⟩⟩
  · intro x hx
    obtain ⟨l', hl', hxl'⟩ := List.mem_flatten.mp hx
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl'
    have hxP := (List.mem_filter.mp hxl').2
    simpa using hxP

/-- **Theorem 2 (`\label{labeling-thr}`, algorithmic correctness)**: On any valid `(n, k)`
list-equipartitions `A` and `B` (`n ≥ 1`), `commonPartitionLabeling (A, B)` returns a complete
labeling assigning every element of `A.flatten` a unique label in `{0, …, k - 1}` such that for
every part `l ∈ A` and every part `l ∈ B` and every label `c < k`, there is a unique element of
`l` receiving label `c`. -/
theorem commonPartitionLabeling_correct {n k : ℕ} (hn : 1 ≤ n) {A B : List (List ℕ)}
    (hAB : IsListEquipartitionPair n k A B) :
    let out := commonPartitionLabeling (A, B)
    (∀ x ∈ A.flatten, ∃! c, c < k ∧ (x, c) ∈ out) ∧
    (∀ l ∈ A, ∀ c < k, ∃! x, x ∈ l ∧ (x, c) ∈ out) ∧
    (∀ l ∈ B, ∀ c < k, ∃! x, x ∈ l ∧ (x, c) ∈ out) := by
  have hk_eq : (A.headD []).length = k := by
    cases hA : A with
    | nil => have := hAB.1; rw [hA] at this; simp at this; omega
    | cons hd tl =>
      simp only [List.headD_cons]
      exact hAB.2.2.1 hd (hA ▸ List.mem_cons_self)
  suffices hgen : ∀ (r : ℕ) (curA curB : List (List ℕ)) (acc : List (ℕ × ℕ))
      (base : ℕ),
      IsListEquipartitionPair n r curA curB →
      (∀ e ∈ acc, e.1 ∉ curA.flatten ∧ e.2 < base) →
      let res := (peelRound^[r] (((curA, curB), acc), base)).1.2
      (∀ x ∈ curA.flatten, ∃! c, base ≤ c ∧ c < base + r ∧ (x, c) ∈ res) ∧
      (∀ l ∈ curA, ∀ c, base ≤ c → c < base + r →
        ∃! x, x ∈ l ∧ (x, c) ∈ res) ∧
      (∀ l ∈ curB, ∀ c, base ≤ c → c < base + r →
        ∃! x, x ∈ l ∧ (x, c) ∈ res) by
    have h0 := hgen k A B [] 0 hAB (by simp)
    dsimp only [commonPartitionLabeling]
    rw [hk_eq]
    refine ⟨fun x hx => ?_, fun l hl c hc => ?_, fun l hl c hc => ?_⟩
    · obtain ⟨c, ⟨_, hc, hmem⟩, huniq⟩ := h0.1 x hx
      refine ⟨c, ⟨by omega, hmem⟩, fun c' ⟨hc', hm'⟩ => ?_⟩
      exact huniq c' ⟨Nat.zero_le _, by omega, hm'⟩
    · obtain ⟨x, hx, huniq⟩ := h0.2.1 l hl c (Nat.zero_le _) (by omega)
      exact ⟨x, hx, huniq⟩
    · obtain ⟨x, hx, huniq⟩ := h0.2.2 l hl c (Nat.zero_le _) (by omega)
      exact ⟨x, hx, huniq⟩
  intro r
  induction r with
  | zero =>
    intro curA curB acc base hEq _
    refine ⟨fun x hx => ?_, fun l hl c h1 h2 => by omega, fun l hl c h1 h2 => by omega⟩
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    have h0 := hEq.2.2.1 l hl
    rw [List.length_eq_zero_iff.mp h0] at hxl
    simp at hxl
  | succ r ih =>
    intro curA curB acc base hEq hacc
    rw [Function.iterate_succ_apply]
    obtain ⟨hEq', picked, hA1_eq, hB1_eq, hacc', hpick_nd, hA_hit, hB_hit,
      hpick_sub, hnext_disj⟩ := peelRound_correct hEq
    set st1 := peelRound (((curA, curB), acc), base)
    have hst1_round : st1.2 = base + 1 := rfl
    have hacc1 : ∀ e ∈ st1.1.2, e.1 ∉ st1.1.1.1.flatten ∧ e.2 < base + 1 := by
      intro e he
      rw [hacc', List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2⟩ := hacc e he
        refine ⟨fun hmem => h1 ?_, Nat.lt_succ_of_lt h2⟩
        obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hmem
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        exact List.mem_flatten.mpr ⟨l₀, hl₀, (List.mem_filter.mp hxl).1⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact ⟨fun hmem => hnext_disj x hmem hx, Nat.lt_succ_self base⟩
    have hIH := ih st1.1.1.1 st1.1.1.2 st1.1.2 (base + 1) hEq' hacc1
    -- `acc` entries persist in `res`, and later entries have label `≥ base + 1`.
    have hres_mem : ∀ e : ℕ × ℕ,
        (e ∈ (peelRound^[r] st1).1.2 ↔
          e ∈ st1.1.2 ∨ (base + 1 ≤ e.2 ∧ e ∈ (peelRound^[r] st1).1.2)) := by
      have hmono : ∀ (t : ℕ) (s : PeelState),
          ∀ e ∈ s.1.2, e ∈ (peelRound^[t] s).1.2 := by
        intro t
        induction t with
        | zero => intro _ _ h; exact h
        | succ t iht =>
          intro s e he
          rw [Function.iterate_succ_apply]
          exact iht (peelRound s) e (List.mem_append_left _ he)
      have hnew : ∀ (t : ℕ) (s : PeelState),
          ∀ e ∈ (peelRound^[t] s).1.2, e ∈ s.1.2 ∨ s.2 ≤ e.2 := by
        intro t
        induction t with
        | zero => intro _ _ h; exact Or.inl h
        | succ t iht =>
          intro s e he
          rw [Function.iterate_succ_apply] at he
          rcases iht (peelRound s) e he with h1 | h2
          · dsimp only [peelRound] at h1
            rw [List.mem_append] at h1
            rcases h1 with h1 | h1
            · exact Or.inl h1
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
              exact Or.inr le_rfl
          · exact Or.inr (Nat.le_of_succ_le h2)
      intro e
      constructor
      · intro he
        rcases hnew r st1 e he with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2, he⟩
      · rintro (h1 | ⟨_, h2⟩)
        · exact hmono r st1 e h1
        · exact h2
    have hres_at_base : ∀ x, (x, base) ∈ (peelRound^[r] st1).1.2 ↔ x ∈ picked := by
      intro x
      rw [hres_mem]
      constructor
      · rintro (h1 | ⟨h2, _⟩)
        · rw [hacc', List.mem_append] at h1
          rcases h1 with h1 | h1
          · exact absurd (hacc _ h1).2 (lt_irrefl base)
          · obtain ⟨y, hy, hEq_xy⟩ := List.mem_map.mp h1
            exact (Prod.mk.inj hEq_xy).1 ▸ hy
        · omega
      · intro hx
        exact Or.inl (hacc' ▸ List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    have hres_gt_base : ∀ x c, base + 1 ≤ c →
        (x, c) ∈ (peelRound^[r] st1).1.2 → x ∈ st1.1.1.1.flatten := by
      -- Every entry added during the remaining `r` rounds belongs to `st1.1.1.1.flatten`.
      have hsub_all : ∀ (t : ℕ) (s : PeelState),
          (∀ e ∈ s.1.2, e.2 < s.2) →
          ∀ x c, s.2 ≤ c → (x, c) ∈ (peelRound^[t] s).1.2 →
            IsListEquipartitionPair n t s.1.1.1 s.1.1.2 →
            x ∈ s.1.1.1.flatten := by
        intro t
        induction t with
        | zero =>
          intro s hs x c hc hmem _
          exact absurd (hs _ hmem) (by omega)
        | succ t iht =>
          rintro ⟨⟨⟨sA, sB⟩, sAcc⟩, sRound⟩ hs x c hc hmem hEqs
          rw [Function.iterate_succ_apply] at hmem
          obtain ⟨hEqs', pk, _, _, hacc_s, _, _, _, hpk_sub, _⟩ :=
            peelRound_correct (acc := sAcc) (round := sRound) hEqs
          by_cases hcb : c = sRound
          · subst hcb
            -- Must have been added at this round, not later (later adds `≥ c + 1`).
            have hnew_t : ∀ (u : ℕ) (s : PeelState),
                ∀ e ∈ (peelRound^[u] s).1.2, e ∈ s.1.2 ∨ s.2 ≤ e.2 := by
              intro u
              induction u with
              | zero => intro _ _ h; exact Or.inl h
              | succ u ihu =>
                intro s e he
                rw [Function.iterate_succ_apply] at he
                rcases ihu (peelRound s) e he with h1 | h2
                · dsimp only [peelRound] at h1
                  rw [List.mem_append] at h1
                  rcases h1 with h1 | h1
                  · exact Or.inl h1
                  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
                    exact Or.inr le_rfl
                · exact Or.inr (Nat.le_of_succ_le h2)
            rcases hnew_t t (peelRound (((sA, sB), sAcc), c)) _ hmem with h1 | h2
            · rw [hacc_s, List.mem_append] at h1
              rcases h1 with h1 | h1
              · exact absurd (hs _ h1) (lt_irrefl _)
              · obtain ⟨y, hy, heq⟩ := List.mem_map.mp h1
                exact (Prod.mk.inj heq).1 ▸ hpk_sub y hy
            · change c + 1 ≤ c at h2; omega
          · have hlt : (peelRound (((sA, sB), sAcc), sRound)).2 ≤ c := by
              change sRound + 1 ≤ c; omega
            have hs' : ∀ e ∈ (peelRound (((sA, sB), sAcc), sRound)).1.2,
                e.2 < (peelRound (((sA, sB), sAcc), sRound)).2 := by
              intro e he
              rw [hacc_s, List.mem_append] at he
              rcases he with h1 | h1
              · exact Nat.lt_succ_of_lt (hs e h1)
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
                exact Nat.lt_succ_self _
            have hmem' := iht (peelRound (((sA, sB), sAcc), sRound)) hs' x c hlt hmem hEqs'
            obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hmem'
            obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
            exact List.mem_flatten.mpr ⟨l₀, hl₀, (List.mem_filter.mp hxl).1⟩
      intro x c hc hmem
      exact hsub_all r st1 (fun e he => (hacc1 e he).2) x c hc hmem hEq'
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      by_cases hxp : x ∈ picked
      · refine ⟨base, ⟨le_rfl, by omega, (hres_at_base x).mpr hxp⟩, ?_⟩
        rintro c ⟨hc1, _, hcmem⟩
        by_contra hne
        have hgt : base + 1 ≤ c := by omega
        exact hnext_disj x (hres_gt_base x c hgt hcmem) hxp
      · have hx1 : x ∈ st1.1.1.1.flatten := by
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
          rw [hA1_eq]
          refine List.mem_flatten.mpr ⟨l.filter (!picked.contains ·),
            List.mem_map_of_mem hl, List.mem_filter.mpr ⟨hxl, by simp [hxp]⟩⟩
        obtain ⟨c, ⟨hc1, hc2, hcmem⟩, huniq⟩ := hIH.1 x hx1
        refine ⟨c, ⟨by omega, by omega, hcmem⟩, ?_⟩
        rintro c' ⟨hc'1, hc'2, hc'mem⟩
        by_cases hcb : c' = base
        · subst hcb
          exact absurd ((hres_at_base x).mp hc'mem) hxp
        · exact huniq c' ⟨by omega, by omega, hc'mem⟩
    · intro l hl c hc1 hc2
      by_cases hcb : c = base
      · subst hcb
        have hlen1 := hA_hit l hl
        cases hfl : l.filter (· ∈ picked) with
        | nil => rw [hfl] at hlen1; simp at hlen1
        | cons x xs =>
          have hxs : xs = [] := by rw [hfl] at hlen1; simpa using hlen1
          subst hxs
          have hx := List.mem_filter.mp (hfl ▸ List.mem_cons_self)
          refine ⟨x, ⟨hx.1, (hres_at_base x).mpr (by simpa using hx.2)⟩, ?_⟩
          rintro y ⟨hyl, hyc⟩
          have hyf : y ∈ l.filter (· ∈ picked) :=
            List.mem_filter.mpr ⟨hyl, by simpa using (hres_at_base y).mp hyc⟩
          rw [hfl, List.mem_singleton] at hyf
          exact hyf
      · have hl1 : l.filter (!picked.contains ·) ∈ st1.1.1.1 :=
          hA1_eq.symm ▸ List.mem_map_of_mem hl
        obtain ⟨x, ⟨hx1, hxmem⟩, huniq⟩ := hIH.2.1 _ hl1 c (by omega) (by omega)
        refine ⟨x, ⟨(List.mem_filter.mp hx1).1, hxmem⟩, ?_⟩
        rintro y ⟨hyl, hymem⟩
        have hy_np : y ∉ picked := fun hyp => hnext_disj y (hres_gt_base y c (by omega) hymem) hyp
        exact huniq y ⟨List.mem_filter.mpr ⟨hyl, by simp [hy_np]⟩, hymem⟩
    · intro l hl c hc1 hc2
      by_cases hcb : c = base
      · subst hcb
        have hlen1 := hB_hit l hl
        cases hfl : l.filter (· ∈ picked) with
        | nil => rw [hfl] at hlen1; simp at hlen1
        | cons x xs =>
          have hxs : xs = [] := by rw [hfl] at hlen1; simpa using hlen1
          subst hxs
          have hx := List.mem_filter.mp (hfl ▸ List.mem_cons_self)
          refine ⟨x, ⟨hx.1, (hres_at_base x).mpr (by simpa using hx.2)⟩, ?_⟩
          rintro y ⟨hyl, hyc⟩
          have hyf : y ∈ l.filter (· ∈ picked) :=
            List.mem_filter.mpr ⟨hyl, by simpa using (hres_at_base y).mp hyc⟩
          rw [hfl, List.mem_singleton] at hyf
          exact hyf
      · have hl1 : l.filter (!picked.contains ·) ∈ st1.1.1.2 :=
          hB1_eq.symm ▸ List.mem_map_of_mem hl
        obtain ⟨x, ⟨hx1, hxmem⟩, huniq⟩ := hIH.2.2 _ hl1 c (by omega) (by omega)
        refine ⟨x, ⟨(List.mem_filter.mp hx1).1, hxmem⟩, ?_⟩
        rintro y ⟨hyl, hymem⟩
        have hy_np : y ∉ picked := fun hyp => hnext_disj y (hres_gt_base y c (by omega) hymem) hyp
        exact huniq y ⟨List.mem_filter.mpr ⟨hyl, by simp [hy_np]⟩, hymem⟩

end PolyTimeLabeling

end Papers.arxiv_2111_05780
