module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Formalised Theorem
   in the Partition Calculus", arXiv:2104.11613 (v2), https://arxiv.org/abs/2104.11613. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11613.Preliminaries

import Mathlib.Data.Finset.Sort

/-!
# Finite Cut Decomposition and Erdős–Milner Claim (10) (`arXiv:2104.11613v2`)

This module formalizes the finite segment cut of a well-ordered set along a finite subset
`F` (Equation (3), `beta_finite_cut_decomposition`) and Erdős–Milner Claim `(10)`
(`claim10_good_point_and_mono_map`), which extracts a good point $x_0 \in A$ and a strictly
monotone self-map $g : Y \to Y$ fixing $F$ pointwise while keeping $\mathrm{tp}(K_1(x_0) \cap
A_{g(\nu)}) \ge \alpha$ for all $\nu \in Y$.

## Main declarations

- `Papers.arxiv_2104_11613.beta_finite_cut_decomposition`: Equation (3) decomposing a
  linear order relative to a finite subset $F = \{\nu_1 < \dots < \nu_p\}$ into segments
  $D_0 < \{\nu_1\} < D_1 < \dots < \{\nu_p\} < D_p$.
- `Papers.arxiv_2104_11613.claim10_good_point_and_mono_map`: Erdős–Milner Claim `(10)`
  constructing $x_0 \in A$ and strictly increasing $g : Y \to Y$ fixing $F$ with
  $\alpha \le \mathrm{tp}(K_1(x_0) \cap A_{g(\nu)})$ for every $\nu$.

## Source correspondence

- `theorem-partition.tex`, Section 5 (lines 310–330):
  Claim `(10)` (`claim10_good_point_and_mono_map`) and Equation (3)
  (`beta_finite_cut_decomposition`).

## Formalization notes

All declarations in this module follow the statements in `arXiv:2104.11613v2`.
-/

public section

open Function Ordinal Set
open scoped Cardinal

universe u

namespace Papers.arxiv_2104_11613

section FiniteCuts

/-- Recursive partition of a subset `S : Set Y` of a linear order into open intervals between
consecutive points of `νs : List Y`. -/
private def cutSegments {Y : Type*} [LinearOrder Y] : List Y → Set Y → List (Set Y)
  | [], S => [S]
  | ν :: νs, S => {y ∈ S | y < ν} :: cutSegments νs {y ∈ S | ν < y}

private lemma cutSegments_length {Y : Type*} [LinearOrder Y] :
    ∀ (νs : List Y) (S : Set Y), (cutSegments νs S).length = νs.length + 1
  | [], _ => rfl
  | _ :: νs, S => by simp [cutSegments, cutSegments_length νs {y ∈ S | _ < y}]

private lemma cutSegments_cover {Y : Type*} [LinearOrder Y] :
    ∀ (νs : List Y) (S : Set Y) (y : Y), y ∈ S → y ∉ νs →
      ∃ i : Fin (cutSegments νs S).length, y ∈ (cutSegments νs S)[i.1]
  | [], S, y, hyS, _ => ⟨⟨0, by simp [cutSegments]⟩, hyS⟩
  | ν :: νs, S, y, hyS, hy_not => by
    have hne : y ≠ ν := fun h ↦ hy_not (h ▸ List.mem_cons_self)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⟨0, by simp [cutSegments]⟩, hyS, hlt⟩
    · have hy' : y ∉ νs := fun h ↦ hy_not (List.mem_cons_of_mem ν h)
      obtain ⟨i, hi⟩ := cutSegments_cover νs {z ∈ S | ν < z} y ⟨hyS, hgt⟩ hy'
      refine ⟨⟨i.1 + 1, by simp [cutSegments]⟩, ?_⟩
      simpa [cutSegments] using hi

private lemma cutSegments_subset {Y : Type*} [LinearOrder Y] :
    ∀ (νs : List Y) (S : Set Y) (i : Fin (cutSegments νs S).length),
      (cutSegments νs S)[i.1] ⊆ S
  | [], S, ⟨0, _⟩ => Subset.rfl
  | ν :: νs, S, ⟨0, _⟩ => fun _ hx ↦ hx.1
  | ν :: νs, S, ⟨i + 1, hi⟩ => by
    have hi' : i < (cutSegments νs {y ∈ S | ν < y}).length := by
      simpa [cutSegments] using hi
    have hrec := cutSegments_subset νs {y ∈ S | ν < y} ⟨i, hi'⟩
    exact fun x hx ↦ (hrec hx).1

private lemma cutSegments_lt_of_lt {Y : Type*} [LinearOrder Y] :
    ∀ (νs : List Y) (S : Set Y) (i : Fin νs.length) (hi : i.1 < (cutSegments νs S).length),
      ∀ y ∈ (cutSegments νs S)[i.1], y < νs[i.1]
  | _ :: _, _, ⟨0, _⟩, _, _, hy => hy.2
  | ν :: νs, S, ⟨i + 1, hi_len⟩, hi, y, hy => by
    have hi' : i < (cutSegments νs {z ∈ S | ν < z}).length := by
      simpa [cutSegments] using hi
    have hlt' : i < νs.length := Nat.lt_of_succ_lt_succ hi_len
    exact cutSegments_lt_of_lt νs {z ∈ S | ν < z} ⟨i, hlt'⟩ hi' y hy

private lemma cutSegments_gt_of_pos {Y : Type*} [LinearOrder Y] :
    ∀ (νs : List Y) (S : Set Y) (i : ℕ) (hi : i + 1 < (cutSegments νs S).length)
      (hν : i < νs.length), ∀ y ∈ (cutSegments νs S)[i + 1], νs[i] < y
  | ν :: νs, S, 0, hi, _, y, hy => by
    have hsub := cutSegments_subset νs {z ∈ S | ν < z} ⟨0, by simpa [cutSegments] using hi⟩
    exact (hsub hy).2
  | ν :: νs, S, i + 1, hi, hν, y, hy => by
    have hi' : (i + 1) + 1 < (cutSegments νs {z ∈ S | ν < z}).length + 1 := hi
    have hi'' : i + 1 < (cutSegments νs {z ∈ S | ν < z}).length := Nat.lt_of_succ_lt_succ hi'
    have hν' : i < νs.length := Nat.lt_of_succ_lt_succ hν
    exact cutSegments_gt_of_pos νs {z ∈ S | ν < z} i hi'' hν' y hy

/-- Finite segment decomposition of a linear order `Y` relative to a finite subset `F`:
returns the strictly sorted list `νs` of elements of `F` and a list `Ds` of `νs.length + 1`
segments covering `Y \ F` with `D₀ < {ν₁} < D₁ < ... < {νₚ} < Dₚ`. -/
theorem beta_finite_cut_decomposition {Y : Type*} [LinearOrder Y] (F : Finset Y) :
    ∃ (νs : List Y) (Ds : List (Set Y)),
      νs.Pairwise (· < ·) ∧
      (∀ y, y ∈ νs ↔ y ∈ F) ∧
      Ds.length = νs.length + 1 ∧
      ((⋃ D ∈ Ds, D) ∪ (F : Set Y) = Set.univ) ∧
      (∀ (i : Fin Ds.length) (ν : Y), ν ∈ F → ν ∉ Ds[i.1]) ∧
      (∀ i j : Fin Ds.length, i < j → ∀ x ∈ Ds[i.1], ∀ y ∈ Ds[j.1], x < y) ∧
      (∀ (i : Fin Ds.length) (j : Fin νs.length), i.1 ≤ j.1 → ∀ x ∈ Ds[i.1], x < νs[j.1]) ∧
      (∀ (j : Fin νs.length) (i : Fin Ds.length), j.1 < i.1 → ∀ y ∈ Ds[i.1], νs[j.1] < y) := by
  let νs : List Y := F.sort (· ≤ ·)
  let Ds : List (Set Y) := cutSegments νs Set.univ
  have hsorted_le : νs.Pairwise (· ≤ ·) := F.pairwise_sort (· ≤ ·)
  have hnodup : νs.Nodup := F.sort_nodup (· ≤ ·)
  have hpw : νs.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsorted_le ⊢
    intro i j hi hj hij
    have hle := hsorted_le i j hi hj hij
    have hne : νs[i] ≠ νs[j] := hnodup.getElem_inj_iff.ne.mpr hij.ne
    exact lt_of_le_of_ne hle hne
  have hmem : ∀ y, y ∈ νs ↔ y ∈ F := fun y ↦ F.mem_sort (· ≤ ·)
  have hlen : Ds.length = νs.length + 1 := cutSegments_length νs Set.univ
  have hlt_seg : ∀ (i : Fin Ds.length) (j : Fin νs.length),
      i.1 ≤ j.1 → ∀ x ∈ Ds[i.1], x < νs[j.1] := by
    intro i j hij x hx
    have hi_lt : i.1 < νs.length := Nat.lt_of_le_of_lt hij j.2
    have hxi : x < νs[i.1] := cutSegments_lt_of_lt νs Set.univ ⟨i.1, hi_lt⟩ i.2 x hx
    rcases hij.eq_or_lt with heq | hlt
    · have : i.1 = j.1 := heq
      simpa [this] using hxi
    · exact hxi.trans ((List.pairwise_iff_getElem.mp hpw) i.1 j.1 hi_lt j.2 hlt)
  have hgt_seg : ∀ (j : Fin νs.length) (i : Fin Ds.length),
      j.1 < i.1 → ∀ y ∈ Ds[i.1], νs[j.1] < y := by
    intro j i hji y hy
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hji
    have hi_eq : i.1 = (j.1 + m) + 1 := by omega
    have hi_succ : (j.1 + m) + 1 < Ds.length := hi_eq ▸ i.2
    have hm_len : j.1 + m < νs.length := by
      have := hlen
      omega
    have hy' : y ∈ Ds[(j.1 + m) + 1] := by
      convert hy using 2
      exact hi_eq.symm
    have hlt_y : νs[j.1 + m] < y :=
      cutSegments_gt_of_pos νs Set.univ (j.1 + m) hi_succ hm_len y hy'
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa using hlt_y
    · have hj_lt : j.1 < j.1 + m := by omega
      exact ((List.pairwise_iff_getElem.mp hpw) j.1 (j.1 + m) j.2 hm_len hj_lt).trans hlt_y
  have hcov : (⋃ D ∈ Ds, D) ∪ (F : Set Y) = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hyF : y ∈ F
    · exact Or.inr hyF
    · have hyν : y ∉ νs := fun h ↦ hyF ((hmem y).mp h)
      obtain ⟨i, hi⟩ := cutSegments_cover νs Set.univ y trivial hyν
      exact Or.inl ⟨Ds[i.1], List.getElem_mem i.2, hi⟩
  have hdisjF : ∀ (i : Fin Ds.length) (ν : Y), ν ∈ F → ν ∉ Ds[i.1] := by
    intro i ν hνF hνD
    obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem ((hmem ν).mpr hνF)
    rcases le_or_gt i.1 j with hij | hji
    · have hlt := hlt_seg i ⟨j, hj_len⟩ hij ν hνD
      exact (hj_eq ▸ hlt).false
    · have hgt := hgt_seg ⟨j, hj_len⟩ i hji ν hνD
      exact (hj_eq ▸ hgt).false
  have hseg_ord : ∀ i j : Fin Ds.length, i < j → ∀ x ∈ Ds[i.1], ∀ y ∈ Ds[j.1], x < y := by
    intro i j hij x hx y hy
    have hi_len : i.1 < νs.length := by
      have : i.1 < j.1 := hij
      omega
    have hxν : x < νs[i.1] := hlt_seg i ⟨i.1, hi_len⟩ le_rfl x hx
    have hνy : νs[i.1] < y := hgt_seg ⟨i.1, hi_len⟩ j hij y hy
    exact hxν.trans hνy
  exact ⟨νs, Ds, hpw, hmem, hlen, hcov, hdisjF, hseg_ord, hlt_seg, hgt_seg⟩

/-- Folding Erdős–Milner Claim `(9)` over a list of subsets `L : List (Set Y)` preserves order
type `≥ α` of `A` while uniformly guaranteeing `typeLT Z ≤ typeLT (monoTargetSet c α Z AA x)`
for every `Z ∈ L`. -/
private lemma fold_claim9_pieces {X : Type u} {Y : Type*}
    [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
    {α γ : Ordinal.{u}} {k : ℕ} {c : {s : Finset X // s.card = 2} → Fin 2}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (hno0 : ¬ ∃ U : Finset X, U.card = 2 * k ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ U → c s = 0)
    (hno1 : ¬ ∃ H : Set X, typeLT H = γ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    {AA : Y → Set X} (hAA : ∀ ν : Y, α ≤ typeLT (AA ν)) :
    ∀ (L : List (Set Y)) (A : Set X), α ≤ typeLT A →
      α ≤ typeLT {x ∈ A | ∀ Z ∈ L, typeLT Z ≤ typeLT (monoTargetSet c α Z AA x)}
  | [], A, hA => by
    have hEq : {x ∈ A | ∀ Z ∈ ([] : List (Set Y)),
        typeLT Z ≤ typeLT (monoTargetSet c α Z AA x)} = A := by
      ext x
      simp
    rwa [hEq]
  | Z₀ :: L', A, hA => by
    let A₁ : Set X := {x ∈ A | typeLT Z₀ ≤ typeLT (monoTargetSet c α Z₀ AA x)}
    have hA₁ : α ≤ typeLT A₁ :=
      claim9 hpart hα hα1 hno0 hno1 hA (fun ν _ ↦ hAA ν)
    have hrec := fold_claim9_pieces hpart hα hα1 hno0 hno1 hAA L' A₁ hA₁
    refine hrec.trans (typeLT_subset_le fun x hx ↦ ?_)
    refine ⟨hx.1.1, fun Z hZ ↦ ?_⟩
    rw [List.mem_cons] at hZ
    rcases hZ with rfl | hZ
    · exact hx.1.2
    · exact hx.2 Z hZ

/-- Given `α → (k, γ)^2` with `α > 1` additively indecomposable, if a $2$-coloring `c` on a
well-ordered type `X` has neither a $0$-monochromatic $(2k)$-element `Finset` nor a
$1$-monochromatic subset of order type `γ`, then for any finite subset `F : Finset Y` of a
well-ordered type `Y`, `A : Set X` with `tp A ≥ α`, and family `AA : Y → Set X` with
`tp (AA ν) ≥ α` for all `ν : Y`, there exist `x₀ ∈ A` and a strictly monotone self-map `g : Y → Y`
fixing `F` pointwise such that `α ≤ tp (monoNbr c 1 x₀ ∩ AA (g ν))` for every `ν : Y`. -/
theorem claim10_good_point_and_mono_map {X Y : Type u}
    [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
    {α γ : Ordinal.{u}} {k : ℕ} {c : {s : Finset X // s.card = 2} → Fin 2}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (hno0 : ¬ ∃ U : Finset X, U.card = 2 * k ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ U → c s = 0)
    (hno1 : ¬ ∃ H : Set X, typeLT H = γ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    (F : Finset Y) {A : Set X} (hA : α ≤ typeLT A)
    {AA : Y → Set X} (hAA : ∀ ν : Y, α ≤ typeLT (AA ν)) :
    ∃ x₀ ∈ A, ∃ g : Y → Y, StrictMono g ∧ (∀ ν ∈ F, g ν = ν) ∧
      (∀ ν : Y, α ≤ typeLT (monoNbr c 1 x₀ ∩ AA (g ν) : Set X)) := by
  classical
  obtain ⟨νs, Ds, _, hνs_mem, _, hcov, hdisjF, hseg_ord, hlt_seg, hgt_seg⟩ :=
    beta_finite_cut_decomposition F
  let L : List (Set Y) := (νs.map fun ν ↦ ({ν} : Set Y)) ++ Ds
  let Bfinal : Set X := {x ∈ A | ∀ Z ∈ L, typeLT Z ≤ typeLT (monoTargetSet c α Z AA x)}
  have hBfinal : α ≤ typeLT Bfinal :=
    fold_claim9_pieces hpart hα hα1 hno0 hno1 hAA L A hA
  have hB_pos : 0 < typeLT Bfinal := (zero_lt_one.trans hα1).trans_le hBfinal
  rw [pos_iff_ne_zero, ne_eq, type_eq_zero_iff_isEmpty, Set.isEmpty_coe_sort] at hB_pos
  obtain ⟨x₀, hx₀B⟩ := Set.nonempty_iff_ne_empty.mpr hB_pos
  have hx₀A : x₀ ∈ A := hx₀B.1
  have hx₀L : ∀ Z ∈ L, typeLT Z ≤ typeLT (monoTargetSet c α Z AA x₀) := hx₀B.2
  have hF_good : ∀ ν ∈ F, α ≤ typeLT (monoNbr c 1 x₀ ∩ AA ν : Set X) := by
    intro ν hνF
    have hmemL : ({ν} : Set Y) ∈ L :=
      List.mem_append_left Ds (List.mem_map.mpr ⟨ν, (hνs_mem ν).mpr hνF, rfl⟩)
    have hle := hx₀L ({ν} : Set Y) hmemL
    have hpos : (0 : Ordinal.{u}) < typeLT (monoTargetSet c α ({ν} : Set Y) AA x₀) := by
      have h1 : (0 : Ordinal.{u}) < typeLT ({ν} : Set Y) := by
        rw [type_eq_one_of_unique]
        exact zero_lt_one
      exact h1.trans_le hle
    rw [pos_iff_ne_zero, ne_eq, type_eq_zero_iff_isEmpty, Set.isEmpty_coe_sort] at hpos
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hpos
    have hw' := mem_monoTargetSet_iff.mp hw
    have hw_eq : w = ν := Set.mem_singleton_iff.mp hw'.1
    exact hw_eq ▸ hw'.2
  let G : Fin Ds.length → Set Y := fun i ↦ monoTargetSet c α Ds[i.1] AA x₀
  have hG_iso : ∀ i : Fin Ds.length, Nonempty (↥Ds[i.1] ≃o ↥(G i)) := by
    intro i
    have hmemL : Ds[i.1] ∈ L := List.mem_append_right _ (List.getElem_mem i.2)
    have hge : typeLT Ds[i.1] ≤ typeLT (G i) := hx₀L Ds[i.1] hmemL
    have hle : typeLT (G i) ≤ typeLT Ds[i.1] :=
      typeLT_subset_le fun _ h ↦ (mem_monoTargetSet_iff.mp h).1
    have htp : typeLT (↥Ds[i.1]) = typeLT (↥(G i)) := le_antisymm hge hle
    obtain ⟨f⟩ := type_eq.mp htp
    exact ⟨OrderIso.ofRelIsoLT f⟩
  let e : ∀ i : Fin Ds.length, ↥Ds[i.1] ≃o ↥(G i) := fun i ↦ Classical.choice (hG_iso i)
  let g : Y → Y := fun y ↦
    if h : ∃ i : Fin Ds.length, y ∈ Ds[i.1] then
      (e h.choose ⟨y, h.choose_spec⟩).1
    else y
  have hchoose_eq : ∀ {y : Y} (hex : ∃ j : Fin Ds.length, y ∈ Ds[j.1]) {i : Fin Ds.length},
      y ∈ Ds[i.1] → hex.choose = i := by
    intro y hex i hyD
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hseg_ord hex.choose i hlt y hex.choose_spec y hyD).false
    · exact (hseg_ord i hex.choose hgt y hyD y hex.choose_spec).false
  have hmem_seg : ∀ {y : Y}, y ∉ F → ∃ i : Fin Ds.length, y ∈ Ds[i.1] := by
    intro y hyF
    have hmemU : y ∈ (⋃ D ∈ Ds, D) ∪ (F : Set Y) := hcov.symm ▸ Set.mem_univ y
    have hyDs : y ∈ ⋃ D ∈ Ds, D := hmemU.resolve_right hyF
    rw [Set.mem_iUnion₂] at hyDs
    obtain ⟨D, hD, hyD⟩ := hyDs
    obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hD
    exact ⟨⟨i, hi_len⟩, hi_eq ▸ hyD⟩
  have hg_fix : ∀ ν ∈ F, g ν = ν := by
    intro ν hνF
    have hnot : ¬ ∃ i : Fin Ds.length, ν ∈ Ds[i.1] := fun ⟨i, hi⟩ ↦ hdisjF i ν hνF hi
    simp [g, hnot]
  have hg_mem_seg : ∀ {y : Y} {i : Fin Ds.length}, y ∈ Ds[i.1] → g y ∈ G i := by
    intro y i hyD
    have hex : ∃ j : Fin Ds.length, y ∈ Ds[j.1] := ⟨i, hyD⟩
    have hj_eq : hex.choose = i := hchoose_eq hex hyD
    simp only [g, hex, ↓reduceDIte]
    have hmemG : (e hex.choose ⟨y, hex.choose_spec⟩).1 ∈ G hex.choose :=
      (e hex.choose ⟨y, hex.choose_spec⟩).2
    exact (congrArg G hj_eq) ▸ hmemG
  have hg_good : ∀ ν : Y, α ≤ typeLT (monoNbr c 1 x₀ ∩ AA (g ν) : Set X) := by
    intro ν
    by_cases hνF : ν ∈ F
    · rw [hg_fix ν hνF]
      exact hF_good ν hνF
    · obtain ⟨i, hνDi⟩ := hmem_seg hνF
      exact (mem_monoTargetSet_iff.mp (hg_mem_seg hνDi)).2
  have hg_mono : StrictMono g := by
    intro y₁ y₂ hy
    by_cases h1 : y₁ ∈ F <;> by_cases h2 : y₂ ∈ F
    · rwa [hg_fix y₁ h1, hg_fix y₂ h2]
    · obtain ⟨i₂, hy₂D⟩ := hmem_seg h2
      obtain ⟨j₁, hj₁_len, hj₁_eq⟩ := List.getElem_of_mem ((hνs_mem y₁).mpr h1)
      have hj₁_lt : j₁ < i₂.1 := by
        by_contra! hi₂_le
        have hlt := hlt_seg i₂ ⟨j₁, hj₁_len⟩ hi₂_le y₂ hy₂D
        rw [hj₁_eq] at hlt
        exact hy.not_gt hlt
      have hgy₂D : g y₂ ∈ Ds[i₂.1] := (mem_monoTargetSet_iff.mp (hg_mem_seg hy₂D)).1
      rw [hg_fix y₁ h1, ← hj₁_eq]
      exact hgt_seg ⟨j₁, hj₁_len⟩ i₂ hj₁_lt (g y₂) hgy₂D
    · obtain ⟨i₁, hy₁D⟩ := hmem_seg h1
      obtain ⟨j₂, hj₂_len, hj₂_eq⟩ := List.getElem_of_mem ((hνs_mem y₂).mpr h2)
      have hi₁_le : i₁.1 ≤ j₂ := by
        by_contra! hj₂_lt
        have hgt := hgt_seg ⟨j₂, hj₂_len⟩ i₁ hj₂_lt y₁ hy₁D
        rw [hj₂_eq] at hgt
        exact hy.not_gt hgt
      have hgy₁D : g y₁ ∈ Ds[i₁.1] := (mem_monoTargetSet_iff.mp (hg_mem_seg hy₁D)).1
      rw [hg_fix y₂ h2, ← hj₂_eq]
      exact hlt_seg i₁ ⟨j₂, hj₂_len⟩ hi₁_le (g y₁) hgy₁D
    · obtain ⟨i₁, hy₁Di⟩ := hmem_seg h1
      obtain ⟨i₂, hy₂Di⟩ := hmem_seg h2
      have hle_idx : i₁ ≤ i₂ := by
        by_contra! hgt_idx
        exact hy.not_gt (hseg_ord i₂ i₁ hgt_idx y₂ hy₂Di y₁ hy₁Di)
      rcases hle_idx.eq_or_lt with rfl | hlt_idx
      · have hex₁ : ∃ i : Fin Ds.length, y₁ ∈ Ds[i.1] := ⟨i₁, hy₁Di⟩
        have hex₂ : ∃ i : Fin Ds.length, y₂ ∈ Ds[i.1] := ⟨i₁, hy₂Di⟩
        have heq₁ : hex₁.choose = i₁ := hchoose_eq hex₁ hy₁Di
        have heq₂ : hex₂.choose = i₁ := hchoose_eq hex₂ hy₂Di
        dsimp only [g]
        simp only [hex₁, hex₂, ↓reduceDIte]
        have hfun : ∀ i j : Fin Ds.length, i = j → ∀ (a : ↥Ds[i.1]) (b : ↥Ds[j.1]),
            a.1 < b.1 → (e i a).1 < (e j b).1 := by
          intro i j hij a b hab
          subst hij
          exact (e i).lt_iff_lt.mpr hab
        exact hfun hex₁.choose hex₂.choose (heq₁.trans heq₂.symm)
          ⟨y₁, hex₁.choose_spec⟩ ⟨y₂, hex₂.choose_spec⟩ hy
      · have hgy₁D : g y₁ ∈ Ds[i₁.1] := (mem_monoTargetSet_iff.mp (hg_mem_seg hy₁Di)).1
        have hgy₂D : g y₂ ∈ Ds[i₂.1] := (mem_monoTargetSet_iff.mp (hg_mem_seg hy₂Di)).1
        exact hseg_ord i₁ i₂ hlt_idx (g y₁) hgy₁D (g y₂) hgy₂D
  exact ⟨x₀, hx₀A, g, hg_mono, hg_fix, hg_good⟩

end FiniteCuts

end Papers.arxiv_2104_11613
