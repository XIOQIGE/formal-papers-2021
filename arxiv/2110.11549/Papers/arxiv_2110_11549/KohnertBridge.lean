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

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.Combinatorics.KeyPolynomial.Demazure
public import PaperLib.Combinatorics.KeyPolynomial.Kohnert
public import PaperLib.Combinatorics.KeyPolynomial.KohnertTheorem
public import Papers.arxiv_2110_11549.Identities

import PaperLib.Combinatorics.KeyPolynomial.KohnertPlacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Key-Polynomial Newton Polytopes, Greedy Kohnert Placements, and Saturated Newton Polytopes

Formalization of Lemma 3.1 (`Lemma \ref{guodu}`), the greedy right-to-left Kohnert placement
algorithm (`main.tex:517-680`), the saturated Newton polytope property of
$\kappa_{t \mathbb{I}(S)}$, and run-block boundary counts (`main.tex:682-736`) for Neil J. Y. Fan
and Yao Li, *On the Ehrhart Polynomial of Schubert Matroids* (`arXiv:2110.11549`).

## Main declarations

- **Lemma 3.1 (`Lemma \ref{guodu}`)**: `newtonPolytope_keyPolynomial_schubertInd`.
- **Kohnert row-weight dominance & SNP**: `IsSchubertKohnertWeight`,
  `isSchubertKohnertWeight_of_mem_kohnertDiagrams`,
  `exists_kohnertDiagram_of_isSchubertKohnertWeight`, `exists_kohnertDiagram_schubertInd_iff`,
  `saturated_newtonPolytope_keyPolynomial_schubertInd`,
  `ehrhartCount_schubertMatroid_eq_card_weights`.
- **Run-block boundary counts**: `exists_block_of_lt_blocksLen`, `blockEnd_le_blocksLen`,
  `blockEnd_mono`, `mem_blocksSet_iff_of_blockEnd`, `card_blocksSet_filter_lt_blockEnd`,
  `card_blocksSet`.

## Source correspondence & errata

In `main.tex`: Section 3 (`main.tex:492-536, 616-736`).
Source discrepancies: None.
-/

public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2110_11549

/-! ### 1. Lemma 3.1: Dilated Schubert Base Polytopes as Key-Polynomial Newton Polytopes -/

section Lemma31

private lemma mem_support_keyPolynomial_real_iff {n : ℕ} (α : Fin n → ℕ) (u : Fin n →₀ ℕ) :
    u ∈ (KeyPolynomial.keyPolynomial ℝ α).support ↔
      ∃ D ∈ KeyPolynomial.kohnertDiagrams α,
        KeyPolynomial.compToFinsupp (KeyPolynomial.diagramRowWeight D) = u := by
  let β : Fin n → ℕ := fun i ↦ u i
  have hu : KeyPolynomial.compToFinsupp β = u := by ext i; simp [β]
  rw [← hu, MvPolynomial.mem_support_iff, KeyPolynomial.coeff_keyPolynomial_eq_card_kohnertDiagrams]
  simp only [ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    not_forall, Classical.not_not, KeyPolynomial.compToFinsupp_eq_iff]
  exact ⟨fun ⟨D, hD, h⟩ ↦ ⟨D, hD, h⟩, fun ⟨D, hD, h⟩ ↦ ⟨D, hD, h⟩⟩

private lemma galeLe_image_of_injOn_of_le {n : ℕ} (S : Finset (Fin n)) {f : Fin n → Fin n}
    (hinj : Set.InjOn f (S : Set (Fin n))) (hle : ∀ r ∈ S, f r ≤ r) :
    (S.image f).GaleLe S := by
  rw [Finset.galeLe_iff_card_filter_le]
  refine ⟨Finset.card_image_of_injOn hinj, fun x ↦ ?_⟩
  have hsub : (S.filter (· ≤ x)).image f ⊆ (S.image f).filter (· ≤ x) := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
    obtain ⟨hrS, hrx⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hrS, (hle r hrS).trans hrx⟩
  calc (S.filter (· ≤ x)).card
      = ((S.filter (· ≤ x)).image f).card := (Finset.card_image_of_injOn
        (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S)))).symm
    _ ≤ ((S.image f).filter (· ≤ x)).card := Finset.card_le_card hsub

private lemma colSet_galeLe_of_kohnertPlacement {n t : ℕ} (S : Finset (Fin n))
    {D : KeyPolynomial.Diagram n} {P : Fin n → ℕ → Fin n}
    (hP : KeyPolynomial.IsKohnertPlacement (fun i ↦ t * schubertInd S i) D P)
    {c : ℕ} (hc : c < t) :
    (KeyPolynomial.diagramColSet D c).GaleLe S := by
  obtain ⟨hmem, hsurj, hinj, hup, _⟩ := (KeyPolynomial.isKohnertPlacement_def _ _ _).mp hP
  have hcol : KeyPolynomial.diagramColSet D c = S.image (fun r ↦ P r c) := by
    ext s; rw [KeyPolynomial.mem_diagramColSet_iff, Finset.mem_image]
    refine ⟨fun hsD ↦ ?_, fun ⟨r, hrS, h⟩ ↦ h ▸ hmem r c (by simp [schubertInd_apply, hrS, hc])⟩
    obtain ⟨r, hr_lt, hPeq⟩ := hsurj (s, c) hsD
    simp only [schubertInd_apply] at hr_lt
    exact ⟨r, by by_contra hrn; simp [hrn] at hr_lt, hPeq⟩
  rw [hcol]
  exact galeLe_image_of_injOn_of_le S
    (fun r₁ hr₁ r₂ hr₂ heq ↦ hinj c r₁ r₂
      (by simp [schubertInd_apply, Finset.mem_coe.mp hr₁, hc])
      (by simp [schubertInd_apply, Finset.mem_coe.mp hr₂, hc]) heq)
    (fun r hr ↦ hup r c (by simp [schubertInd_apply, hr, hc]))

private lemma exponentCast_diagramRowWeight_mem_smul_basePolytope {n t : ℕ} (ht : 1 ≤ t)
    (S : Finset (Fin n)) {D : KeyPolynomial.Diagram n}
    (hD : D ∈ KeyPolynomial.kohnertDiagrams (fun i ↦ t * schubertInd S i)) :
    MvPolynomial.exponentCast (KeyPolynomial.compToFinsupp (KeyPolynomial.diagramRowWeight D)) ∈
      (t : ℝ) • (schubertMatroid S).basePolytope := by
  obtain ⟨P, hP⟩ := KeyPolynomial.mem_kohnertDiagrams_iff_exists_placement.mp hD
  have hmax : ∀ p ∈ D, p.2 < t := fun p hp ↦ by
    obtain ⟨r, hr, _⟩ := (KeyPolynomial.isKohnertPlacement_def _ _ _).mp hP |>.2.1 p hp
    simp only [schubertInd_apply] at hr; by_cases hrS : r ∈ S <;> simp_all
  have hsum_vec :
      MvPolynomial.exponentCast (KeyPolynomial.compToFinsupp (KeyPolynomial.diagramRowWeight D)) =
        ∑ c ∈ Finset.range t,
          Matroid.baseIndicator (KeyPolynomial.diagramColSet D c : Set (Fin n)) := by
    ext i
    simp only [MvPolynomial.exponentCast_apply, KeyPolynomial.compToFinsupp_apply,
      Finset.sum_apply, ← KeyPolynomial.card_diagramRowSet]
    have hset : KeyPolynomial.diagramRowSet D i =
        (Finset.range t).filter (fun c ↦ i ∈ KeyPolynomial.diagramColSet D c) := by
      ext c; simp only [KeyPolynomial.mem_diagramRowSet_iff, Finset.mem_filter, Finset.mem_range,
        KeyPolynomial.mem_diagramColSet_iff]
      exact ⟨fun h ↦ ⟨hmax (i, c) h, h⟩, And.right⟩
    rw [hset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by
      by_cases hic : i ∈ KeyPolynomial.diagramColSet D c <;> simp [hic]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let y : Fin n → ℝ := ∑ c ∈ Finset.range t, (t : ℝ)⁻¹ •
    Matroid.baseIndicator (KeyPolynomial.diagramColSet D c : Set (Fin n))
  refine ⟨y, (Matroid.convex_basePolytope (schubertMatroid S)).sum_mem
    (fun _ _ ↦ inv_nonneg.mpr ht_pos.le)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ ht_pos.ne'])
    (fun c hc ↦ Matroid.baseIndicator_mem_basePolytope ((schubertMatroid_isBase_iff S _).mpr
      (colSet_galeLe_of_kohnertPlacement S hP (Finset.mem_range.mp hc)))), ?_⟩
  rw [hsum_vec]; dsimp only [y]
  rw [← Finset.smul_sum, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]

private lemma smul_indicator_mem_newtonPolytope_keyPolynomial {n t : ℕ}
    (S Bf : Finset (Fin n)) (hBf : Bf.GaleLe S) :
    (t : ℝ) • Set.indicator (Bf : Set (Fin n)) (1 : Fin n → ℝ) ∈
      (KeyPolynomial.keyPolynomial ℝ (fun i ↦ t * schubertInd S i)).newtonPolytope := by
  let α : Fin n → ℕ := fun i ↦ t * schubertInd S i
  have hcard : Bf.card = S.card := (Finset.galeLe_iff_card_filter_le Bf S).mp hBf |>.1
  have hord := (Finset.galeLe_iff_orderEmbOfFin hcard rfl).mp hBf
  let φ : S ≃o Bf := (S.orderIsoOfFin rfl).symm.trans (Bf.orderIsoOfFin hcard)
  have hφ_le : ∀ r : S, (φ r).1 ≤ r.1 := fun r ↦ by
    let j : Fin S.card := (S.orderIsoOfFin rfl).symm r
    have hjS : S.orderEmbOfFin rfl j = r.1 := by
      change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm r)).1 = r.1; simp
    exact hjS ▸ hord j
  let DB : KeyPolynomial.Diagram n := Bf ×ˢ Finset.range t
  let P : Fin n → ℕ → Fin n := fun r _ ↦ if hr : r ∈ S then (φ ⟨r, hr⟩).1 else r
  have hPl : KeyPolynomial.IsKohnertPlacement α DB P := by
    rw [KeyPolynomial.isKohnertPlacement_def]
    refine ⟨fun r c hc ↦ ?_, fun p hp ↦ ?_, fun c r₁ r₂ hc₁ hc₂ heq ↦ ?_,
      fun r c hc ↦ ?_, fun _ _ _ ↦ le_rfl⟩
    · simp only [α, schubertInd_apply] at hc
      have hrS : r ∈ S := by by_contra h; simp [h] at hc
      simp only [P, hrS, ↓reduceDIte, DB, Finset.mem_product, Finset.mem_range]
      exact ⟨(φ ⟨r, hrS⟩).2, by simpa [hrS] using hc⟩
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      let r := φ.symm ⟨p.1, hp1⟩
      exact ⟨r.1, by simp [α, schubertInd_apply, r.2, Finset.mem_range.mp hp2], by simp [P, r.2, r]⟩
    · simp only [α, schubertInd_apply] at hc₁ hc₂
      have hr₁ : r₁ ∈ S := by by_contra h; simp [h] at hc₁
      have hr₂ : r₂ ∈ S := by by_contra h; simp [h] at hc₂
      simp only [P, hr₁, hr₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (φ.injective (Subtype.ext heq))
    · simp only [α, schubertInd_apply] at hc
      have hrS : r ∈ S := by by_contra h; simp [h] at hc
      simp only [P, hrS, ↓reduceDIte]; exact hφ_le ⟨r, hrS⟩
  have hDB : DB ∈ KeyPolynomial.kohnertDiagrams α :=
    KeyPolynomial.mem_kohnertDiagrams_iff_exists_placement.mpr ⟨P, hPl⟩
  have hexp_mem := MvPolynomial.exponentCast_mem_newtonPolytope
    ((mem_support_keyPolynomial_real_iff α _).mpr ⟨DB, hDB, rfl⟩)
  have hexp_eq :
      MvPolynomial.exponentCast (KeyPolynomial.compToFinsupp (KeyPolynomial.diagramRowWeight DB)) =
        (t : ℝ) • Set.indicator (Bf : Set (Fin n)) (1 : Fin n → ℝ) := by
    ext i
    simp only [MvPolynomial.exponentCast_apply, KeyPolynomial.compToFinsupp_apply,
      ← KeyPolynomial.card_diagramRowSet, Pi.smul_apply, smul_eq_mul]
    have hrow : KeyPolynomial.diagramRowSet DB i = if i ∈ Bf then Finset.range t else ∅ := by
      ext c; by_cases hi : i ∈ Bf <;> simp [DB, hi, KeyPolynomial.mem_diagramRowSet_iff]
    rw [hrow]; by_cases hi : i ∈ Bf <;> simp [hi]
  rwa [hexp_eq] at hexp_mem

/-- **Lemma 3.1** (`Lemma \ref{guodu}`, `main.tex:492-496`): for `1 ≤ t` and `S : Finset (Fin n)`,
$\mathrm{Newt}(\kappa_{t \mathbb{I}(S)}) = t \mathcal{P}(\mathrm{SM}_n(S))$. -/
theorem newtonPolytope_keyPolynomial_schubertInd {n t : ℕ} (ht : 1 ≤ t) (S : Finset (Fin n)) :
    (KeyPolynomial.keyPolynomial ℝ (fun i ↦ t * schubertInd S i)).newtonPolytope =
      (t : ℝ) • (schubertMatroid S).basePolytope := by
  let α : Fin n → ℕ := fun i ↦ t * schubertInd S i
  refine Set.Subset.antisymm ?_ ?_
  · rw [MvPolynomial.newtonPolytope_def]
    refine convexHull_min ?_ ((Matroid.convex_basePolytope (schubertMatroid S)).smul (t : ℝ))
    rintro x ⟨u, hu, rfl⟩
    obtain ⟨D, hD, rfl⟩ := (mem_support_keyPolynomial_real_iff α u).mp hu
    exact exponentCast_diagramRowWeight_mem_smul_basePolytope ht S hD
  · rintro y ⟨x, hx, rfl⟩
    have hconv : Convex ℝ {w : Fin n → ℝ |
        (t : ℝ) • w ∈ (KeyPolynomial.keyPolynomial ℝ α).newtonPolytope} := by
      intro a ha b hb u v hu hv huv
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [smul_add, smul_comm (t : ℝ) u, smul_comm (t : ℝ) v]
      exact MvPolynomial.convex_newtonPolytope _ ha hb hu hv huv
    refine Matroid.basePolytope_mem_of_convex
      (fun w ↦ (t : ℝ) • w ∈ (KeyPolynomial.keyPolynomial ℝ α).newtonPolytope) ?_ hconv hx
    intro B hB; obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
    exact smul_indicator_mem_newtonPolytope_keyPolynomial S Bf
      ((schubertMatroid_isBase_iff S Bf).mp hB)

end Lemma31

/-! ### 2. Greedy Right-to-Left Kohnert Placement and Saturated Newton Polytopes -/

section GreedyKohnertAndSNP

/-- Dominance and capacity conditions characterizing the row-weight weak compositions
`β : Fin n → ℕ` of Kohnert diagrams of `t * schubertInd S` (`main.tex:518-536, 616-680`). -/
def IsSchubertKohnertWeight {n : ℕ} (S : Finset (Fin n)) (t : ℕ) (β : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, β i ≤ t) ∧ ∑ i : Fin n, β i = t * S.card ∧
    ∀ s : Fin n, t * (S.filter (· < s)).card ≤ ∑ i ∈ Finset.univ.filter (· < s), β i

theorem isSchubertKohnertWeight_def {n : ℕ} (S : Finset (Fin n)) (t : ℕ) (β : Fin n → ℕ) :
    IsSchubertKohnertWeight S t β ↔
      (∀ i : Fin n, β i ≤ t) ∧ ∑ i : Fin n, β i = t * S.card ∧
        ∀ s : Fin n, t * (S.filter (· < s)).card ≤ ∑ i ∈ Finset.univ.filter (· < s), β i := by
  simp only [IsSchubertKohnertWeight]

@[simp, grind =]
theorem isSchubertKohnertWeight_iff {n : ℕ} {S : Finset (Fin n)} {t : ℕ} {β : Fin n → ℕ} :
    IsSchubertKohnertWeight S t β ↔
      (∀ i : Fin n, β i ≤ t) ∧ ∑ i : Fin n, β i = t * S.card ∧
        ∀ s : Fin n, t * (S.filter (· < s)).card ≤ ∑ i ∈ Finset.univ.filter (· < s), β i :=
  isSchubertKohnertWeight_def S t β

instance instDecidableIsSchubertKohnertWeight {n : ℕ} (S : Finset (Fin n)) (t : ℕ)
    (β : Fin n → ℕ) : Decidable (IsSchubertKohnertWeight S t β) :=
  decidable_of_iff _ (isSchubertKohnertWeight_def S t β).symm

private lemma sum_schubertInd_mul {n : ℕ} (S : Finset (Fin n)) (t : ℕ) :
    ∑ i : Fin n, t * schubertInd S i = t * S.card := by
  rw [← Finset.mul_sum]; congr 1; simp [schubertInd_apply]

/-- Every Kohnert diagram of `t * schubertInd S` has row weight satisfying
`IsSchubertKohnertWeight S t` (`main.tex:518-536`). -/
theorem isSchubertKohnertWeight_of_mem_kohnertDiagrams {n t : ℕ} (S : Finset (Fin n))
    {D : KeyPolynomial.Diagram n}
    (hD : D ∈ KeyPolynomial.kohnertDiagrams (fun i ↦ t * schubertInd S i)) :
    IsSchubertKohnertWeight S t (KeyPolynomial.diagramRowWeight D) := by
  let α : Fin n → ℕ := fun i ↦ t * schubertInd S i
  have hreach := KeyPolynomial.mem_kohnertDiagrams_iff.mp hD
  have hsky_col : ∀ p ∈ KeyPolynomial.skylineDiagram α, p.2 < t := fun p hp ↦ by
    have hlt := KeyPolynomial.mem_skylineDiagram_prod_iff.mp hp
    simp only [α, schubertInd_apply] at hlt; by_cases hr : p.1 ∈ S <;> simp_all
  have hD_col := hreach.maxCol_le hsky_col
  have hsum : ∑ i : Fin n, KeyPolynomial.diagramRowWeight D i = t * S.card := by
    rw [KeyPolynomial.sum_diagramRowWeight, hreach.card_eq, KeyPolynomial.card_skylineDiagram]
    exact sum_schubertInd_mul S t
  refine ⟨fun i ↦ ?_, hsum, fun s ↦ ?_⟩
  · rw [← KeyPolynomial.card_diagramRowSet]
    exact (Finset.card_le_card fun c hc ↦ Finset.mem_range.mpr
      (hD_col (i, c) (KeyPolynomial.mem_diagramRowSet_iff.mp hc))).trans (by simp)
  · by_cases hs0 : s.1 = 0
    · rw [show S.filter (· < s) = ∅ by ext i; simp [Fin.lt_def, hs0]]; simp
    · let m : Fin n := ⟨s.1 - 1, by omega⟩
      have hdom := (KeyPolynomial.compDominates_def _ _).mp hreach.compDominates m
      rw [KeyPolynomial.diagramRowWeight_skylineDiagram] at hdom
      have hIic : Finset.univ.filter (· < s) = Finset.Iic m := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
          Fin.lt_def, Fin.le_iff_val_le_val, m]; omega
      have hα_sum : ∑ i ∈ Finset.Iic m, α i = t * (S.filter (· < s)).card := by
        have h1 : ∑ i ∈ Finset.Iic m, α i = t * ∑ i ∈ Finset.Iic m, (if i ∈ S then 1 else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [α, schubertInd_apply]
        rw [h1, Finset.sum_boole, Nat.cast_id]; congr 2; ext i
        simp only [Finset.mem_filter, Finset.mem_Iic, Fin.lt_def, Fin.le_iff_val_le_val, m]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩⟩
      rwa [hIic, ← hα_sum]

private def labelFilter {n : ℕ} (β : Fin n → ℕ) (p : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun s : Fin n ↦ p < ∑ i ∈ Finset.univ.filter (· ≤ s), β i

private lemma labelFilter_nonempty {n : ℕ} {β : Fin n → ℕ} {p : ℕ} (hp : p < ∑ i : Fin n, β i) :
    (labelFilter β p).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hp
  · let last : Fin n := ⟨n - 1, by omega⟩
    refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [Finset.filter_eq_self.mpr fun i _ ↦
      Fin.le_iff_val_le_val.mpr (by dsimp only [last]; have := i.isLt; omega)]

private def labelOfIdx {n : ℕ} (β : Fin n → ℕ) (p : ℕ) (hp : p < ∑ i : Fin n, β i) : Fin n :=
  (labelFilter β p).min' (labelFilter_nonempty hp)

private lemma labelOfIdx_bounds {n : ℕ} {β : Fin n → ℕ} {p : ℕ} (hp : p < ∑ i : Fin n, β i) :
    ∑ i ∈ Finset.univ.filter (· < labelOfIdx β p hp), β i ≤ p ∧
      p < ∑ i ∈ Finset.univ.filter (· ≤ labelOfIdx β p hp), β i := by
  set s := labelOfIdx β p hp
  refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem _ (labelFilter_nonempty hp))).2⟩
  by_cases hs0 : s.1 = 0
  · rw [show Finset.univ.filter (· < s) = ∅ by ext i; simp [Fin.lt_def, hs0]]; simp
  · let s' : Fin n := ⟨s.1 - 1, by omega⟩
    have hs'_not : s' ∉ labelFilter β p := fun hmem ↦ by
      have : s.1 ≤ s'.1 := Fin.le_iff_val_le_val.mp (Finset.min'_le _ s' hmem)
      dsimp only [s'] at this; omega
    simp only [labelFilter, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs'_not
    rwa [show Finset.univ.filter (· < s) = Finset.univ.filter (· ≤ s') by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.le_iff_val_le_val, s']; omega]

private lemma labelOfIdx_eq_iff {n : ℕ} {β : Fin n → ℕ} {p : ℕ} (hp : p < ∑ i : Fin n, β i)
    (q : Fin n) :
    labelOfIdx β p hp = q ↔ ∑ i ∈ Finset.univ.filter (· < q), β i ≤ p ∧
      p < ∑ i ∈ Finset.univ.filter (· ≤ q), β i := by
  refine ⟨fun h ↦ h ▸ labelOfIdx_bounds hp, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  obtain ⟨hlo_s, hhi_s⟩ := labelOfIdx_bounds hp
  set s := labelOfIdx β p hp
  rcases lt_trichotomy s q with hsq | hsq | hqs
  · have := Finset.sum_le_sum_of_subset (f := β) (s := Finset.univ.filter (· ≤ s))
      (t := Finset.univ.filter (· < q)) fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hsq⟩
    omega
  · exact hsq
  · have := Finset.sum_le_sum_of_subset (f := β) (s := Finset.univ.filter (· ≤ q))
      (t := Finset.univ.filter (· < s)) fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hqs⟩
    omega

private lemma labelOfIdx_mono {n : ℕ} {β : Fin n → ℕ} {p₁ p₂ : ℕ}
    (hp₁ : p₁ < ∑ i : Fin n, β i) (hp₂ : p₂ < ∑ i : Fin n, β i) (h12 : p₁ ≤ p₂) :
    labelOfIdx β p₁ hp₁ ≤ labelOfIdx β p₂ hp₂ :=
  Finset.min'_le (labelFilter β p₁) (labelOfIdx β p₂ hp₂)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt h12 (labelOfIdx_bounds hp₂).2⟩)

private def cellIdx {n : ℕ} (S : Finset (Fin n)) (t : ℕ) (r : Fin n) (c : ℕ) : ℕ :=
  t * (S.filter (· < r)).card + (t - 1 - c)

private lemma card_filter_lt_succ_le {n : ℕ} {S : Finset (Fin n)} {r₁ r₂ : Fin n}
    (hr₁ : r₁ ∈ S) (hlt : r₁ < r₂) :
    (S.filter (· < r₁)).card + 1 ≤ (S.filter (· < r₂)).card := by
  rw [← Finset.card_insert_of_notMem (show r₁ ∉ S.filter (· < r₁) by simp)]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact Finset.mem_filter.mpr ⟨hr₁, hlt⟩
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1,
      (Finset.mem_filter.mp hx').2.trans hlt⟩

private lemma cellIdx_lt {n t : ℕ} {S : Finset (Fin n)} {r : Fin n} {c : ℕ}
    (hr : r ∈ S) (hc : c < t) :
    cellIdx S t r c < t * S.card := by
  have hcard : (S.filter (· < r)).card + 1 ≤ S.card := by
    rw [← Finset.card_insert_of_notMem (show r ∉ S.filter (· < r) by simp)]
    exact Finset.card_le_card fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hr)
      fun hx' ↦ (Finset.mem_filter.mp hx').1
  have hmul : t * (S.filter (· < r)).card + t ≤ t * S.card := by
    simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left t hcard
  dsimp only [cellIdx]; omega

private lemma cellIdx_injOn {n t : ℕ} (S : Finset (Fin n)) :
    Set.InjOn (fun p : Fin n × ℕ ↦ cellIdx S t p.1 p.2)
      ((KeyPolynomial.skylineDiagram (fun i ↦ t * schubertInd S i) : KeyPolynomial.Diagram n) :
        Set (Fin n × ℕ)) := by
  rintro ⟨r₁, c₁⟩ hp₁ ⟨r₂, c₂⟩ hp₂ heq
  have h₁ := KeyPolynomial.mem_skylineDiagram_iff.mp (Finset.mem_coe.mp hp₁)
  have h₂ := KeyPolynomial.mem_skylineDiagram_iff.mp (Finset.mem_coe.mp hp₂)
  simp only [schubertInd_apply] at h₁ h₂
  have hr₁ : r₁ ∈ S := by by_contra h; simp [h] at h₁
  have hr₂ : r₂ ∈ S := by by_contra h; simp [h] at h₂
  have hc₁ : c₁ < t := by simpa [hr₁] using h₁
  have hc₂ : c₂ < t := by simpa [hr₂] using h₂
  dsimp only [cellIdx] at heq
  have hr_eq : r₁ = r₂ := by
    rcases lt_trichotomy r₁ r₂ with hlt | h | hgt
    · have : t * (S.filter (· < r₁)).card + t ≤ t * (S.filter (· < r₂)).card := by
        simpa [Nat.mul_add, Nat.mul_one] using
          Nat.mul_le_mul_left t (card_filter_lt_succ_le hr₁ hlt)
      omega
    · exact h
    · have : t * (S.filter (· < r₂)).card + t ≤ t * (S.filter (· < r₁)).card := by
        simpa [Nat.mul_add, Nat.mul_one] using
          Nat.mul_le_mul_left t (card_filter_lt_succ_le hr₂ hgt)
      omega
  subst hr_eq; exact Prod.ext rfl (by omega)

/-- Greedy right-to-left Kohnert placement (`main.tex:616-680`): every weak composition `β`
satisfying `IsSchubertKohnertWeight S t β` is the row weight of a Kohnert diagram of
`t * schubertInd S`. -/
theorem exists_kohnertDiagram_of_isSchubertKohnertWeight {n t : ℕ} (S : Finset (Fin n))
    {β : Fin n → ℕ} (hβ : IsSchubertKohnertWeight S t β) :
    ∃ D ∈ KeyPolynomial.kohnertDiagrams (fun i ↦ t * schubertInd S i),
      KeyPolynomial.diagramRowWeight D = β := by
  let α : Fin n → ℕ := fun i ↦ t * schubertInd S i
  obtain ⟨hβ_le, hβ_sum, hβ_pref⟩ := isSchubertKohnertWeight_iff.mp hβ
  by_cases hM : t * S.card = 0
  · have hβ0 : β = 0 := funext fun i ↦ by
      have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (β j)) (Finset.mem_univ i); simp; omega
    have hα0 : α = 0 := funext fun i ↦ by
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)
      have hsumα : ∑ j : Fin n, α j = t * S.card := sum_schubertInd_mul S t
      simp only [Pi.zero_apply]; omega
    refine ⟨KeyPolynomial.skylineDiagram α, KeyPolynomial.skylineDiagram_mem_kohnertDiagrams α, ?_⟩
    rw [KeyPolynomial.diagramRowWeight_skylineDiagram, hα0, hβ0]
  · let P : Fin n → ℕ → Fin n := fun r c ↦
      if h : r ∈ S ∧ c < t then
        labelOfIdx β (cellIdx S t r c) (by rw [hβ_sum]; exact cellIdx_lt h.1 h.2)
      else r
    let sky := KeyPolynomial.skylineDiagram α
    let D : KeyPolynomial.Diagram n := sky.image (fun p ↦ (P p.1 p.2, p.2))
    have hsky_iff : ∀ r c, (r, c) ∈ sky ↔ r ∈ S ∧ c < t := fun r c ↦ by
      rw [KeyPolynomial.mem_skylineDiagram_iff]; simp only [α, schubertInd_apply]
      by_cases hr : r ∈ S <;> simp [hr]
    have hsum_split : ∀ q : Fin n, ∑ i ∈ Finset.univ.filter (· ≤ q), β i =
        (∑ i ∈ Finset.univ.filter (· < q), β i) + β q := fun q ↦ by
      have hins : Finset.univ.filter (· ≤ q) = insert q (Finset.univ.filter (· < q)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ (lt_or_eq_of_le h).symm, fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
      rw [hins, Finset.sum_insert (by simp), Nat.add_comm]
    have hcol_inj : ∀ c r₁ r₂, c < α r₁ → c < α r₂ → P r₁ c = P r₂ c → r₁ = r₂ := by
      intro c r₁ r₂ hc₁ hc₂ heq
      have h1 : r₁ ∈ S ∧ c < t := (hsky_iff r₁ c).mp (KeyPolynomial.mem_skylineDiagram_iff.mpr hc₁)
      have h2 : r₂ ∈ S ∧ c < t := (hsky_iff r₂ c).mp (KeyPolynomial.mem_skylineDiagram_iff.mpr hc₂)
      simp only [P, h1, h2, and_self, ↓reduceDIte] at heq
      set q := labelOfIdx β (cellIdx S t r₁ c) (by rw [hβ_sum]; exact cellIdx_lt h1.1 h1.2)
      obtain ⟨hq1_lo, hq1_hi⟩ := (labelOfIdx_eq_iff _ q).mp rfl
      obtain ⟨hq2_lo, hq2_hi⟩ := (labelOfIdx_eq_iff _ q).mp heq.symm
      have hsp := hsum_split q; have hq_cap := hβ_le q
      rcases lt_trichotomy r₁ r₂ with hlt | hr_eq | hgt
      · have hmul : t * (S.filter (· < r₁)).card + t ≤ t * (S.filter (· < r₂)).card := by
          simpa [Nat.mul_add, Nat.mul_one] using
            Nat.mul_le_mul_left t (card_filter_lt_succ_le h1.1 hlt)
        dsimp only [cellIdx] at hq1_lo hq1_hi hq2_lo hq2_hi; omega
      · exact hr_eq
      · have hmul : t * (S.filter (· < r₂)).card + t ≤ t * (S.filter (· < r₁)).card := by
          simpa [Nat.mul_add, Nat.mul_one] using
            Nat.mul_le_mul_left t (card_filter_lt_succ_le h2.1 hgt)
        dsimp only [cellIdx] at hq1_lo hq1_hi hq2_lo hq2_hi; omega
    have hPl : KeyPolynomial.IsKohnertPlacement α D P := by
      rw [KeyPolynomial.isKohnertPlacement_def]
      refine ⟨fun r c hc ↦ Finset.mem_image.mpr ⟨(r, c),
          KeyPolynomial.mem_skylineDiagram_iff.mpr hc, rfl⟩,
        fun p hp ↦ let ⟨⟨r, c⟩, hrc, h⟩ := Finset.mem_image.mp hp
          ⟨r, h ▸ KeyPolynomial.mem_skylineDiagram_iff.mp hrc, by rw [← h]⟩,
        hcol_inj, fun r c hc ↦ ?_, fun r c hc ↦ ?_⟩
      · have h1 : r ∈ S ∧ c < t := (hsky_iff r c).mp (KeyPolynomial.mem_skylineDiagram_iff.mpr hc)
        simp only [P, h1, and_self, ↓reduceDIte]
        set q := labelOfIdx β (cellIdx S t r c) (by rw [hβ_sum]; exact cellIdx_lt h1.1 h1.2)
        by_contra hnot
        have hrq : r < q := lt_of_not_ge hnot
        have hlo : ∑ i ∈ Finset.univ.filter (· < q), β i ≤ cellIdx S t r c :=
          (labelOfIdx_bounds (by rw [hβ_sum]; exact cellIdx_lt h1.1 h1.2)).1
        have hidx_lt : cellIdx S t r c < t * (S.filter (· < r)).card + t := by
          dsimp only [cellIdx]; have := h1.2; omega
        have hmul : t * (S.filter (· < r)).card + t ≤ t * (S.filter (· < q)).card := by
          simpa [Nat.mul_add, Nat.mul_one] using
            Nat.mul_le_mul_left t (card_filter_lt_succ_le h1.1 hrq)
        have := hβ_pref q; omega
      · have h1 : r ∈ S ∧ c < t :=
          (hsky_iff r c).mp (KeyPolynomial.mem_skylineDiagram_iff.mpr (by omega))
        have h2 : r ∈ S ∧ c + 1 < t :=
          (hsky_iff r (c + 1)).mp (KeyPolynomial.mem_skylineDiagram_iff.mpr hc)
        simp only [P, h1, h2, and_self, ↓reduceDIte]
        exact labelOfIdx_mono _ _ (by dsimp only [cellIdx]; omega)
    refine ⟨D, KeyPolynomial.mem_kohnertDiagrams_iff_exists_placement.mpr ⟨P, hPl⟩, ?_⟩
    ext q; rw [KeyPolynomial.diagramRowWeight_apply]
    have hmap_inj : Set.InjOn (fun p : Fin n × ℕ ↦ (P p.1 p.2, p.2)) (sky : Set (Fin n × ℕ)) := by
      rintro ⟨r₁, c₁⟩ hp₁ ⟨r₂, c₂⟩ hp₂ heq
      obtain ⟨hPeq, rfl⟩ := Prod.mk.inj heq
      exact Prod.ext (hcol_inj c₁ r₁ r₂
        (KeyPolynomial.mem_skylineDiagram_iff.mp (Finset.mem_coe.mp hp₁))
        (KeyPolynomial.mem_skylineDiagram_iff.mp (Finset.mem_coe.mp hp₂)) hPeq) rfl
    have hflt_img : D.filter (fun p ↦ p.1 = q) =
        (sky.filter fun p ↦ P p.1 p.2 = q).image (fun p ↦ (P p.1 p.2, p.2)) := by
      ext x; simp only [D, Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨p, hp, hpx⟩, hq⟩ ↦ ⟨p, ⟨hp, by rwa [← hpx] at hq⟩, hpx⟩,
        fun ⟨p, ⟨hp, hq⟩, hpx⟩ ↦ ⟨⟨p, hp, hpx⟩, by rwa [← hpx]⟩⟩
    rw [hflt_img, Finset.card_image_of_injOn
      (hmap_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    have himg_all : sky.image (fun p ↦ cellIdx S t p.1 p.2) = Finset.range (t * S.card) := by
      refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
      · rcases Finset.mem_image.mp hm with ⟨⟨r, c⟩, hrc, rfl⟩
        exact Finset.mem_range.mpr (cellIdx_lt ((hsky_iff r c).mp hrc).1 ((hsky_iff r c).mp hrc).2)
      · rw [Finset.card_range, Finset.card_image_of_injOn (cellIdx_injOn S)]
        have hcs := KeyPolynomial.card_skylineDiagram α; rw [sum_schubertInd_mul] at hcs
        exact hcs.ge
    let lo := ∑ i ∈ Finset.univ.filter (· < q), β i
    let hi := ∑ i ∈ Finset.univ.filter (· ≤ q), β i
    have hhi_le : hi ≤ t * S.card := hβ_sum ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have himg_q : (sky.filter fun p ↦ P p.1 p.2 = q).image (fun p ↦ cellIdx S t p.1 p.2) =
        Finset.Ico lo hi := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨?_, fun ⟨hmlo, hmhi⟩ ↦ ?_⟩
      · rintro ⟨⟨r, c⟩, ⟨hrc, hPq⟩, rfl⟩
        have hrc' := (hsky_iff r c).mp hrc
        simp only [P, hrc', and_self, ↓reduceDIte] at hPq
        exact (labelOfIdx_eq_iff _ q).mp hPq
      · have hm_range : m ∈ Finset.range (t * S.card) :=
          Finset.mem_range.mpr (lt_of_lt_of_le hmhi hhi_le)
        rw [← himg_all] at hm_range
        rcases Finset.mem_image.mp hm_range with ⟨⟨r, c⟩, hrc, hm_eq⟩
        have hrc' := (hsky_iff r c).mp hrc
        refine ⟨(r, c), ⟨hrc, ?_⟩, hm_eq⟩; simp only [P, hrc', and_self, ↓reduceDIte]
        exact (labelOfIdx_eq_iff _ q).mpr ⟨hm_eq ▸ hmlo, hm_eq ▸ hmhi⟩
    rw [← Finset.card_image_of_injOn ((cellIdx_injOn S).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ sky))), himg_q, Nat.card_Ico]
    dsimp only [lo, hi]; rw [hsum_split q]; omega

/-- Exact equivalence between Kohnert diagram row weights of `t * schubertInd S` and
`IsSchubertKohnertWeight S t`. -/
theorem exists_kohnertDiagram_schubertInd_iff {n t : ℕ} (S : Finset (Fin n)) (β : Fin n → ℕ) :
    (∃ D ∈ KeyPolynomial.kohnertDiagrams (fun i ↦ t * schubertInd S i),
      KeyPolynomial.diagramRowWeight D = β) ↔ IsSchubertKohnertWeight S t β :=
  ⟨fun ⟨_, hD, hwt⟩ ↦ hwt ▸ isSchubertKohnertWeight_of_mem_kohnertDiagrams S hD,
    exists_kohnertDiagram_of_isSchubertKohnertWeight S⟩

private lemma real_bounds_of_mem_newtonPolytope_schubertInd {n t : ℕ} (S : Finset (Fin n))
    {x : Fin n → ℝ}
    (hx : x ∈ (KeyPolynomial.keyPolynomial ℝ (fun i ↦ t * schubertInd S i)).newtonPolytope) :
    (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ (t : ℝ)) ∧ ∑ i : Fin n, x i = (t * S.card : ℝ) ∧
      ∀ s : Fin n, (t * (S.filter (· < s)).card : ℝ) ≤ ∑ i ∈ Finset.univ.filter (· < s), x i := by
  let α : Fin n → ℕ := fun i ↦ t * schubertInd S i
  let C : Set (Fin n → ℝ) := {y | (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ (t : ℝ)) ∧
    ∑ i : Fin n, y i = (t * S.card : ℝ) ∧
    ∀ s : Fin n, (t * (S.filter (· < s)).card : ℝ) ≤ ∑ i ∈ Finset.univ.filter (· < s), y i}
  have hconv : Convex ℝ C := by
    intro a ⟨ha_bd, ha_sum, ha_pref⟩ b ⟨hb_bd, hb_sum, hb_pref⟩ u v hu hv huv
    refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg hu (ha_bd i).1) (mul_nonneg hv (hb_bd i).1), ?_⟩,
      ?_, fun s ↦ ?_⟩
    · calc u * a i + v * b i ≤ u * (t : ℝ) + v * (t : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left (ha_bd i).2 hu)
              (mul_le_mul_of_nonneg_left (hb_bd i).2 hv)
        _ = (t : ℝ) := by linear_combination (t : ℝ) * huv
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ha_sum, hb_sum]
      linear_combination (t * S.card : ℝ) * huv
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc (t * (S.filter (· < s)).card : ℝ)
          = u * (t * (S.filter (· < s)).card : ℝ) + v * (t * (S.filter (· < s)).card : ℝ) := by
            linear_combination -(t * (S.filter (· < s)).card : ℝ) * huv
        _ ≤ u * ∑ i ∈ Finset.univ.filter (· < s), a i +
              v * ∑ i ∈ Finset.univ.filter (· < s), b i :=
          add_le_add (mul_le_mul_of_nonneg_left (ha_pref s) hu)
            (mul_le_mul_of_nonneg_left (hb_pref s) hv)
  rw [MvPolynomial.newtonPolytope_def] at hx
  refine convexHull_min ?_ hconv hx
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨D, hD, rfl⟩ := (mem_support_keyPolynomial_real_iff α w).mp hw
  obtain ⟨hD_le, hD_sum, hD_pref⟩ :=
    isSchubertKohnertWeight_iff.mp (isSchubertKohnertWeight_of_mem_kohnertDiagrams S hD)
  refine ⟨fun i ↦ ?_, ?_, fun s ↦ ?_⟩ <;>
    simp only [MvPolynomial.exponentCast_apply, KeyPolynomial.compToFinsupp_apply]
  · exact ⟨Nat.cast_nonneg _, by exact_mod_cast hD_le i⟩
  · exact_mod_cast hD_sum
  · exact_mod_cast hD_pref s

/-- **Saturated Newton Polytope (SNP)** for $\kappa_{t \mathbb{I}(S)}$ (`main.tex:514-515`): every
integer lattice point in $\mathrm{Newt}(\kappa_{t \mathbb{I}(S)})$ lies in the monomial support of
$\kappa_{t \mathbb{I}(S)}$ (valid for all `t : ℕ`, including `t = 0`). -/
theorem saturated_newtonPolytope_keyPolynomial_schubertInd {n t : ℕ} (S : Finset (Fin n))
    (z : Fin n → ℤ) :
    (fun i ↦ (z i : ℝ)) ∈
      (KeyPolynomial.keyPolynomial ℝ (fun i ↦ t * schubertInd S i)).newtonPolytope ↔
      ∃ β : Fin n → ℕ, (∀ i, z i = β i) ∧ KeyPolynomial.compToFinsupp β ∈
        (KeyPolynomial.keyPolynomial ℝ (fun i ↦ t * schubertInd S i)).support := by
  let α : Fin n → ℕ := fun i ↦ t * schubertInd S i
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨hz_bd, hz_sum, hz_pref⟩ := real_bounds_of_mem_newtonPolytope_schubertInd S hz
    have hz_nn : ∀ i : Fin n, 0 ≤ z i := fun i ↦ by exact_mod_cast (hz_bd i).1
    let β : Fin n → ℕ := fun i ↦ (z i).toNat
    have hzβ : ∀ i : Fin n, z i = (β i : ℤ) := fun i ↦ (Int.toNat_of_nonneg (hz_nn i)).symm
    have hβ_wt : IsSchubertKohnertWeight S t β := by
      rw [isSchubertKohnertWeight_iff]; refine ⟨fun i ↦ ?_, ?_, fun s ↦ ?_⟩
      · have hle : (z i : ℝ) ≤ (t : ℝ) := (hz_bd i).2; rw [hzβ i] at hle; exact_mod_cast hle
      · have hsum' : (∑ i : Fin n, (β i : ℝ)) = ((t * S.card : ℕ) : ℝ) := by
          simpa [hzβ] using hz_sum
        exact_mod_cast hsum'
      · have hpref' : ((t * (S.filter (· < s)).card : ℕ) : ℝ) ≤
            ∑ i ∈ Finset.univ.filter (· < s), (β i : ℝ) := by simpa [hzβ] using hz_pref s
        exact_mod_cast hpref'
    obtain ⟨D, hD, hwt⟩ := exists_kohnertDiagram_of_isSchubertKohnertWeight S hβ_wt
    exact ⟨β, hzβ, (mem_support_keyPolynomial_real_iff α _).mpr ⟨D, hD, by rw [hwt]⟩⟩
  · rintro ⟨β, hzβ, hsupp⟩
    have hexp := MvPolynomial.exponentCast_mem_newtonPolytope hsupp
    rwa [show MvPolynomial.exponentCast (KeyPolynomial.compToFinsupp β) = fun i ↦ (z i : ℝ) by
      ext i; simp [hzβ i]] at hexp

/-- Exact cardinality bridge from `(schubertMatroid S).ehrhartCount t` to valid Kohnert row
weights `IsSchubertKohnertWeight S t` (valid for all `t : ℕ`, including `t = 0`). -/
theorem ehrhartCount_schubertMatroid_eq_card_weights {n : ℕ} (S : Finset (Fin n)) (t : ℕ) :
    (schubertMatroid S).ehrhartCount t =
      (Finset.univ.filter fun β : Fin n → Fin (t + 1) ↦
        IsSchubertKohnertWeight S t (fun i ↦ (β i : ℕ))).card := by
  by_cases ht0 : t = 0
  · subst ht0; rw [Matroid.ehrhartCount_zero]
    have huniq : (Finset.univ.filter fun β : Fin n → Fin 1 ↦
        IsSchubertKohnertWeight S 0 (fun i ↦ (β i : ℕ))) = {fun _ ↦ 0} := by
      ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSchubertKohnertWeight_iff,
        Nat.zero_mul, Nat.zero_le, implies_true, and_true, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Subsingleton.elim (β i) 0, fun h ↦ by subst h; simp⟩
    rw [huniq, Finset.card_singleton]
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    rw [Matroid.ehrhartCount_def]
    let W := Finset.univ.filter fun β : Fin n → Fin (t + 1) ↦
      IsSchubertKohnertWeight S t (fun i ↦ (β i : ℕ))
    let Z : Set (Fin n → ℤ) :=
      {z | ∃ x ∈ (schubertMatroid S).basePolytope, ∀ i, (z i : ℝ) = (t : ℝ) * x i}
    have hZ_iff : ∀ z : Fin n → ℤ, z ∈ Z ↔
        ∃ β : Fin n → ℕ, (∀ i, z i = β i) ∧ IsSchubertKohnertWeight S t β := fun z ↦ by
      have hmem : z ∈ Z ↔ (fun i ↦ (z i : ℝ)) ∈ (t : ℝ) • (schubertMatroid S).basePolytope := by
        simp only [Z, Set.mem_ofPred_eq, Set.mem_smul_set]
        exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, funext fun i ↦ (hzx i).symm⟩,
          fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, fun i ↦ (congrFun hzx i).symm⟩⟩
      rw [hmem, ← newtonPolytope_keyPolynomial_schubertInd ht1 S,
        saturated_newtonPolytope_keyPolynomial_schubertInd]
      refine exists_congr fun β ↦ and_congr_right fun _ ↦ ?_
      rw [mem_support_keyPolynomial_real_iff]
      simp only [KeyPolynomial.compToFinsupp_eq_iff, exists_kohnertDiagram_schubertInd_iff]
    have hZ_eq : Z = (fun β : Fin n → Fin (t + 1) ↦ fun i ↦ ((β i : ℕ) : ℤ)) '' (W : Set _) := by
      ext z; rw [hZ_iff]
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, W]
      exact ⟨fun ⟨β, hzβ, hwt⟩ ↦ ⟨fun i ↦ ⟨β i, Nat.lt_succ_of_le (hwt.1 i)⟩, hwt,
        funext fun i ↦ (hzβ i).symm⟩, fun ⟨β, hwt, h⟩ ↦ ⟨fun i ↦ (β i : ℕ),
        fun i ↦ (congrFun h i).symm, hwt⟩⟩
    have hinj : Function.Injective
        (fun β : Fin n → Fin (t + 1) ↦ fun i ↦ ((β i : ℕ) : ℤ)) := fun β₁ β₂ h ↦
      funext fun i ↦ Fin.ext (Int.ofNat.inj (congrFun h i))
    change Z.ncard = W.card
    rw [hZ_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

end GreedyKohnertAndSNP

/-! ### 3. Run-Block Membership and Boundary Counts -/

section BlockBoundaryCounts

/-- Every index `m < blocksLen L` lies in `[blockEnd L l, blockEnd L (l + 1))` for some `l`. -/
theorem exists_block_of_lt_blocksLen {L : List (ℕ × ℕ)} {m : ℕ} (hm : m < blocksLen L) :
    ∃ l : Fin L.length, blockEnd L l.1 ≤ m ∧ m < blockEnd L (l.1 + 1) := by
  induction L generalizing m with
  | nil => simp at hm
  | cons p rest ih =>
      by_cases hm0 : m < p.1 + p.2
      · refine ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, ?_⟩
        have h1 := blockEnd_succ_of_lt (p :: rest) (Nat.zero_lt_succ rest.length)
        simp only [blockEnd_zero, List.getElem_cons_zero, Nat.zero_add] at h1
        change m < blockEnd (p :: rest) 1; omega
      · simp only [blocksLen_cons] at hm
        obtain ⟨l', hlo, hhi⟩ := ih (m := m - (p.1 + p.2)) (by omega)
        refine ⟨⟨l'.1 + 1, Nat.succ_lt_succ l'.isLt⟩, ?_, ?_⟩ <;>
          (simp only [blockEnd_def, List.take_succ_cons, blocksLen_cons];
            rw [← blockEnd_def]; omega)

/-- Every block boundary `blockEnd L j` is at most `blocksLen L`. -/
theorem blockEnd_le_blocksLen (L : List (ℕ × ℕ)) (j : ℕ) : blockEnd L j ≤ blocksLen L := by
  rw [blockEnd_def]
  have h := congrArg blocksLen (List.take_append_drop j L).symm
  rw [blocksLen_append] at h; omega

/-- Monotonicity of `blockEnd L` in the block index. -/
theorem blockEnd_mono (L : List (ℕ × ℕ)) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    blockEnd L j₁ ≤ blockEnd L j₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      rw [← Nat.add_assoc]; refine (ih (by omega)).trans ?_
      by_cases hlt : j₁ + d < L.length
      · rw [blockEnd_succ_of_lt L hlt]; omega
      · simp [blockEnd_def, List.take_of_length_le (show L.length ≤ j₁ + d by omega),
          List.take_of_length_le (show L.length ≤ j₁ + d + 1 by omega)]

/-- Within block `l < L.length`, coordinate `i` with `blockEnd L l ≤ i.1 < blockEnd L (l + 1)`
belongs to `blocksSet L` if and only if `blockEnd L l + L[l].1 ≤ i.1`. -/
theorem mem_blocksSet_iff_of_blockEnd {L : List (ℕ × ℕ)} {l : ℕ} (hl : l < L.length)
    {i : Fin (blocksLen L)} (hlo : blockEnd L l ≤ i.1) (hhi : i.1 < blockEnd L (l + 1)) :
    i ∈ blocksSet L ↔ blockEnd L l + L[l].1 ≤ i.1 := by
  induction L generalizing l with
  | nil => simp at hl
  | cons p rest ih =>
      cases l with
      | zero =>
          have h1 := blockEnd_succ_of_lt (p :: rest) (Nat.zero_lt_succ rest.length)
          simp only [blockEnd_zero, List.getElem_cons_zero, Nat.zero_add] at hlo h1 hhi ⊢
          rw [mem_blocksSet_iff, blocksMembership_cons]
          by_cases hlt1 : i.1 < p.1
          · simp [hlt1, show ¬ (p.1 ≤ i.1) by omega]
          · simp [hlt1, show i.1 < p.1 + p.2 by omega, show p.1 ≤ i.1 by omega]
      | succ l' =>
          have hl' : l' < rest.length := Nat.lt_of_succ_lt_succ hl
          have hbe1 : blockEnd (p :: rest) (l' + 1) = (p.1 + p.2) + blockEnd rest l' := by
            simp [blockEnd_def]
          have hbe2 : blockEnd (p :: rest) (l' + 2) = (p.1 + p.2) + blockEnd rest (l' + 1) := by
            simp [blockEnd_def]
          rw [hbe1] at hlo ⊢; rw [hbe2] at hhi
          let i' : Fin (blocksLen rest) :=
            ⟨i.1 - (p.1 + p.2), by have := i.isLt; simp only [blocksLen_cons] at this; omega⟩
          have hsub := ih hl' (i := i') (by dsimp [i']; omega) (by dsimp [i']; omega)
          rw [mem_blocksSet_iff, blocksMembership_cons]
          simp only [show ¬ (i.1 < p.1) by omega, ↓reduceIte,
            show ¬ (i.1 < p.1 + p.2) by omega, List.getElem_cons_succ]
          rw [← mem_blocksSet_iff rest i', hsub]; dsimp only [i']; omega

/-- Number of elements of `blocksSet L` strictly before `blockEnd L j` (`j ≤ L.length`) equals
`blockOnesPrefix L j`. -/
theorem card_blocksSet_filter_lt_blockEnd (L : List (ℕ × ℕ)) {j : ℕ} (hj : j ≤ L.length) :
    ((blocksSet L).filter fun i ↦ i.1 < blockEnd L j).card = blockOnesPrefix L j := by
  induction j with
  | zero => simp
  | succ l ih =>
      have hl : l < L.length := Nat.lt_of_succ_le hj
      have hbe_succ := blockEnd_succ_of_lt L hl
      have hbe_le := blockEnd_le_blocksLen L (l + 1)
      let A := (blocksSet L).filter fun i ↦ i.1 < blockEnd L l
      let B := (blocksSet L).filter fun i ↦ blockEnd L l ≤ i.1 ∧ i.1 < blockEnd L (l + 1)
      have hunion : ((blocksSet L).filter fun i ↦ i.1 < blockEnd L (l + 1)) = A ∪ B := by
        ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨hi, hlt⟩ ↦ if h1 : i.1 < blockEnd L l then Or.inl ⟨hi, h1⟩
          else Or.inr ⟨hi, by omega, hlt⟩,
          fun h ↦ h.elim (fun ⟨hi, h1⟩ ↦ ⟨hi, by omega⟩) (fun ⟨hi, _, h2⟩ ↦ ⟨hi, h2⟩)⟩
      have hB_eq : B = Finset.univ.image (fun r : Fin L[l].2 ↦
          (⟨blockEnd L l + L[l].1 + r.1, by have := r.isLt; omega⟩ : Fin (blocksLen L))) := by
        ext i; simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hiS, hlo, hhi⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
        · have hge := (mem_blocksSet_iff_of_blockEnd hl hlo hhi).mp hiS
          exact ⟨⟨i.1 - (blockEnd L l + L[l].1), by omega⟩, Fin.ext (by dsimp; omega)⟩
        · subst hr; have := r.isLt
          exact ⟨(mem_blocksSet_iff_of_blockEnd hl (by dsimp; omega) (by dsimp; omega)).mpr
            (by dsimp; omega), by dsimp; omega, by dsimp; omega⟩
      have hB_card : B.card = L[l].2 := by
        rw [hB_eq, Finset.card_image_of_injective _ fun r₁ r₂ h ↦
          Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega),
          Finset.card_univ, Fintype.card_fin]
      rw [hunion, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
        ih (Nat.le_of_lt hl), hB_card, blockOnesPrefix_succ_of_lt L hl]

/-- Total cardinality of `blocksSet L` equals `(L.map Prod.snd).sum`. -/
theorem card_blocksSet (L : List (ℕ × ℕ)) : (blocksSet L).card = (L.map Prod.snd).sum := by
  have h := card_blocksSet_filter_lt_blockEnd L le_rfl
  rwa [blockEnd_length, blockOnesPrefix_length, Finset.filter_eq_self.mpr fun i _ ↦ i.isLt] at h

end BlockBoundaryCounts

end Papers.arxiv_2110_11549
