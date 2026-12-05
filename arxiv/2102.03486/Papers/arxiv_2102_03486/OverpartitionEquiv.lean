module

/- Source paper attribution (adapted work):
Hartosh Singh Bal and Gaurav Bhatnagar, "Stanley--Elder--Fine theorems for colored partitions",
arXiv:2102.03486 (submitted 2021-02-05, updated 2021-03-04), https://arxiv.org/abs/2102.03486.
Copyright © 2021 Hartosh Singh Bal and Gaurav Bhatnagar.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2102_03486.OverpartitionDefs
public import Papers.arxiv_2102_03486.OddDistinctCount
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Color-Splitting Equivalences, `(1, 1)` Bridges, and Generating Series for Overpartitions

Formalization of the color-splitting equivalences, `(r, s)`-colored overpartition and
odd-overlined partition equinumerosity, `(1, 1)` bridges to `Nat.Partition.overpartitions`,
Table 1 convolution decompositions, and formal generating series product identities from
Section 6 (``, lines 597-640) of Hartosh Singh Bal and Gaurav Bhatnagar,
*Stanley--Elder--Fine theorems for colored partitions* (`arXiv:2102.03486`, revised 2021-03-04).

## Main declarations

- Color-splitting equivalences and generalized Euler identity:
  `Papers.arxiv_2102_03486.coloredPartitionNodupEquiv`,
  `Papers.arxiv_2102_03486.coloredPartitionOddEquiv`,
  `Papers.arxiv_2102_03486.card_coloredPartition_nodup_eq_odd`.
- Convolution counts and `(r, s)`-colored equinumerosity:
  `Papers.arxiv_2102_03486.card_coloredOverpartition_eq_sum`,
  `Papers.arxiv_2102_03486.card_coloredOddOverlined_eq_sum`,
  `Papers.arxiv_2102_03486.card_coloredOverpartition_eq_coloredOddOverlined`.
- Bridges at `(r, s) = (1, 1)` and Table 1 decompositions (``):
  `Papers.arxiv_2102_03486.coloredOverpartitionOneOneEquiv`,
  `Papers.arxiv_2102_03486.card_coloredOverpartition_one_one`,
  `Papers.arxiv_2102_03486.coloredOverpartitionOneOneSplitEquiv`,
  `Papers.arxiv_2102_03486.coloredOddOverlinedOneOneEquiv`,
  `Papers.arxiv_2102_03486.card_coloredOddOverlined_one_one`,
  `Papers.arxiv_2102_03486.card_coloredOverpartition_one_one_eq_sum`,
  `Papers.arxiv_2102_03486.card_coloredOddOverlined_one_one_eq_sum`.
- Formal generating series and infinite product identities (`lines 628-638`):
  `Papers.arxiv_2102_03486.coloredOverpartitionSeries`,
  `Papers.arxiv_2102_03486.coloredOverpartitionSeries_eq_mul`,
  `Papers.arxiv_2102_03486.coloredOverpartitionSeries_eq_mul_odd`,
  `Papers.arxiv_2102_03486.hasProd_coloredOverpartitionSeries`,
  `Papers.arxiv_2102_03486.tprod_coloredOverpartitionSeries`,
  `Papers.arxiv_2102_03486.hasProd_coloredOverpartitionSeries_odd`,
  `Papers.arxiv_2102_03486.tprod_coloredOverpartitionSeries_odd`,
  `Papers.arxiv_2102_03486.coloredOverpartitionSeries_one_one`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 6 (``, lines 597-640): Table 1 (``,
  lines 602-625), overpartition generating function (`lines 628-631`), and colored
  overpartition / odd-overlined equinumerosity and product identities (`lines 634-639`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Private Helpers -/

private lemma sum_map_fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

private lemma multiset_eq_sum_filter_snd (s : Multiset (ℕ × ℕ)) (m : ℕ)
    (hs : ∀ p ∈ s, p.2 < m) :
    s = ∑ c : Fin m, s.filter fun q ↦ q.2 = c.1 := by
  rw [Multiset.ext]; intro q; rw [Multiset.count_sum']; simp_rw [Multiset.count_filter]
  by_cases hq : q ∈ s
  · let c₀ : Fin m := ⟨q.2, hs q hq⟩
    rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by
      have hne : q.2 ≠ c.1 := fun heq ↦ hc (Fin.ext heq.symm)
      simp [hne]) (fun h ↦ absurd (Finset.mem_univ c₀) h)]
    simp [c₀]
  · rw [Multiset.count_eq_zero.mpr hq]; symm
    exact Finset.sum_eq_zero fun c _ ↦ by simp

private lemma filter_snd_sum_map_pair (m : ℕ) (f : Fin m → Multiset ℕ) (c₀ : Fin m) :
    (∑ c : Fin m, (f c).map (·, c.1)).filter (fun q ↦ q.2 = c₀.1) = (f c₀).map (·, c₀.1) := by
  rw [Multiset.ext]; intro q; rw [Multiset.count_filter, Multiset.count_sum']
  by_cases hq : q.2 = c₀.1
  · rw [ite_eq_left hq, Finset.sum_eq_single c₀]
    · intro c _ hc; rw [Multiset.count_eq_zero]; intro hmem
      obtain ⟨_, _, hpair⟩ := Multiset.mem_map.mp hmem
      exact hc (Fin.ext ((congrArg Prod.snd hpair).trans hq))
    · intro h; exact absurd (Finset.mem_univ c₀) h
  · rw [ite_eq_right hq]; symm; rw [Multiset.count_eq_zero]; intro hmem
    obtain ⟨_, _, hpair⟩ := Multiset.mem_map.mp hmem
    exact hq (congrArg Prod.snd hpair).symm

private lemma sigma_fun_ext {s n : ℕ} (P : ∀ w : ℕ, Nat.Partition w → Prop)
    {x y : Σ w : {w : Fin s → Fin (n + 1) // ∑ c : Fin s, (w c).1 = n},
      ∀ c : Fin s, {p : Nat.Partition (w.1 c).1 // P (w.1 c).1 p}}
    (h1 : x.1.1 = y.1.1)
    (h2 : ∀ c : Fin s, (x.2 c).1.parts = (y.2 c).1.parts) : x = y := by
  rcases x with ⟨⟨wx, _⟩, dx⟩
  rcases y with ⟨⟨wy, _⟩, dy⟩
  dsimp only at h1 h2; subst h1
  exact Sigma.ext rfl (heq_of_eq (funext fun c ↦ Subtype.ext (Nat.Partition.ext (h2 c))))

private theorem hasProd_of_discrete {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ [TopologicalSpace R], DiscreteTopology R → HasProd f g) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_nhds_of_eventually_eq ?_
  let _ : TopologicalSpace R := ⊥
  have hd_inst : DiscreteTopology R := ⟨rfl⟩
  have hd := h hd_inst
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hd
  have hd' := hd d
  rwa [nhds_discrete, Filter.tendsto_pure] at hd'

/-! ### Color-Splitting Equivalences and Generalized Euler Identity -/

/-- Splitting an `s`-colored distinct-part partition of `n` by color `c : Fin s` into an `s`-tuple
of ordinary distinct partitions `Nat.Partition.distincts` whose weights sum to `n`. -/
def coloredPartitionNodupEquiv (s n : ℕ) :
    {Λ : ColoredPartition (fun _ ↦ s) n // Λ.parts.Nodup} ≃
      Σ w : {w : Fin s → Fin (n + 1) // ∑ c : Fin s, (w c).1 = n},
        ∀ c : Fin s, {p : Nat.Partition (w.1 c).1 // p ∈ Nat.Partition.distincts (w.1 c).1} where
  toFun Λ :=
    let partC : Fin s → Multiset ℕ := fun c ↦ (Λ.1.parts.filter fun q ↦ q.2 = c.1).map Prod.fst
    have hle : ∀ c : Fin s, (partC c).sum ≤ n := fun c ↦ by
      have hsub := congrArg (fun ms : Multiset (ℕ × ℕ) ↦ (ms.map Prod.fst).sum)
        (Multiset.filter_add_not (fun q ↦ q.2 = c.1) Λ.1.parts)
      rw [Multiset.map_add, Multiset.sum_add, Λ.1.parts_sum] at hsub
      change (partC c).sum + _ = n at hsub; omega
    let w : Fin s → Fin (n + 1) := fun c ↦ ⟨(partC c).sum, Nat.lt_succ_of_le (hle c)⟩
    have hw : ∑ c : Fin s, (w c).1 = n := by
      have hsplit := multiset_eq_sum_filter_snd Λ.1.parts s fun _ hp ↦ Λ.1.parts_color hp
      have hsum := congrArg (fun ms : Multiset (ℕ × ℕ) ↦ (ms.map Prod.fst).sum) hsplit
      rw [Λ.1.parts_sum, sum_map_fst_finset_sum] at hsum; exact hsum.symm
    ⟨⟨w, hw⟩, fun c ↦
      ⟨{ parts := partC c
         parts_pos hm := by
           obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hm
           exact Λ.1.parts_pos (Multiset.mem_of_mem_filter hq)
         parts_sum := rfl },
       by
         simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
         refine Multiset.Nodup.map_on (fun q₁ hq₁ q₂ hq₂ hfst ↦ ?_) (Λ.2.filter _)
         exact Prod.ext hfst
           ((Multiset.mem_filter.mp hq₁).2.trans (Multiset.mem_filter.mp hq₂).2.symm)⟩⟩
  invFun y :=
    ⟨{ parts := ∑ c : Fin s, (y.2 c).1.parts.map (·, c.1)
       parts_pos hp := by
         rw [Multiset.mem_sum] at hp; obtain ⟨c, _, hc⟩ := hp
         obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hc; exact (y.2 c).1.parts_pos hm
       parts_color hp := by
         rw [Multiset.mem_sum] at hp; obtain ⟨c, _, hc⟩ := hp
         obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hc; exact c.2
       parts_sum := by
         rw [sum_map_fst_finset_sum]; simp only [Multiset.map_map, Function.comp_apply]
         have hsum : (∑ c : Fin s, ((y.2 c).1.parts.map fun x ↦ x).sum) =
             ∑ c : Fin s, (y.1.1 c).1 :=
           Finset.sum_congr rfl fun c _ ↦ by rw [Multiset.map_id', (y.2 c).1.parts_sum]
         exact hsum.trans y.1.2 },
     by
       rw [Multiset.nodup_iff_count_le_one]; rintro ⟨m, k⟩; rw [Multiset.count_sum']
       by_cases hk : k < s
       · let c₀ : Fin s := ⟨k, hk⟩
         rw [Finset.sum_eq_single c₀]
         · have hnodup : (y.2 c₀).1.parts.Nodup := by
             have hmem := (y.2 c₀).2
             simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
               true_and] at hmem
             exact hmem
           rw [Multiset.count_map_eq_count' (·, c₀.1) _ (fun a b h ↦ (Prod.mk.inj h).1)]
           exact Multiset.nodup_iff_count_le_one.mp hnodup m
         · intro c _ hc; rw [Multiset.count_eq_zero]; intro hmem
           obtain ⟨_, _, hpair⟩ := Multiset.mem_map.mp hmem
           exact hc (Fin.ext (congrArg Prod.snd hpair))
         · intro h; exact absurd (Finset.mem_univ c₀) h
       · refine (Finset.sum_eq_zero fun c _ ↦ ?_).le.trans (Nat.zero_le 1)
         rw [Multiset.count_eq_zero]; intro hmem
         obtain ⟨_, _, hpair⟩ := Multiset.mem_map.mp hmem
         have hc : c.1 = k := congrArg Prod.snd hpair
         exact hk (hc ▸ c.2)⟩
  left_inv Λ := by
    ext1; ext1; dsimp only
    conv_rhs => rw [multiset_eq_sum_filter_snd Λ.1.parts s fun _ hp ↦ Λ.1.parts_color hp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' (Λ.1.parts.filter fun q ↦ q.2 = c.1)]
    exact Multiset.map_congr rfl fun q hq ↦ Prod.ext rfl (Multiset.mem_filter.mp hq).2.symm
  right_inv y := by
    refine sigma_fun_ext (fun w p ↦ p ∈ Nat.Partition.distincts w) ?_ fun c ↦ ?_
    · ext c; dsimp only
      rw [filter_snd_sum_map_pair s (fun c' ↦ (y.2 c').1.parts) c, Multiset.map_map]
      simp [(y.2 c).1.parts_sum]
    · dsimp only
      rw [filter_snd_sum_map_pair s (fun c' ↦ (y.2 c').1.parts) c, Multiset.map_map]
      simp

/-- Splitting an `s`-colored odd-part partition of `n` by color `c : Fin s` into an `s`-tuple of
ordinary odd-part partitions `Nat.Partition.odds` whose weights sum to `n`. -/
def coloredPartitionOddEquiv (s n : ℕ) :
    ColoredPartition (fun a ↦ if Odd a then s else 0) n ≃
      Σ w : {w : Fin s → Fin (n + 1) // ∑ c : Fin s, (w c).1 = n},
        ∀ c : Fin s, {p : Nat.Partition (w.1 c).1 // p ∈ Nat.Partition.odds (w.1 c).1} where
  toFun Λ :=
    let partC : Fin s → Multiset ℕ := fun c ↦ (Λ.parts.filter fun q ↦ q.2 = c.1).map Prod.fst
    have hle : ∀ c : Fin s, (partC c).sum ≤ n := fun c ↦ by
      have hsub := congrArg (fun ms : Multiset (ℕ × ℕ) ↦ (ms.map Prod.fst).sum)
        (Multiset.filter_add_not (fun q ↦ q.2 = c.1) Λ.parts)
      rw [Multiset.map_add, Multiset.sum_add, Λ.parts_sum] at hsub
      change (partC c).sum + _ = n at hsub; omega
    let w : Fin s → Fin (n + 1) := fun c ↦ ⟨(partC c).sum, Nat.lt_succ_of_le (hle c)⟩
    have hcolor : ∀ p ∈ Λ.parts, p.2 < s := fun p hp ↦ by
      have hc := Λ.parts_color hp; split_ifs at hc with hodd
      · exact hc
      · exact absurd hc (Nat.not_lt_zero _)
    have hw : ∑ c : Fin s, (w c).1 = n := by
      have hsplit := multiset_eq_sum_filter_snd Λ.parts s hcolor
      have hsum := congrArg (fun ms : Multiset (ℕ × ℕ) ↦ (ms.map Prod.fst).sum) hsplit
      rw [Λ.parts_sum, sum_map_fst_finset_sum] at hsum; exact hsum.symm
    ⟨⟨w, hw⟩, fun c ↦
      ⟨{ parts := partC c
         parts_pos hm := by
           obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hm
           exact Λ.parts_pos (Multiset.mem_of_mem_filter hq)
         parts_sum := rfl },
       by
         simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
           Finset.mem_univ, true_and, Nat.not_even_iff_odd]
         intro a ha; obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp ha
         have hc := Λ.parts_color (Multiset.mem_of_mem_filter hq)
         by_contra hnot; simp [hnot] at hc⟩⟩
  invFun y :=
    { parts := ∑ c : Fin s, (y.2 c).1.parts.map (·, c.1)
      parts_pos hp := by
        rw [Multiset.mem_sum] at hp; obtain ⟨c, _, hc⟩ := hp
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hc; exact (y.2 c).1.parts_pos hm
      parts_color hp := by
        rw [Multiset.mem_sum] at hp; obtain ⟨c, _, hc⟩ := hp
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hc
        have hodd : Odd m := by
          have hy := (y.2 c).2
          simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
            Finset.mem_univ, true_and, Nat.not_even_iff_odd] at hy
          exact hy m hm
        simp [hodd, c.2]
      parts_sum := by
        rw [sum_map_fst_finset_sum]; simp only [Multiset.map_map, Function.comp_apply]
        have hsum : (∑ c : Fin s, ((y.2 c).1.parts.map fun x ↦ x).sum) =
            ∑ c : Fin s, (y.1.1 c).1 :=
          Finset.sum_congr rfl fun c _ ↦ by rw [Multiset.map_id', (y.2 c).1.parts_sum]
        exact hsum.trans y.1.2 }
  left_inv Λ := by
    ext1; dsimp only
    have hcolor : ∀ p ∈ Λ.parts, p.2 < s := fun p hp ↦ by
      have hc := Λ.parts_color hp; split_ifs at hc with hodd
      · exact hc
      · exact absurd hc (Nat.not_lt_zero _)
    conv_rhs => rw [multiset_eq_sum_filter_snd Λ.parts s hcolor]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' (Λ.parts.filter fun q ↦ q.2 = c.1)]
    exact Multiset.map_congr rfl fun q hq ↦ Prod.ext rfl (Multiset.mem_filter.mp hq).2.symm
  right_inv y := by
    refine sigma_fun_ext (fun w p ↦ p ∈ Nat.Partition.odds w) ?_ fun c ↦ ?_
    · ext c; dsimp only
      rw [filter_snd_sum_map_pair s (fun c' ↦ (y.2 c').1.parts) c, Multiset.map_map]
      simp [(y.2 c).1.parts_sum]
    · dsimp only
      rw [filter_snd_sum_map_pair s (fun c' ↦ (y.2 c').1.parts) c, Multiset.map_map]
      simp

/-- Generalized Euler partition identity: for every `s n : ℕ`, the number of `s`-colored
distinct-part partitions of `n` equals the number of `s`-colored odd-part partitions of `n`. -/
theorem card_coloredPartition_nodup_eq_odd (s n : ℕ) :
    Fintype.card {Λ : ColoredPartition (fun _ ↦ s) n // Λ.parts.Nodup} =
      Fintype.card (ColoredPartition (fun a ↦ if Odd a then s else 0) n) := by
  rw [Fintype.card_congr (coloredPartitionNodupEquiv s n),
    Fintype.card_congr (coloredPartitionOddEquiv s n), Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [Fintype.card_pi, Fintype.card_pi]
  refine Finset.prod_congr rfl fun c _ ↦ ?_; rw [Fintype.card_coe, Fintype.card_coe]
  exact (Nat.Partition.card_odds_eq_card_distincts (w.1 c).1).symm

/-! ### Convolution Formulas and Equinumerosity -/

/-- Convolution formula for the number of `(r, s)`-colored overpartitions of `n`. -/
theorem card_coloredOverpartition_eq_sum (r s n : ℕ) :
    Fintype.card (ColoredOverpartition r s n) =
      ∑ m ∈ Finset.range (n + 1),
        weightedPartitionCount (fun _ ↦ r) m *
          Fintype.card {Λ : ColoredPartition (fun _ ↦ s) (n - m) // Λ.parts.Nodup} := by
  rw [Fintype.card_congr (ColoredOverpartition.equivSigma r s n), Fintype.card_sigma]
  refine (Fin.sum_univ_eq_sum_range (fun m ↦ Fintype.card
    (ColoredPartition (fun _ ↦ r) m ×
      {Λ : ColoredPartition (fun _ ↦ s) (n - m) // Λ.parts.Nodup})) (n + 1)).trans ?_
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Fintype.card_prod, card_coloredPartition]

/-- Convolution formula for the number of `(r, s)`-colored odd-overlined partitions of `n`. -/
theorem card_coloredOddOverlined_eq_sum (r s n : ℕ) :
    Fintype.card (ColoredOddOverlined r s n) =
      ∑ m ∈ Finset.range (n + 1),
        weightedPartitionCount (fun _ ↦ r) m *
          weightedPartitionCount (fun a ↦ if Odd a then s else 0) (n - m) := by
  rw [Fintype.card_congr (ColoredOddOverlined.equivSigma r s n), Fintype.card_sigma]
  refine (Fin.sum_univ_eq_sum_range (fun m ↦ Fintype.card
    (ColoredPartition (fun _ ↦ r) m ×
      ColoredPartition (fun a ↦ if Odd a then s else 0) (n - m))) (n + 1)).trans ?_
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Fintype.card_prod, card_coloredPartition, card_coloredPartition]

/-- Equinumerosity of `(r, s)`-colored overpartitions and `(r, s)`-colored odd-overlined
partitions of `n` for all `r s n : ℕ`. -/
theorem card_coloredOverpartition_eq_coloredOddOverlined (r s n : ℕ) :
    Fintype.card (ColoredOverpartition r s n) = Fintype.card (ColoredOddOverlined r s n) := by
  rw [card_coloredOverpartition_eq_sum, card_coloredOddOverlined_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [card_coloredPartition_nodup_eq_odd s (n - m), card_coloredPartition]

/-! ### Bridges at `(1, 1)` and Table 1 Decompositions -/

/-- Canonical equivalence between `(1, 1)`-colored overpartitions `ColoredOverpartition 1 1 n` and
canonical overpartitions `{x // x ∈ Nat.Partition.overpartitions n}`. -/
def coloredOverpartitionOneOneEquiv (n : ℕ) :
    ColoredOverpartition 1 1 n ≃ {x // x ∈ Nat.Partition.overpartitions n} where
  toFun x :=
    let p : Nat.Partition n :=
      { parts := x.distParts.parts.map Prod.fst + x.ordParts.parts.map Prod.fst
        parts_pos ha := by
          rcases Multiset.mem_add.mp ha with ha | ha
          · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp ha; exact x.distParts.parts_pos hq
          · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp ha; exact x.ordParts.parts_pos hq
        parts_sum := by
          rw [Multiset.sum_add, x.distParts.parts_sum, x.ordParts.parts_sum, add_comm,
            x.weight_add] }
    ⟨(p, (x.distParts.parts.map Prod.fst).toFinset), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      rw [Multiset.mem_toFinset] at ha ⊢; exact Multiset.mem_add.mpr (Or.inl ha))⟩
  invFun y :=
    have hle : y.1.2.val ≤ y.1.1.parts := by
      have hS := Nat.Partition.mem_overpartitions.mp y.2
      rw [Nat.Partition.isOverpartition_iff] at hS
      exact (Multiset.le_iff_subset y.1.2.nodup).mpr fun a ha ↦ Multiset.mem_toFinset.mp (hS ha)
    { ordWeight := (y.1.1.parts - y.1.2.val).sum
      distWeight := y.1.2.val.sum
      ordParts :=
        { parts := (y.1.1.parts - y.1.2.val).map (·, 0)
          parts_pos ha := by
            obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp ha
            exact y.1.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hm)
          parts_color ha := by
            obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ha; exact zero_lt_one
          parts_sum := by simp }
      distParts :=
        { parts := y.1.2.val.map (·, 0)
          parts_pos ha := by
            obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp ha
            exact y.1.1.parts_pos (Multiset.mem_of_le hle hm)
          parts_color ha := by
            obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ha; exact zero_lt_one
          parts_sum := by simp }
      dist_nodup := y.1.2.nodup.map fun a b h ↦ (Prod.mk.inj h).1
      weight_add := by rw [← Multiset.sum_add, Multiset.sub_add_cancel hle, y.1.1.parts_sum] }
  left_inv x := by
    have hzero_ord : ∀ p ∈ x.ordParts.parts, p.2 = 0 := fun p hp ↦
      Nat.lt_one_iff.mp (x.ordParts.parts_color hp)
    have hzero_dist : ∀ p ∈ x.distParts.parts, p.2 = 0 := fun p hp ↦
      Nat.lt_one_iff.mp (x.distParts.parts_color hp)
    have hd_nodup : (x.distParts.parts.map Prod.fst).Nodup :=
      x.dist_nodup.map_on fun a ha b hb hfst ↦
        Prod.ext hfst ((hzero_dist a ha).trans (hzero_dist b hb).symm)
    have hdedup : (x.distParts.parts.map Prod.fst).dedup = x.distParts.parts.map Prod.fst :=
      Multiset.dedup_eq_self.mpr hd_nodup
    ext1
    · dsimp only
      have hsub : (x.distParts.parts.map Prod.fst + x.ordParts.parts.map Prod.fst) -
          (x.distParts.parts.map Prod.fst).toFinset.val = x.ordParts.parts.map Prod.fst := by
        change (x.distParts.parts.map Prod.fst + x.ordParts.parts.map Prod.fst) -
          (x.distParts.parts.map Prod.fst).dedup = x.ordParts.parts.map Prod.fst
        rw [hdedup, add_tsub_cancel_left]
      rw [hsub, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' x.ordParts.parts]
      exact Multiset.map_congr rfl fun p hp ↦ Prod.ext rfl (hzero_ord p hp).symm
    · dsimp only
      change ((x.distParts.parts.map Prod.fst).dedup).map (·, 0) = x.distParts.parts
      rw [hdedup, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' x.distParts.parts]
      exact Multiset.map_congr rfl fun p hp ↦ Prod.ext rfl (hzero_dist p hp).symm
  right_inv y := by
    obtain ⟨⟨p, S⟩, hy⟩ := y
    have hle : S.val ≤ p.parts := by
      have hS := Nat.Partition.mem_overpartitions.mp hy
      rw [Nat.Partition.isOverpartition_iff] at hS
      exact (Multiset.le_iff_subset S.nodup).mpr fun a ha ↦ Multiset.mem_toFinset.mp (hS ha)
    refine Subtype.ext (Prod.ext (Nat.Partition.ext ?_) ?_)
    · dsimp only; simp only [Multiset.map_map, Function.comp_apply]
      have hmap : ∀ s : Multiset ℕ, (s.map fun x ↦ (x, 0).1) = s := fun s ↦ by simp
      rw [hmap, hmap, add_comm, Multiset.sub_add_cancel hle]
    · dsimp only; simp only [Multiset.map_map, Function.comp_apply]; ext a; simp

@[simp] theorem coloredOverpartitionOneOneEquiv_apply_parts (n : ℕ)
    (x : ColoredOverpartition 1 1 n) :
    (coloredOverpartitionOneOneEquiv n x).1.1.parts =
      x.distParts.parts.map Prod.fst + x.ordParts.parts.map Prod.fst := rfl

@[simp] theorem coloredOverpartitionOneOneEquiv_apply_overlined (n : ℕ)
    (x : ColoredOverpartition 1 1 n) :
    (coloredOverpartitionOneOneEquiv n x).1.2 = (x.distParts.parts.map Prod.fst).toFinset := rfl

@[simp] theorem coloredOverpartitionOneOneEquiv_symm_apply_ordParts (n : ℕ)
    (y : {x // x ∈ Nat.Partition.overpartitions n}) :
    ((coloredOverpartitionOneOneEquiv n).symm y).ordParts.parts =
      (y.1.1.parts - y.1.2.val).map (·, 0) := rfl

@[simp] theorem coloredOverpartitionOneOneEquiv_symm_apply_distParts (n : ℕ)
    (y : {x // x ∈ Nat.Partition.overpartitions n}) :
    ((coloredOverpartitionOneOneEquiv n).symm y).distParts.parts = y.1.2.val.map (·, 0) := rfl

/-- At `(r, s) = (1, 1)`, the number of colored overpartitions equals
`Nat.Partition.overpartitionCount n`. -/
theorem card_coloredOverpartition_one_one (n : ℕ) :
    Fintype.card (ColoredOverpartition 1 1 n) = Nat.Partition.overpartitionCount n := by
  rw [Fintype.card_congr (coloredOverpartitionOneOneEquiv n), Fintype.card_coe,
    Nat.Partition.overpartitionCount_def]

/-- Table 1 bijection (``) splitting `(1, 1)`-colored overpartitions into an
ordinary partition of `m` and a distinct-part partition of `n - m`. -/
def coloredOverpartitionOneOneSplitEquiv (n : ℕ) :
    ColoredOverpartition 1 1 n ≃
      (m : Fin (n + 1)) × Nat.Partition m.1 × {d // d ∈ Nat.Partition.distincts (n - m.1)} :=
  (ColoredOverpartition.equivSigma 1 1 n).trans <|
    Equiv.sigmaCongrRight fun m ↦
      Equiv.prodCongr (coloredPartitionConstOneEquiv m.1)
        { toFun := fun Λ ↦
            ⟨coloredPartitionConstOneEquiv (n - m.1) Λ.1, by
              have hzero : ∀ p ∈ Λ.1.parts, p.2 = 0 := fun p hp ↦
                Nat.lt_one_iff.mp (Λ.1.parts_color hp)
              simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
                coloredPartitionConstOneEquiv_apply_parts]
              exact Λ.2.map_on fun a ha b hb hfst ↦
                Prod.ext hfst ((hzero a ha).trans (hzero b hb).symm)⟩
          invFun := fun d ↦
            ⟨(coloredPartitionConstOneEquiv (n - m.1)).symm d.1, by
              have hd : d.1.parts.Nodup := by
                have hmem := d.2
                simpa [Nat.Partition.distincts] using hmem
              simpa [coloredPartitionConstOneEquiv_symm_apply_parts] using
                hd.map fun a b h ↦ (Prod.mk.inj h).1⟩
          left_inv := fun Λ ↦ Subtype.ext ((coloredPartitionConstOneEquiv (n - m.1)).left_inv Λ.1)
          right_inv := fun d ↦
            Subtype.ext ((coloredPartitionConstOneEquiv (n - m.1)).right_inv d.1) }

/-- Table 1 bijection (``) splitting `(1, 1)`-colored odd-overlined partitions into
an ordinary partition of `m` and an odd-part partition of `n - m`. -/
def coloredOddOverlinedOneOneEquiv (n : ℕ) :
    ColoredOddOverlined 1 1 n ≃
      (m : Fin (n + 1)) × Nat.Partition m.1 × {q // q ∈ Nat.Partition.odds (n - m.1)} :=
  (ColoredOddOverlined.equivSigma 1 1 n).trans <|
    Equiv.sigmaCongrRight fun m ↦
      Equiv.prodCongr (coloredPartitionConstOneEquiv m.1)
        { toFun := fun Λ ↦
            ⟨{ parts := Λ.parts.map Prod.fst
               parts_pos hm := by
                 obtain ⟨_, hp, rfl⟩ := Multiset.mem_map.mp hm; exact Λ.parts_pos hp
               parts_sum := Λ.parts_sum },
             by
               simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
                 Finset.mem_univ, true_and, Nat.not_even_iff_odd]
               intro a ha; obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
               have hc := Λ.parts_color hp; by_contra hnot; simp [hnot] at hc⟩
          invFun := fun q ↦
            { parts := q.1.parts.map (·, 0)
              parts_pos hm := by
                obtain ⟨_, hk, rfl⟩ := Multiset.mem_map.mp hm; exact q.1.parts_pos hk
              parts_color hp := by
                obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
                have hodd : Odd a := by
                  have hq := q.2
                  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
                    Finset.mem_univ, true_and, Nat.not_even_iff_odd] at hq
                  exact hq a ha
                simp [hodd]
              parts_sum := by simp [q.1.parts_sum] }
          left_inv := fun Λ ↦ by
            ext1; dsimp only; rw [Multiset.map_map]
            conv_rhs => rw [← Multiset.map_id' Λ.parts]
            refine Multiset.map_congr rfl fun p hp ↦ ?_
            have hc := Λ.parts_color hp; split_ifs at hc with hodd
            · exact Prod.ext rfl (Nat.lt_one_iff.mp hc).symm
            · exact absurd hc (Nat.not_lt_zero _)
          right_inv := fun q ↦ by
            apply Subtype.ext; apply Nat.Partition.ext; dsimp only; rw [Multiset.map_map]; simp }

/-- At `(r, s) = (1, 1)`, the number of colored odd-overlined partitions equals
`Nat.Partition.overpartitionCount n`. -/
theorem card_coloredOddOverlined_one_one (n : ℕ) :
    Fintype.card (ColoredOddOverlined 1 1 n) = Nat.Partition.overpartitionCount n := by
  rw [← card_coloredOverpartition_eq_coloredOddOverlined 1 1 n, card_coloredOverpartition_one_one]

/-- Table 1 (``, `main.tex` line 624) explicit `(1, 1)` convolution count formula
for overpartitions: `∑_{m=0}^n p(m) p(n - m | distinct parts)`. -/
theorem card_coloredOverpartition_one_one_eq_sum (n : ℕ) :
    Fintype.card (ColoredOverpartition 1 1 n) =
      ∑ m ∈ Finset.range (n + 1),
        Fintype.card (Nat.Partition m) * (Nat.Partition.distincts (n - m)).card := by
  rw [Fintype.card_congr (coloredOverpartitionOneOneSplitEquiv n), Fintype.card_sigma]
  refine (Fin.sum_univ_eq_sum_range (fun m ↦ Fintype.card
    (Nat.Partition m × {d // d ∈ Nat.Partition.distincts (n - m)})) (n + 1)).trans ?_
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Fintype.card_prod, Fintype.card_coe]

/-- Table 1 (``, `main.tex` lines 624 & 634) explicit `(1, 1)` convolution count
formula for odd-overlined partitions: `∑_{m=0}^n p(m) p(n - m | odd parts)`. -/
theorem card_coloredOddOverlined_one_one_eq_sum (n : ℕ) :
    Fintype.card (ColoredOddOverlined 1 1 n) =
      ∑ m ∈ Finset.range (n + 1),
        Fintype.card (Nat.Partition m) * (Nat.Partition.odds (n - m)).card := by
  rw [Fintype.card_congr (coloredOddOverlinedOneOneEquiv n), Fintype.card_sigma]
  refine (Fin.sum_univ_eq_sum_range (fun m ↦ Fintype.card
    (Nat.Partition m × {q // q ∈ Nat.Partition.odds (n - m)})) (n + 1)).trans ?_
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Fintype.card_prod, Fintype.card_coe]

/-! ### Section 6 Generating Series and Product Identities -/

/-- Ordinary generating series `∑_{n ≥ 0} #(ColoredOverpartition r s n) X^n ∈ R⟦X⟧` of
`(r, s)`-colored overpartitions (`main.tex` line 637). -/
noncomputable def coloredOverpartitionSeries (R : Type*) [Semiring R] (r s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (ColoredOverpartition r s n) : R)

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredOverpartitionSeries`. -/
theorem coloredOverpartitionSeries_def (R : Type*) [Semiring R] (r s : ℕ) :
    coloredOverpartitionSeries R r s =
      PowerSeries.mk fun n ↦ (Fintype.card (ColoredOverpartition r s n) : R) :=
  rfl

/-- The `n`-th coefficient of `coloredOverpartitionSeries R r s` equals
`(Fintype.card (ColoredOverpartition r s n) : R)`. -/
@[simp, grind =] theorem coeff_coloredOverpartitionSeries (R : Type*) [Semiring R]
    (r s n : ℕ) :
    PowerSeries.coeff n (coloredOverpartitionSeries R r s) =
      (Fintype.card (ColoredOverpartition r s n) : R) :=
  PowerSeries.coeff_mk n _

/-- Cauchy-convolution factorization of the `(r, s)`-colored overpartition generating series
(`main.tex` line 637): `coloredOverpartitionSeries R r s` equals
`coloredPartitionSeries R (fun _ ↦ r) * distinctColoredSeries R (fun _ ↦ s)`. -/
theorem coloredOverpartitionSeries_eq_mul (R : Type*) [CommSemiring R] (r s : ℕ) :
    coloredOverpartitionSeries R r s =
      coloredPartitionSeries R (fun _ ↦ r) * distinctColoredSeries R (fun _ ↦ s) := by
  ext n
  rw [coeff_coloredOverpartitionSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, card_coloredOverpartition_eq_sum,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.cast_mul, coeff_coloredPartitionSeries, coeff_distinctColoredSeries,
    Fintype.card_subtype, ← distinctColoredPartitions_def]

/-- Odd-part Cauchy-convolution factorization of the `(r, s)`-colored overpartition generating
series (`main.tex` line 637): `coloredOverpartitionSeries R r s` equals
`coloredPartitionSeries R (fun _ ↦ r) * coloredPartitionSeries R (oddColorBounds s)`. -/
theorem coloredOverpartitionSeries_eq_mul_odd (R : Type*) [CommRing R] (r s : ℕ) :
    coloredOverpartitionSeries R r s =
      coloredPartitionSeries R (fun _ ↦ r) * coloredPartitionSeries R (oddColorBounds s) := by
  rw [coloredOverpartitionSeries_eq_mul,
    distinctColoredSeries_const_eq_weightedPartitionSeries_oddColorBounds,
    ← coloredPartitionSeries_eq_weightedPartitionSeries]

/-- Infinite product formula (`HasProd` form) for `coloredOverpartitionSeries`
(`main.tex` line 637) over any topological commutative ring `R`. -/
theorem hasProd_coloredOverpartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (r s : ℕ) :
    HasProd
      (fun k : ℕ ↦
        (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ s *
          (((PowerSeries.oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^ r : R⟦X⟧ˣ) : R⟦X⟧))
      (coloredOverpartitionSeries R r s) := by
  refine hasProd_of_discrete fun _ ↦ ?_
  have hmul := (hasProd_distinctColoredSeries R (fun _ ↦ s)).mul
    (hasProd_coloredPartitionSeries (R := R) (fun _ ↦ r))
  rwa [mul_comm, ← coloredOverpartitionSeries_eq_mul] at hmul

/-- Infinite product formula (`tprod` form) for `coloredOverpartitionSeries`
(`main.tex` line 637) over any Hausdorff topological commutative ring `R`. -/
theorem tprod_coloredOverpartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r s : ℕ) :
    coloredOverpartitionSeries R r s =
      ∏' k : ℕ,
        (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ s *
          (((PowerSeries.oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^ r : R⟦X⟧ˣ) : R⟦X⟧) :=
  (hasProd_coloredOverpartitionSeries R r s).tprod_eq.symm

/-- Odd-part infinite product formula (`HasProd` form) for `coloredOverpartitionSeries`
(`main.tex` line 637) over any topological commutative ring `R`. -/
theorem hasProd_coloredOverpartitionSeries_odd (R : Type*) [CommRing R] [TopologicalSpace R]
    (r s : ℕ) :
    HasProd
      (fun k : ℕ ↦
        (((PowerSeries.oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^ r : R⟦X⟧ˣ) : R⟦X⟧) *
          (((PowerSeries.oneSubXPowUnit R (2 * k + 1) (Nat.succ_ne_zero (2 * k)))⁻¹ ^ s :
            R⟦X⟧ˣ) : R⟦X⟧))
      (coloredOverpartitionSeries R r s) := by
  refine hasProd_of_discrete fun _ ↦ ?_
  have hmul := (hasProd_coloredPartitionSeries (R := R) (fun _ ↦ r)).mul
    (hasProd_weightedPartitionSeries_oddColorBounds R s)
  rwa [← coloredPartitionSeries_eq_weightedPartitionSeries,
    ← coloredOverpartitionSeries_eq_mul_odd] at hmul

/-- Odd-part infinite product formula (`tprod` form) for `coloredOverpartitionSeries`
(`main.tex` line 637) over any Hausdorff topological commutative ring `R`. -/
theorem tprod_coloredOverpartitionSeries_odd (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (r s : ℕ) :
    coloredOverpartitionSeries R r s =
      ∏' k : ℕ,
        (((PowerSeries.oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^ r : R⟦X⟧ˣ) : R⟦X⟧) *
          (((PowerSeries.oneSubXPowUnit R (2 * k + 1) (Nat.succ_ne_zero (2 * k)))⁻¹ ^ s :
            R⟦X⟧ˣ) : R⟦X⟧) :=
  (hasProd_coloredOverpartitionSeries_odd R r s).tprod_eq.symm

/-- At `(r, s) = (1, 1)`, `coloredOverpartitionSeries R 1 1` coincides with
`Nat.Partition.overpartitionSeries R` (`main.tex` line 628). -/
theorem coloredOverpartitionSeries_one_one (R : Type*) [Semiring R] :
    coloredOverpartitionSeries R 1 1 = Nat.Partition.overpartitionSeries R := by
  ext n
  rw [coeff_coloredOverpartitionSeries, Nat.Partition.coeff_overpartitionSeries,
    card_coloredOverpartition_one_one]

end Papers.arxiv_2102_03486
