module

/- Source paper attribution (adapted work):
   Adapted from: Prabh Simrat Kaur, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji,
   "Minimal excludant over partitions into distinct parts", arXiv:2105.13875,
   https://arxiv.org/abs/2105.13875. Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2105_13875.Excludants

import Mathlib.Tactic.Ring

/-!
# Combinatorial Fiber Bijections for $\mathrm{moex}$ and $\mathrm{maex}$

This module proves the exact fiber-counting decompositions for the minimal odd excludant
`Papers.arxiv_2105_13875.moex` and maximal excludant `Papers.arxiv_2105_13875.maex` over
distinct-part partitions `Nat.Partition.distincts n`, used in the proofs of Theorems
`\ref{Sigma_d_MOEX}` and `\ref{MAEX_D(N)}` of Kaur--Bhoria--Eyyunni--Maji (`arXiv:2105.13875`).

## Main declarations

- `Papers.arxiv_2105_13875.distinctCountMoexEq_of_even`: no partition has an even minimal odd
  excludant.
- `Papers.arxiv_2105_13875.sigmaDMoex_eq_sum_distinctCountMoexEq`: fiber expansion of
  $\sigma_d\mathrm{moex}(n)$.
- `Papers.arxiv_2105_13875.distinctCountMoexEq_odd`: convolution formula for
  $p_d^{\mathrm{moex}}(2k+1, n)$ via splitting into even parts, the forced odd prefix
  $\{1, 3, \dots, 2k - 1\}$, and odd parts $> 2k + 1$.
- `Papers.arxiv_2105_13875.sigmaDMaex_eq_sum_distinctCountMaexEq`: fiber expansion of
  $\sigma_d\mathrm{maex}(n)$.
- `Papers.arxiv_2105_13875.distinctCountMaexEq_eq`: block decomposition of $p_{d, k}(n)$
  ($k \ge 1$) into a distinct-part partition with parts $< k$ and a consecutive block
  $\{k + 1, \dots, k + m\}$.

## Source correspondence

Corresponds to Section 4.3 (proofs of Theorems `\ref{Sigma_d_MOEX}` and `\ref{MAEX_D(N)}`) of
`main.tex` (`arXiv:2105.13875`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13875

open Nat.Partition
open scoped Finset

/-! ### Private Arithmetic Helpers -/

private lemma multiset_sum_le_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]
  exact Nat.le_add_right _ _

private lemma sum_odd_range (k : ℕ) :
    ((Finset.range k).image (fun j ↦ 2 * j + 1)).val.sum = k ^ 2 := by
  have h : ((Finset.range k).image (fun j ↦ 2 * j + 1)).val.sum =
      ∑ x ∈ (Finset.range k).image (fun j ↦ 2 * j + 1), x := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  rw [h, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  clear h
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_Icc_shift (k m : ℕ) :
    (Finset.Icc (k + 1) (k + m)).val.sum = m * (m + 1) / 2 + k * m := by
  have h : (Finset.Icc (k + 1) (k + m)).val.sum = ∑ x ∈ Finset.Icc (k + 1) (k + m), x := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  rw [h]; clear h
  induction m with
  | zero => simp
  | succ r ih =>
    rw [show k + (r + 1) = k + r + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : 2 ∣ r * (r + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
    have h2 : 2 ∣ (r + 1) * (r + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
    have h3 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
    have h4 : k * (r + 1) = k * r + k := by ring
    have h5 : (r + 1) * (r + 1 + 1) = (r + 1) * (r + 2) := rfl
    omega

private lemma two_mul_sum_div_two_even {s : Multiset ℕ} (hs : ∀ a ∈ s, Even a) :
    2 * (s.map (· / 2)).sum = s.sum := by
  rw [← Multiset.sum_map_mul_left]
  have hmap : Multiset.map (fun i ↦ 2 * (i / 2)) s = s := by
    conv_rhs => rw [← Multiset.map_id' s]
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    obtain ⟨c, hc⟩ := hs a ha; omega
  rw [hmap]

private lemma sigma_parts_ext {α : Type*} {f : α → ℕ} {a b : α}
    {p : (f a).Partition} {q : (f b).Partition} (hab : a = b) (hpq : p.parts = q.parts) :
    (⟨a, p⟩ : Sigma (fun x ↦ (f x).Partition)) = ⟨b, q⟩ := by
  subst hab
  exact congrArg (Sigma.mk a) (Nat.Partition.ext hpq)

private lemma sigma_prod_parts_ext {α : Type*} {f g : α → ℕ} {a b : α}
    {p₁ : (f a).Partition} {p₂ : (g a).Partition}
    {q₁ : (f b).Partition} {q₂ : (g b).Partition}
    (hab : a = b) (hpq₁ : p₁.parts = q₁.parts) (hpq₂ : p₂.parts = q₂.parts) :
    (⟨a, (p₁, p₂)⟩ : Sigma (fun x ↦ (f x).Partition × (g x).Partition)) = ⟨b, (q₁, q₂)⟩ := by
  subst hab
  exact congrArg (Sigma.mk a)
    (Prod.ext (Nat.Partition.ext hpq₁) (Nat.Partition.ext hpq₂))

/-! ### Minimal Odd Excludant (`moex`) Fiber Decomposition -/

/-- No partition has an even minimal odd excludant. -/
theorem distinctCountMoexEq_of_even {m n : ℕ} (hm : Even m) :
    distinctCountMoexEq m n = 0 := by
  rw [distinctCountMoexEq_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hodd := odd_moex p
  rw [(Finset.mem_filter.mp hp).2] at hodd
  exact (Nat.not_odd_iff_even.mpr hm) hodd

/-- Expressing $\sigma_d\mathrm{moex}(n)$ as
$\sum_{k=0}^{n} (2k + 1)\,p_d^{\mathrm{moex}}(2k + 1, n)$. -/
theorem sigmaDMoex_eq_sum_distinctCountMoexEq (n : ℕ) :
    sigmaDMoex n = ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * distinctCountMoexEq (2 * k + 1) n := by
  rw [sigmaDMoex_def]
  have hfiber : ∑ p ∈ distincts n, moex p =
      ∑ k ∈ Finset.range (n + 1),
        ∑ p ∈ (distincts n).filter (fun p ↦ (moex p - 1) / 2 = k), moex p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : n.Partition ↦ (moex p - 1) / 2)
      (t := Finset.range (n + 1))]
    intro p _
    have := moex_le p
    rw [Finset.mem_range]; omega
  rw [hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : (distincts n).filter (fun p ↦ (moex p - 1) / 2 = k) =
      (distincts n).filter (fun p ↦ moex p = 2 * k + 1) := by
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    obtain ⟨r, hr⟩ := odd_moex p
    omega
  rw [hfilt, Finset.sum_congr rfl (fun p hp ↦ (Finset.mem_filter.mp hp).2), Finset.sum_const,
    smul_eq_mul, mul_comm, distinctCountMoexEq_def]

/-- Exact convolution formula for $p_d^{\mathrm{moex}}(2k + 1, n)$: decomposing a distinct-part
partition into its even parts (halved), the forced odd parts $\{1, 3, \dots, 2k - 1\}$ of sum
$k^2$, and its odd parts $> 2k + 1$. -/
theorem distinctCountMoexEq_odd (k n : ℕ) :
    distinctCountMoexEq (2 * k + 1) n =
      if k ^ 2 ≤ n then
        ∑ r ∈ Finset.range ((n - k ^ 2) / 2 + 1),
          #(distincts r) * oddDistinctCountMinPartGt (n - k ^ 2 - 2 * r) k
      else 0 := by
  split_ifs with hk
  · rw [distinctCountMoexEq_def]
    let T := (Finset.range ((n - k ^ 2) / 2 + 1)).sigma fun r ↦
      distincts r ×ˢ oddDistinctsMinPartGt (n - k ^ 2 - 2 * r) k
    have hcardT : #T = ∑ r ∈ Finset.range ((n - k ^ 2) / 2 + 1),
        #(distincts r) * oddDistinctCountMinPartGt (n - k ^ 2 - 2 * r) k := by
      simp [T, Finset.card_sigma, Finset.card_product, oddDistinctCountMinPartGt_def]
    rw [← hcardT]
    refine Finset.card_bij
      (fun p hp ↦
        let pe := p.parts.filter Even
        let r := (pe.map (· / 2)).sum
        let po := p.parts.filter (fun a ↦ Odd a ∧ 2 * k + 1 < a)
        ⟨r,
          ⟨⟨pe.map (· / 2),
              fun ha ↦ by
                obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
                obtain ⟨hb_mem, ⟨c, hc⟩⟩ := Multiset.mem_filter.mp hb
                have := p.parts_pos hb_mem; omega,
              rfl⟩,
           ⟨po,
              fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha),
              by
                have hmem := Finset.mem_filter.mp hp
                have hnd : p.parts.Nodup := mem_distincts_iff.mp hmem.1
                have hpe : 2 * r = pe.sum :=
                  two_mul_sum_div_two_even fun a ha ↦ (Multiset.mem_filter.mp ha).2
                have hsmall : (p.parts.filter (fun a ↦ Odd a ∧ a < 2 * k + 1)).sum = k ^ 2 := by
                  have hset : p.parts.filter (fun a ↦ Odd a ∧ a < 2 * k + 1) =
                      ((Finset.range k).image (fun j ↦ 2 * j + 1)).val := by
                    refine (Multiset.Nodup.ext (hnd.filter _)
                      ((Finset.range k).image (fun j ↦ 2 * j + 1)).nodup).mpr fun a ↦ ?_
                    simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_image,
                      Finset.mem_range]
                    constructor
                    · rintro ⟨_, ⟨j, rfl⟩, hlt⟩; exact ⟨j, by omega, by omega⟩
                    · rintro ⟨j, hj, rfl⟩
                      exact ⟨mem_parts_of_odd_lt_moex ⟨j, rfl⟩ (by rw [hmem.2]; omega),
                        ⟨j, rfl⟩, by omega⟩
                  rw [hset, sum_odd_range]
                have hsplit1 := congrArg Multiset.sum (Multiset.filter_add_not Even p.parts)
                rw [Multiset.sum_add, p.parts_sum] at hsplit1
                have hnot_even : p.parts.filter (fun a ↦ ¬ Even a) = p.parts.filter Odd := by
                  congr 1; ext a; exact Nat.not_even_iff_odd
                rw [hnot_even] at hsplit1
                have hsplit2 := congrArg Multiset.sum
                  (Multiset.filter_add_not (2 * k + 1 < ·) (p.parts.filter Odd))
                rw [Multiset.sum_add, Multiset.filter_filter, Multiset.filter_filter] at hsplit2
                have hf1 : (p.parts.filter fun a ↦ 2 * k + 1 < a ∧ Odd a) = po := by
                  congr 1; ext a; exact and_comm
                have hf2 : (p.parts.filter fun a ↦ ¬ 2 * k + 1 < a ∧ Odd a) =
                    p.parts.filter (fun a ↦ Odd a ∧ a < 2 * k + 1) := by
                  refine Multiset.filter_congr fun a ha ↦ ?_
                  have hne : a ≠ 2 * k + 1 := fun heq ↦
                    moex_notMem_parts p (hmem.2 ▸ heq ▸ ha)
                  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h1⟩⟩
                rw [hf1, hf2, hsmall] at hsplit2
                have hpe' : (p.parts.filter Even).sum = 2 * r := hpe.symm
                have hsum_all : 2 * r + (po.sum + k ^ 2) = n := by
                  rw [← hpe', hsplit2, hsplit1]
                change po.sum = n - k ^ 2 - 2 * r
                omega⟩⟩⟩) ?_ ?_ ?_
    · intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hnd : p.parts.Nodup := mem_distincts_iff.mp hmem.1
      have hpe : 2 * ((p.parts.filter Even).map (· / 2)).sum = (p.parts.filter Even).sum :=
        two_mul_sum_div_two_even fun a ha ↦ (Multiset.mem_filter.mp ha).2
      have hsmall : ((Finset.range k).image (fun j ↦ 2 * j + 1)).val ≤
          p.parts.filter (fun a ↦ ¬ Even a) := by
        rw [Multiset.le_iff_subset ((Finset.range k).image (fun j ↦ 2 * j + 1)).nodup]
        intro a ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
        rw [Finset.mem_range] at hj
        exact Multiset.mem_filter.mpr
          ⟨mem_parts_of_odd_lt_moex ⟨j, rfl⟩ (by rw [hmem.2]; omega),
            Nat.not_even_iff_odd.mpr ⟨j, rfl⟩⟩
      have hsum_small := multiset_sum_le_of_le hsmall
      rw [sum_odd_range] at hsum_small
      have hsplit := congrArg Multiset.sum (Multiset.filter_add_not Even p.parts)
      rw [Multiset.sum_add, p.parts_sum] at hsplit
      simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        mem_oddDistinctsMinPartGt_iff, mem_distincts_iff]
      refine ⟨by omega, ?_, hnd.filter _, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
      refine Multiset.Nodup.map_on (fun a ha b hb hab ↦ ?_) (hnd.filter _)
      obtain ⟨c, hc⟩ := (Multiset.mem_filter.mp ha).2
      obtain ⟨d, hd⟩ := (Multiset.mem_filter.mp hb).2
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      have hnd1 : p₁.parts.Nodup := mem_distincts_iff.mp h1.1
      have hnd2 : p₂.parts.Nodup := mem_distincts_iff.mp h2.1
      have hmap_eq : (p₁.parts.filter Even).map (· / 2) = (p₂.parts.filter Even).map (· / 2) :=
        congrArg (fun x : Sigma (fun r ↦ r.Partition × (n - k ^ 2 - 2 * r).Partition) ↦
          x.2.1.parts) heq
      have heven_eq : p₁.parts.filter Even = p₂.parts.filter Even := by
        refine (Multiset.Nodup.ext (hnd1.filter _) (hnd2.filter _)).mpr fun a ↦ ?_
        constructor
        · intro ha
          have ha_ev := (Multiset.mem_filter.mp ha).2
          obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp (hmap_eq ▸ Multiset.mem_map_of_mem _ ha)
          obtain ⟨c, hc⟩ := ha_ev; obtain ⟨d, hd⟩ := (Multiset.mem_filter.mp hb).2
          have : b = a := by omega
          exact this ▸ hb
        · intro ha
          have ha_ev := (Multiset.mem_filter.mp ha).2
          obtain ⟨b, hb, hba⟩ :=
            Multiset.mem_map.mp (hmap_eq.symm ▸ Multiset.mem_map_of_mem _ ha)
          obtain ⟨c, hc⟩ := ha_ev; obtain ⟨d, hd⟩ := (Multiset.mem_filter.mp hb).2
          have : b = a := by omega
          exact this ▸ hb
      have hodd_gt_eq : p₁.parts.filter (fun a ↦ Odd a ∧ 2 * k + 1 < a) =
          p₂.parts.filter (fun a ↦ Odd a ∧ 2 * k + 1 < a) :=
        congrArg (fun x : Sigma (fun r ↦ r.Partition × (n - k ^ 2 - 2 * r).Partition) ↦
          x.2.2.parts) heq
      ext1
      refine (Multiset.Nodup.ext hnd1 hnd2).mpr fun a ↦ ?_
      rcases Nat.even_or_odd a with ha_ev | ha_odd
      · simpa [Multiset.mem_filter, ha_ev] using congrArg (a ∈ ·) heven_eq
      · by_cases hgt : 2 * k + 1 < a
        · simpa [Multiset.mem_filter, ha_odd, hgt] using congrArg (a ∈ ·) hodd_gt_eq
        · by_cases heqa : a = 2 * k + 1
          · subst heqa
            exact ⟨fun h ↦ absurd (h1.2 ▸ h) (moex_notMem_parts p₁),
              fun h ↦ absurd (h2.2 ▸ h) (moex_notMem_parts p₂)⟩
          · have hlt : a < 2 * k + 1 := by omega
            exact ⟨fun _ ↦ mem_parts_of_odd_lt_moex ha_odd (h2.2 ▸ hlt),
              fun _ ↦ mem_parts_of_odd_lt_moex ha_odd (h1.2 ▸ hlt)⟩
    · rintro ⟨r, ⟨pe, po⟩⟩ hmem
      simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        mem_oddDistinctsMinPartGt_iff, mem_distincts_iff] at hmem
      obtain ⟨hr, hpe_nd, hpo_nd, hpo_prop⟩ := hmem
      let evParts := pe.parts.map (2 * ·)
      let smallOdd := ((Finset.range k).image (fun j ↦ 2 * j + 1)).val
      have hev_nd : evParts.Nodup := hpe_nd.map fun a b hab ↦ by omega
      have hsmall_nd : smallOdd.Nodup := ((Finset.range k).image (fun j ↦ 2 * j + 1)).nodup
      have hd1 : Disjoint evParts smallOdd := by
        rw [Multiset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha2)
        omega
      have hd2 : Disjoint (evParts + smallOdd) po.parts := by
        rw [Multiset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨⟨c, hc⟩, hgt⟩ := hpo_prop a ha2
        rcases Multiset.mem_add.mp ha1 with h1 | h2
        · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp h1; omega
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp h2)
          rw [Finset.mem_range] at hj; omega
      have hsum_ev : evParts.sum = 2 * r := by
        change (pe.parts.map (2 * ·)).sum = 2 * r
        rw [Multiset.sum_map_mul_left, Multiset.map_id', pe.parts_sum]
      have hsum_small : smallOdd.sum = k ^ 2 := sum_odd_range k
      let p : n.Partition :=
        ⟨evParts + smallOdd + po.parts,
          fun ha ↦ by
            rcases Multiset.mem_add.mp ha with h12 | h3
            · rcases Multiset.mem_add.mp h12 with h1 | h2
              · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp h1
                have := pe.parts_pos hb; omega
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp h2); omega
            · exact po.parts_pos h3,
          by rw [Multiset.sum_add, Multiset.sum_add, hsum_ev, hsum_small, po.parts_sum]; omega⟩
      have hp_nd : p.parts.Nodup :=
        Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr ⟨hev_nd, hsmall_nd, hd1⟩, hpo_nd, hd2⟩
      have hp_moex : moex p = 2 * k + 1 := by
        rw [moex_eq_iff]
        refine ⟨⟨k, rfl⟩, ?_, fun j ⟨m, hm⟩ hlt ↦ ?_⟩
        · intro h
          rcases Multiset.mem_add.mp h with h12 | h3
          · rcases Multiset.mem_add.mp h12 with h1 | h2
            · obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h1; omega
            · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (Finset.mem_val.mp h2)
              rw [Finset.mem_range] at hj; omega
          · have := (hpo_prop _ h3).2; omega
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
            (Finset.mem_val.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega),
              by omega⟩)))))
      refine ⟨p, Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr hp_nd, hp_moex⟩, ?_⟩
      have hfilt_ev : p.parts.filter Even = evParts := by
        change (evParts + smallOdd + po.parts).filter Even = evParts
        rw [Multiset.filter_add, Multiset.filter_add,
          Multiset.filter_eq_self.mpr (fun a ha ↦ by
            obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact ⟨b, by ring⟩),
          Multiset.filter_eq_nil.mpr (fun a ha ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
            exact Nat.not_even_iff_odd.mpr ⟨j, rfl⟩),
          Multiset.filter_eq_nil.mpr (fun a ha ↦ Nat.not_even_iff_odd.mpr (hpo_prop a ha).1),
          add_zero, add_zero]
      have hmap_ev : (p.parts.filter Even).map (· / 2) = pe.parts := by
        rw [hfilt_ev, Multiset.map_map]
        have hcomp : ((· / 2) ∘ (2 * ·)) = fun x ↦ x := funext fun a ↦ by simp
        rw [hcomp, Multiset.map_id']
      have hfilt_po : p.parts.filter (fun a ↦ Odd a ∧ 2 * k + 1 < a) = po.parts := by
        change (evParts + smallOdd + po.parts).filter (fun a ↦ Odd a ∧ 2 * k + 1 < a) = po.parts
        rw [Multiset.filter_add, Multiset.filter_add,
          Multiset.filter_eq_nil.mpr (fun a ha ↦ by
            obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
            rintro ⟨⟨c, hc⟩, _⟩; omega),
          Multiset.filter_eq_nil.mpr (fun a ha ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
            rw [Finset.mem_range] at hj; omega),
          Multiset.filter_eq_self.mpr hpo_prop, zero_add, zero_add]
      have hr_eq : ((p.parts.filter Even).map (· / 2)).sum = r := by
        rw [hmap_ev, pe.parts_sum]
      exact sigma_prod_parts_ext (f := id) (g := fun r ↦ n - k ^ 2 - 2 * r)
        hr_eq hmap_ev hfilt_po
  · rw [distinctCountMoexEq_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hsub : ((Finset.range k).image (fun j ↦ 2 * j + 1)).val ≤ p.parts := by
      rw [Multiset.le_iff_subset ((Finset.range k).image (fun j ↦ 2 * j + 1)).nodup]
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
      rw [Finset.mem_range] at hj
      exact mem_parts_of_odd_lt_moex ⟨j, rfl⟩ (by rw [hmem.2]; omega)
    have hsum := multiset_sum_le_of_le hsub
    rw [sum_odd_range, p.parts_sum] at hsum
    omega

/-! ### Maximal Excludant (`maex`) Fiber Decomposition -/

/-- Expressing $\sigma_d\mathrm{maex}(n)$ as $\sum_{k=1}^{n} k\,p_{d, k}(n)$. -/
theorem sigmaDMaex_eq_sum_distinctCountMaexEq (n : ℕ) :
    sigmaDMaex n = ∑ k ∈ Finset.Icc 1 n, k * distinctCountMaexEq k n := by
  rw [sigmaDMaex_def]
  have hfiber : ∑ p ∈ distincts n, maex p =
      ∑ k ∈ Finset.range (n + 1), ∑ p ∈ (distincts n).filter (fun p ↦ maex p = k), maex p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := maex) (t := Finset.range (n + 1))]
    intro p _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (maex_le p))
  rw [hfiber, Finset.sum_range_succ']
  have hzero : ∑ p ∈ (distincts n).filter (fun p ↦ maex p = 0), maex p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ (Finset.mem_filter.mp hp).2
  rw [hzero, add_zero]
  have hrange : (Finset.range n).sum (fun k ↦
      ∑ p ∈ (distincts n).filter (fun p ↦ maex p = k + 1), maex p) =
      ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ (distincts n).filter (fun p ↦ maex p = k), maex p := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrange]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun p hp ↦ (Finset.mem_filter.mp hp).2), Finset.sum_const, smul_eq_mul,
    mul_comm, distinctCountMaexEq_def]

/-- Exact block-decomposition formula for $p_{d, k}(n)$ ($k \ge 1$):
a distinct-part partition of `n` with $\mathrm{maex}(\pi) = k \ge 1$ decomposes uniquely into a
distinct-part partition with all parts $< k$ and a nonempty consecutive block
$\{k + 1, \dots, k + m\}$ of sum $m(m+1)/2 + k m$. -/
theorem distinctCountMaexEq_eq {k n : ℕ} (hk : 1 ≤ k) :
    distinctCountMaexEq k n =
      ∑ m ∈ Finset.Icc 1 n,
        if m * (m + 1) / 2 + k * m ≤ n then
          distinctCountPartLt (n - (m * (m + 1) / 2 + k * m)) k
        else 0 := by
  rw [distinctCountMaexEq_def]
  let T := (Finset.Icc 1 n).sigma fun m ↦
    if m * (m + 1) / 2 + k * m ≤ n then distinctsPartLt (n - (m * (m + 1) / 2 + k * m)) k
    else ∅
  have hcardT : #T = ∑ m ∈ Finset.Icc 1 n,
      if m * (m + 1) / 2 + k * m ≤ n then
        distinctCountPartLt (n - (m * (m + 1) / 2 + k * m)) k
      else 0 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp [distinctCountPartLt_def]
  rw [← hcardT]
  refine Finset.card_bij
    (fun p hp ↦
      let m := p.largestPart - k
      ⟨m, ⟨p.parts.filter (· < k),
        fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha),
        by
          have hmem := Finset.mem_filter.mp hp
          have hnd : p.parts.Nodup := mem_distincts_iff.mp hmem.1
          have hn : 0 < n := by
            by_contra h0
            have h0' : n = 0 := by omega
            subst h0'
            have := hmem.2; rw [maex_zero] at this; omega
          have hk_lt : k < p.largestPart := hmem.2 ▸ maex_lt_largestPart hn p
          have hgt : p.parts.filter (fun a ↦ ¬ a < k) = (Finset.Icc (k + 1) (k + m)).val := by
            refine (Multiset.Nodup.ext (hnd.filter _) (Finset.Icc (k + 1) (k + m)).nodup).mpr
              fun a ↦ ?_
            simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc, not_lt]
            constructor
            · rintro ⟨ha, hka⟩
              have hne : a ≠ k := fun heq ↦ maex_notMem_parts p (hmem.2 ▸ heq ▸ ha)
              have hle := le_largestPart_of_mem ha
              exact ⟨by omega, by omega⟩
            · rintro ⟨ha1, ha2⟩
              by_cases htop : a = p.largestPart
              · exact ⟨htop ▸ largestPart_mem_parts hn p, by omega⟩
              · exact ⟨mem_parts_of_maex_lt_lt_largestPart (by rw [hmem.2]; omega) (by omega),
                  by omega⟩
          have hsum_gt : (p.parts.filter (fun a ↦ ¬ a < k)).sum = m * (m + 1) / 2 + k * m := by
            rw [hgt, sum_Icc_shift]
          have hsplit := congrArg Multiset.sum (Multiset.filter_add_not (· < k) p.parts)
          rw [Multiset.sum_add, p.parts_sum, hsum_gt] at hsplit
          omega⟩⟩) ?_ ?_ ?_
  · intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hnd : p.parts.Nodup := mem_distincts_iff.mp hmem.1
    have hn : 0 < n := by
      by_contra h0
      have h0' : n = 0 := by omega
      subst h0'
      have := hmem.2; rw [maex_zero] at this; omega
    have hk_lt : k < p.largestPart := hmem.2 ▸ maex_lt_largestPart hn p
    have hl_le : p.largestPart ≤ n := largestPart_le p
    set m := p.largestPart - k
    have hsub_le : (Finset.Icc (k + 1) (k + m)).val ≤ p.parts := by
      rw [Multiset.le_iff_subset (Finset.Icc (k + 1) (k + m)).nodup]
      intro a ha
      have ha' := Finset.mem_Icc.mp (Finset.mem_val.mp ha)
      by_cases htop : a = p.largestPart
      · exact htop ▸ largestPart_mem_parts hn p
      · exact mem_parts_of_maex_lt_lt_largestPart (by rw [hmem.2]; omega) (by omega)
    have hsum_le := multiset_sum_le_of_le hsub_le
    rw [sum_Icc_shift, p.parts_sum] at hsum_le
    simp only [T, Finset.mem_sigma, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [ite_eq_left hsum_le, mem_distinctsPartLt_iff, mem_distincts_iff]
    exact ⟨hnd.filter _, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_filter.mp hp₁
    have h2 := Finset.mem_filter.mp hp₂
    have hnd1 : p₁.parts.Nodup := mem_distincts_iff.mp h1.1
    have hnd2 : p₂.parts.Nodup := mem_distincts_iff.mp h2.1
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have := h1.2; rw [maex_zero] at this; omega
      · exact hpos
    have hk1 : k < p₁.largestPart := h1.2 ▸ maex_lt_largestPart hn p₁
    have hk2 : k < p₂.largestPart := h2.2 ▸ maex_lt_largestPart hn p₂
    have hm_eq : p₁.largestPart - k = p₂.largestPart - k := congrArg Sigma.fst heq
    have hl_eq : p₁.largestPart = p₂.largestPart := by omega
    have hlt_eq : p₁.parts.filter (· < k) = p₂.parts.filter (· < k) :=
      congrArg (fun x : Sigma (fun m ↦ (n - (m * (m + 1) / 2 + k * m)).Partition) ↦ x.2.parts) heq
    ext1
    refine (Multiset.Nodup.ext hnd1 hnd2).mpr fun a ↦ ?_
    by_cases ha : a < k
    · simpa [Multiset.mem_filter, ha] using congrArg (a ∈ ·) hlt_eq
    · by_cases heqa : a = k
      · subst heqa
        exact ⟨fun h ↦ absurd (h1.2 ▸ h) (maex_notMem_parts p₁),
          fun h ↦ absurd (h2.2 ▸ h) (maex_notMem_parts p₂)⟩
      · by_cases hle : a ≤ p₁.largestPart
        · have h1m : a ∈ p₁.parts := by
            by_cases htop : a = p₁.largestPart
            · exact htop ▸ largestPart_mem_parts hn p₁
            · exact mem_parts_of_maex_lt_lt_largestPart (by rw [h1.2]; omega) (by omega)
          have h2m : a ∈ p₂.parts := by
            rw [hl_eq] at hle
            by_cases htop : a = p₂.largestPart
            · exact htop ▸ largestPart_mem_parts hn p₂
            · exact mem_parts_of_maex_lt_lt_largestPart (by rw [h2.2]; omega) (by omega)
          exact ⟨fun _ ↦ h2m, fun _ ↦ h1m⟩
        · exact ⟨fun h ↦ absurd (le_largestPart_of_mem h) hle,
            fun h ↦ absurd (hl_eq ▸ le_largestPart_of_mem h) hle⟩
  · rintro ⟨m, q⟩ hmem
    simp only [T, Finset.mem_sigma, Finset.mem_Icc] at hmem
    obtain ⟨⟨hm1, _⟩, hq_if⟩ := hmem
    split_ifs at hq_if with hle
    · rw [mem_distinctsPartLt_iff, mem_distincts_iff] at hq_if
      obtain ⟨hq_nd, hq_lt⟩ := hq_if
      let block := (Finset.Icc (k + 1) (k + m)).val
      have hdisj : Disjoint q.parts block := by
        rw [Multiset.disjoint_left]
        intro a ha1 ha2
        have := hq_lt a ha1
        have := (Finset.mem_Icc.mp (Finset.mem_val.mp ha2)).1
        omega
      have hsum_b : block.sum = m * (m + 1) / 2 + k * m := sum_Icc_shift k m
      let p : n.Partition :=
        ⟨q.parts + block,
          fun ha ↦ (Multiset.mem_add.mp ha).elim q.parts_pos (fun h2 ↦
            have := (Finset.mem_Icc.mp (Finset.mem_val.mp h2)).1; by omega),
          by rw [Multiset.sum_add, q.parts_sum, hsum_b]; omega⟩
      have hp_nd : p.parts.Nodup :=
        Multiset.nodup_add.mpr ⟨hq_nd, (Finset.Icc (k + 1) (k + m)).nodup, hdisj⟩
      have hn : 0 < n := by
        have : 0 < k * m := Nat.mul_pos hk hm1; omega
      have hp_max : p.largestPart = k + m := by
        rw [largestPart_eq_iff (by omega)]
        refine ⟨Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr
            (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))), fun a ha ↦ ?_⟩
        rcases Multiset.mem_add.mp ha with h1 | h2
        · have := hq_lt a h1; omega
        · exact (Finset.mem_Icc.mp (Finset.mem_val.mp h2)).2
      have hp_maex : maex p = k := by
        rw [maex_eq_iff hn, hp_max]
        refine ⟨by omega, ?_, fun j hj1 hj2 ↦ ?_⟩
        · intro h
          rcases Multiset.mem_add.mp h with h1 | h2
          · have := hq_lt k h1; omega
          · have := (Finset.mem_Icc.mp (Finset.mem_val.mp h2)).1; omega
        · exact Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
      refine ⟨p, Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr hp_nd, hp_maex⟩, ?_⟩
      have hm_eq : p.largestPart - k = m := by rw [hp_max]; omega
      have hfilt : p.parts.filter (· < k) = q.parts := by
        change (q.parts + block).filter (· < k) = q.parts
        rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hq_lt,
          Multiset.filter_eq_nil.mpr (fun a ha ↦ by
            have := (Finset.mem_Icc.mp (Finset.mem_val.mp ha)).1; omega),
          add_zero]
      exact sigma_parts_ext (f := fun m ↦ n - (m * (m + 1) / 2 + k * m)) hm_eq hfilt
    · exact absurd hq_if (Finset.notMem_empty q)

end Papers.arxiv_2105_13875
