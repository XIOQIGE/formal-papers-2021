module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
   "Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302,
   https://arxiv.org/abs/2109.08302. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
"Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302 (v1),
https://arxiv.org/abs/2109.08302.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08302.RackModel

import Mathlib.Data.Finset.Powerset

/-!
# Rack-Aware and Universally Error-Resilient Cut-Set Bounds

This module proves the Section 1 rack-aware cut-set bound (Equation (1), ``) and
its universally error-resilient (UER) generalization (Equation (2), ``) of
`arXiv:2109.08302v1` (*Rack-Aware MSR Codes with Multiple Erasure Tolerance* by Jiaojiao Wang,
Dabin Zheng, and Shenghua Li), together with optimality corollaries for `HasUEROptimalRepair` and
`IsMSRRCode`.

## Main declarations

* `Papers.arxiv_2109_08302.rackAware_uer_cutSet_bound`,
  `Papers.arxiv_2109_08302.rackAware_rat_uer_cutSet_bound`
* `Papers.arxiv_2109_08302.rackAware_cutSet_bound`,
  `Papers.arxiv_2109_08302.rackAware_rat_cutSet_bound`,
  `Papers.arxiv_2109_08302.rackAware_linear_cutSet_bound`
* `Papers.arxiv_2109_08302.HasUEROptimalRepair.optimal_of_hasRackAwareUERRepair`,
  `Papers.arxiv_2109_08302.IsMSRRCode.optimal_of_hasRackAwareRepair`

## Source correspondence

* `main.tex` (`arXiv:2109.08302v1`), Section 1:
  Equation (1) (``, line 127) and Equation (2) (``, line 135).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_08302

private lemma card_mul_le_mul_sum_of_powersetCard_le {ι : Type*}
    {D : Finset ι} {d m ℓ : ℕ} (hD : D.card = d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (f : ι → ℕ) (hbound : ∀ T ∈ D.powersetCard m, ℓ ≤ ∑ i ∈ T, f i) :
    d * ℓ ≤ m * ∑ i ∈ D, f i := by
  classical
  have hsum_all : (D.powersetCard m).card * ℓ ≤ ∑ T ∈ D.powersetCard m, ∑ i ∈ T, f i := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun T hT ↦ hbound T hT
  have hswap :
      ∑ T ∈ D.powersetCard m, ∑ i ∈ T, f i =
        ∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * f i := by
    calc
      ∑ T ∈ D.powersetCard m, ∑ i ∈ T, f i
          = ∑ T ∈ D.powersetCard m, ∑ i ∈ D, (if i ∈ T then f i else 0) := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hTsub : T ⊆ D := (Finset.mem_powersetCard.mp hT).1
            exact (Finset.sum_congr rfl fun i hiT ↦ by simp [hiT]).trans
              (Finset.sum_subset hTsub fun i _ hiT ↦ by simp [hiT])
      _ = ∑ i ∈ D, ∑ T ∈ D.powersetCard m, (if i ∈ T then f i else 0) := Finset.sum_comm
      _ = ∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcount :
      ∀ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card = (d - 1).choose (m - 1) := by
    intro i hiD
    have hbij :
        ((D.powersetCard m).filter fun T ↦ i ∈ T).card =
          ((D.erase i).powersetCard (m - 1)).card := by
      refine Finset.card_bij (fun T _ ↦ T.erase i) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTm, hiT⟩
        rcases Finset.mem_powersetCard.mp hTm with ⟨hTD, hTcard⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase i hTD, ?_⟩
        rw [Finset.card_erase_of_mem hiT, hTcard]
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
      · intro U hU
        rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
        have hiU : i ∉ U := fun hi ↦ Finset.notMem_erase i D (hUsub hi)
        refine ⟨insert i U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hiD, hUsub.trans (Finset.erase_subset i D)⟩,
            by rw [Finset.card_insert_of_notMem hiU, hUcard]; omega⟩,
          Finset.mem_insert_self i U⟩, Finset.erase_insert hiU⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hiD, hD]
  rw [hswap] at hsum_all
  have hrhs :
      (∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * f i) =
        (d - 1).choose (m - 1) * ∑ i ∈ D, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hcount i hi]
  rw [hrhs, Finset.card_powersetCard, hD] at hsum_all
  have hchoose_mul : m * d.choose m = d * (d - 1).choose (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq d' m').symm
  have hmul : m * (d.choose m * ℓ) ≤ m * ((d - 1).choose (m - 1) * ∑ i ∈ D, f i) :=
    Nat.mul_le_mul_left m hsum_all
  have hmul2 : (d - 1).choose (m - 1) * (d * ℓ) ≤ (d - 1).choose (m - 1) * (m * ∑ i ∈ D, f i) := by
    calc
      (d - 1).choose (m - 1) * (d * ℓ) = (d * (d - 1).choose (m - 1)) * ℓ := by ring
      _ = (m * d.choose m) * ℓ := by rw [hchoose_mul]
      _ = m * (d.choose m * ℓ) := by ring
      _ ≤ m * ((d - 1).choose (m - 1) * ∑ i ∈ D, f i) := hmul
      _ = (d - 1).choose (m - 1) * (m * ∑ i ∈ D, f i) := by ring
  exact Nat.le_of_mul_le_mul_left hmul2 (Nat.choose_pos (by omega))

private lemma sum_sub_eq_sum_toFinset {ν : Type*} (D : Set ν) [Fintype D]
    [DecidablePred (· ∈ D)] (β : D → ℕ) :
    ∑ i : D, β i = ∑ i ∈ D.toFinset, (fun x ↦ if hx : x ∈ D then β ⟨x, hx⟩ else 0) i :=
  Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Set.mem_toFinset.mpr i.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, Set.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ by
      by_cases h : i.1 ∈ D
      · simp [h]
      · exact absurd i.2 h

private lemma sum_finset_subtype_eq {ν : Type*} (D : Set ν) [DecidablePred (· ∈ D)]
    (β : D → ℕ) (T : Finset ν) (hSD : (T : Set ν) ⊆ D) :
    ∑ i : T, β ⟨i.1, hSD i.2⟩ = ∑ i ∈ T, (fun x ↦ if hx : x ∈ D then β ⟨x, hx⟩ else 0) i := by
  refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (hSD i.2) h

/-- **Universally Error-Resilient (UER) Rack-Aware Cut-Set Bound** (``): for any
`(n_bar * u, k)` MDS array code `C` over a finite field `F` with `1 ≤ k_bar`, `k_bar * u ≤ k`, and
`k_bar + 2 * e_bar ≤ d_bar`, any UER rack-aware repair scheme recovering `h = F_fail.ncard`
failed nodes in host rack `i_star` from `d_bar = D.ncard` helper racks while tolerating up to
`e_bar` erroneous helper racks satisfies
`d_bar * (h * Fintype.card α) ≤ (d_bar - 2 * e_bar - k_bar + 1) * ∑ i : D, β i`. -/
theorem rackAware_uer_cutSet_bound {F α : Type*} [Field F] [Finite F] [Fintype α]
    {n_bar u k k_bar h d_bar e_bar : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    (hmds : TauCeti.IsMDSArrayCode C k)
    (hk_bar : 1 ≤ k_bar) (hku : k_bar * u ≤ k)
    (hke : k_bar + 2 * e_bar ≤ d_bar)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)}
    (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} [Fintype D] (hD : D.ncard = d_bar)
    {β : D → ℕ}
    (hrep : HasRackAwareUERRepair (C : Set (Fin n_bar × Fin u → α → F)) i_star F_fail D e_bar β) :
    d_bar * (h * Fintype.card α) ≤ (d_bar - 2 * e_bar - k_bar + 1) * ∑ i : D, β i := by
  classical
  obtain ⟨hi_star, helper, recover, hrec⟩ := (hasRackAwareUERRepair_def ..).mp hrep
  let β_ext : Fin n_bar → ℕ := fun i ↦ if hi : i ∈ D then β ⟨i, hi⟩ else 0
  rw [sum_sub_eq_sum_toFinset]
  have hD_card : D.toFinset.card = d_bar := by rwa [Set.ncard_eq_toFinset_card'] at hD
  refine card_mul_le_mul_sum_of_powersetCard_le hD_card (by omega) (by omega) β_ext ?_
  intro T hT
  rcases Finset.mem_powersetCard.mp hT with ⟨hTD, hTcard⟩
  have hSD : (T : Set (Fin n_bar)) ⊆ D := fun i hi ↦ Set.mem_toFinset.mp (hTD hi)
  have hDT_card : (D \ (T : Set (Fin n_bar))).ncard = (k_bar - 1) + 2 * e_bar := by
    have hdisj : Disjoint (D \ (T : Set (Fin n_bar))) (T : Set (Fin n_bar)) :=
      disjoint_sdiff_self_left
    have hsum := Set.ncard_union_eq hdisj
    rw [Set.sdiff_union_of_subset hSD, hD, Set.ncard_coe_finset, hTcard] at hsum
    omega
  obtain ⟨K0, hK0_sub, hK0_card⟩ :=
    Set.exists_subset_card_eq (by omega : k_bar - 1 ≤ (D \ (T : Set (Fin n_bar))).ncard)
  let E : Set (Fin n_bar) := (D \ (T : Set (Fin n_bar))) \ K0
  have hE_card : E.ncard = 2 * e_bar := by
    have hdisj : Disjoint E K0 := disjoint_sdiff_self_left
    have hsum := Set.ncard_union_eq hdisj
    rw [Set.sdiff_union_of_subset hK0_sub, hDT_card, hK0_card] at hsum
    omega
  obtain ⟨E₁, hE₁_sub, hE₁_card⟩ :=
    Set.exists_subset_card_eq (by omega : e_bar ≤ E.ncard)
  let E₂ : Set (Fin n_bar) := E \ E₁
  have hE₂_card : E₂.ncard = e_bar := by
    have hdisj : Disjoint E₂ E₁ := disjoint_sdiff_self_left
    have hsum := Set.ncard_union_eq hdisj
    rw [Set.sdiff_union_of_subset hE₁_sub, hE_card, hE₁_card] at hsum
    omega
  let S_racks : Set (Fin n_bar) := insert i_star K0
  have hi_star_not_K0 : i_star ∉ K0 := fun hiK ↦ hi_star (hK0_sub hiK).1
  have hSracks_card : S_racks.ncard = k_bar := by
    rw [Set.ncard_insert_of_notMem hi_star_not_K0, hK0_card]
    omega
  let S_nodes : Set (Fin n_bar × Fin u) := S_racks ×ˢ Set.univ
  have hSnodes_card : S_nodes.ncard = k_bar * u := by
    rw [Set.ncard_prod, hSracks_card, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hk_univ : k ≤ (Set.univ : Set (Fin n_bar × Fin u)).ncard := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hmds.le_card
  have hcompl_le : k - k_bar * u ≤ S_nodesᶜ.ncard := by
    have hsum := Set.ncard_add_ncard_compl S_nodes
    rw [← Set.ncard_univ, hSnodes_card] at hsum
    omega
  obtain ⟨S_extra, hSextra_sub, hSextra_card⟩ := Set.exists_subset_card_eq hcompl_le
  let S_full : Set (Fin n_bar × Fin u) := S_nodes ∪ S_extra
  have hSnodes_sub : S_nodes ⊆ S_full := Set.subset_union_left
  have hSfull_card : S_full.ncard = k := by
    have hdisj : Disjoint S_nodes S_extra :=
      Set.disjoint_left.mpr fun _ hx hxe ↦ (hSextra_sub hxe) hx
    rw [Set.ncard_union_eq hdisj, hSnodes_card, hSextra_card]
    omega
  let putV : (F_fail → α → F) → (S_full → α → F) := fun v x ↦
    if hx : x.1.1 = i_star ∧ x.1.2 ∈ F_fail then v ⟨x.1.2, hx.2⟩ else 0
  let cOf : (F_fail → α → F) → C := fun v ↦ (hmds.equiv hSfull_card).symm (putV v)
  have hcOf_fail : ∀ (v : F_fail → α → F) (g : F_fail), (cOf v).1 (i_star, g.1) = v g := by
    intro v g
    have hmem : (i_star, g.1) ∈ S_full :=
      hSnodes_sub ⟨Set.mem_insert i_star K0, Set.mem_univ g.1⟩
    have hval := hmds.equiv_symm_apply hSfull_card (putV v) ⟨(i_star, g.1), hmem⟩
    simpa [cOf, putV, g.2] using hval
  have hcOf_surv : ∀ (v : F_fail → α → F) (g : ↥F_failᶜ), (cOf v).1 (i_star, g.1) = 0 := by
    intro v g
    have hmem : (i_star, g.1) ∈ S_full :=
      hSnodes_sub ⟨Set.mem_insert i_star K0, Set.mem_univ g.1⟩
    have hval := hmds.equiv_symm_apply hSfull_card (putV v) ⟨(i_star, g.1), hmem⟩
    have hgnot : g.1 ∉ F_fail := g.2
    simpa [cOf, putV, hgnot] using hval
  have hcOf_K0 : ∀ (v : F_fail → α → F) {i : Fin n_bar}, i ∈ K0 → ∀ g : Fin u,
      (cOf v).1 (i, g) = 0 := by
    intro v i hiK0 g
    have hmem : (i, g) ∈ S_full :=
      hSnodes_sub ⟨Set.mem_insert_of_mem i_star hiK0, Set.mem_univ g⟩
    have hval := hmds.equiv_symm_apply hSfull_card (putV v) ⟨(i, g), hmem⟩
    have hne : i ≠ i_star := fun heq ↦ hi_star_not_K0 (heq ▸ hiK0)
    simpa [cOf, putV, hne] using hval
  let φ : (F_fail → α → F) → (∀ i : T, Fin (β ⟨i.1, hSD i.2⟩) → F) :=
    fun v i ↦ helper ⟨i.1, hSD i.2⟩ (fun g ↦ (cOf v).1 (i.1, g))
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ hv
    let dl₁ : ∀ i : D, Fin (β i) → F := fun i ↦ helper i (fun g ↦ (cOf v₁).1 (i.1, g))
    let dl₂ : ∀ i : D, Fin (β i) → F := fun i ↦ helper i (fun g ↦ (cOf v₂).1 (i.1, g))
    let y : ∀ i : D, Fin (β i) → F := fun i ↦ if i.1 ∈ E₂ then dl₂ i else dl₁ i
    let err₁ : ∀ i : D, Fin (β i) → F := fun i ↦ y i - dl₁ i
    let err₂ : ∀ i : D, Fin (β i) → F := fun i ↦ y i - dl₂ i
    have hy₁ : (fun i : D ↦ dl₁ i + err₁ i) = y := by
      ext i b
      simp [err₁]
    have hy₂ : (fun i : D ↦ dl₂ i + err₂ i) = y := by
      ext i b
      simp [err₂]
    have herr₁_sub : Subtype.val '' {i : D | err₁ i ≠ 0} ⊆ E₂ := by
      rintro _ ⟨i, hi, rfl⟩
      by_contra hnot
      apply hi
      simp [err₁, y, hnot]
    have herr₁_card : {i : D | err₁ i ≠ 0}.ncard ≤ e_bar := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard herr₁_sub).trans_eq hE₂_card
    have herr₂_sub : Subtype.val '' {i : D | err₂ i ≠ 0} ⊆ E₁ := by
      rintro _ ⟨i, hi, rfl⟩
      by_cases hiE₂ : i.1 ∈ E₂
      · exfalso
        apply hi
        simp [err₂, y, hiE₂]
      · by_cases hiT : i.1 ∈ (T : Set (Fin n_bar))
        · exfalso
          apply hi
          have hT_eq : dl₁ i = dl₂ i := congrFun hv ⟨i.1, hiT⟩
          simp [err₂, y, hiE₂, hT_eq]
        · by_cases hiK0 : i.1 ∈ K0
          · exfalso
            apply hi
            have hK1 : (fun g ↦ (cOf v₁).1 (i.1, g)) = 0 := funext (hcOf_K0 v₁ hiK0)
            have hK2 : (fun g ↦ (cOf v₂).1 (i.1, g)) = 0 := funext (hcOf_K0 v₂ hiK0)
            simp [err₂, y, hiE₂, dl₁, dl₂, hK1, hK2]
          · have hiE : i.1 ∈ E := ⟨⟨i.2, hiT⟩, hiK0⟩
            by_contra hiE₁
            exact hiE₂ ⟨hiE, hiE₁⟩
    have herr₂_card : {i : D | err₂ i ≠ 0}.ncard ≤ e_bar := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard herr₂_sub).trans_eq hE₁_card
    have hrec₁ := hrec (cOf v₁).1 (cOf v₁).2 err₁ herr₁_card
    have hrec₂ := hrec (cOf v₂).1 (cOf v₂).2 err₂ herr₂_card
    have hsurv₁ : (fun g : ↥F_failᶜ ↦ (cOf v₁).1 (i_star, g.1)) = 0 := funext (hcOf_surv v₁)
    have hsurv₂ : (fun g : ↥F_failᶜ ↦ (cOf v₂).1 (i_star, g.1)) = 0 := funext (hcOf_surv v₂)
    have hfail₁ : (fun g : F_fail ↦ (cOf v₁).1 (i_star, g.1)) = v₁ := funext (hcOf_fail v₁)
    have hfail₂ : (fun g : F_fail ↦ (cOf v₂).1 (i_star, g.1)) = v₂ := funext (hcOf_fail v₂)
    rw [hsurv₁, hy₁, hfail₁] at hrec₁
    rw [hsurv₂, hy₂, hfail₂] at hrec₂
    exact hrec₁.symm.trans hrec₂
  have hcard := Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_fun, Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card (α := α)] at hcard
  have hF_nat : Nat.card F_fail = h := by
    rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, hF_card]
  rw [hF_nat, ← pow_mul, mul_comm (Fintype.card α) h] at hcard
  simp only [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at hcard
  have hle := (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := F))).mp hcard
  exact hle.trans_eq (sum_finset_subtype_eq D β T hSD)

/-- Rational form of the UER rack-aware cut-set bound over a finite field (``). -/
theorem rackAware_rat_uer_cutSet_bound {F α : Type*} [Field F] [Finite F] [Fintype α]
    {n_bar u k k_bar h d_bar e_bar : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    (hmds : TauCeti.IsMDSArrayCode C k)
    (hk_bar : 1 ≤ k_bar) (hku : k_bar * u ≤ k)
    (hke : k_bar + 2 * e_bar ≤ d_bar)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)}
    (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} [Fintype D] (hD : D.ncard = d_bar)
    {β : D → ℕ}
    (hrep : HasRackAwareUERRepair (C : Set (Fin n_bar × Fin u → α → F)) i_star F_fail D e_bar β) :
    ((d_bar : ℚ) * (h : ℚ) * (Fintype.card α : ℚ)) /
      ((d_bar - 2 * e_bar - k_bar + 1 : ℕ) : ℚ) ≤ ∑ i : D, (β i : ℚ) := by
  have hnat := rackAware_uer_cutSet_bound hmds hk_bar hku hke hF_card hD hrep
  have hpos : (0 : ℚ) < ((d_bar - 2 * e_bar - k_bar + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < d_bar - 2 * e_bar - k_bar + 1)
  rw [div_le_iff₀ hpos]
  have hnat' : d_bar * h * Fintype.card α ≤ (∑ i : D, β i) * (d_bar - 2 * e_bar - k_bar + 1) := by
    calc
      d_bar * h * Fintype.card α = d_bar * (h * Fintype.card α) := by ring
      _ ≤ (d_bar - 2 * e_bar - k_bar + 1) * ∑ i : D, β i := hnat
      _ = (∑ i : D, β i) * (d_bar - 2 * e_bar - k_bar + 1) := by ring
  exact_mod_cast hnat'

/-- **Rack-Aware Cut-Set Bound (error-free exact repair over a finite field)**
(``). -/
theorem rackAware_cutSet_bound {F α : Type*} [Field F] [Finite F] [Fintype α]
    {n_bar u k k_bar h d_bar : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    (hmds : TauCeti.IsMDSArrayCode C k)
    (hk_bar : 1 ≤ k_bar) (hku : k_bar * u ≤ k)
    (hkd : k_bar ≤ d_bar)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)}
    (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} [Fintype D] (hD : D.ncard = d_bar)
    {β : D → ℕ}
    (hrep : HasRackAwareRepair (C : Set (Fin n_bar × Fin u → α → F)) i_star F_fail D β) :
    d_bar * (h * Fintype.card α) ≤ (d_bar - k_bar + 1) * ∑ i : D, β i := by
  simpa using rackAware_uer_cutSet_bound hmds hk_bar hku (e_bar := 0) (by omega) hF_card hD
    hrep.hasRackAwareUERRepair_zero

/-- Rational form of the error-free rack-aware cut-set bound over a finite field
(``). -/
theorem rackAware_rat_cutSet_bound {F α : Type*} [Field F] [Finite F] [Fintype α]
    {n_bar u k k_bar h d_bar : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    (hmds : TauCeti.IsMDSArrayCode C k)
    (hk_bar : 1 ≤ k_bar) (hku : k_bar * u ≤ k)
    (hkd : k_bar ≤ d_bar)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)}
    (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} [Fintype D] (hD : D.ncard = d_bar)
    {β : D → ℕ}
    (hrep : HasRackAwareRepair (C : Set (Fin n_bar × Fin u → α → F)) i_star F_fail D β) :
    ((d_bar : ℚ) * (h : ℚ) * (Fintype.card α : ℚ)) /
      ((d_bar - k_bar + 1 : ℕ) : ℚ) ≤ ∑ i : D, (β i : ℚ) := by
  simpa using rackAware_rat_uer_cutSet_bound hmds hk_bar hku (e_bar := 0) (by omega) hF_card hD
    hrep.hasRackAwareUERRepair_zero

/-- **Rack-Aware Linear Cut-Set Bound (over an arbitrary field)**. -/
theorem rackAware_linear_cutSet_bound {F α : Type*} [Field F] [Fintype α]
    {n_bar u k k_bar h d_bar : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    (hmds : TauCeti.IsMDSArrayCode C k)
    (hk_bar : 1 ≤ k_bar) (hku : k_bar * u ≤ k)
    (hkd : k_bar ≤ d_bar)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)}
    (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} [Fintype D] (hD : D.ncard = d_bar)
    {β : D → ℕ}
    (hrep : HasRackAwareLinearRepair C i_star F_fail D β) :
    d_bar * (h * Fintype.card α) ≤ (d_bar - k_bar + 1) * ∑ i : D, β i := by
  classical
  obtain ⟨hi_star, helper, recover, hrec⟩ := (hasRackAwareLinearRepair_def ..).mp hrep
  let β_ext : Fin n_bar → ℕ := fun i ↦ if hi : i ∈ D then β ⟨i, hi⟩ else 0
  rw [sum_sub_eq_sum_toFinset]
  have hD_card : D.toFinset.card = d_bar := by rwa [Set.ncard_eq_toFinset_card'] at hD
  refine card_mul_le_mul_sum_of_powersetCard_le hD_card (by omega) (by omega) β_ext ?_
  intro T hT
  rcases Finset.mem_powersetCard.mp hT with ⟨hTD, hTcard⟩
  have hSD : (T : Set (Fin n_bar)) ⊆ D := fun i hi ↦ Set.mem_toFinset.mp (hTD hi)
  let K0 : Set (Fin n_bar) := D \ (T : Set (Fin n_bar))
  have hK0_card : K0.ncard = k_bar - 1 := by
    have hdisj : Disjoint K0 (T : Set (Fin n_bar)) := disjoint_sdiff_self_left
    have hsum := Set.ncard_union_eq hdisj
    rw [Set.sdiff_union_of_subset hSD, hD, Set.ncard_coe_finset, hTcard] at hsum
    omega
  let S_racks : Set (Fin n_bar) := insert i_star K0
  have hi_star_not_K0 : i_star ∉ K0 := fun hiK ↦ hi_star hiK.1
  have hSracks_card : S_racks.ncard = k_bar := by
    rw [Set.ncard_insert_of_notMem hi_star_not_K0, hK0_card]
    omega
  let S_nodes : Set (Fin n_bar × Fin u) := S_racks ×ˢ Set.univ
  have hSnodes_card : S_nodes.ncard = k_bar * u := by
    rw [Set.ncard_prod, hSracks_card, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hk_univ : k ≤ (Set.univ : Set (Fin n_bar × Fin u)).ncard := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hmds.le_card
  have hcompl_le : k - k_bar * u ≤ S_nodesᶜ.ncard := by
    have hsum := Set.ncard_add_ncard_compl S_nodes
    rw [← Set.ncard_univ, hSnodes_card] at hsum
    omega
  obtain ⟨S_extra, hSextra_sub, hSextra_card⟩ := Set.exists_subset_card_eq hcompl_le
  let S_full : Set (Fin n_bar × Fin u) := S_nodes ∪ S_extra
  have hSnodes_sub : S_nodes ⊆ S_full := Set.subset_union_left
  have hSfull_card : S_full.ncard = k := by
    have hdisj : Disjoint S_nodes S_extra :=
      Set.disjoint_left.mpr fun _ hx hxe ↦ (hSextra_sub hxe) hx
    rw [Set.ncard_union_eq hdisj, hSnodes_card, hSextra_card]
    omega
  let putV : (F_fail → α → F) →ₗ[F] (S_full → α → F) :=
    { toFun := fun v x ↦
        if hx : x.1.1 = i_star ∧ x.1.2 ∈ F_fail then v ⟨x.1.2, hx.2⟩ else 0
      map_add' := fun v₁ v₂ ↦ by
        ext x a
        by_cases hx : x.1.1 = i_star ∧ x.1.2 ∈ F_fail <;> simp [hx]
      map_smul' := fun r v ↦ by
        ext x a
        by_cases hx : x.1.1 = i_star ∧ x.1.2 ∈ F_fail <;> simp [hx] }
  let extLin : (F_fail → α → F) →ₗ[F] C := (hmds.equiv hSfull_card).symm.toLinearMap.comp putV
  let rackAt : Fin n_bar → C →ₗ[F] (Fin u → α → F) := fun i ↦
    { toFun := fun c g ↦ c.1 (i, g)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let projT : (F_fail → α → F) →ₗ[F] (∀ i : T, Fin (β ⟨i.1, hSD i.2⟩) → F) :=
    LinearMap.pi fun i : T ↦ (helper ⟨i.1, hSD i.2⟩).comp ((rackAt i.1).comp extLin)
  have hproj_inj : Function.Injective projT := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hall : ∀ i : D, helper i (fun g ↦ (extLin v).1 (i.1, g)) = 0 := by
      intro i
      by_cases hiT : i.1 ∈ T
      · exact funext fun b ↦ congrFun (congrFun hv ⟨i.1, hiT⟩) b
      · have hrack0 : (fun g : Fin u ↦ (extLin v).1 (i.1, g)) = 0 := by
          ext g a
          have hmem : (i.1, g) ∈ S_full :=
            hSnodes_sub ⟨Set.mem_insert_of_mem i_star ⟨i.2, hiT⟩, Set.mem_univ g⟩
          have hval := hmds.equiv_symm_apply hSfull_card (putV v) ⟨(i.1, g), hmem⟩
          have hne : i.1 ≠ i_star := fun heq ↦ hi_star (heq ▸ i.2)
          simpa [extLin, putV, hne] using congrFun hval a
        rw [hrack0, map_zero]
    have hsurv0 : (fun g : ↥F_failᶜ ↦ (extLin v).1 (i_star, g.1)) = 0 := by
      ext g a
      have hmem : (i_star, g.1) ∈ S_full :=
        hSnodes_sub ⟨Set.mem_insert i_star K0, Set.mem_univ g.1⟩
      have hval := hmds.equiv_symm_apply hSfull_card (putV v) ⟨(i_star, g.1), hmem⟩
      have hgnot : g.1 ∉ F_fail := g.2
      simpa [extLin, putV, hgnot] using congrFun hval a
    have hfail : (fun g : F_fail ↦ (extLin v).1 (i_star, g.1)) = v := by
      ext g a
      have hmem : (i_star, g.1) ∈ S_full :=
        hSnodes_sub ⟨Set.mem_insert i_star K0, Set.mem_univ g.1⟩
      have hval := hmds.equiv_symm_apply hSfull_card (putV v) ⟨(i_star, g.1), hmem⟩
      simpa [extLin, putV, g.2] using congrFun hval a
    have hrec0 := hrec (extLin v).1 (extLin v).2
    have hall0 : (fun i : D ↦ helper i (fun g ↦ (extLin v).1 (i.1, g))) = 0 := funext hall
    rw [hsurv0, hall0, hfail, Prod.mk_zero_zero, map_zero] at hrec0
    exact hrec0.symm
  have hdim := LinearMap.finrank_le_finrank_of_injective hproj_inj
  have hcardF : Fintype.card F_fail = h := by
    rwa [Set.fintypeCard_eq_ncard]
  have hdom : Module.finrank F (F_fail → α → F) = h * Fintype.card α := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_fintype_fun_eq_card, hcardF]
  have hcod : Module.finrank F (∀ i : T, Fin (β ⟨i.1, hSD i.2⟩) → F) =
      ∑ i : T, β ⟨i.1, hSD i.2⟩ := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hdom, hcod] at hdim
  exact hdim.trans_eq (sum_finset_subtype_eq D β T hSD)

/-- Any code with `HasUEROptimalRepair` achieves the exact minimum repair download bandwidth
`(d_bar * h * Fintype.card α) / (d_bar - 2 * e_bar - k_bar + 1)` among all (possibly nonlinear)
UER rack-aware repair schemes over a finite field. -/
theorem HasUEROptimalRepair.optimal_of_hasRackAwareUERRepair
    {F α : Type*} [Field F] [Finite F] [Fintype α] {n_bar u : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {k k_bar h d_bar e_bar : ℕ}
    (hopt : HasUEROptimalRepair C k k_bar h d_bar e_bar)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} [Fintype D] (hi_star : i_star ∉ D) (hD : D.ncard = d_bar)
    {β' : D → ℕ}
    (hrep' : HasRackAwareUERRepair (C : Set (Fin n_bar × Fin u → α → F)) i_star F_fail D e_bar β') :
    ∃ β : D → ℕ, HasRackAwareUERLinearRepair C i_star F_fail D e_bar β ∧
      (∑ i : D, β i) = (d_bar * h * Fintype.card α) / (d_bar - 2 * e_bar - k_bar + 1) ∧
      (∑ i : D, β i) ≤ ∑ i : D, β' i := by
  rcases (hasUEROptimalRepair_def ..).mp hopt with
    ⟨hmds, hk_bar, hku, -, -, -, hke, -, -, hrep⟩
  obtain ⟨β, hlin, hbw⟩ := hrep i_star F_fail D hF_card hi_star hD
  rw [finsum_eq_sum_of_fintype] at hbw
  have hcut := rackAware_uer_cutSet_bound hmds hk_bar hku hke hF_card hD hrep'
  have hs_pos : 0 < d_bar - 2 * e_bar - k_bar + 1 := by omega
  have hdiv : ∑ i : D, β i = (d_bar * h * Fintype.card α) / (d_bar - 2 * e_bar - k_bar + 1) := by
    rw [← hbw, Nat.mul_div_cancel_left _ hs_pos]
  have hcut' : (d_bar - 2 * e_bar - k_bar + 1) * ∑ i : D, β i ≤
      (d_bar - 2 * e_bar - k_bar + 1) * ∑ i : D, β' i := by
    calc
      (d_bar - 2 * e_bar - k_bar + 1) * ∑ i : D, β i = d_bar * (h * Fintype.card α) := by
        rw [hbw]; ring
      _ ≤ (d_bar - 2 * e_bar - k_bar + 1) * ∑ i : D, β' i := hcut
  exact ⟨β, hlin, hdiv, Nat.le_of_mul_le_mul_left hcut' hs_pos⟩

/-- An MSRR code achieves the exact minimum repair download bandwidth
`(d_bar * h * Fintype.card α) / (d_bar - k_bar + 1)` among all (possibly nonlinear) rack-aware
repair schemes over a finite field. -/
theorem IsMSRRCode.optimal_of_hasRackAwareRepair
    {F α : Type*} [Field F] [Finite F] [Fintype α] {n_bar u : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {k k_bar h d_bar : ℕ}
    (hmsrr : IsMSRRCode C k k_bar h d_bar)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} [Fintype D] (hi_star : i_star ∉ D) (hD : D.ncard = d_bar)
    {β' : D → ℕ}
    (hrep' : HasRackAwareRepair (C : Set (Fin n_bar × Fin u → α → F)) i_star F_fail D β') :
    ∃ β : D → ℕ, HasRackAwareUERLinearRepair C i_star F_fail D 0 β ∧
      (∑ i : D, β i) = (d_bar * h * Fintype.card α) / (d_bar - k_bar + 1) ∧
      (∑ i : D, β i) ≤ ∑ i : D, β' i := by
  simpa using HasUEROptimalRepair.optimal_of_hasRackAwareUERRepair
    ((isMSRRCode_def ..).mp hmsrr) hF_card hi_star hD hrep'.hasRackAwareUERRepair_zero

end Papers.arxiv_2109_08302
