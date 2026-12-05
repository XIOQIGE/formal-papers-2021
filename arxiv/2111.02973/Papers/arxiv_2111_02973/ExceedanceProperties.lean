module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Martin Rubey, "An
   equidistribution involving invisible inversions", arXiv:2111.02973 (v1),
   https://arxiv.org/abs/2111.02973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02973.Exceedances

/-!
# Run-Set Reconstruction, Invisible Inversion Bottoms, and Global Ascents for $\chi_e$

This module formalizes the remaining results of Section 3 of Coopman and Rubey
(`arXiv:2111.02973v1`) under standard Lean axioms:

1. **Run-set reconstruction**: `chiE π₁ = chiE π₂ ↔ descRunSet π₁ = descRunSet π₂`
   (`chiE_eq_iff_descRunSet_eq`, Lemma `lem:runs`).
2. **Invisible inversion bottoms**: for any permutation `σ` extending `chiE π` with no further
   exceedances, `invisibleInversionBottoms σ = descentViewBottoms π`
   (`invisibleInversionBottoms_eq_of_agrees_chiE`, Lemma `lem:multiset`).
3. **Global ascents**: for any permutation `σ` extending `chiE π` with no further exceedances,
   `globalAscents σ = globalAscents π` (`globalAscents_eq_of_agrees_chiE`,
   Proposition `p:global_ascents`).
4. **Non-vacuity witnesses**: verification on the `Fin 9` running example
   `52 96 8731 4` (`375??89??`) and `Fin 4` examples.

## Main declarations

- `chiE_eq_iff_descRunSet_eq`.
- `weakDeficiencySet_eq_runTopSet_of_agrees_chiE`,
  `excedanceSet_eq_compl_runTopSet_of_agrees_chiE`,
  `excedanceValues_eq_compl_runBottomSet_of_agrees_chiE`,
  `weakDeficiencyValues_eq_runBottomSet_of_agrees_chiE`,
  `invisibleInversionBottoms_eq_of_agrees_chiE`,
  `globalAscents_eq_of_agrees_chiE`.

## Source correspondence

* `invisible-inversions.tex` (`arXiv:2111.02973v1`), Section 3:
  * ``: `chiE_eq_iff_descRunSet_eq`.
  * ``: `invisibleInversionBottoms_eq_of_agrees_chiE`.
  * ``: `globalAscents_eq_of_agrees_chiE`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

private lemma eq_of_card_filter_lt_eq {α : Type*} [LinearOrder α]
    {U : Finset α} {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (h : (U.filter (· < x)).card = (U.filter (· < y)).card) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hss : U.filter (· < x) ⊂ U.filter (· < y) :=
      (Finset.ssubset_iff_of_subset fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hlt⟩).mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, by simp⟩
    exact absurd (Finset.card_lt_card hss) (by omega)
  · rfl
  · have hss : U.filter (· < y) ⊂ U.filter (· < x) :=
      (Finset.ssubset_iff_of_subset fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hgt⟩).mpr
        ⟨y, Finset.mem_filter.mpr ⟨hy, hgt⟩, by simp⟩
    exact absurd (Finset.card_lt_card hss) (by omega)

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa [Fin.lt_def] using hij

/-! ### 2. Run-set reconstruction from $\chi_e$ (Lemma `lem:runs`) -/

section RunReconstruction

variable {n : ℕ}

private lemma runTopSet_eq_of_chiE_eq {π₁ π₂ : Perm (Fin n)} (h : (chiE π₁) = (chiE π₂)) :
    (runTopSet π₁) = (runTopSet π₂) := by
  have hd := congrArg PartialPerm.dom h
  rw [chiE_dom, chiE_dom] at hd
  exact compl_inj_iff.mp hd

private lemma runBottomSet_eq_of_chiE_eq {π₁ π₂ : Perm (Fin n)} (h : (chiE π₁) = (chiE π₂)) :
    (runBottomSet π₁) = (runBottomSet π₂) := by
  have hi := congrArg PartialPerm.img h
  rw [chiE_img, chiE_img] at hi
  exact compl_inj_iff.mp hi

private lemma dvCount_eq_of_chiE_eq {π₁ π₂ : Perm (Fin n)} (h : (chiE π₁) = (chiE π₂))
    {v : Fin n} (hv : v ∉ (runBottomSet π₁)) : (dvCount π₁) v = (dvCount π₂) v := by
  have hv₂ : v ∉ (runBottomSet π₂) := runBottomSet_eq_of_chiE_eq h ▸ hv
  rw [← count_inversionBottoms_chiE π₁ hv, ← count_inversionBottoms_chiE π₂ hv₂, h]

private lemma card_filter_lt_dv_of_mem_runTopSet {π : Perm (Fin n)} {t : Fin n}
    (ht : t ∈ (runTopSet π)) (_ht_not : t ∉ (runBottomSet π)) :
    let M := Finset.univ.filter fun w : Fin n ↦ w ∈ (runTopSet π) ∧ w < t
    let U := (runBottomSet π) \ M.image (runBottomOf π)
    (runBottomOf π) t ∈ U ∧ (U.filter (· < (runBottomOf π) t)).card = (dvCount π) t := by
  intro M U
  have hmemU : (runBottomOf π) t ∈ U := by
    rw [Finset.mem_sdiff]
    refine ⟨(runBottomOf_mem_runBottomSet π) t, fun himg ↦ ?_⟩
    obtain ⟨w, hwM, hbot_eq⟩ := Finset.mem_image.mp himg
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hwM
    have hsame : (descRunOf π) w = (descRunOf π) t := by
      rw [← (mem_descRunOf_iff π)]
      exact (mem_descRunOf_iff_runBottomOf_eq π w t).mpr hbot_eq
    have htop_eq : (runTopOf π) w = (runTopOf π) t := by simp only [runTopOf_def, hsame]
    rw [(runTopOf_eq_self_iff π w).mpr hwM.1, (runTopOf_eq_self_iff π t).mpr ht] at htop_eq
    exact hwM.2.ne htop_eq
  refine ⟨hmemU, ?_⟩
  rw [dvCount_eq_countP_descRuns, ← List.toFinset_card_of_nodup ((nodup_descRuns π).filter _)]
  refine Finset.card_bij (fun b _ ↦ (descRunOf π) b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, M, U,
      Finset.mem_univ, true_and] at hb
    rcases hb with ⟨⟨hb_bot, hnot_img⟩, hblt⟩
    have hrmem := (descRunOf_mem_descRuns π) b
    have hrne := ne_nil_of_mem_descRuns hrmem
    have hlast : (descRunOf π b).getLast hrne = b := by
      rw [← runBottomOf_def]; exact (runBottomOf_eq_self_iff π b).mpr hb_bot
    have htop_mem : (runTopOf π) b ∈ (runTopSet π) := (runTopOf_mem_runTopSet π) b
    have htop_ne : (runTopOf π) b ≠ t := by
      intro heq
      have hbot_eq : (runBottomOf π) (runTopOf π b) = (runBottomOf π) t := by rw [heq]
      rw [runBottomOf_runTopOf, (runBottomOf_eq_self_iff π b).mpr hb_bot] at hbot_eq
      exact hblt.ne hbot_eq
    have ht_lt_top : t < (runTopOf π) b := by
      by_contra hle; rw [not_lt] at hle
      exact hnot_img ⟨(runTopOf π) b, ⟨htop_mem, lt_of_le_of_ne hle htop_ne⟩,
        by rw [runBottomOf_runTopOf, (runBottomOf_eq_self_iff π b).mpr hb_bot]⟩
    have hbot_lt_t : b < t := lt_of_lt_of_le hblt (runBottomOf_le_self π t)
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hrmem, decide_eq_true ⟨hrne, ?_, ?_, ?_⟩⟩)
    · simpa [hlast] using hbot_lt_t
    · simpa only [← runTopOf_def] using ht_lt_top
    · simpa [hlast] using hblt
  · intro b₁ hb₁ b₂ hb₂ heq
    have hb₁' : b₁ ∈ (runBottomSet π) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₁).1).1
    have hb₂' : b₂ ∈ (runBottomSet π) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₂).1).1
    rw [← (runBottomOf_eq_self_iff π b₁).mpr hb₁', ← (runBottomOf_eq_self_iff π b₂).mpr hb₂']
    simp only [runBottomOf_def, heq]
  · intro r hr
    rcases List.mem_filter.mp (List.mem_toFinset.mp hr) with ⟨hrmem, hp⟩
    rw [decide_eq_true_eq] at hp
    rcases hp with ⟨hrne, _, hmax, hbot_lt⟩
    let b := r.getLast hrne
    have hb_bot : b ∈ (runBottomSet π) := (mem_runBottomSet_iff_exists π b).mpr ⟨r, hrmem, rfl⟩
    have hr_eq : (descRunOf π) b = r := (eq_descRunOf_of_mem hrmem (List.getLast_mem hrne)).symm
    have htop_gt : t < (runTopOf π) b := by simp only [runTopOf_def, hr_eq]; exact hmax
    have hnot_img : b ∉ M.image (runBottomOf π) := by
      intro himg
      obtain ⟨w, hwM, hbot_eq⟩ := Finset.mem_image.mp himg
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hwM
      have hsame : (descRunOf π) w = (descRunOf π) b :=
        (mem_descRunOf_iff π w b).mp ((mem_descRunOf_iff_runBottomOf_eq π w b).mpr
          (hbot_eq.trans ((runBottomOf_eq_self_iff π b).mpr hb_bot).symm))
      have htop_eq : (runTopOf π) w = (runTopOf π) b := by simp only [runTopOf_def, hsame]
      rw [(runTopOf_eq_self_iff π w).mpr hwM.1] at htop_eq
      exact absurd (htop_eq ▸ hwM.2) (lt_asymm htop_gt)
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_bot, hnot_img⟩, hbot_lt⟩, hr_eq⟩

private lemma card_filter_lt_dv_of_notMem_sets {π : Perm (Fin n)} {v : Fin n}
    (hv_bot : v ∉ (runBottomSet π)) (hv_top : v ∉ (runTopSet π)) :
    let Cand := (runBottomSet π).filter fun b ↦ b < v ∧ v < (runTopOf π) b
    (runBottomOf π) v ∈ Cand ∧ (Cand.filter (· < (runBottomOf π) v)).card = (dvCount π) v := by
  intro Cand
  have hmemC : (runBottomOf π) v ∈ Cand := by
    refine Finset.mem_filter.mpr ⟨(runBottomOf_mem_runBottomSet π) v, ?_, ?_⟩
    · exact lt_of_le_of_ne (runBottomOf_le_self π v)
        fun heq ↦ hv_bot ((runBottomOf_eq_self_iff π v).mp heq)
    · rw [runTopOf_runBottomOf]
      exact lt_of_le_of_ne (self_le_runTopOf π v)
        fun heq ↦ hv_top ((runTopOf_eq_self_iff π v).mp heq.symm)
  refine ⟨hmemC, ?_⟩
  rw [dvCount_eq_countP_descRuns, ← List.toFinset_card_of_nodup ((nodup_descRuns π).filter _)]
  refine Finset.card_bij (fun b _ ↦ (descRunOf π) b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Cand] at hb
    rcases hb with ⟨⟨hb_bot, hbv, hvtop⟩, hblt⟩
    have hrmem := (descRunOf_mem_descRuns π) b
    have hrne := ne_nil_of_mem_descRuns hrmem
    have hlast : (descRunOf π b).getLast hrne = b := by
      rw [← runBottomOf_def]; exact (runBottomOf_eq_self_iff π b).mpr hb_bot
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hrmem, decide_eq_true ⟨hrne, ?_, ?_, ?_⟩⟩)
    · simpa [hlast] using hbv
    · simpa only [← runTopOf_def] using hvtop
    · simpa [hlast] using hblt
  · intro b₁ hb₁ b₂ hb₂ heq
    have hb₁' : b₁ ∈ (runBottomSet π) := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
    have hb₂' : b₂ ∈ (runBottomSet π) := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1
    rw [← (runBottomOf_eq_self_iff π b₁).mpr hb₁', ← (runBottomOf_eq_self_iff π b₂).mpr hb₂']
    simp only [runBottomOf_def, heq]
  · intro r hr
    rcases List.mem_filter.mp (List.mem_toFinset.mp hr) with ⟨hrmem, hp⟩
    rw [decide_eq_true_eq] at hp
    rcases hp with ⟨hrne, hmin, hmax, hbot_lt⟩
    let b := r.getLast hrne
    have hb_bot : b ∈ (runBottomSet π) := (mem_runBottomSet_iff_exists π b).mpr ⟨r, hrmem, rfl⟩
    have hr_eq : (descRunOf π) b = r := (eq_descRunOf_of_mem hrmem (List.getLast_mem hrne)).symm
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hb_bot, hmin, by simp only [runTopOf_def, hr_eq]; exact hmax⟩, hbot_lt⟩, hr_eq⟩

/-- Two permutations `π₁, π₂` determine the same exceedance partial bijection `χ_e(π₁) = χ_e(π₂)`
if and only if they have the same set of descending runs `(descRunSet π₁) = (descRunSet π₂)`. -/
theorem chiE_eq_iff_descRunSet_eq (π₁ π₂ : Perm (Fin n)) :
    (chiE π₁) = (chiE π₂) ↔ (descRunSet π₁) = (descRunSet π₂) := by
  constructor
  · intro hchi
    have hRT : (runTopSet π₁) = (runTopSet π₂) := runTopSet_eq_of_chiE_eq hchi
    have hRB : (runBottomSet π₁) = (runBottomSet π₂) := runBottomSet_eq_of_chiE_eq hchi
    have htop_bot : ∀ k : ℕ, ∀ t : Fin n, t.val < k → t ∈ (runTopSet π₁) →
        (runBottomOf π₁) t = (runBottomOf π₂) t := by
      intro k
      induction k with
      | zero => intro t ht; omega
      | succ k ih =>
        intro t htk ht₁
        have ht₂ : t ∈ (runTopSet π₂) := hRT ▸ ht₁
        by_cases hbot₁ : t ∈ (runBottomSet π₁)
        · have hbot₂ : t ∈ (runBottomSet π₂) := hRB ▸ hbot₁
          rw [(runBottomOf_eq_self_iff π₁ t).mpr hbot₁,
            (runBottomOf_eq_self_iff π₂ t).mpr hbot₂]
        · have hbot₂ : t ∉ (runBottomSet π₂) := hRB ▸ hbot₁
          let M := Finset.univ.filter fun w : Fin n ↦ w ∈ (runTopSet π₁) ∧ w < t
          have hM_img : M.image (runBottomOf π₁) = M.image (runBottomOf π₂) := by
            refine Finset.image_congr fun w hw ↦ ?_
            rw [Finset.mem_coe] at hw
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact ih w (Nat.lt_of_lt_of_le (Fin.lt_def.mp hw.2) (Nat.le_of_lt_succ htk)) hw.1
          have hM₂ : M = Finset.univ.filter fun w : Fin n ↦ w ∈ (runTopSet π₂) ∧ w < t := by
            ext w; simp [M, hRT]
          let U := (runBottomSet π₁) \ M.image (runBottomOf π₁)
          have hc₁ := card_filter_lt_dv_of_mem_runTopSet ht₁ hbot₁
          have hc₂ := card_filter_lt_dv_of_mem_runTopSet ht₂ hbot₂
          have hU₂ : (runBottomSet π₂) \
              (Finset.univ.filter fun w : Fin n ↦
                w ∈ runTopSet π₂ ∧ w < t).image (runBottomOf π₂) =
              U := by
            dsimp only [U]; rw [← hM₂, ← hM_img, ← hRB]
          dsimp only at hc₁ hc₂
          rw [hU₂] at hc₂
          exact eq_of_card_filter_lt_eq hc₁.1 hc₂.1
            (hc₁.2.trans ((dvCount_eq_of_chiE_eq hchi hbot₁).trans hc₂.2.symm))
    have hbot_top : ∀ b ∈ (runBottomSet π₁), (runTopOf π₁) b = (runTopOf π₂) b := by
      intro b hb₁
      let t := (runTopOf π₁) b
      have ht₁ : t ∈ (runTopSet π₁) := (runTopOf_mem_runTopSet π₁) b
      have hbt₁ : (runBottomOf π₁) t = b := by
        dsimp only [t]; rw [runBottomOf_runTopOf, (runBottomOf_eq_self_iff π₁ b).mpr hb₁]
      have hbt₂ : (runBottomOf π₂) t = b := (htop_bot n t t.isLt ht₁).symm.trans hbt₁
      have htop_eq := congrArg (runTopOf π₂) hbt₂
      rw [runTopOf_runBottomOf, (runTopOf_eq_self_iff π₂ t).mpr (hRT ▸ ht₁)] at htop_eq
      exact htop_eq
    have hall_bot : ∀ v : Fin n, (runBottomOf π₁) v = (runBottomOf π₂) v := by
      intro v
      by_cases hv_bot : v ∈ (runBottomSet π₁)
      · rw [(runBottomOf_eq_self_iff π₁ v).mpr hv_bot,
          (runBottomOf_eq_self_iff π₂ v).mpr (hRB ▸ hv_bot)]
      · by_cases hv_top : v ∈ (runTopSet π₁)
        · exact htop_bot n v v.isLt hv_top
        · have hc₁ := card_filter_lt_dv_of_notMem_sets hv_bot hv_top
          have hc₂ := card_filter_lt_dv_of_notMem_sets (hRB ▸ hv_bot) (hRT ▸ hv_top)
          have hC_eq : (runBottomSet π₂).filter (fun b ↦ b < v ∧ v < (runTopOf π₂) b) =
              (runBottomSet π₁).filter (fun b ↦ b < v ∧ v < (runTopOf π₁) b) := by
            ext b; simp only [Finset.mem_filter, hRB]
            refine and_congr_right fun hb ↦ and_congr_right fun _ ↦ ?_
            rw [hbot_top b (hRB ▸ hb)]
          dsimp only at hc₁ hc₂
          rw [hC_eq] at hc₂
          exact eq_of_card_filter_lt_eq hc₁.1 hc₂.1
            (hc₁.2.trans ((dvCount_eq_of_chiE_eq hchi hv_bot).trans hc₂.2.symm))
    ext s
    have hmem_iff : ∀ (π : Perm (Fin n)),
        s ∈ (descRunSet π) ↔
          ∃ b ∈ (runBottomSet π), s = Finset.univ.filter fun v ↦ (runBottomOf π) v = b := by
      intro π
      rw [mem_descRunSet_iff]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hrne := ne_nil_of_mem_descRuns hr
        refine ⟨r.getLast hrne, (mem_runBottomSet_iff_exists π _).mpr ⟨r, hr, rfl⟩, ?_⟩
        ext v
        simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        have hr_eq := eq_descRunOf_of_mem hr (List.getLast_mem hrne)
        have hbot_b : (runBottomOf π) (r.getLast hrne) = r.getLast hrne :=
          (runBottomOf_eq_self_iff π _).mpr ((mem_runBottomSet_iff_exists π _).mpr ⟨r, hr, rfl⟩)
        rw [← hbot_b, ← (mem_descRunOf_iff_runBottomOf_eq π) v (r.getLast hrne)]
        have hmem_r : v ∈ r ↔ v ∈ (descRunOf π) (r.getLast hrne) := by conv_lhs => rw [hr_eq]
        exact hmem_r
      · rintro ⟨b, hb, rfl⟩
        refine ⟨(descRunOf π) b, (descRunOf_mem_descRuns π) b, ?_⟩
        ext v
        simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(mem_descRunOf_iff_runBottomOf_eq π) v b, (runBottomOf_eq_self_iff π b).mpr hb]
    rw [hmem_iff π₁, hmem_iff π₂, hRB]
    simp_rw [hall_bot]
  · intro hset
    symm
    refine chiE_unique π₁ ?_ ?_ ?_
    · rw [chiE_dom, runTopSet_eq_of_descRunSet_eq hset]
    · rw [chiE_img]
      ext v
      simp only [Finset.mem_compl]
      rw [← runBottomOf_eq_self_iff π₁ v, ← runBottomOf_eq_self_iff π₂ v]
      simp only [runBottomOf_def, descRunOf_eq_of_descRunSet_eq hset v]
    · rw [inversionBottoms_chiE, descentViewBottoms_eq_of_descRunSet_eq hset]
      refine Multiset.ext.mpr fun v ↦ ?_
      have hrb : v ∈ (runBottomSet π₁) ↔ v ∈ (runBottomSet π₂) := by
        rw [← runBottomOf_eq_self_iff π₁ v, ← runBottomOf_eq_self_iff π₂ v]
        simp only [runBottomOf_def, descRunOf_eq_of_descRunSet_eq hset v]
      by_cases hv : v ∈ (runBottomSet π₂)
      · rw [Multiset.count_filter_of_neg (p := (· ∉ (runBottomSet π₂))) (by simp [hv]),
          Multiset.count_filter_of_neg (p := (· ∉ (runBottomSet π₁))) (by simp [hrb.mpr hv])]
      · rw [Multiset.count_filter_of_pos (p := (· ∉ (runBottomSet π₂))) (by simp [hv]),
          Multiset.count_filter_of_pos (p := (· ∉ (runBottomSet π₁))) (by simp [mt hrb.mp hv])]

end RunReconstruction

/-! ### 3. Invisible inversion bottoms and global ascents for extensions of $\chi_e(\pi)$ -/

section ExtensionsOfChiE

variable {n : ℕ}

/-- Any permutation `σ` extending `chiE π` with weak deficiencies on `runTopSet π` has
`(weakDeficiencySet σ) = (runTopSet π)`. -/
theorem weakDeficiencySet_eq_runTopSet_of_agrees_chiE {π σ : Perm (Fin n)}
    (hexc : ∀ i ∉ (runTopSet π), (chiE π).toFun i = some (σ i))
    (hwdef : ∀ i ∈ (runTopSet π), σ i ≤ i) :
    (weakDeficiencySet σ) = (runTopSet π) := by
  ext i
  rw [mem_weakDeficiencySet_iff]
  by_cases hi : i ∈ (runTopSet π)
  · exact ⟨fun _ ↦ hi, fun _ ↦ hwdef i hi⟩
  · have hlt := lt_of_toFun_chiE_eq_some (hexc i hi)
    exact ⟨fun hle ↦ absurd hlt (not_lt_of_ge hle), fun hmem ↦ absurd hmem hi⟩

/-- Any permutation `σ` extending `chiE π` with weak deficiencies on `runTopSet π` has
`σ.excedanceSet = (runTopSet π)ᶜ`. -/
theorem excedanceSet_eq_compl_runTopSet_of_agrees_chiE {π σ : Perm (Fin n)}
    (hexc : ∀ i ∉ (runTopSet π), (chiE π).toFun i = some (σ i))
    (hwdef : ∀ i ∈ (runTopSet π), σ i ≤ i) :
    σ.excedanceSet = (runTopSet π)ᶜ := by
  rw [← compl_inj_iff, ← weakDeficiencySet_eq_compl_excedanceSet, compl_compl]
  exact weakDeficiencySet_eq_runTopSet_of_agrees_chiE hexc hwdef

/-- Any permutation `σ` extending `chiE π` with weak deficiencies on `runTopSet π` has
`(excedanceValues σ) = (runBottomSet π)ᶜ`. -/
theorem excedanceValues_eq_compl_runBottomSet_of_agrees_chiE {π σ : Perm (Fin n)}
    (hexc : ∀ i ∉ (runTopSet π), (chiE π).toFun i = some (σ i))
    (hwdef : ∀ i ∈ (runTopSet π), σ i ≤ i) :
    (excedanceValues σ) = (runBottomSet π)ᶜ := by
  have hex_set := excedanceSet_eq_compl_runTopSet_of_agrees_chiE hexc hwdef
  ext v
  rw [excedanceValues_def, Finset.mem_image, hex_set, ← chiE_img, PartialPerm.mem_img_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hexc i (Finset.mem_compl.mp hi)⟩
  · rintro ⟨i, hi⟩
    have hdom : i ∈ (chiE π).dom := PartialPerm.mem_dom_iff_exists.mpr ⟨v, hi⟩
    rw [chiE_dom] at hdom
    have hσi : σ i = v := Option.some.inj ((hexc i (Finset.mem_compl.mp hdom)).symm.trans hi)
    exact ⟨i, hdom, hσi⟩

/-- Any permutation `σ` extending `chiE π` with weak deficiencies on `runTopSet π` has
`(weakDeficiencyValues σ) = (runBottomSet π)`. -/
theorem weakDeficiencyValues_eq_runBottomSet_of_agrees_chiE {π σ : Perm (Fin n)}
    (hexc : ∀ i ∉ (runTopSet π), (chiE π).toFun i = some (σ i))
    (hwdef : ∀ i ∈ (runTopSet π), σ i ≤ i) :
    (weakDeficiencyValues σ) = (runBottomSet π) := by
  rw [weakDeficiencyValues_eq_compl_excedanceValues,
    excedanceValues_eq_compl_runBottomSet_of_agrees_chiE hexc hwdef, compl_compl]

/-- For any permutation `σ` agreeing with `chiE π` on `(runTopSet π)ᶜ` and having weak deficiencies
on `runTopSet π`, the multiset of invisible inversion bottoms of `σ` equals the multiset of
descent views of `π`. -/
theorem invisibleInversionBottoms_eq_of_agrees_chiE {π σ : Perm (Fin n)}
    (hexc : ∀ i ∉ (runTopSet π), (chiE π).toFun i = some (σ i))
    (hwdef : ∀ i ∈ (runTopSet π), σ i ≤ i) :
    (invisibleInversionBottoms σ) = (descentViewBottoms π) := by
  have hwd_set := weakDeficiencySet_eq_runTopSet_of_agrees_chiE hexc hwdef
  have hex_set := excedanceSet_eq_compl_runTopSet_of_agrees_chiE hexc hwdef
  have hex_val := excedanceValues_eq_compl_runBottomSet_of_agrees_chiE hexc hwdef
  have hwd_val := weakDeficiencyValues_eq_runBottomSet_of_agrees_chiE hexc hwdef
  refine Multiset.ext.mpr fun v ↦ ?_
  rw [← dvCount_def]
  by_cases hv : v ∈ (runBottomSet π)
  · classical
    have hv_wd : σ.symm v ∈ (weakDeficiencySet σ) := by
      rw [mem_weakDeficiencySet_iff, apply_symm_apply, ← mem_weakDeficiencyValues_iff, hwd_val]
      exact hv
    rw [count_invisibleInversionBottoms_of_mem_weakDeficiencySet σ hv_wd,
      dvCount_eq_card_filter_runBottomSet_of_mem π hv]
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ i < v
    let A : Finset (Fin n) := I.filter fun w ↦ w ∉ (runBottomSet π)
    let B : Finset (Fin n) := I.filter fun w ↦ w ∈ (runBottomSet π) ∧ (runTopOf π) w ≤ v
    let C : Finset (Fin n) := I.filter fun w ↦ w ∈ (runBottomSet π) ∧ v < (runTopOf π) w
    let F : Finset (Fin n) := I.filter fun i ↦ σ i ≤ i
    let G : Finset (Fin n) := I.filter fun i ↦ i < σ i ∧ σ i ≤ v
    let H : Finset (Fin n) := I.filter fun i ↦ i < σ i ∧ v < σ i
    have hI₁ : A ∪ B ∪ C = I := by
      ext x; simp only [A, B, C, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        by_cases h1 : x ∈ (runBottomSet π)
        · by_cases h2 : (runTopOf π) x ≤ v
          · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
          · exact Or.inr ⟨hx, h1, lt_of_not_ge h2⟩
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
    have hI₂ : F ∪ G ∪ H = I := by
      ext x; simp only [F, G, H, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        by_cases h1 : σ x ≤ x
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : σ x ≤ v
          · exact Or.inl (Or.inr ⟨hx, lt_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨hx, lt_of_not_ge h1, lt_of_not_ge h2⟩
    have hdisj₁ : _root_.Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at hx1 hx2
      rcases hx1 with ⟨_, hnot⟩ | ⟨_, _, hle⟩
      · exact hnot hx2.2.1
      · exact absurd hle (not_le_of_gt hx2.2.2)
    have hdisjAB : _root_.Disjoint A B := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [A, B, Finset.mem_filter] at hx1 hx2; exact hx1.2 hx2.2.1
    have hdisj₂ : _root_.Disjoint (F ∪ G) H := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [F, G, H, Finset.mem_union, Finset.mem_filter] at hx1 hx2
      rcases hx1 with ⟨_, hle⟩ | ⟨_, _, hle⟩
      · exact absurd hle (not_le_of_gt hx2.2.1)
      · exact absurd hle (not_le_of_gt hx2.2.2)
    have hdisjFG : _root_.Disjoint F G := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [F, G, Finset.mem_filter] at hx1 hx2; exact absurd hx1.2 (not_le_of_gt hx2.2.1)
    have hFB : F.card = B.card := by
      refine Finset.card_bij (fun i _ ↦ (runBottomOf π) i) ?_ ?_ ?_
      · intro i hi
        simp only [F, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hi_top : i ∈ (runTopSet π) := by rw [← hwd_set, mem_weakDeficiencySet_iff]; exact hi.2
        have htop_lt : (runTopOf π) (runBottomOf π i) < v := by
          rw [runTopOf_runBottomOf, (runTopOf_eq_self_iff π i).mpr hi_top]; exact hi.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (runBottomOf_le_self π i) hi.1⟩,
          (runBottomOf_mem_runBottomSet π) i, htop_lt.le⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ ∈ (runTopSet π) := by
          rw [← hwd_set, mem_weakDeficiencySet_iff]
          exact (Finset.mem_filter.mp hi₁).2
        have h2 : i₂ ∈ (runTopSet π) := by
          rw [← hwd_set, mem_weakDeficiencySet_iff]
          exact (Finset.mem_filter.mp hi₂).2
        have htop := congrArg (runTopOf π) heq
        simpa only [runTopOf_runBottomOf, (runTopOf_eq_self_iff π i₁).mpr h1,
          (runTopOf_eq_self_iff π i₂).mpr h2] using htop
      · intro w hw
        simp only [B, I, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨hw_lt, hw_bot, htop_le⟩
        have htop_ne : (runTopOf π) w ≠ v := by
          intro heq
          have hbot_eq : (runBottomOf π) (runTopOf π w) = (runBottomOf π) v := by rw [heq]
          rw [runBottomOf_runTopOf, (runBottomOf_eq_self_iff π w).mpr hw_bot,
            (runBottomOf_eq_self_iff π v).mpr hv] at hbot_eq
          exact hw_lt.ne hbot_eq
        have htop_lt : (runTopOf π) w < v := lt_of_le_of_ne htop_le htop_ne
        have htop_top : (runTopOf π) w ∈ (runTopSet π) := (runTopOf_mem_runTopSet π) w
        refine ⟨(runTopOf π) w, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop_lt⟩,
            (mem_weakDeficiencySet_iff σ _).mp (hwd_set ▸ htop_top)⟩, ?_⟩
        rw [runBottomOf_runTopOf, (runBottomOf_eq_self_iff π w).mpr hw_bot]
    have hGA : G.card = A.card := by
      refine Finset.card_bij (fun i _ ↦ σ i) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
      · intro i hi
        simp only [G, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨_, hi_exc, hle_v⟩
        have himg : σ i ∈ (runBottomSet π)ᶜ := by
          rw [← hex_val, mem_excedanceValues_iff, symm_apply_apply]; exact hi_exc
        have hne : σ i ≠ v := fun heq ↦ Finset.mem_compl.mp himg (heq ▸ hv)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne hle_v hne⟩, Finset.mem_compl.mp himg⟩
      · intro w hw
        simp only [A, I, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw_val : w ∈ (excedanceValues σ) := hex_val ▸ Finset.mem_compl.mpr hw.2
        rw [mem_excedanceValues_iff] at hw_val
        refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hw_val.trans hw.1⟩, ?_⟩, apply_symm_apply σ w⟩
        rw [apply_symm_apply]; exact ⟨hw_val, hw.1.le⟩
    have hsum₁ : A.card + B.card + C.card = I.card := by
      rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisj₁, hI₁]
    have hsum₂ : F.card + G.card + H.card = I.card := by
      rw [← Finset.card_union_of_disjoint hdisjFG, ← Finset.card_union_of_disjoint hdisj₂, hI₂]
    have hH : H.card =
        (Finset.univ.filter fun i : Fin n ↦ i < v ∧ σ.IsExcedanceAt i ∧ v < σ i).card := by
      congr 1; ext i; simp [H, I]
    have hC : C.card =
        (Finset.univ.filter fun w : Fin n ↦
          w < v ∧ w ∈ (runBottomSet π) ∧ v < (runTopOf π) w).card := by
      congr 1; ext w; simp [C, I]
    omega
  · have hv_exc : σ.symm v ∈ σ.excedanceSet := by
      rw [mem_excedanceSet_iff, apply_symm_apply, ← mem_excedanceValues_iff, hex_val]
      exact Finset.mem_compl.mpr hv
    rw [count_invisibleInversionBottoms_of_mem_excedanceSet σ hv_exc,
      ← count_inversionBottoms_chiE π hv,
      PartialPerm.count_inversionBottoms_of_toFun_eq_some
        ((hexc (σ.symm v) (Finset.mem_compl.mp (hex_set ▸ hv_exc))).trans
          (by rw [apply_symm_apply]))]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi_lt, hv_lt⟩
      have hv_lt_exc : σ.symm v < v := (mem_excedanceSet_iff σ (σ.symm v)).mp hv_exc |>.trans_eq
        (apply_symm_apply σ v)
      have hi_exc : i < σ i := lt_trans (lt_trans hi_lt hv_lt_exc) hv_lt
      have hi_not : i ∉ (runTopSet π) :=
        Finset.mem_compl.mp (hex_set ▸ ((mem_excedanceSet_iff σ i).mpr hi_exc))
      exact ⟨hi_lt, σ i, hexc i hi_not, hv_lt⟩
    · rintro ⟨hi_lt, a, hia, hva⟩
      have hi_not : i ∉ (runTopSet π) :=
        Finset.mem_compl.mp (chiE_dom π ▸ PartialPerm.mem_dom_iff_exists.mpr ⟨a, hia⟩)
      have ha : σ i = a := Option.some.inj ((hexc i hi_not).symm.trans hia)
      exact ⟨hi_lt, ha ▸ hva⟩

private lemma descRuns_filter_head_eq_last_of_card_eq {π : Perm (Fin n)} {m : Fin n}
    (hcard_rt_rb : ((runTopSet π).filter (· ≤ m)).card = ((runBottomSet π).filter (· ≤ m)).card) :
    ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.head hr ≤ m)) =
      ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr ≤ m)) := by
  have hsub : ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.head hr ≤ m)).toFinset ⊆
      ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr ≤ m)).toFinset := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hr ⊢
    rcases hr with ⟨hm_r, hrne, hhead⟩
    refine ⟨hm_r, hrne, ?_⟩
    have hle : r.getLast hrne ≤ r.head hrne := by
      have hbot_r : (runBottomOf π) (r.head hrne) = r.getLast hrne := by
        simp only [runBottomOf_def, ← eq_descRunOf_of_mem hm_r (List.head_mem hrne)]
      rw [← hbot_r]
      exact (runBottomOf_le_self π) (r.head hrne)
    exact hle.trans hhead
  have hcard_top :
      ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.head hr ≤ m)).toFinset.card =
        ((runTopSet π).filter (· ≤ m)).card := by
    refine Finset.card_bij
      (fun r hr ↦ r.head (ne_nil_of_mem_descRuns
        (List.mem_filter.mp (List.mem_toFinset.mp hr)).1)) ?_ ?_ ?_
    · intro r hr
      rcases List.mem_filter.mp (List.mem_toFinset.mp hr) with ⟨hm_r, hp⟩
      rw [decide_eq_true_eq] at hp
      exact Finset.mem_filter.mpr ⟨(mem_runTopSet_iff_exists π _).mpr ⟨r, hm_r, rfl⟩,
        hp.choose_spec⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have hm₁ := (List.mem_filter.mp (List.mem_toFinset.mp hr₁)).1
      have hm₂ := (List.mem_filter.mp (List.mem_toFinset.mp hr₂)).1
      have h₂ : r₂.head (ne_nil_of_mem_descRuns hm₂) ∈ r₁ := by
        rw [← heq]; exact List.head_mem _
      exact eq_of_mem_descRuns π hm₁ hm₂ h₂ (List.head_mem _)
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨r, hm_r, rfl⟩ := (mem_runTopSet_iff_exists π t).mp ht.1
      exact ⟨r, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨hm_r, decide_eq_true ⟨ne_nil_of_mem_descRuns hm_r, ht.2⟩⟩), rfl⟩
  have hcard_bot :
      ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr ≤ m)).toFinset.card =
        ((runBottomSet π).filter (· ≤ m)).card := by
    refine Finset.card_bij
      (fun r hr ↦ r.getLast (ne_nil_of_mem_descRuns
        (List.mem_filter.mp (List.mem_toFinset.mp hr)).1)) ?_ ?_ ?_
    · intro r hr
      rcases List.mem_filter.mp (List.mem_toFinset.mp hr) with ⟨hm_r, hp⟩
      rw [decide_eq_true_eq] at hp
      exact Finset.mem_filter.mpr ⟨(mem_runBottomSet_iff_exists π _).mpr ⟨r, hm_r, rfl⟩,
        hp.choose_spec⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have hm₁ := (List.mem_filter.mp (List.mem_toFinset.mp hr₁)).1
      have hm₂ := (List.mem_filter.mp (List.mem_toFinset.mp hr₂)).1
      have h₂ : r₂.getLast (ne_nil_of_mem_descRuns hm₂) ∈ r₁ := by
        rw [← heq]; exact List.getLast_mem _
      exact eq_of_mem_descRuns π hm₁ hm₂ h₂ (List.getLast_mem _)
    · intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨r, hm_r, rfl⟩ := (mem_runBottomSet_iff_exists π b).mp hb.1
      exact ⟨r, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨hm_r, decide_eq_true ⟨ne_nil_of_mem_descRuns hm_r, hb.2⟩⟩), rfl⟩
  have hfs_eq : ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.head hr ≤ m)).toFinset =
      ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr ≤ m)).toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_top, hcard_bot, hcard_rt_rb])
  refine List.filter_congr fun r hr ↦ ?_
  have hiff : r ∈ ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.head hr ≤ m)).toFinset ↔
      r ∈ ((descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr ≤ m)).toFinset := by
    rw [hfs_eq]
  simp only [List.mem_toFinset, List.mem_filter, hr, true_and] at hiff
  exact Bool.eq_iff_iff.mpr hiff

private lemma split_chain_by_head_le_m {m : Fin n} (L : List (List (Fin n)))
    (hch : L.IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ < r₂.head h₂))
    (hiff : ∀ r ∈ L, ∃ hr : r ≠ [], r.head hr ≤ m ↔ r.getLast hr ≤ m) :
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧
      (∀ r ∈ L₁, decide (∃ hr : r ≠ [], r.head hr ≤ m) = true) ∧
      (∀ r ∈ L₂, decide (∃ hr : r ≠ [], r.head hr ≤ m) = false) := by
  let p : List (Fin n) → Bool := fun r ↦ decide (∃ hr : r ≠ [], r.head hr ≤ m)
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons r rs ih =>
    obtain ⟨L₁, L₂, hrs, hL₁, hL₂⟩ := ih hch.tail fun s hs ↦ hiff s (List.mem_cons_of_mem _ hs)
    by_cases hpr : p r = true
    · exact ⟨r :: L₁, L₂, by simp [hrs], fun s hs ↦ by
        rcases List.mem_cons.mp hs with rfl | hs' <;> [exact hpr; exact hL₁ s hs'], hL₂⟩
    · have hpr_f : p r = false := Bool.eq_false_iff.mpr hpr
      have hr_head_gt : ∀ hr : r ≠ [], m < r.head hr := by
        intro hr; by_contra hle; rw [not_lt] at hle
        exact absurd (decide_eq_true ⟨hr, hle⟩ : p r = true) hpr
      have hr_last_gt : ∀ hr : r ≠ [], m < r.getLast hr := by
        intro hr
        obtain ⟨hr', heq⟩ := hiff r List.mem_cons_self
        by_contra hle; rw [not_lt] at hle
        exact absurd (heq.mpr hle) (not_le_of_gt (hr_head_gt hr'))
      have hL₁_nil : L₁ = [] := by
        cases L₁ with
        | nil => rfl
        | cons s ss =>
          have hch_rs := List.isChain_cons.mp hch
          have hs_head : s ∈ rs.head? := by rw [hrs]; simp
          have hps := hL₁ s List.mem_cons_self
          simp only [decide_eq_true_eq] at hps
          obtain ⟨hsne, hs_le⟩ := hps
          obtain ⟨hrne, _⟩ := hiff r List.mem_cons_self
          have hstep := hch_rs.1 s hs_head hrne hsne
          exact absurd ((hr_last_gt hrne).trans (hstep.trans_le hs_le)) (lt_irrefl _)
      subst hL₁_nil; rw [List.nil_append] at hrs
      exact ⟨[], r :: L₂, by simp [hrs], by simp, fun s hs ↦ by
        rcases List.mem_cons.mp hs with rfl | hs' <;> [exact hpr_f; exact hL₂ s hs']⟩

private lemma mem_globalAscents_of_mem_sigma {π σ : Perm (Fin n)}
    (hexc : ∀ i ∉ (runTopSet π), (chiE π).toFun i = some (σ i))
    (hwdef : ∀ i ∈ (runTopSet π), σ i ≤ i) {m : Fin n} (hm : m ∈ (globalAscents σ)) :
    m ∈ (globalAscents π) := by
  have hwd_set := weakDeficiencySet_eq_runTopSet_of_agrees_chiE hexc hwdef
  have hwd_val := weakDeficiencyValues_eq_runBottomSet_of_agrees_chiE hexc hwdef
  have hsymm_m := (mem_globalAscents_iff_symm σ m).mp hm
  have hcard_rt_rb :
      ((runTopSet π).filter (· ≤ m)).card = ((runBottomSet π).filter (· ≤ m)).card := by
    refine Finset.card_bij (fun t _ ↦ σ t) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      have ht_wd : t ∈ (weakDeficiencySet σ) := hwd_set ▸ ht.1
      have hst_val : σ t ∈ (runBottomSet π) := by
        rw [← hwd_val, mem_weakDeficiencyValues_iff, symm_apply_apply]
        exact (mem_weakDeficiencySet_iff σ t).mp ht_wd
      exact ⟨hst_val, (mem_globalAscents_iff σ m).mp hm t ht.2⟩
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hb_val : b ∈ (weakDeficiencyValues σ) := hwd_val ▸ hb.1
      rw [mem_weakDeficiencyValues_iff] at hb_val
      have hsb_top : σ.symm b ∈ (runTopSet π) := by
        rw [← hwd_set, mem_weakDeficiencySet_iff, apply_symm_apply]; exact hb_val
      have hsb_le : σ.symm b ≤ m := (mem_globalAscents_iff σ.symm m).mp hsymm_m b hb.2
      exact ⟨σ.symm b, Finset.mem_filter.mpr ⟨hsb_top, hsb_le⟩, apply_symm_apply σ b⟩
  have hruns_eq := descRuns_filter_head_eq_last_of_card_eq hcard_rt_rb
  let p : List (Fin n) → Bool := fun r ↦ decide (∃ hr : r ≠ [], r.head hr ≤ m)
  obtain ⟨L₁, L₂, hruns_eq_app, hL₁, hL₂⟩ := split_chain_by_head_le_m (descRuns π)
    (isChain_descRuns π) fun r hr ↦ by
      have hrne := ne_nil_of_mem_descRuns hr
      have hmem_iff : (r ∈ (descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.head hr ≤ m)) ↔
          (r ∈ (descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr ≤ m)) := by
        rw [hruns_eq]
      simp only [List.mem_filter, hr, true_and, decide_eq_true_eq] at hmem_iff
      exact ⟨hrne, ⟨fun h ↦ let ⟨_, h'⟩ := hmem_iff.mp ⟨hrne, h⟩; h',
        fun h ↦ let ⟨_, h'⟩ := hmem_iff.mpr ⟨hrne, h⟩; h'⟩⟩
  have hflat_eq : L₁.flatten ++ L₂.flatten = π.toWord := by
    rw [← List.flatten_append, ← hruns_eq_app, flatten_descRuns]
  have hL₁_le : ∀ x ∈ L₁.flatten, x ≤ m := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hx
    have hpr := hL₁ r hr
    simp only [decide_eq_true_eq] at hpr
    obtain ⟨hrne, hhead⟩ := hpr
    have hr_mem : r ∈ (descRuns π) := hruns_eq_app ▸ List.mem_append_left _ hr
    have htop_r : (runTopOf π) x = r.head hrne := by
      simp only [runTopOf_def, ← eq_descRunOf_of_mem hr_mem hxr]
    exact (self_le_runTopOf π x).trans (htop_r ▸ hhead)
  have hL₂_gt : ∀ x ∈ L₂.flatten, m < x := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hx
    have hpr := hL₂ r hr
    have hr_mem : r ∈ (descRuns π) := hruns_eq_app ▸ List.mem_append_right _ hr
    have hrne := ne_nil_of_mem_descRuns hr_mem
    have hhead_gt : m < r.head hrne := by
      by_contra hle; rw [not_lt] at hle
      exact absurd (decide_eq_true ⟨hrne, hle⟩ : p r = true) (Bool.eq_false_iff.mp hpr)
    have hlast_gt : m < r.getLast hrne := by
      by_contra hle; rw [not_lt] at hle
      have hmem_l : r ∈ (descRuns π).filter fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr ≤ m) :=
        List.mem_filter.mpr ⟨hr_mem, decide_eq_true ⟨hrne, hle⟩⟩
      rw [← hruns_eq] at hmem_l
      have hp := (List.mem_filter.mp hmem_l).2
      rw [decide_eq_true_eq] at hp
      exact absurd hp.choose_spec (not_le_of_gt hhead_gt)
    have hbot_r : (runBottomOf π) x = r.getLast hrne := by
      simp only [runBottomOf_def, ← eq_descRunOf_of_mem hr_mem hxr]
    exact hlast_gt.trans_le (hbot_r ▸ (runBottomOf_le_self π) x)
  have hlen_L₁ : L₁.flatten.length = m.val + 1 := by
    have hsub1 : L₁.flatten.toFinset ⊆ Finset.Iic m := fun x hx ↦
      Finset.mem_Iic.mpr (hL₁_le x (List.mem_toFinset.mp hx))
    have hsub2 : Finset.Iic m ⊆ L₁.flatten.toFinset := by
      intro x hx
      rw [Finset.mem_Iic] at hx
      have hx_w : x ∈ L₁.flatten ++ L₂.flatten := hflat_eq.symm ▸ π.mem_toWord x
      rcases List.mem_append.mp hx_w with h1 | h2
      · exact List.mem_toFinset.mpr h1
      · exact absurd (hx.trans_lt (hL₂_gt x h2)) (lt_irrefl _)
    have hnd1 : L₁.flatten.Nodup := (List.nodup_append.mp (hflat_eq.symm ▸ π.nodup_toWord)).1
    have hcard : (Finset.Iic m).card = m.val + 1 := by
      have hIic : Finset.Iic m = Finset.univ.filter fun x : Fin n ↦ x.val < m.val + 1 := by
        ext x; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [hIic]
      trans (Finset.range (m.val + 1)).card
      · refine Finset.card_bij (fun (x : Fin n) _ ↦ x.val) (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
        · rw [Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2
        · rw [Finset.mem_range] at hk
          exact ⟨⟨k, Nat.lt_of_lt_of_le hk (Nat.succ_le_of_lt m.isLt)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · exact Finset.card_range (m.val + 1)
    rw [← List.toFinset_card_of_nodup hnd1, Finset.Subset.antisymm hsub1 hsub2, hcard]
  rw [mem_globalAscents_iff]
  intro i hi
  have hi_len : i.val < L₁.flatten.length := by
    rw [hlen_L₁]; exact Nat.lt_succ_of_le (Fin.le_def.mp hi)
  have hmem : π i ∈ L₁.flatten := by
    have hw : π.toWord[i.val]'(by simp) = π i := getElem_toWord π i.val (by simp)
    rw [← hw]
    have hget : (L₁.flatten ++ L₂.flatten)[i.val]'(by rw [hflat_eq, length_toWord]; exact i.isLt) =
        L₁.flatten[i.val]'hi_len := List.getElem_append_left hi_len
    simp_rw [hflat_eq] at hget
    rw [hget]
    exact List.getElem_mem hi_len
  exact hL₁_le (π i) hmem

private lemma descRuns_no_cross_of_mem_globalAscents {π : Perm (Fin n)} {m : Fin n}
    (hm : m ∈ (globalAscents π)) :
    ∀ r ∈ (descRuns π), ∀ x ∈ r, ∀ y ∈ r, x ≤ m ↔ y ≤ m := by
  have hfor_gt := (mem_globalAscents_iff_forall_gt π m).mp hm
  have hle_iff : ∀ j : Fin n, π j ≤ m ↔ j ≤ m := fun j ↦ by
    refine ⟨fun h ↦ ?_, (mem_globalAscents_iff π m).mp hm j⟩
    by_contra hgt; rw [not_le] at hgt
    exact absurd (lt_of_lt_of_le (hfor_gt j hgt) h) (lt_irrefl _)
  intro r hr x hx y hy
  have hdesc : ∀ (i : Fin n) (hi : i.val + 1 < n), π ⟨i.val + 1, hi⟩ < π i →
      (π i ≤ m ↔ π ⟨i.val + 1, hi⟩ ≤ m) := fun i hi hlt_pi ↦ by
    rw [hle_iff i, hle_iff ⟨i.val + 1, hi⟩]
    constructor
    · intro him
      rcases lt_or_eq_of_le him with hlt | rfl
      · exact Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      · have hlt_m := hlt_pi.trans_le ((mem_globalAscents_iff π i).mp hm i le_rfl)
        exact absurd (lt_of_lt_of_le (hfor_gt ⟨i.val + 1, hi⟩
          (Fin.lt_def.mpr (Nat.lt_succ_self _))) hlt_m.le) (lt_irrefl _)
    · intro hsucc; exact le_trans (Fin.le_def.mpr (by dsimp; omega)) hsucc
  have hr_adj : ∀ k (hk : k + 1 < r.length), r[k] ≤ m ↔ r[k + 1] ≤ m := by
    intro k hk
    obtain ⟨p, q, hpq⟩ := List.mem_iff_append.mp hr
    have hflat : p.flatten ++ r ++ q.flatten = π.toWord := by rw [← flatten_descRuns π, hpq]; simp
    have hlen_w : p.flatten.length + k + 1 < n := by
      have hl := congrArg List.length hflat
      simp only [List.length_append, length_toWord] at hl; omega
    have hget : ∀ j (hj : j < r.length) (hj' : p.flatten.length + j < n),
        π ⟨p.flatten.length + j, hj'⟩ = r[j] := fun j hj hj' ↦ by
      have hw := getElem_toWord π (p.flatten.length + j) (by simpa [length_toWord] using hj')
      simp_rw [← hflat] at hw
      rw [← hw, List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    have hlt_rk := List.isChain_iff_getElem.mp (isChain_gt_of_mem_descRuns hr) k hk
    have hi0 := hget k (Nat.lt_of_succ_lt hk) (by omega)
    have hi1 := hget (k + 1) hk hlen_w
    have hi0' : π ⟨p.flatten.length + k, by omega⟩ = r[k] := hi0
    have hi1' : π ⟨(⟨p.flatten.length + k, by omega⟩ : Fin n).val + 1, hlen_w⟩ = r[k + 1] := hi1
    rw [← hi0', ← hi1']
    exact hdesc ⟨p.flatten.length + k, by omega⟩ hlen_w (by rw [hi0', hi1']; exact hlt_rk)
  have hall : ∀ k (hk : k < r.length), r[k] ≤ m ↔ r[0]'(Nat.pos_of_ne_zero
      (List.length_pos_iff.mpr (ne_nil_of_mem_descRuns hr)).ne') ≤ m := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (hr_adj k hk).symm.trans (ih (Nat.lt_of_succ_lt hk))
  obtain ⟨kx, hkx, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨ky, hky, rfl⟩ := List.mem_iff_getElem.mp hy
  exact (hall kx hkx).trans (hall ky hky).symm

private lemma mem_globalAscents_sigma_of_mem {π σ : Perm (Fin n)}
    (hexc : ∀ i ∉ (runTopSet π), (chiE π).toFun i = some (σ i))
    (hwdef : ∀ i ∈ (runTopSet π), σ i ≤ i) {m : Fin n} (hm : m ∈ (globalAscents π)) :
    m ∈ (globalAscents σ) := by
  have hno_cross := descRuns_no_cross_of_mem_globalAscents hm
  let S_m := (Finset.Iic m).filter (· ∉ (runTopSet π))
  let T_m := (Finset.Iic m).filter (· ∉ (runBottomSet π))
  have hcard_rt_rb :
      (Finset.Iic m ∩ (runTopSet π)).card = (Finset.Iic m ∩ (runBottomSet π)).card := by
    refine Finset.card_bij (fun t _ ↦ (runBottomOf π) t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_inter, Finset.mem_Iic] at ht
      refine Finset.mem_inter.mpr ⟨Finset.mem_Iic.mpr ?_, (runBottomOf_mem_runBottomSet π) t⟩
      exact (hno_cross (descRunOf π t) (descRunOf_mem_descRuns π t)
        (runBottomOf π t) (runBottomOf_mem_descRunOf π t) t (mem_descRunOf_self π t)).mpr ht.1
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (Finset.mem_inter.mp ht₁).2
      have h2 := (Finset.mem_inter.mp ht₂).2
      have htop := congrArg (runTopOf π) heq
      simpa only [runTopOf_runBottomOf, (runTopOf_eq_self_iff π t₁).mpr h1,
        (runTopOf_eq_self_iff π t₂).mpr h2] using htop
    · intro b hb
      rw [Finset.mem_inter, Finset.mem_Iic] at hb
      refine ⟨(runTopOf π) b, Finset.mem_inter.mpr ⟨Finset.mem_Iic.mpr ?_,
        (runTopOf_mem_runTopSet π) b⟩, ?_⟩
      · exact (hno_cross (descRunOf π b) (descRunOf_mem_descRuns π b)
          (runTopOf π b) (runTopOf_mem_descRunOf π b) b (mem_descRunOf_self π b)).mpr hb.1
      · rw [runBottomOf_runTopOf, (runBottomOf_eq_self_iff π b).mpr hb.2]
  have hcard_ST : S_m.card = T_m.card := by
    have h1 : S_m.card + (Finset.Iic m ∩ (runTopSet π)).card = (Finset.Iic m).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [S_m, Finset.mem_filter, Finset.mem_inter] at hx1 hx2
        exact hx1.2 hx2.2)]
      congr 1; ext x; simp only [S_m, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
      tauto
    have h2 : T_m.card + (Finset.Iic m ∩ (runBottomSet π)).card = (Finset.Iic m).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [T_m, Finset.mem_filter, Finset.mem_inter] at hx1 hx2
        exact hx1.2 hx2.2)]
      congr 1; ext x; simp only [T_m, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
      tauto
    omega
  have hsymm_maps : Set.MapsTo σ.symm T_m S_m := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hv
    have hv_img : v ∈ (chiE π).img := (chiE_img π) ▸ Finset.mem_compl.mpr hv.2
    obtain ⟨i, hi⟩ := PartialPerm.mem_img_iff.mp hv_img
    have hi_not : i ∉ (runTopSet π) :=
      Finset.mem_compl.mp (chiE_dom π ▸ PartialPerm.mem_dom_iff_exists.mpr ⟨v, hi⟩)
    have hσi : σ i = v := Option.some.inj ((hexc i hi_not).symm.trans hi)
    have hsymm_eq : σ.symm v = i := ((σ.eq_symm_apply).mpr hσi).symm
    rw [hsymm_eq]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Iic.mpr ((lt_of_toFun_chiE_eq_some hi).le.trans hv.1), hi_not⟩)
  have hbij_ST : Set.BijOn σ.symm T_m S_m :=
    ⟨hsymm_maps, σ.symm.injective.injOn,
      Finset.surjOn_of_injOn_of_card_le σ.symm hsymm_maps σ.symm.injective.injOn hcard_ST.le⟩
  rw [mem_globalAscents_iff]
  intro i hi
  by_cases hi_top : i ∈ (runTopSet π)
  · exact (hwdef i hi_top).trans hi
  · obtain ⟨v, hv_T, hv_eq⟩ :=
      hbij_ST.surjOn (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hi, hi_top⟩)
    have hσi : σ i = v := by rw [← hv_eq, apply_symm_apply]
    rw [hσi]
    exact Finset.mem_Iic.mp (Finset.mem_filter.mp hv_T).1

/-- Any permutation `σ` agreeing with `chiE π` on `(runTopSet π)ᶜ` and having weak deficiencies on
`runTopSet π` has the same set of global ascents as `π`. -/
theorem globalAscents_eq_of_agrees_chiE {π σ : Perm (Fin n)}
    (hexc : ∀ i ∉ (runTopSet π), (chiE π).toFun i = some (σ i))
    (hwdef : ∀ i ∈ (runTopSet π), σ i ≤ i) :
    (globalAscents σ) = (globalAscents π) :=
  Finset.ext fun _ ↦ ⟨mem_globalAscents_of_mem_sigma hexc hwdef,
    mem_globalAscents_sigma_of_mem hexc hwdef⟩

end ExtensionsOfChiE

/-! ### 4. Non-vacuity and running-example witnesses -/

section Witnesses

/-- Concrete `Fin 9` witness matching the Coopman–Rubey running example `52 96 8731 4`
(0-indexed `[4, 1, 8, 5, 7, 6, 2, 0, 3]`), verifying `chiE` equals `375??89??`
(0-indexed `[some 2, some 6, some 4, none, none, some 7, some 8, none, none]`), its
`inversionBottoms`, and `invisibleInversionBottoms = descentViewBottoms` for an extension `σ`. -/
theorem chiE_witness_fin9 :
    let w : List (Fin 9) := [4, 1, 8, 5, 7, 6, 2, 0, 3]
    have hw : w.Perm (List.finRange 9) := by decide
    let π := Equiv.Perm.ofWord w hw
    let σw : List (Fin 9) := [2, 6, 4, 1, 0, 7, 8, 3, 5]
    have hσw : σw.Perm (List.finRange 9) := by decide
    let σ := Equiv.Perm.ofWord σw hσw
    (chiE π).toFun 0 = some 2 ∧ (chiE π).toFun 1 = some 6 ∧ (chiE π).toFun 2 = some 4 ∧
      (chiE π).toFun 3 = none ∧ (chiE π).toFun 4 = none ∧ (chiE π).toFun 5 = some 7 ∧
      (chiE π).toFun 6 = some 8 ∧ (chiE π).toFun 7 = none ∧ (chiE π).toFun 8 = none ∧
      (chiE π).inversionBottoms = ({4} : Multiset (Fin 9)) ∧
      (invisibleInversionBottoms σ) = (descentViewBottoms π) ∧
      (globalAscents σ) = (globalAscents π) := by
  decide

/-- Non-vacuity witness on `Fin 4` with nontrivial global ascent `1`: verifying `chiE`,
`invisibleInversionBottoms_eq_of_agrees_chiE`, and `globalAscents_eq_of_agrees_chiE`. -/
theorem chiE_witness_fin4_globalAscent :
    let π := Equiv.Perm.ofWord ([1, 0, 3, 2] : List (Fin 4)) (by decide)
    let σ := Equiv.Perm.ofWord ([1, 0, 3, 2] : List (Fin 4)) (by decide)
    (chiE π).dom = {0, 2} ∧ (1 : Fin 4) ∈ globalAscents σ ∧ globalAscents σ = globalAscents π ∧
      (invisibleInversionBottoms σ) = (descentViewBottoms π) := by
  decide

end Witnesses

end Papers.arxiv_2111_02973
