module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.ValeArchipelago

/-!
# Admissible Vale Set Characterization and Catalan Composition Enumeration

Prefix-excess characterization of `Papers.arxiv_2105_10388.admissibleValeSets` and the
Diaz-Lopez–Harris–Huang–Insko–Nilsen binomial product formula counting `admissibleValeSets n S`
over `Papers.arxiv_2105_10388.catalanWeakCompositions` under standard Lean axioms (re-exporting
`ValeExcess` and `ValeArchipelago`).

## Main declarations

- `Papers.arxiv_2105_10388.mem_admissibleValeSets_iff_valeExcess`.
- `Papers.arxiv_2105_10388.card_admissibleValeSets`.
- `Papers.arxiv_2105_10388.valeEnumeration_witness_four_and_five`.

## Source correspondence

`main.tex` (Section 4, lines 1349–1383):
- Admissible vale-pair excess criterion (lines 1350–1366):
  `mem_admissibleValeSets_iff_valeExcess`.
- `` (lines 1368–1382): `card_admissibleValeSets`,
  `valeEnumeration_witness_four_and_five` (summing over `catalanWeakCompositions` from
  `ValeExcess`).

## Formalization Notes

`main.tex`, Section 4 (line 1351): `` holds under
boundary-inclusive vales (`Papers.arxiv_2105_10388.valeSet`), whereas interior-only vales fail at
`n = 3, S = ∅` (`Papers.arxiv_2105_10388.interiorValeSets_counterexamples_three`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Characterization of admissible vale sets and Catalan weak-composition counts -/

section ValeSetCount

private lemma card_filter_lt_orderEmb {S : Finset ℕ} (j : Fin S.card) :
    (S.filter (· < S.orderEmbOfFin rfl j)).card = j.val := by
  have himg : (Finset.Iio j).image (S.orderEmbOfFin rfl) =
      S.filter (· < S.orderEmbOfFin rfl j) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
    refine ⟨fun ⟨i, hij, hx⟩ ↦ hx ▸ ⟨Finset.orderEmbOfFin_mem S rfl i,
      (S.orderEmbOfFin rfl).lt_iff_lt.mpr hij⟩, fun ⟨hxS, hlt⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    exact ⟨i, (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, Fin.card_Iio]

/-- Characterization of `T ∈ admissibleValeSets n S` (`1 ≤ n`, `S ⊆ Finset.Icc 1 n`): `(S, T)` is
`n`-admissible if and only if `1 ∈ T`, `T ⊆ Finset.Icc 1 n \ S`, `|T| = |S| + 1`, and every
pinnacle `s ∈ S` satisfies `2 ≤ valeExcess S T s`. -/
theorem mem_admissibleValeSets_iff_valeExcess {n : ℕ} (hn : 1 ≤ n) {S T : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) : T ∈ admissibleValeSets n S ↔
      1 ∈ T ∧ T ⊆ Finset.Icc 1 n \ S ∧ T.card = S.card + 1 ∧ ∀ s ∈ S, 2 ≤ valeExcess S T s := by
  refine ⟨fun hT ↦ ?_, fun ⟨h1, hT_sdiff, hcard, hex⟩ ↦ ?_⟩
  · obtain ⟨π, rfl, rfl⟩ := mem_admissibleValeSets_iff.mp hT
    refine ⟨one_mem_valeSet hn π,
      Finset.subset_sdiff.mpr ⟨valeSet_subset_Icc π, (disjoint_pinnacleSet_valeSet π).symm⟩,
      card_valeSet hn π, fun s hs ↦ ?_⟩
    by_contra hlt2
    have hch0 : (valeExcess (pinnacleSet π) (valeSet π) s).choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have hprod0 :
        (∏ x ∈ pinnacleSet π, 2 * (valeExcess (pinnacleSet π) (valeSet π) x).choose 2) = 0 :=
      Finset.prod_eq_zero hs (by simp [hch0])
    have hpos : 0 < (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        pinnacleSet σ = pinnacleSet π ∧ valeSet σ = valeSet π)).card :=
      Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    rw [card_perm_fiber_eq_valeExcess_prod hS (valeSet_subset_Icc π)
      (disjoint_pinnacleSet_valeSet π) (card_valeSet hn π), hprod0, zero_mul] at hpos
    exact Nat.lt_irrefl 0 hpos
  · obtain ⟨hT_sub, hdisj_TS⟩ := Finset.subset_sdiff.mp hT_sdiff
    have ht_pos : ∀ t ∈ Finset.Icc 1 n \ (S ∪ T), 1 ≤ valeExcess S T t := fun t ht ↦ by
      obtain ⟨ht_Icc, ht_not⟩ := Finset.mem_sdiff.mp ht
      have ht1 : 1 < t := lt_of_le_of_ne (Finset.mem_Icc.mp ht_Icc).1
        (fun h ↦ ht_not (Finset.mem_union_right _ (h ▸ h1)))
      rcases (S.filter (· < t)).eq_empty_or_nonempty with hemp | hne
      · have hc1 : 1 ≤ (T.filter (· < t)).card :=
          Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨h1, ht1⟩⟩
        rw [valeExcess_def, hemp, Finset.card_empty]; omega
      · let s₀ := (S.filter (· < t)).max' hne
        obtain ⟨hs₀S, hs₀_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hne)
        have hS_eq : S.filter (· < t) = insert s₀ (S.filter (· < s₀)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨hxS, hxt⟩ ↦ ?_, fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨hs₀S, hs₀_lt⟩)
            (fun ⟨hxS, hxs⟩ ↦ ⟨hxS, hxs.trans hs₀_lt⟩)⟩
          exact (eq_or_lt_of_le (Finset.le_max' (S.filter (· < t)) x
            (Finset.mem_filter.mpr ⟨hxS, hxt⟩))).imp id fun h ↦ ⟨hxS, h⟩
        have hS_card : (S.filter (· < t)).card = (S.filter (· < s₀)).card + 1 := by
          rw [hS_eq, Finset.card_insert_of_notMem (by simp)]
        have hT_mono : (T.filter (· < s₀)).card ≤ (T.filter (· < t)).card :=
          Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hs₀_lt⟩
        have hs₀_ex := hex s₀ hs₀S; rw [valeExcess_def] at hs₀_ex ⊢; omega
    have hprod_pos : 0 < (∏ s ∈ S, 2 * (valeExcess S T s).choose 2) *
        ∏ t ∈ Finset.Icc 1 n \ (S ∪ T), 2 * valeExcess S T t :=
      Nat.mul_pos (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s hs ↦
          Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.choose_pos (hex s hs)))))
        (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun t ht ↦ by have := ht_pos t ht; omega))
    rw [← card_perm_fiber_eq_valeExcess_prod hS hT_sub hdisj_TS.symm hcard] at hprod_pos
    obtain ⟨π, hπ⟩ := Finset.card_pos.mp hprod_pos
    exact mem_admissibleValeSets_iff.mpr ⟨π, (Finset.mem_filter.mp hπ).2⟩

private def valeInterval (S : Finset ℕ) (n : ℕ) (j : Fin S.card) : Finset ℕ :=
  if j.val = 0 then Finset.Ioo 1 (pinnacleBoundary S n 1)
  else Finset.Ioo (pinnacleBoundary S n j.val) (pinnacleBoundary S n (j.val + 1))

private lemma valeInterval_props {n : ℕ} {S : Finset ℕ} (hS : S ∈ admissiblePinnacleSets n)
    (hn : 1 ≤ n) :
    (∀ j : Fin S.card, ∀ x ∈ valeInterval S n j, 2 ≤ x) ∧
      (∀ j₁ j₂ : Fin S.card, j₁ ≠ j₂ → Disjoint (valeInterval S n j₁) (valeInterval S n j₂)) ∧
      (∀ k ∈ Finset.Icc 1 S.card,
        (Finset.univ.filter (fun j : Fin S.card ↦ j.val < k)).biUnion (valeInterval S n) =
          (Finset.Iio (pinnacleBoundary S n k)).filter (fun x ↦ 2 ≤ x ∧ x ∉ S)) ∧
      (∀ j : Fin S.card, valeInterval S n j ⊆ Finset.Icc 1 n \ S) := by
  obtain ⟨hadm, hS_sub⟩ := (mem_admissiblePinnacleSets_iff_admissible hn).mp hS
  have h3 := three_le_of_mem_of_isAdmissiblePinnacleSet hadm
  have hb_eq : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ S.card),
      pinnacleBoundary S n k = S.orderEmbOfFin rfl ⟨k - 1, by omega⟩ := fun k _ _ ↦
    pinnacleBoundary_of_lt S n (by omega) (by omega)
  have hb_ge3 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ S.card), 3 ≤ pinnacleBoundary S n k :=
    fun k hk1 hkd ↦ hb_eq k hk1 hkd ▸ h3 _ (Finset.orderEmbOfFin_mem S rfl _)
  have hb_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ S.card + 1 →
      pinnacleBoundary S n a ≤ pinnacleBoundary S n b := fun hab hbd ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl)
      (fun hlt ↦ (pinnacleBoundary_strictMono hS_sub hlt hbd).le)
  have hge2 : ∀ j : Fin S.card, ∀ x ∈ valeInterval S n j, 2 ≤ x := fun j x hx ↦ by
    dsimp only [valeInterval] at hx; split_ifs at hx with hj0
    · have := (Finset.mem_Ioo.mp hx).1; omega
    · have := hb_ge3 j.val (Nat.pos_of_ne_zero hj0) (by omega)
      have := (Finset.mem_Ioo.mp hx).1; omega
  have hlt_disj : ∀ j₁ j₂ : Fin S.card, j₁.val < j₂.val →
      Disjoint (valeInterval S n j₁) (valeInterval S n j₂) :=
    fun j₁ j₂ hlt ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have hhi₁ : x < pinnacleBoundary S n (j₁.val + 1) := by
        dsimp only [valeInterval] at hx₁; split_ifs at hx₁ with h0
        · rw [h0]; exact (Finset.mem_Ioo.mp hx₁).2
        · exact (Finset.mem_Ioo.mp hx₁).2
      have hlo₂ : pinnacleBoundary S n j₂.val < x := by
        dsimp only [valeInterval] at hx₂; rw [ite_eq_right (by omega : j₂.val ≠ 0)] at hx₂
        exact (Finset.mem_Ioo.mp hx₂).1
      have := hb_mono (show j₁.val + 1 ≤ j₂.val by omega) (by omega); omega
  have hpref : ∀ k ∈ Finset.Icc 1 S.card,
      (Finset.univ.filter (fun j : Fin S.card ↦ j.val < k)).biUnion (valeInterval S n) =
        (Finset.Iio (pinnacleBoundary S n k)).filter (fun x ↦ 2 ≤ x ∧ x ∉ S) := fun k hk ↦ by
    obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk; ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hjk, hxI⟩
      have h2 := hge2 j x hxI; have hle_k := hb_mono (show j.val + 1 ≤ k by omega) (by omega)
      dsimp only [valeInterval] at hxI; split_ifs at hxI with hj0
      · obtain ⟨_, hlt1⟩ := Finset.mem_Ioo.mp hxI
        refine ⟨lt_of_lt_of_le hlt1 (hb_mono (show 1 ≤ k by omega) (by omega)), h2, fun hxS ↦ ?_⟩
        obtain ⟨m, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
        rw [hb_eq 1 le_rfl (by omega)] at hlt1
        have hm0 : m.val < 0 := (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt1; omega
      · obtain ⟨hgt_j, hlt_j1⟩ := Finset.mem_Ioo.mp hxI
        refine ⟨lt_of_lt_of_le hlt_j1 hle_k, h2, fun hxS ↦ ?_⟩
        obtain ⟨m, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
        rw [hb_eq j.val (Nat.pos_of_ne_zero hj0) (by omega)] at hgt_j
        rw [hb_eq (j.val + 1) (by omega) (by omega)] at hlt_j1
        have hm1 : j.val - 1 < m.val := (S.orderEmbOfFin rfl).lt_iff_lt.mp hgt_j
        have hm2 : m.val < j.val := (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt_j1; omega
    · rintro ⟨hlt_k, h2, hx_notS⟩
      let m := (S.filter (· < x)).card
      have hm_lt_k : m < k := by
        have hle_m : m ≤ (S.filter (· < pinnacleBoundary S n k)).card := Finset.card_le_card
          fun y hy ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hlt_k⟩
        rw [hb_eq k hk1 hkd, card_filter_lt_orderEmb] at hle_m; dsimp only at hle_m; omega
      have hlt_m1 : x < pinnacleBoundary S n (m + 1) := by
        by_contra hnot; have hpb := hb_eq (m + 1) (by omega) (by omega)
        have hge : S.orderEmbOfFin rfl ⟨m, by omega⟩ ≤ x := by
          have : pinnacleBoundary S n (m + 1) = S.orderEmbOfFin rfl ⟨m, by omega⟩ := by
            simpa using hpb
          omega
        have hlt_sm : S.orderEmbOfFin rfl ⟨m, by omega⟩ < x :=
          lt_of_le_of_ne hge fun h ↦ hx_notS (h ▸ Finset.orderEmbOfFin_mem S rfl _)
        let sm := S.orderEmbOfFin rfl ⟨m, by omega⟩
        have hc_ins : (insert sm (S.filter (· < sm))).card ≤ m := Finset.card_le_card fun y hy ↦
          (Finset.mem_insert.mp hy).elim
            (fun h ↦ h ▸ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S rfl _, hlt_sm⟩)
            fun hy' ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hy').1, (Finset.mem_filter.mp hy').2.trans hlt_sm⟩
        rw [Finset.card_insert_of_notMem (by simp), card_filter_lt_orderEmb] at hc_ins
        dsimp only at hc_ins; omega
      refine ⟨⟨m, by omega⟩, hm_lt_k, ?_⟩; dsimp only [valeInterval]
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0, Finset.mem_Ioo]; rw [hm0] at hlt_m1; exact ⟨by omega, hlt_m1⟩
      · rw [ite_eq_right hm0, Finset.mem_Ioo]; refine ⟨?_, hlt_m1⟩
        by_contra hnot
        have hle_sm : x ≤ S.orderEmbOfFin rfl ⟨m - 1, by omega⟩ := by
          rw [← hb_eq m (Nat.pos_of_ne_zero hm0) (by omega)]; omega
        have hc_le : m ≤ (S.filter (· < S.orderEmbOfFin rfl ⟨m - 1, by omega⟩)).card :=
          Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hy).1, lt_of_lt_of_le (Finset.mem_filter.mp hy).2 hle_sm⟩
        rw [card_filter_lt_orderEmb] at hc_le; dsimp only at hc_le; omega
  refine ⟨hge2, fun j₁ j₂ hne ↦ (lt_trichotomy j₁.val j₂.val).elim (hlt_disj j₁ j₂)
    (fun h ↦ h.elim (fun heq ↦ absurd (Fin.ext heq) hne) fun hgt ↦ (hlt_disj j₂ j₁ hgt).symm),
    hpref, fun j x hx ↦ ?_⟩
  have hm : x ∈ (Finset.univ.filter (fun i : Fin S.card ↦ i.val < S.card)).biUnion
      (valeInterval S n) := Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, j.isLt⟩, hx⟩
  rw [hpref S.card (Finset.mem_Icc.mpr ⟨by have := j.isLt; omega, le_rfl⟩)] at hm
  obtain ⟨hlt_sd, hge, hnotS⟩ := Finset.mem_filter.mp hm
  rw [Finset.mem_Iio, hb_eq S.card (by have := j.isLt; omega) le_rfl] at hlt_sd
  have hsd_n := (Finset.mem_Icc.mp (hS_sub (Finset.orderEmbOfFin_mem S rfl
    ⟨S.card - 1, by have := j.isLt; omega⟩))).2
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnotS⟩

private def valeProfile (S : Finset ℕ) (n : ℕ) (T : Finset ℕ) (j : Fin S.card) : ℕ :=
  ((T.erase 1) ∩ valeInterval S n j).card

private lemma valeProfile_props {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n)
    (hS : S ∈ admissiblePinnacleSets n) (hd : 0 < S.card) :
    (∀ T ∈ admissibleValeSets n S, valeProfile S n T ∈ catalanWeakCompositions S.card ∧
      T.erase 1 ⊆ Finset.univ.biUnion (valeInterval S n)) ∧
      ∀ (T : Finset ℕ), 1 ∈ T → T ⊆ Finset.Icc 1 n \ S → ∀ k ∈ Finset.Icc 1 S.card,
        (T.filter (· < pinnacleBoundary S n k)).card =
          1 + ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ j.val < k), valeProfile S n T j := by
  obtain ⟨hadm, hS_sub⟩ := (mem_admissiblePinnacleSets_iff_admissible hn).mp hS
  have h3 := three_le_of_mem_of_isAdmissiblePinnacleSet hadm
  obtain ⟨_, hI_disj, hI_prefix, _⟩ := valeInterval_props hS hn
  have hb_eq : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ S.card),
      pinnacleBoundary S n k = S.orderEmbOfFin rfl ⟨k - 1, by omega⟩ := fun k _ _ ↦
    pinnacleBoundary_of_lt S n (by omega) (by omega)
  have hsum : ∀ (T : Finset ℕ), T ⊆ Finset.Icc 1 n \ S → ∀ k ∈ Finset.Icc 1 S.card,
      ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ j.val < k), valeProfile S n T j =
        ((T.erase 1).filter (· < pinnacleBoundary S n k)).card := fun T hTs k hk ↦ by
    have hf : (T.erase 1).filter (· < pinnacleBoundary S n k) =
        (Finset.univ.filter (fun j : Fin S.card ↦ j.val < k)).biUnion
          (fun j ↦ (T.erase 1) ∩ valeInterval S n j) := by
      rw [← Finset.inter_biUnion, hI_prefix k hk]; ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, Finset.mem_Iio]
      refine ⟨fun ⟨⟨hx1, hxT⟩, hlt⟩ ↦ ⟨⟨hx1, hxT⟩, hlt, ?_, (Finset.mem_sdiff.mp (hTs hxT)).2⟩,
        fun ⟨h, hlt, _, _⟩ ↦ ⟨h, hlt⟩⟩
      have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hTs hxT)).1).1; omega
    rw [hf, Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
      (hI_disj j₁ j₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right]; rfl
  have hcard_lt : ∀ (T : Finset ℕ), 1 ∈ T → T ⊆ Finset.Icc 1 n \ S → ∀ k ∈ Finset.Icc 1 S.card,
      (T.filter (· < pinnacleBoundary S n k)).card =
        1 + ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ j.val < k), valeProfile S n T j :=
    fun T h1 hTs k hk ↦ by
      obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
      have h1_lt : 1 < pinnacleBoundary S n k := by
        have := hb_eq k hk1 hkd ▸ h3 _ (Finset.orderEmbOfFin_mem S rfl ⟨k - 1, by omega⟩); omega
      have hsp : T.filter (· < pinnacleBoundary S n k) =
          insert 1 ((T.erase 1).filter (· < pinnacleBoundary S n k)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨hxT, hlt⟩ ↦ if hx1 : x = 1 then Or.inl hx1 else Or.inr ⟨⟨hx1, hxT⟩, hlt⟩,
          fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨h1, h1_lt⟩) (fun ⟨⟨_, hxT⟩, hlt⟩ ↦ ⟨hxT, hlt⟩)⟩
      rw [hsp, Finset.card_insert_of_notMem (by simp), hsum T hTs k hk, add_comm]
  refine ⟨fun T hT ↦ ?_, hcard_lt⟩
  obtain ⟨h1, hTs, hcard, hex⟩ := (mem_admissibleValeSets_iff_valeExcess hn hS_sub).mp hT
  have hsd_ex := hex _ (hb_eq S.card (by omega) le_rfl ▸ Finset.orderEmbOfFin_mem S rfl _)
  rw [valeExcess_def, hb_eq S.card (by omega) le_rfl, card_filter_lt_orderEmb] at hsd_ex
  have hT_sd : T.filter (· < pinnacleBoundary S n S.card) = T := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ T)
    rw [hb_eq S.card (by omega) le_rfl]; dsimp only at hsd_ex; omega
  have hsum_d := hsum T hTs S.card (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have htot : Finset.univ.filter (fun j : Fin S.card ↦ j.val < S.card) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.isLt
  have herase_sd : (T.erase 1).filter (· < pinnacleBoundary S n S.card) = T.erase 1 :=
    Finset.filter_eq_self.mpr fun x hx ↦ by
      have hxT := Finset.mem_of_mem_erase hx; rw [← hT_sd] at hxT
      exact (Finset.mem_filter.mp hxT).2
  rw [htot, herase_sd, Finset.card_erase_of_mem h1, hcard, Nat.add_sub_cancel] at hsum_d
  refine ⟨mem_catalanWeakCompositions_iff.mpr ⟨hsum_d, fun k hk ↦ ?_⟩, ?_⟩
  · obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
    have hsk_ex := hex _ (hb_eq k hk1 hkd ▸ Finset.orderEmbOfFin_mem S rfl _)
    rw [valeExcess_def, hcard_lt T h1 hTs k hk, hb_eq k hk1 hkd, card_filter_lt_orderEmb] at hsk_ex
    dsimp only at hsk_ex; omega
  · rw [← htot, hI_prefix S.card (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    intro x hx; obtain ⟨hx1, hxT⟩ := Finset.mem_erase.mp hx
    have hxT' := hxT; rw [← hT_sd] at hxT'
    obtain ⟨hx_Icc, hx_notS⟩ := Finset.mem_sdiff.mp (hTs hxT)
    have := (Finset.mem_Icc.mp hx_Icc).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (Finset.mem_filter.mp hxT').2, by omega,
      hx_notS⟩

/-- Diaz-Lopez–Harris–Huang–Insko–Nilsen binomial product formula: for `1 ≤ n` and
`S ∈ admissiblePinnacleSets n`, the number of `n`-admissible vale sets in
`admissibleValeSets n S` equals the sum over `α ∈ catalanWeakCompositions |S|` of
`((n_0 - 1).choose α_1) * ∏_{i = 2}^{|S|} (n_{i - 1}).choose α_i` (with empty product `1` when
`S = ∅`). -/
theorem card_admissibleValeSets {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) : (admissibleValeSets n S).card =
      ∑ α ∈ catalanWeakCompositions S.card,
        (if h : 0 < S.card then (pinnacleGap S n 0 - 1).choose (α ⟨0, h⟩) else 1) *
          ∏ i ∈ (Finset.univ : Finset (Fin S.card)).filter (fun i ↦ 0 < i.val),
            (pinnacleGap S n i.val).choose (α i) := by
  obtain ⟨hadm, hS_sub⟩ := (mem_admissiblePinnacleSets_iff_admissible hn).mp hS
  have h3 := three_le_of_mem_of_isAdmissiblePinnacleSet hadm
  rcases Nat.eq_zero_or_pos S.card with hd0 | hd
  · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hd0; subst hS_emp
    have hv_emp : admissibleValeSets n ∅ = {{1}} := by
      ext T; rw [mem_admissibleValeSets_iff_valeExcess hn (Finset.empty_subset _),
        Finset.mem_singleton]
      refine ⟨fun ⟨h1, _, hc, _⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨by simp, Finset.singleton_subset_iff.mpr (by simp [hn]), by simp, by simp⟩⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; rw [Finset.mem_singleton.mp h1]
    rw [hv_emp, Finset.card_singleton, Finset.card_empty, catalanWeakCompositions_zero,
      Finset.sum_singleton]; simp
  · obtain ⟨hI_ge2, hI_disj, _, hI_sub⟩ := valeInterval_props hS hn
    obtain ⟨hmaps_sub, hcard_lt_sk⟩ := valeProfile_props hn hS hd
    rw [Finset.card_eq_sum_card_fiberwise (fun T hT ↦ (hmaps_sub T hT).1)]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    obtain ⟨hα_sum, hα_pref⟩ := mem_catalanWeakCompositions_iff.mp hα
    let boxes := Fintype.piFinset fun j : Fin S.card ↦ (valeInterval S n j).powersetCard (α j)
    let build : (Fin S.card → Finset ℕ) → Finset ℕ := fun B ↦ insert 1 (Finset.univ.biUnion B)
    have h1_not_B : ∀ B ∈ boxes, 1 ∉ Finset.univ.biUnion B := fun B hB hm ↦ by
      obtain ⟨j, _, h1B⟩ := Finset.mem_biUnion.mp hm
      have := hI_ge2 j 1 ((Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) j)).1 h1B)
      omega
    have hB_inter : ∀ B ∈ boxes, ∀ j₀ : Fin S.card,
        (Finset.univ.biUnion B) ∩ valeInterval S n j₀ = B j₀ := fun B hB j₀ ↦ by
      ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨j, hxj⟩, hxj₀⟩ ↦ if hjj₀ : j = j₀ then hjj₀ ▸ hxj else absurd
        ((Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) j)).1 hxj)
        (fun h ↦ Finset.disjoint_left.mp (hI_disj j j₀ hjj₀) h hxj₀), fun hxj₀ ↦ ⟨⟨j₀, hxj₀⟩,
          (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) j₀)).1 hxj₀⟩⟩
    have hfib_eq : (admissibleValeSets n S).filter (fun T ↦ valeProfile S n T = α) =
        boxes.image build := by
      ext T; rw [Finset.mem_filter, Finset.mem_image]; refine ⟨?_, ?_⟩
      · rintro ⟨hT, h⟩; subst h
        obtain ⟨h1, _, _, _⟩ := (mem_admissibleValeSets_iff_valeExcess hn hS_sub).mp hT
        refine ⟨fun j ↦ (T.erase 1) ∩ valeInterval S n j, Fintype.mem_piFinset.mpr fun j ↦
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩, ?_⟩
        dsimp only [build]; rw [← Finset.inter_biUnion,
          Finset.inter_eq_left.mpr (hmaps_sub T hT).2, Finset.insert_erase h1]
      · rintro ⟨B, hB, h⟩; subst h
        have hprof : ∀ j : Fin S.card, valeProfile S n (build B) j = α j := fun j ↦ by
          dsimp only [valeProfile, build]; rw [Finset.erase_insert (h1_not_B B hB), hB_inter B hB j]
          exact (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) j)).2
        have hB_sdiff : build B ⊆ Finset.Icc 1 n \ S := fun x hx ↦
          (Finset.mem_insert.mp hx).elim
            (fun h ↦ h.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩,
              fun h1S ↦ absurd (h3 1 h1S) (by decide)⟩) fun hxB ↦ by
            obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxB
            exact hI_sub j ((Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) j)).1 hxj)
        refine ⟨(mem_admissibleValeSets_iff_valeExcess hn hS_sub).mpr
          ⟨Finset.mem_insert_self _ _, hB_sdiff, ?_, ?_⟩, funext hprof⟩
        · rw [Finset.card_insert_of_notMem (h1_not_B B hB), Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
            (hI_disj j₁ j₂ hne).mono
              (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) j₁)).1
              (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) j₂)).1,
            Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin S.card))) ↦
              (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) j)).2, hα_sum, add_comm]
        · intro s hs
          obtain ⟨m, rfl⟩ : s ∈ Set.range (S.orderEmbOfFin rfl) := by
            rwa [Finset.range_orderEmbOfFin]
          have hk_mem : m.val + 1 ∈ Finset.Icc 1 S.card := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsk_eq : S.orderEmbOfFin rfl m = pinnacleBoundary S n (m.val + 1) := by
            rw [pinnacleBoundary_of_lt S n (by omega) (by omega)]; congr 1
          have hpref_k := hα_pref (m.val + 1) hk_mem
          have hsum_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ j.val < m.val + 1),
              valeProfile S n (build B) j) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ j.val < m.val + 1), α j :=
            Finset.sum_congr rfl fun j _ ↦ hprof j
          rw [valeExcess_def, card_filter_lt_orderEmb m, hsk_eq,
            hcard_lt_sk (build B) (Finset.mem_insert_self _ _) hB_sdiff (m.val + 1) hk_mem, hsum_eq]
          omega
    have hinj_build : Set.InjOn build ↑boxes := fun B₁ hB₁ B₂ hB₂ heq ↦ funext fun j ↦ by
      have hj_eq := congrArg (fun X ↦ X.erase 1 ∩ valeInterval S n j) heq
      dsimp only [build] at hj_eq
      rwa [Finset.erase_insert (h1_not_B B₁ hB₁), hB_inter B₁ hB₁ j,
        Finset.erase_insert (h1_not_B B₂ hB₂), hB_inter B₂ hB₂ j] at hj_eq
    rw [hfib_eq, Finset.card_image_of_injOn hinj_build, Fintype.card_piFinset, dite_eq_left hd]
    have huniv_split : (Finset.univ : Finset (Fin S.card)) =
        insert ⟨0, hd⟩ (Finset.univ.filter (fun i : Fin S.card ↦ 0 < i.val)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact (Nat.eq_zero_or_pos i.val).imp Fin.ext id
    rw [Finset.prod_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin S.card))) ↦
      Finset.card_powersetCard (α j) (valeInterval S n j)]
    conv_lhs => rw [huniv_split]
    rw [Finset.prod_insert (by simp)]; congr 1
    · simp [valeInterval, pinnacleGap_def]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_; dsimp only [valeInterval]
      rw [ite_eq_right (Nat.ne_of_gt (Finset.mem_filter.mp hj).2), Nat.card_Ioo, pinnacleGap_def]

/-- Joint non-vacuity and concrete evaluation witness on `Equiv.Perm (Fin 4)` (`S = {4}`, `d = 1`,
`n_0 = 3`, nonempty complement `[1, 4] \ ({4} ∪ T)`, `admissibleValeSets 4 {4} = {{1, 2}, {1, 3}}`,
`p_{4}(4) = 12`) and on `S = {3, 5}` at `n = 5` (`d = 2`, `(admissibleValeSets 5 {3, 5}).card = 1`,
`p_{3, 5}(5) = 4`). -/
theorem valeEnumeration_witness_four_and_five :
    1 ≤ 4 ∧ ({4} : Finset ℕ) ∈ admissiblePinnacleSets 4 ∧
      admissibleValeSets 4 {4} = {{1, 2}, {1, 3}} ∧ (admissibleValeSets 4 {4}).card = 2 ∧
      pinnaclePermCount {4} 4 = 12 ∧ ({3, 5} : Finset ℕ) ∈ admissiblePinnacleSets 5 ∧
      (admissibleValeSets 5 {3, 5}).card = 1 ∧ pinnaclePermCount {3, 5} 5 = 4 := by
  have h35 : ({3, 5} : Finset ℕ) ∈ admissiblePinnacleSets 5 :=
    (mem_admissiblePinnacleSets_iff_admissible (by decide)).mpr ⟨by decide, by decide⟩
  have hval35 : admissibleValeSets 5 {3, 5} = {{1, 2, 4}} := by
    ext T; rw [mem_admissibleValeSets_iff_valeExcess (by decide) (by decide), Finset.mem_singleton]
    refine ⟨fun ⟨_, hsub, hc, _⟩ ↦ (Finset.eq_of_subset_of_card_le (hsub.trans
      (by decide : Finset.Icc 1 5 \ {3, 5} ⊆ {1, 2, 4})) (by rw [hc]; decide)).symm ▸ rfl,
      fun h ↦ h ▸ by decide⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, h35, by rw [hval35]; decide,
    by rw [pinnaclePermCount_eq_sum_admissibleValeSets (by decide) h35, hval35]; decide⟩

end ValeSetCount

end Papers.arxiv_2105_10388
