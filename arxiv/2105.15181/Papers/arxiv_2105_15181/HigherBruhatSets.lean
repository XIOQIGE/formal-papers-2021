module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hothem, "Extending higher Bruhat
   orders to non-longest words in $S_n$", arXiv:2105.15181, https://arxiv.org/abs/2105.15181.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15181.HigherBruhatRecursion

/-!
# Realizability of Recursive Endpoint Sets and Ben Elias's Counterexample (`arXiv:2105.15181v1`)

Formalization of §4.2 (through `DGH:lem:KsMsreal`) and §5 of Daniel Hothem, *Extending Higher
Bruhat Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`, `GenBruhat.tex:211-441` and
`461-498`):
* `DGH:lem:nobadLpMF`, `DGH:lem:nobadK0MF`: `no_bad_segmentation_LpMF`, `no_bad_triple_LpMF`,
  `no_bad_segmentation_K0MF`, `no_bad_triple_K0MF`.
* `DGH:lem:Mireal`, `DGH:lem:KsMsreal`: `lowerBruhatSet_isRealizable`,
  `upperBruhatSet_isRealizable`, `suffix_union_upperBruhatSet_isRealizable`.
* §5 counterexample (`n = 9, k = 5`): `eliasV9`, `eliasForbidden5`, `eliasJ5`, `eliasK7`, endpoint
  identities at ranks `6` and `7`, `elias_bad_triple`, `elias_bad_segmentation`,
  `elias_suffix_union_not_isRealizable`, `elias_no_realizable_two_set`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_15181
open HigherBruhat

section EndpointHelpers
variable {α : Type*} [LinearOrder α]

private def IsThreeSeg (P S₁ S₂ S₃ : Finset (Finset α)) : Prop :=
  P ⊆ S₁ ∪ S₂ ∪ S₃ ∧ (P ∩ S₁).Nonempty ∧ (P ∩ S₂).Nonempty ∧ (P ∩ S₃).Nonempty ∧
    (∀ u ∈ P ∩ S₁, ∀ v ∈ P ∩ S₂, lexLt u v) ∧ (∀ u ∈ P ∩ S₂, ∀ v ∈ P ∩ S₃, lexLt u v)

private lemma lexLt_of_isLexPrefix {P S : Finset (Finset α)} (hp : IsLexPrefix P S)
    {u v : Finset α} (hu : u ∈ P) (hv : v ∈ P) (huS : u ∈ S) (hvS : v ∉ S) : lexLt u v :=
  (lexLt_trichotomous u v).elim id fun h ↦ h.elim (fun e ↦ absurd (e ▸ huS) hvS)
    (fun hvu ↦ absurd (hp hv hu hvu huS) hvS)

private lemma lexLt_of_isLexSuffix {P S : Finset (Finset α)} (hs : IsLexSuffix P S)
    {u v : Finset α} (hu : u ∈ P) (hv : v ∈ P) (huS : u ∉ S) (hvS : v ∈ S) : lexLt u v :=
  (lexLt_trichotomous u v).elim id fun h ↦ h.elim (fun e ↦ absurd (e ▸ hvS) huS)
    (fun hvu ↦ absurd (hs hv hu hvu hvS) huS)

private lemma fullPackets_sdiff_eq_inter_empty (V : Finset α) (m : ℕ) (B A : Finset (Finset α)) :
    fullPackets V m (B \ A) = fullPackets V m B ∩ emptyPackets V m A := by
  ext X; simp only [Finset.mem_inter, mem_fullPackets, mem_emptyPackets]
  exact ⟨fun ⟨hX, hs⟩ ↦ ⟨⟨hX, fun u hu ↦ (Finset.mem_sdiff.mp (hs hu)).1⟩,
      ⟨hX, Finset.disjoint_left.mpr fun u hu ↦ (Finset.mem_sdiff.mp (hs hu)).2⟩⟩,
    fun ⟨⟨hX, hB⟩, ⟨_, hd⟩⟩ ↦ ⟨hX, fun u hu ↦
      Finset.mem_sdiff.mpr ⟨hB hu, Finset.disjoint_left.mp hd hu⟩⟩⟩

private lemma prefixPackets_empty_eq (V : Finset α) (m : ℕ) :
    prefixPackets V m (∅ : Finset (Finset α)) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hX ↦
    let ⟨u, hu⟩ := (mem_prefixPackets.mp hX).2.1; Finset.notMem_empty u (Finset.mem_inter.mp hu).2

private lemma fullPackets_upperBruhatSet_eq_union {V : Finset α} {J : Finset (Finset α)} {i : ℕ}
    (hi : 2 ≤ i) (hL : IsRealizable V i (lowerBruhatSet V J i)) :
    fullPackets V i (upperBruhatSet V J i) =
      (fullPackets V i (upperBruhatSet V J i) ∩ prefixPackets V i (lowerBruhatSet V J i)) ∪
        fullPackets V i (upperBruhatSet V J i \ lowerBruhatSet V J i) := by
  rw [lowerBruhatSet_def] at hL ⊢; rw [upperBruhatSet_def]
  exact fullPackets_upperBruhatSetFrom_eq_union hi hL

private lemma seg_K0MF_of_triple {V : Finset α} {i : ℕ} {K M : Finset (Finset α)}
    (hK : IsRealizable V i K) (hM : IsRealizable V i M) (hKM : K ⊆ M)
    {X : Finset α} (hX : X ∈ V.powersetCard (i + 2)) {A B C : Finset α}
    (hA : A ∈ packet X (i + 1)) (hB : B ∈ packet X (i + 1)) (hC : C ∈ packet X (i + 1))
    (hAB : lexLt A B) (hBC : lexLt B C) (hAmem : A ∈ emptyPackets V i K ∩ suffixPackets V i M)
    (hBmem : B ∈ emptyPackets V i K ∩ fullPackets V i M)
    (hCmem : C ∈ suffixPackets V i K ∩ fullPackets V i M) :
    IsThreeSeg (packet X (i + 1)) (emptyPackets V i K ∩ suffixPackets V i M)
      (emptyPackets V i K ∩ fullPackets V i M) (suffixPackets V i K ∩ fullPackets V i M) := by
  obtain ⟨hAK0, hAMs⟩ := Finset.mem_inter.mp hAmem; obtain ⟨hBK0, hBMF⟩ := Finset.mem_inter.mp hBmem
  obtain ⟨hCKs, hCMF⟩ := Finset.mem_inter.mp hCmem
  obtain ⟨hppK, hssK⟩ := ((packet_segmentation hK hX).2).resolve_left fun ⟨hsp, _⟩ ↦
    Finset.disjoint_left.mp (disjoint_empty_suffix V i K) hBK0 (hsp hB hC hBC hCKs)
  obtain ⟨hspM, hpsM⟩ := ((packet_segmentation hM hX).2).resolve_right fun ⟨_, hss⟩ ↦
    Finset.disjoint_left.mp (disjoint_full_suffix V i M) hBMF (hss hA hB hAB hAMs)
  have hPK : packet X (i + 1) ⊆ emptyPackets V i K ∪ suffixPackets V i K := fun U hU ↦ by
    rcases packet_mem_cases hK (packet_subset_powersetCard hX hU) with hKp | hKs | hKF | hK0
    · have hUMs := hspM hU hA (lexLt_of_isLexPrefix hppK hU hA hKp
        (Finset.disjoint_left.mp (disjoint_empty_prefix V i K) hAK0)) hAMs
      exact False.elim <| (Finset.mem_union.mp (prefixPackets_subset_of_subset_right hM hKM
        hKp)).elim (Finset.disjoint_left.mp (disjoint_prefix_suffix V i M).symm hUMs)
          (Finset.disjoint_left.mp (disjoint_full_suffix V i M).symm hUMs)
    · exact Finset.mem_union_right _ hKs
    · exact False.elim (not_mem_full_and_empty_in_packet hX hU hKF hA hAK0)
    · exact Finset.mem_union_left _ hK0
  have hPM : packet X (i + 1) ⊆ suffixPackets V i M ∪ fullPackets V i M := fun U hU ↦ by
    rcases packet_mem_cases hM (packet_subset_powersetCard hX hU) with hMp | hMs | hMF | hM0
    · have hUKs := hssK hC hU (lexLt_of_isLexSuffix hpsM hC hU
        (Finset.disjoint_left.mp (disjoint_full_prefix V i M) hCMF) hMp) hCKs
      exact False.elim <| (Finset.mem_union.mp (suffixPackets_subset_of_subset_right hM hKM
        hUKs)).elim (Finset.disjoint_left.mp (disjoint_prefix_suffix V i M) hMp)
          (Finset.disjoint_left.mp (disjoint_full_prefix V i M).symm hMp)
    · exact Finset.mem_union_left _ hMs
    · exact Finset.mem_union_right _ hMF
    · exact False.elim (not_mem_full_and_empty_in_packet hX hB hBMF hU hM0)
  refine ⟨fun U hU ↦ ?_, ⟨A, Finset.mem_inter.mpr ⟨hA, hAmem⟩⟩,
    ⟨B, Finset.mem_inter.mpr ⟨hB, hBmem⟩⟩, ⟨C, Finset.mem_inter.mpr ⟨hC, hCmem⟩⟩,
    fun u hu v hv ↦ lexLt_of_isLexPrefix hspM (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1
      (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2 (Finset.disjoint_left.mp
        (disjoint_full_suffix V i M) (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2),
    fun u hu v hv ↦ lexLt_of_isLexSuffix hssK (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1
      (Finset.disjoint_left.mp (disjoint_empty_suffix V i K)
        (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1)
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1⟩
  rcases Finset.mem_union.mp (hPK hU) with hK0 | hKs <;>
    rcases Finset.mem_union.mp (hPM hU) with hMs | hMF
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hK0, hMs⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hK0, hMF⟩))
  · exact absurd (lexLt_of_isLexPrefix hspM hU hB hMs
      (Finset.disjoint_left.mp (disjoint_full_suffix V i M) hBMF)) (lexLt_asymm
      (lexLt_of_isLexSuffix hssK hB hU (Finset.disjoint_left.mp (disjoint_empty_suffix V i K) hBK0)
        hKs))
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hKs, hMF⟩)

private lemma seg_LpMF_of_triple {V : Finset α} {i : ℕ} {L M : Finset (Finset α)}
    (hL : IsRealizable V i L) (hM : IsRealizable V i M) (hLM : L ⊆ M)
    {X : Finset α} (hX : X ∈ V.powersetCard (i + 2)) {A B C : Finset α}
    (hA : A ∈ packet X (i + 1)) (hB : B ∈ packet X (i + 1)) (hC : C ∈ packet X (i + 1))
    (hAB : lexLt A B) (hBC : lexLt B C) (hAmem : A ∈ prefixPackets V i L ∩ fullPackets V i M)
    (hBmem : B ∈ emptyPackets V i L ∩ fullPackets V i M)
    (hCmem : C ∈ emptyPackets V i L ∩ prefixPackets V i M) :
    IsThreeSeg (packet X (i + 1)) (prefixPackets V i L ∩ fullPackets V i M)
      (emptyPackets V i L ∩ fullPackets V i M) (emptyPackets V i L ∩ prefixPackets V i M) := by
  have h1 : emptyPackets V i (V.powersetCard i \ M) ∩ suffixPackets V i (V.powersetCard i \ L) =
      prefixPackets V i L ∩ fullPackets V i M := by
    rw [emptyPackets_sdiff, suffixPackets_sdiff, Finset.inter_comm]
  have h2 : emptyPackets V i (V.powersetCard i \ M) ∩ fullPackets V i (V.powersetCard i \ L) =
      emptyPackets V i L ∩ fullPackets V i M := by
    rw [emptyPackets_sdiff, fullPackets_sdiff, Finset.inter_comm]
  have h3 : suffixPackets V i (V.powersetCard i \ M) ∩ fullPackets V i (V.powersetCard i \ L) =
      emptyPackets V i L ∩ prefixPackets V i M := by
    rw [suffixPackets_sdiff, fullPackets_sdiff, Finset.inter_comm]
  simpa only [h1, h2, h3] using seg_K0MF_of_triple (isRealizable_sdiff_iff.mpr hM)
    (isRealizable_sdiff_iff.mpr hL) (Finset.sdiff_subset_sdiff Finset.Subset.rfl hLM)
    hX hA hB hC hAB hBC (h1.symm ▸ hAmem) (h2.symm ▸ hBmem) (h3.symm ▸ hCmem)

private lemma mem_first_and_last_of_three_seg {S₁ S₂ S₃ : Finset (Finset α)} {X : Finset α}
    {k : ℕ} (hXc : X.card = k + 1) (hXne : X.Nonempty) (hseg : IsThreeSeg (packet X k) S₁ S₂ S₃) :
    X.erase (X.max' hXne) ∈ S₁ ∧ X.erase (X.min' hXne) ∈ S₃ := by
  obtain ⟨hsub, ⟨u, hu⟩, ⟨w, hw⟩, ⟨v, hv⟩, hlt12, hlt23⟩ := hseg
  have hminP := mem_packet_erase hXc (Finset.max'_mem X hXne)
  have hmaxP := mem_packet_erase hXc (Finset.min'_mem X hXne)
  refine ⟨by_contra fun hm1 ↦ ?_, by_contra fun hm3 ↦ ?_⟩
  · have hm := hsub hminP; simp only [Finset.mem_union] at hm
    have hlt := (erase_max'_lexLe_of_mem_packet hXc hXne (Finset.mem_inter.mp hu).1).resolve_right
      fun e ↦ hm1 (e ▸ (Finset.mem_inter.mp hu).2)
    rcases hm with (h1 | hm2) | hm3
    · exact hm1 h1
    · exact lexLt_asymm hlt (hlt12 u hu _ (Finset.mem_inter.mpr ⟨hminP, hm2⟩))
    · exact lexLt_asymm hlt (isStrictTotalOrder_lexLt.trans _ _ _ (hlt12 u hu w hw)
        (hlt23 w hw _ (Finset.mem_inter.mpr ⟨hminP, hm3⟩)))
  · have hm := hsub hmaxP; simp only [Finset.mem_union] at hm
    have hlt := (lexLe_erase_min'_of_mem_packet hXc hXne (Finset.mem_inter.mp hv).1).resolve_right
      fun e ↦ hm3 (e.symm ▸ (Finset.mem_inter.mp hv).2)
    rcases hm with (hm1 | hm2) | h3
    · exact lexLt_asymm hlt (isStrictTotalOrder_lexLt.trans _ _ _
        (hlt12 _ (Finset.mem_inter.mpr ⟨hmaxP, hm1⟩) w hw) (hlt23 w hw v hv))
    · exact lexLt_asymm hlt (hlt23 _ (Finset.mem_inter.mpr ⟨hmaxP, hm2⟩) v hv)
    · exact hm3 h3

private lemma min_lt_erase_min {X : Finset α} (hXne : X.Nonempty)
    (hXe0 : (X.erase (X.min' hXne)).Nonempty) :
    X.min' hXne < (X.erase (X.min' hXne)).min' hXe0 :=
  lt_of_le_of_ne (Finset.min'_le X _ (Finset.mem_of_mem_erase (Finset.min'_mem _ hXe0)))
    (Finset.mem_erase.mp (Finset.min'_mem _ hXe0)).1.symm

private lemma pair_subset_erase_max {X Y : Finset α} (hXne : X.Nonempty)
    (hXe0 : (X.erase (X.min' hXne)).Nonempty) (hYX : Y ⊆ X) (hYc : 3 ≤ Y.card)
    (hpair : ({X.min' hXne, (X.erase (X.min' hXne)).min' hXe0} : Finset α) ⊆ Y)
    (hYne : Y.Nonempty) :
    ({X.min' hXne, (X.erase (X.min' hXne)).min' hXe0} : Finset α) ⊆ Y.erase (Y.max' hYne) := by
  have hx₀₁ := min_lt_erase_min hXne hXe0
  have hx₁_lt : (X.erase (X.min' hXne)).min' hXe0 < Y.max' hYne := by
    by_contra hle; rw [not_lt] at hle
    have hsub : Y ⊆ {X.min' hXne, (X.erase (X.min' hXne)).min' hXe0} := fun w hw ↦ by
      by_cases hw0 : w = X.min' hXne; · simp [hw0]
      simp [le_antisymm (le_trans (Finset.le_max' Y w hw) hle)
        (Finset.min'_le _ w (Finset.mem_erase.mpr ⟨hw0, hYX hw⟩))]
    have := (Finset.card_le_card hsub).trans (Finset.card_pair hx₀₁.ne).le; omega
  exact Finset.insert_subset
    (Finset.mem_erase.mpr ⟨(lt_trans hx₀₁ hx₁_lt).ne, hpair (Finset.mem_insert_self _ _)⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr
      ⟨hx₁_lt.ne, hpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩))

private lemma no_three_seg_of_ih {V : Finset α} {J S₁ S₂ S₃ : Finset (Finset α)} {i : ℕ}
    (hi : 2 ≤ i) (hIH : ∀ t, 2 ≤ t → t < i →
      IsRealizable V t (lowerBruhatSet V J t) ∧ IsRealizable V t (upperBruhatSet V J t))
    {X : Finset α} (hXv : X ∈ V.powersetCard (i + 2))
    (hseg : IsThreeSeg (packet X (i + 1)) S₁ S₂ S₃) (hd23 : Disjoint S₂ S₃)
    (hS₂ : S₂ ⊆ emptyPackets V i (lowerBruhatSet V J i) ∩ fullPackets V i (upperBruhatSet V J i))
    (hx₁ : ∀ {hXne : X.Nonempty} {hXe0 : (X.erase (X.min' hXne)).Nonempty},
      X.erase (X.min' hXne) ∈ S₃ →
      (X.erase (X.min' hXne)).erase ((X.erase (X.min' hXne)).min' hXe0) ∈
        packet (X.erase ((X.erase (X.min' hXne)).min' hXe0)) i →
      X.erase ((X.erase (X.min' hXne)).min' hXe0) ∉ S₂)
    (hWm : ∀ {hXne : X.Nonempty} {hXe0 : (X.erase (X.min' hXne)).Nonempty},
      X.erase (X.min' hXne) ∈ S₃ →
      (X.erase (X.min' hXne)).erase ((X.erase (X.min' hXne)).max' hXe0) ∈
        packet (X.erase (X.min' hXne)) i →
      (X.erase (X.min' hXne)).erase ((X.erase (X.min' hXne)).max' hXe0) ∈
        upperBruhatSet V J i \ lowerBruhatSet V J i)
    (b : ℕ) (hbase : ∀ {hXne : X.Nonempty}, X.erase (X.max' hXne) ∈ S₁ →
      (b % 2 = 0 → X.erase (X.max' hXne) ∈ prefixPackets V i (lowerBruhatSet V J i)) ∧
      (b % 2 = 1 → X.erase (X.max' hXne) ∈ suffixPackets V i (upperBruhatSet V J i))) : False := by
  have ⟨hXV, hXc⟩ := Finset.mem_powersetCard.mp hXv
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ := X.min' hXne
  have hXe0 : (X.erase x₀).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.min'_mem X hXne), hXc]; omega)
  let x₁ := (X.erase x₀).min' hXe0; let W := (X.erase x₀).erase (X.max' hXne)
  have hx₀₁ := min_lt_erase_min hXne hXe0
  obtain ⟨hminS1, hmaxS3⟩ := mem_first_and_last_of_three_seg hXc hXne hseg
  obtain ⟨B, hBP2⟩ := hseg.2.2.1; obtain ⟨hBP, hBS2⟩ := Finset.mem_inter.mp hBP2
  obtain ⟨hB_L0, hB_MF⟩ := Finset.mem_inter.mp (hS₂ hBS2)
  obtain ⟨z, _, rfl⟩ := eq_erase_of_mem_packet hXc hBP
  have hx₁_pkt : (X.erase x₀).erase x₁ ∈ packet (X.erase x₁) i := erase_comm_set x₀ x₁ X ▸
    mem_packet_erase (by
      rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase (Finset.min'_mem _ hXe0)), hXc]; omega)
      (Finset.mem_erase.mpr ⟨hx₀₁.ne, Finset.min'_mem X hXne⟩)
  have hpair_sub : ({x₀, x₁} : Finset α) ⊆ X.erase z := Finset.insert_subset
    (Finset.mem_erase.mpr ⟨fun e ↦ Finset.disjoint_left.mp hd23 hBS2 (e ▸ hmaxS3),
      Finset.min'_mem X hXne⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr
      ⟨fun e ↦ hx₁ hmaxS3 hx₁_pkt (by dsimp only [x₁, x₀] at e; exact e ▸ hBS2),
       Finset.mem_of_mem_erase (Finset.min'_mem _ hXe0)⟩))
  have hB_diff : X.erase z ∈ upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1) := by
    rw [upperBruhatSet_sdiff_lowerBruhatSet_succ V J hi, fullPackets_sdiff_eq_inter_empty]
    exact Finset.mem_inter.mpr ⟨hB_MF, hB_L0⟩
  have hpair_J : ({x₀, x₁} : Finset α) ∈ J := by
    have hm := subset_mem_bruhatDiff_sub (l := i - 1) (by omega) (by omega) hB_diff hpair_sub
      (by rw [Finset.card_pair hx₀₁.ne]; omega)
    simpa [show i + 1 - (i - 1) = 2 by omega] using (Finset.mem_sdiff.mp hm).1
  have hlt_mm : x₀ < X.max' hXne := lt_of_lt_of_le hx₀₁
    (Finset.le_max' X _ (Finset.mem_of_mem_erase (Finset.min'_mem _ hXe0)))
  have hmax_e0 : (X.erase x₀).max' hXe0 = X.max' hXne := le_antisymm
    (Finset.max'_le _ _ _ fun w hw ↦ Finset.le_max' X w (Finset.mem_of_mem_erase hw))
    (Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hlt_mm.ne', Finset.max'_mem X hXne⟩))
  have hW : W ∈ upperBruhatSet V J i \ lowerBruhatSet V J i := by
    dsimp only [W, x₀]; rw [← hmax_e0]
    exact hWm hmaxS3 (mem_packet_erase
      (by rw [Finset.card_erase_of_mem (Finset.min'_mem X hXne), hXc]; omega)
      (Finset.max'_mem _ hXe0))
  suffices hdesc : ∀ d, 2 + d ≤ i → ∀ (c : ℕ) {Y : Finset α},
      Y ⊆ X → Y.card = 2 + d + 1 → ({x₀, x₁} : Finset α) ⊆ Y → Y.erase x₀ ⊆ W →
      ((c % 2 = 0 → Y ∈ prefixPackets V (2 + d) (lowerBruhatSet V J (2 + d))) ∧
       (c % 2 = 1 → Y ∈ suffixPackets V (2 + d) (upperBruhatSet V J (2 + d)))) → False by
    have hd : 2 + (i - 2) = i := by omega
    refine hdesc (i - 2) (by omega) b (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem (Finset.max'_mem X hXne), hXc]; omega)
      (pair_subset_erase_max hXne hXe0 Finset.Subset.rfl (by omega) (Finset.insert_subset
        (Finset.min'_mem X hXne) (Finset.singleton_subset_iff.mpr
          (Finset.mem_of_mem_erase (Finset.min'_mem _ hXe0)))) hXne) (by rw [erase_comm_set]) ?_
    rw [hd]; exact hbase hminS1
  intro d; induction d with
  | zero =>
    intro _ c Y hYX hYc hpairY _ hc
    have hYne : Y.Nonempty := ⟨x₀, hpairY (Finset.mem_insert_self _ _)⟩
    rcases Nat.mod_two_eq_zero_or_one c with he | ho
    · have hp := hc.1 he; rw [Nat.add_zero, lowerBruhatSet_two, prefixPackets_empty_eq] at hp
      exact Finset.notMem_empty Y hp
    · have hs := hc.2 ho; rw [Nat.add_zero, upperBruhatSet_two] at hs
      have heq : ({x₀, x₁} : Finset α) = Y.erase (Y.max' hYne) :=
        Finset.eq_of_subset_of_card_le (pair_subset_erase_max hXne hXe0 hYX (by omega) hpairY hYne)
          (by rw [Finset.card_erase_of_mem (Finset.max'_mem Y hYne), Finset.card_pair hx₀₁.ne, hYc])
      exact packet_erase_notMem_of_suffix hs hYne (heq ▸ hpair_J)
  | succ d ih =>
    intro hdi c Y hYX hYc hpairY hYW hc
    let k := 2 + d; have hk : 2 ≤ k := by omega
    have hYne : Y.Nonempty := ⟨x₀, hpairY (Finset.mem_insert_self _ _)⟩
    let Y' := Y.erase (Y.max' hYne)
    have hY'X : Y' ⊆ X := (Finset.erase_subset _ _).trans hYX
    have hY'c : Y'.card = k + 1 := by
      dsimp only [Y', k]; rw [Finset.card_erase_of_mem (Finset.max'_mem Y hYne), hYc]; omega
    have hpairY' := pair_subset_erase_max hXne hXe0 hYX (by omega) hpairY hYne
    have hY'W : Y'.erase x₀ ⊆ W :=
      (Finset.erase_subset_erase x₀ (Finset.erase_subset (Y.max' hYne) Y)).trans hYW
    refine ih (by omega) (c + 1) hY'X hY'c hpairY' hY'W ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have hs := hc.2 (by omega); rw [show 2 + (d + 1) = k + 1 by omega] at hs
      have hnotM : Y' ∉ upperBruhatSet V J (k + 1) := packet_erase_notMem_of_suffix hs hYne
      have hx₀Y' : x₀ ∈ Y' := hpairY' (Finset.mem_insert_self _ _)
      have hY'ne : Y'.Nonempty := ⟨x₀, hx₀Y'⟩
      have hZ_mem : Y'.erase (Y'.min' hY'ne) ∈ upperBruhatSet V J k := by
        rw [le_antisymm (Finset.min'_le Y' x₀ hx₀Y')
          (Finset.le_min' Y' _ _ fun w hw ↦ Finset.min'_le X w (hY'X hw))]
        have hm := subset_mem_bruhatDiff_sub (l := i - k) (by omega) (by omega) hW hY'W
          (by rw [Finset.card_erase_of_mem hx₀Y', hY'c]; omega)
        simpa [show i - (i - k) = k by omega] using (Finset.mem_sdiff.mp hm).1
      obtain ⟨hLk, hMk⟩ := hIH k hk (by omega)
      have hY'F : Y' ∈ fullPackets V k (upperBruhatSet V J k) := by
        rcases packet_mem_cases hMk (Finset.mem_powersetCard.mpr ⟨hY'X.trans hXV, hY'c⟩) with
          hYp | hYs | hYF | hY0
        · exact absurd hZ_mem (packet_erase_notMem_of_prefix hYp hY'ne)
        · exact absurd (upperBruhatSet_succ V J hk ▸ Finset.mem_union_left _ hYs) hnotM
        · exact hYF
        · exact absurd hZ_mem (Finset.disjoint_left.mp (mem_emptyPackets.mp hY0).2
            (mem_packet_erase hY'c (Finset.min'_mem Y' hY'ne)))
      rw [fullPackets_upperBruhatSet_eq_union hk hLk] at hY'F
      exact (Finset.mem_union.mp hY'F).elim (fun hMp ↦ (Finset.mem_inter.mp hMp).2)
        (fun hMd ↦ absurd (upperBruhatSet_succ V J hk ▸ Finset.mem_union_right _ hMd) hnotM)
    · have hp := hc.1 (by omega); rw [show 2 + (d + 1) = k + 1 by omega] at hp
      have hin := packet_erase_mem_of_prefix hp hYne; rwa [lowerBruhatSet_succ V J hk] at hin

end EndpointHelpers

/-! ### Realizability and Forbidden Segmentations in §4.2
(`DGH:lem:nobadLpMF`, `DGH:lem:Mireal`, `DGH:lem:nobadK0MF`, `DGH:lem:KsMsreal`) -/

section Section42Realizability

variable {α : Type*} [LinearOrder α] {V : Finset α} {J : Finset (Finset α)}

private lemma no_bad_seg_LpMF_of_ih {i : ℕ} (hi : 2 ≤ i)
    (hIH : ∀ t, 2 ≤ t → t ≤ i →
      IsRealizable V t (lowerBruhatSet V J t) ∧ IsRealizable V t (upperBruhatSet V J t))
    {X : Finset α} (hX : X ∈ V.powersetCard (i + 2)) :
    ¬ IsThreeSeg (packet X (i + 1))
        (prefixPackets V i (lowerBruhatSet V J i) ∩ fullPackets V i (upperBruhatSet V J i))
        (emptyPackets V i (lowerBruhatSet V J i) ∩ fullPackets V i (upperBruhatSet V J i))
        (emptyPackets V i (lowerBruhatSet V J i) ∩ prefixPackets V i (upperBruhatSet V J i)) :=
  fun hseg ↦ no_three_seg_of_ih hi (fun t ht hti ↦ hIH t ht hti.le) hX hseg
    ((disjoint_full_prefix V i (upperBruhatSet V J i)).mono
      Finset.inter_subset_right Finset.inter_subset_right) Finset.Subset.rfl
    (fun hm3 hp hS2 ↦ packet_erase_notMem_of_prefix (Finset.mem_inter.mp hm3).2 _
      ((mem_fullPackets.mp (Finset.mem_inter.mp hS2).2).2 hp))
    (fun hm3 hp ↦ Finset.mem_sdiff.mpr ⟨packet_erase_mem_of_prefix (Finset.mem_inter.mp hm3).2 _,
      Finset.disjoint_left.mp (mem_emptyPackets.mp (Finset.mem_inter.mp hm3).1).2 hp⟩)
    0 (fun hm1 ↦ ⟨fun _ ↦ (Finset.mem_inter.mp hm1).1, by omega⟩)

private lemma bruhatBounds_isRealizable (hJ : IsRealizable V 2 J) : ∀ i, 2 ≤ i →
    IsRealizable V i (lowerBruhatSet V J i) ∧ IsRealizable V i (upperBruhatSet V J i) := by
  intro i; induction i using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; by_cases hn2 : n = 2
    · subst hn2; exact ⟨by rw [lowerBruhatSet_two]; exact empty_isRealizable V 2,
        by rw [upperBruhatSet_two]; exact hJ⟩
    · obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
      have hi : 2 ≤ i := by omega
      have hIH : ∀ t, 2 ≤ t → t ≤ i →
          IsRealizable V t (lowerBruhatSet V J t) ∧ IsRealizable V t (upperBruhatSet V J t) :=
        fun t ht _ ↦ ih t (by omega) ht
      obtain ⟨hL, hM⟩ := hIH i hi le_rfl
      refine ⟨lowerBruhatSet_isRealizable_of_prev (by omega) hM, ?_⟩
      let L := lowerBruhatSet V J i; let M := upperBruhatSet V J i
      have hLM := lowerBruhatSet_subset_upperBruhatSet V J i
      have hM'_eq : upperBruhatSet V J (i + 1) =
          suffixPackets V i M ∪ (fullPackets V i M ∩ emptyPackets V i L) := by
        dsimp only [M, L]; rw [upperBruhatSet_succ V J hi, fullPackets_sdiff_eq_inter_empty]
      have hM'_sub : upperBruhatSet V J (i + 1) ⊆ suffixPackets V i M ∪ fullPackets V i M := by
        dsimp only [M]; rw [upperBruhatSet_def, upperBruhatSet_def]
        exact upperBruhatSetFrom_succ_subset_union_full V J hi
      have hdisj_Lp : Disjoint (prefixPackets V i L) (upperBruhatSet V J (i + 1)) := by
        dsimp only [L]; rw [lowerBruhatSet_def, upperBruhatSet_def]
        exact disjoint_prefixPackets_lowerBruhatSetFrom_succ V J hi
      have hMsF_decomp : ∀ {Y}, Y ∈ suffixPackets V i M ∪ fullPackets V i M →
          Y ∉ upperBruhatSet V J (i + 1) → Y ∈ prefixPackets V i L ∧ Y ∈ fullPackets V i M :=
        fun hY hYn ↦ (Finset.mem_union.mp hY).elim
          (fun hYs ↦ absurd (hM'_eq.symm ▸ Finset.mem_union_left _ hYs) hYn) fun hYF ↦ by
            rw [fullPackets_upperBruhatSet_eq_union hi hL] at hYF
            rcases Finset.mem_union.mp hYF with hMp | hMd
            · exact ⟨(Finset.mem_inter.mp hMp).2, (Finset.mem_inter.mp hMp).1⟩
            · rw [fullPackets_sdiff_eq_inter_empty] at hMd
              exact absurd (hM'_eq.symm ▸ Finset.mem_union_right _ hMd) hYn
      rw [isRealizable_iff_convex]; intro X hX A B C hA hB hC hAB hBC
      have cMsF := isRealizable_iff_convex.mp
        (union_suffix_full_isRealizable hM) X hX hA hB hC hAB hBC
      have cLp := isRealizable_iff_convex.mp (prefixPackets_isRealizable hL) X hX hA hB hC hAB hBC
      have cMs := isRealizable_iff_convex.mp (suffixPackets_isRealizable hM) X hX hA hB hC hAB hBC
      refine ⟨fun ⟨hAM, hCM⟩ ↦ by_contra fun hBM ↦
        (cLp.2 (hMsF_decomp (cMsF.1 ⟨hM'_sub hAM, hM'_sub hCM⟩) hBM).1).elim
          (Finset.disjoint_left.mp hdisj_Lp · hAM) (Finset.disjoint_left.mp hdisj_Lp · hCM),
        fun hBM ↦ ?_⟩
      by_contra hn; push Not at hn; obtain ⟨hAn, hCn⟩ := hn; rw [hM'_eq] at hBM
      rcases Finset.mem_union.mp hBM with hBMs | hBMF0
      · exact (cMs.2 hBMs).elim (fun h ↦ hAn (hM'_eq.symm ▸ Finset.mem_union_left _ h))
          (fun h ↦ hCn (hM'_eq.symm ▸ Finset.mem_union_left _ h))
      · obtain ⟨hBMF, hBL0⟩ := Finset.mem_inter.mp hBMF0
        have hBLn := Finset.disjoint_left.mp (disjoint_empty_prefix V i L) hBL0
        rcases cMsF.2 (Finset.mem_union_right _ hBMF) with hAMsF | hCMsF
        · obtain ⟨hALp, hAMF⟩ := hMsF_decomp hAMsF hAn
          rcases packet_mem_cases hM (packet_subset_powersetCard hX hC) with
            hCMp | hCMs | hCMF | hCM0
          · rw [prefixPackets_eq_union_inter_of_subset hL hLM] at hCMp
            rcases Finset.mem_union.mp hCMp with hCLp | hCL0
            · exact hBLn (cLp.1 ⟨hALp, (Finset.mem_inter.mp hCLp).2⟩)
            · exact no_bad_seg_LpMF_of_ih hi hIH hX (seg_LpMF_of_triple hL hM hLM hX hA hB hC
                hAB hBC (Finset.mem_inter.mpr ⟨hALp, hAMF⟩) (Finset.mem_inter.mpr ⟨hBL0, hBMF⟩)
                (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hCL0).2, (Finset.mem_inter.mp hCL0).1⟩))
          · exact hCn (hM'_eq.symm ▸ Finset.mem_union_left _ hCMs)
          · exact hBLn (cLp.1 ⟨hALp, (hMsF_decomp (Finset.mem_union_right _ hCMF) hCn).1⟩)
          · exact not_mem_full_and_empty_in_packet hX hB hBMF hC hCM0
        · obtain ⟨hCLp, hCMF⟩ := hMsF_decomp hCMsF hCn
          rcases packet_mem_cases hM (packet_subset_powersetCard hX hA) with
            hAMp | hAMs | hAMF | hAM0
          · obtain ⟨hppM, hssM⟩ := ((packet_segmentation hM hX).2).resolve_left fun ⟨_, hps⟩ ↦
              Finset.disjoint_left.mp (disjoint_full_prefix V i M) hBMF (hps hA hB hAB hAMp)
            obtain ⟨_, hpsL⟩ := ((packet_segmentation hL hX).2).resolve_right fun ⟨hpp, _⟩ ↦
              hBLn (hpp hB hC hBC hCLp)
            refine forbidden_seg_prefix_full hX (fun D hD ↦ ?_)
              ⟨A, Finset.mem_inter.mpr ⟨hA, hAMp⟩⟩ ⟨B, Finset.mem_inter.mpr ⟨hB, hBMF⟩⟩
              fun u hu v hv ↦ lexLt_of_isLexPrefix hppM (Finset.mem_inter.mp hu).1
                (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hu).2
                (Finset.disjoint_left.mp (disjoint_full_prefix V i M) (Finset.mem_inter.mp hv).2)
            rcases packet_mem_cases hM (packet_subset_powersetCard hX hD) with
              hDMp | hDMs | hDMF | hDM0
            · exact Finset.mem_union_left _ hDMp
            · exact absurd (hM'_eq.symm ▸ Finset.mem_union_left _ hDMs)
                (Finset.disjoint_left.mp hdisj_Lp (hpsL hC hD (lexLt_of_isLexSuffix hssM hC hD
                  (Finset.disjoint_left.mp (disjoint_full_suffix V i M) hCMF) hDMs) hCLp))
            · exact Finset.mem_union_right _ hDMF
            · exact False.elim (not_mem_full_and_empty_in_packet hX hB hBMF hD hDM0)
          · exact hAn (hM'_eq.symm ▸ Finset.mem_union_left _ hAMs)
          · exact hBLn (cLp.1 ⟨(hMsF_decomp (Finset.mem_union_right _ hAMF) hAn).1, hCLp⟩)
          · exact not_mem_full_and_empty_in_packet hX hB hBMF hA hAM0

/-- Realizability of the lower endpoint `i`-set `L^i` for `2 ≤ i` (`GenBruhat.tex:161-166`). -/
theorem lowerBruhatSet_isRealizable (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i) :
    IsRealizable V i (lowerBruhatSet V J i) := (bruhatBounds_isRealizable hJ i hi).1

/-- Lemma `DGH:lem:Mireal` (`GenBruhat.tex:300-392`): `M^i` is realizable for `2 ≤ i`. -/
theorem upperBruhatSet_isRealizable (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i) :
    IsRealizable V i (upperBruhatSet V J i) := (bruhatBounds_isRealizable hJ i hi).2

/-- Lemma `DGH:lem:nobadLpMF` (`GenBruhat.tex:228-264`, eq. `DGH:eq:badLpMF`): no `(i + 1)`-packet
is segmented as `(L^i_p ∩ M^i_F) <_lex (L^i_∅ ∩ M^i_F) <_lex (L^i_∅ ∩ M^i_p)`. -/
theorem no_bad_segmentation_LpMF (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i) {X : Finset α}
    (hX : X ∈ V.powersetCard (i + 2)) :
    let P := packet X (i + 1)
    let S₁ := prefixPackets V i (lowerBruhatSet V J i) ∩ fullPackets V i (upperBruhatSet V J i)
    let S₂ := emptyPackets V i (lowerBruhatSet V J i) ∩ fullPackets V i (upperBruhatSet V J i)
    let S₃ := emptyPackets V i (lowerBruhatSet V J i) ∩ prefixPackets V i (upperBruhatSet V J i)
    ¬ (P ⊆ S₁ ∪ S₂ ∪ S₃ ∧ (P ∩ S₁).Nonempty ∧ (P ∩ S₂).Nonempty ∧ (P ∩ S₃).Nonempty ∧
        (∀ u ∈ P ∩ S₁, ∀ v ∈ P ∩ S₂, lexLt u v) ∧ (∀ u ∈ P ∩ S₂, ∀ v ∈ P ∩ S₃, lexLt u v)) :=
  no_bad_seg_LpMF_of_ih hi (fun t ht _ ↦ bruhatBounds_isRealizable hJ t ht) hX

/-- Three-element witness form of Lemma `DGH:lem:nobadLpMF` (`GenBruhat.tex:228-264`). -/
theorem no_bad_triple_LpMF (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i) {X : Finset α}
    (hX : X ∈ V.powersetCard (i + 2)) {A B C : Finset α}
    (hA : A ∈ packet X (i + 1)) (hB : B ∈ packet X (i + 1)) (hC : C ∈ packet X (i + 1))
    (hAB : lexLt A B) (hBC : lexLt B C)
    (hAmem : A ∈ prefixPackets V i (lowerBruhatSet V J i) ∩ fullPackets V i (upperBruhatSet V J i))
    (hBmem : B ∈ emptyPackets V i (lowerBruhatSet V J i) ∩ fullPackets V i (upperBruhatSet V J i))
    (hCmem : C ∈ emptyPackets V i (lowerBruhatSet V J i) ∩
      prefixPackets V i (upperBruhatSet V J i)) : False :=
  no_bad_segmentation_LpMF hJ hi hX (seg_LpMF_of_triple (lowerBruhatSet_isRealizable hJ hi)
    (upperBruhatSet_isRealizable hJ hi) (lowerBruhatSet_subset_upperBruhatSet V J i)
    hX hA hB hC hAB hBC hAmem hBmem hCmem)

/-- Lemma `DGH:lem:nobadK0MF` (`GenBruhat.tex:266-298`, eq. `nobadK0MF:eqn:seg`): for `2 ≤ i` and
`L^i ⊆ K`, no `(i + 1)`-packet is segmented as
`(K_∅ ∩ M^i_s) <_lex (K_∅ ∩ M^i_F) <_lex (K_s ∩ M^i_F)`. -/
theorem no_bad_segmentation_K0MF (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i)
    {K : Finset (Finset α)} (hLK : lowerBruhatSet V J i ⊆ K) {X : Finset α}
    (hX : X ∈ V.powersetCard (i + 2)) :
    let P := packet X (i + 1)
    let S₁ := emptyPackets V i K ∩ suffixPackets V i (upperBruhatSet V J i)
    let S₂ := emptyPackets V i K ∩ fullPackets V i (upperBruhatSet V J i)
    let S₃ := suffixPackets V i K ∩ fullPackets V i (upperBruhatSet V J i)
    ¬ (P ⊆ S₁ ∪ S₂ ∪ S₃ ∧ (P ∩ S₁).Nonempty ∧ (P ∩ S₂).Nonempty ∧ (P ∩ S₃).Nonempty ∧
        (∀ u ∈ P ∩ S₁, ∀ v ∈ P ∩ S₂, lexLt u v) ∧ (∀ u ∈ P ∩ S₂, ∀ v ∈ P ∩ S₃, lexLt u v)) :=
  fun hseg ↦ no_three_seg_of_ih hi (fun t ht _ ↦ bruhatBounds_isRealizable hJ t ht) hX hseg
    ((disjoint_empty_suffix V i K).mono Finset.inter_subset_left Finset.inter_subset_left)
    (Finset.inter_subset_inter (emptyPackets_subset_of_subset hLK) Finset.Subset.rfl)
    (fun hm3 hp hS2 ↦ Finset.disjoint_left.mp (mem_emptyPackets.mp (Finset.mem_inter.mp hS2).1).2 hp
      (packet_erase_mem_of_suffix (Finset.mem_inter.mp hm3).1 _))
    (fun hm3 hp ↦ Finset.mem_sdiff.mpr ⟨(mem_fullPackets.mp (Finset.mem_inter.mp hm3).2).2 hp,
      fun hL ↦ packet_erase_notMem_of_suffix (Finset.mem_inter.mp hm3).1 _ (hLK hL)⟩)
    1 (fun hm1 ↦ ⟨by omega, fun _ ↦ (Finset.mem_inter.mp hm1).2⟩)

/-- Three-element witness form of Lemma `DGH:lem:nobadK0MF` (`GenBruhat.tex:266-298`). -/
theorem no_bad_triple_K0MF (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i) {K : Finset (Finset α)}
    (hK : IsRealizable V i K) (hLK : lowerBruhatSet V J i ⊆ K) (hKM : K ⊆ upperBruhatSet V J i)
    {X : Finset α} (hX : X ∈ V.powersetCard (i + 2)) {A B C : Finset α}
    (hA : A ∈ packet X (i + 1)) (hB : B ∈ packet X (i + 1)) (hC : C ∈ packet X (i + 1))
    (hAB : lexLt A B) (hBC : lexLt B C)
    (hAmem : A ∈ emptyPackets V i K ∩ suffixPackets V i (upperBruhatSet V J i))
    (hBmem : B ∈ emptyPackets V i K ∩ fullPackets V i (upperBruhatSet V J i))
    (hCmem : C ∈ suffixPackets V i K ∩ fullPackets V i (upperBruhatSet V J i)) : False :=
  no_bad_segmentation_K0MF hJ hi hLK hX (seg_K0MF_of_triple hK
    (upperBruhatSet_isRealizable hJ hi) hKM hX hA hB hC hAB hBC hAmem hBmem hCmem)

/-- Lemma `DGH:lem:KsMsreal` (`GenBruhat.tex:396-441`): for any realizable `2`-set `J`, `2 ≤ i`,
and realizable `i`-set `K` with `L^i ⊆ K ⊆ M^i`, `K_s ∪ M^i_s` is realizable at rank `i + 1`. -/
theorem suffix_union_upperBruhatSet_isRealizable (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i)
    {K : Finset (Finset α)} (hK : IsRealizable V i K) (hLK : lowerBruhatSet V J i ⊆ K)
    (hKM : K ⊆ upperBruhatSet V J i) :
    IsRealizable V (i + 1) (suffixPackets V i K ∪ suffixPackets V i (upperBruhatSet V J i)) := by
  let M := upperBruhatSet V J i; have hM := upperBruhatSet_isRealizable hJ hi
  rw [isRealizable_iff_convex]; intro X hX A B C hA hB hC hAB hBC
  have hAC : lexLt A C := isStrictTotalOrder_lexLt.trans _ _ _ hAB hBC
  have cKs := isRealizable_iff_convex.mp (suffixPackets_isRealizable hK) X hX hA hB hC hAB hBC
  have cMs := isRealizable_iff_convex.mp (suffixPackets_isRealizable hM) X hX hA hB hC hAB hBC
  refine ⟨fun ⟨hAU, hCU⟩ ↦ ?_, fun hBU ↦ (Finset.mem_union.mp hBU).elim
    (fun h ↦ (cKs.2 h).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
    (fun h ↦ (cMs.2 h).imp (Finset.mem_union_right _) (Finset.mem_union_right _))⟩
  by_contra hBU
  have hBnK : B ∉ suffixPackets V i K := fun h ↦ hBU (Finset.mem_union_left _ h)
  have hBnM : B ∉ suffixPackets V i M := fun h ↦ hBU (Finset.mem_union_right _ h)
  have hcases : (A ∈ suffixPackets V i K ∧ A ∉ suffixPackets V i M ∧
        C ∈ suffixPackets V i M ∧ C ∉ suffixPackets V i K) ∨
      (A ∈ suffixPackets V i M ∧ A ∉ suffixPackets V i K ∧
        C ∈ suffixPackets V i K ∧ C ∉ suffixPackets V i M) := by
    rcases Finset.mem_union.mp hAU with h1 | h1 <;> rcases Finset.mem_union.mp hCU with h2 | h2
    · exact absurd (cKs.1 ⟨h1, h2⟩) hBnK
    · exact (em (A ∈ suffixPackets V i M)).elim (fun h ↦ absurd (cMs.1 ⟨h, h2⟩) hBnM) fun hAM ↦
        (em (C ∈ suffixPackets V i K)).elim (fun h ↦ absurd (cKs.1 ⟨h1, h⟩) hBnK)
          (fun h ↦ Or.inl ⟨h1, hAM, h2, h⟩)
    · exact (em (A ∈ suffixPackets V i K)).elim (fun h ↦ absurd (cKs.1 ⟨h, h2⟩) hBnK) fun hAK ↦
        (em (C ∈ suffixPackets V i M)).elim (fun h ↦ absurd (cMs.1 ⟨h1, h⟩) hBnM)
          (fun h ↦ Or.inr ⟨h1, hAK, h2, h⟩)
    · exact absurd (cMs.1 ⟨h1, h2⟩) hBnM
  rcases hcases with ⟨hAKs, hAMs, hCMs, hCKs⟩ | ⟨hAMs, hAKs, hCKs, hCMs⟩
  · have hAMF := (Finset.mem_union.mp
      (suffixPackets_subset_of_subset_right hM hKM hAKs)).resolve_left hAMs
    obtain ⟨hppM, hssM⟩ := ((packet_segmentation hM hX).2).resolve_left fun ⟨hsp, _⟩ ↦
      hAMs (hsp hA hC hAC hCMs)
    obtain ⟨hspK, _⟩ := ((packet_segmentation hK hX).2).resolve_right fun ⟨_, hss⟩ ↦
      hCKs (hss hA hC hAC hAKs)
    refine forbidden_seg_full_suffix hX (fun D hD ↦ ?_) ⟨A, Finset.mem_inter.mpr ⟨hA, hAMF⟩⟩
      ⟨C, Finset.mem_inter.mpr ⟨hC, hCMs⟩⟩ fun u hu v hv ↦
      lexLt_of_isLexSuffix hssM (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1
        (Finset.disjoint_left.mp (disjoint_full_suffix V i M) (Finset.mem_inter.mp hu).2)
        (Finset.mem_inter.mp hv).2
    rcases packet_mem_cases hM (packet_subset_powersetCard hX hD) with hDMp | hDMs | hDMF | hDM0
    · have hDA := lexLt_of_isLexPrefix hppM hD hA hDMp
        (Finset.disjoint_left.mp (disjoint_full_prefix V i M) hAMF)
      exact False.elim <| (Finset.mem_union.mp
          (suffixPackets_subset_of_subset_right hM hKM (hspK hD hA hDA hAKs))).elim
        (Finset.disjoint_left.mp (disjoint_prefix_suffix V i M) hDMp)
        (Finset.disjoint_left.mp (disjoint_full_prefix V i M).symm hDMp)
    · exact Finset.mem_union_right _ hDMs
    · exact Finset.mem_union_left _ hDMF
    · exact False.elim (not_mem_full_and_empty_in_packet hX hA hAMF hD hDM0)
  · have hAK0 : A ∈ emptyPackets V i K := by
      have hm := hAMs; rw [suffixPackets_eq_union_inter_of_subset hK hKM] at hm
      exact (Finset.mem_union.mp hm).elim (fun h1 ↦ absurd (Finset.mem_inter.mp h1).2 hAKs)
        (fun h2 ↦ (Finset.mem_inter.mp h2).2)
    have hCMF := (Finset.mem_union.mp
      (suffixPackets_subset_of_subset_right hM hKM hCKs)).resolve_left hCMs
    obtain ⟨hppK, _⟩ := ((packet_segmentation hK hX).2).resolve_left fun ⟨hsp, _⟩ ↦
      hAKs (hsp hA hC hAC hCKs)
    obtain ⟨_, hpsM⟩ := ((packet_segmentation hM hX).2).resolve_right fun ⟨_, hss⟩ ↦
      hCMs (hss hA hC hAC hAMs)
    have hBK0 : B ∈ emptyPackets V i K :=
      (packet_mem_cases hK (packet_subset_powersetCard hX hB)).elim
        (fun h ↦ absurd (hppK hA hB hAB h)
          (Finset.disjoint_left.mp (disjoint_empty_prefix V i K) hAK0))
        fun h ↦ h.elim (fun h ↦ absurd h hBnK) fun h ↦ h.elim
          (fun h ↦ False.elim (not_mem_full_and_empty_in_packet hX hB h hA hAK0)) id
    have hBMF : B ∈ fullPackets V i M :=
      (packet_mem_cases hM (packet_subset_powersetCard hX hB)).elim
        (fun h ↦ absurd (hpsM hB hC hBC h)
          (Finset.disjoint_left.mp (disjoint_full_prefix V i M) hCMF))
        fun h ↦ h.elim (fun h ↦ absurd h hBnM) fun h ↦ h.elim id
          (fun h ↦ False.elim (not_mem_full_and_empty_in_packet hX hC hCMF hB h))
    exact no_bad_triple_K0MF hJ hi hK hLK hKM hX hA hB hC hAB hBC
      (Finset.mem_inter.mpr ⟨hAK0, hAMs⟩) (Finset.mem_inter.mpr ⟨hBK0, hBMF⟩)
      (Finset.mem_inter.mpr ⟨hCKs, hCMF⟩)

end Section42Realizability

/-! ### Section 5: Ben Elias's `n = 9, k = 5` Counterexample (`GenBruhat.tex:461-498`) -/

section EliasCounterexample

/-- Ground set `Finset.univ : Finset (Fin 9)` (`n = 9`) for Ben Elias's counterexample. -/
abbrev eliasV9 : Finset (Fin 9) := Finset.univ
/-- Forbidden `5`-subset `{0, 1, 2, 3, 4}` (`{12345}` in `1`-indexed notation). -/
def eliasForbidden5 : Finset (Fin 9) := {0, 1, 2, 3, 4}
/-- Unfolding identity for `eliasForbidden5`. -/
theorem eliasForbidden5_def : eliasForbidden5 = ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by rfl
/-- Base realizable `5`-set `J = C(9, 5) \ {{0, 1, 2, 3, 4}}` (`GenBruhat.tex:468`). -/
def eliasJ5 : Finset (Finset (Fin 9)) := eliasV9.powersetCard 5 \ {eliasForbidden5}
/-- Unfolding identity for `eliasJ5`. -/
theorem eliasJ5_def : eliasJ5 = eliasV9.powersetCard 5 \ {eliasForbidden5} := by rfl
/-- `eliasJ5` is a subset of `C(9, 5)`. -/
theorem eliasJ5_subset : eliasJ5 ⊆ eliasV9.powersetCard 5 := Finset.sdiff_subset

private lemma mem_eliasForbidden5_iff (x : Fin 9) : x ∈ eliasForbidden5 ↔ x.val < 5 := by
  fin_cases x <;> decide
private lemma card_eliasForbidden5 : eliasForbidden5.card = 5 := by decide

private lemma isLexPrefix_superset_eliasForbidden5 {m : ℕ} {X : Finset (Fin 9)}
    (hXv : X ∈ eliasV9.powersetCard (m + 1)) :
    IsLexPrefix (packet X m) ((eliasV9.powersetCard m).filter (eliasForbidden5 ⊆ ·)) := by
  have hXc := (Finset.mem_powersetCard.mp hXv).2; intro u v hu hv huv hvF
  obtain ⟨r, hrX, rfl⟩ := eq_erase_of_mem_packet hXc hu
  obtain ⟨s, hsX, rfl⟩ := eq_erase_of_mem_packet hXc hv
  have hvsub := (Finset.mem_filter.mp hvF).2
  have hs5 : 5 ≤ s.val := by
    have := (mem_eliasForbidden5_iff s).not.mp fun h ↦ (Finset.notMem_erase s X) (hvsub h); omega
  have hrn : r ∉ eliasForbidden5 := (mem_eliasForbidden5_iff r).not.mpr
    (not_lt.mpr (le_trans hs5 (Fin.lt_def.mp ((erase_lexLt_erase_iff hrX hsX).mp huv)).le))
  exact Finset.mem_filter.mpr ⟨packet_subset_powersetCard hXv hu,
    fun w hw ↦ Finset.mem_erase.mpr ⟨fun e ↦ hrn (e ▸ hw), Finset.mem_of_mem_erase (hvsub hw)⟩⟩

private lemma filter_superset_five :
    (eliasV9.powersetCard 5).filter (eliasForbidden5 ⊆ ·) = {eliasForbidden5} := by
  ext Y; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
  refine ⟨fun ⟨⟨_, hc⟩, hs⟩ ↦
    (Finset.eq_of_subset_of_card_le hs (by rw [hc, card_eliasForbidden5])).symm, ?_⟩
  rintro rfl; exact ⟨⟨Finset.subset_univ _, card_eliasForbidden5⟩, Finset.Subset.rfl⟩

/-- `eliasJ5` is a realizable `5`-set (`GenBruhat.tex:468`). -/
theorem eliasJ5_isRealizable : IsRealizable eliasV9 5 eliasJ5 := by
  rw [eliasJ5_def, ← filter_superset_five, isRealizable_sdiff_iff]
  exact fun _ hX ↦ Or.inl (isLexPrefix_superset_eliasForbidden5 hX)

/-- Explicit formula `L^6 = {X ∈ C(9, 6) | {0, 1, 2, 3, 4} ⊆ X}` (`GenBruhat.tex:470`). -/
theorem elias_lowerBruhatSetFrom_six : lowerBruhatSetFrom eliasV9 5 eliasJ5 6 =
    (eliasV9.powersetCard 6).filter (eliasForbidden5 ⊆ ·) := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, lowerBruhatSetFrom_succ eliasV9 eliasJ5 le_rfl,
    upperBruhatSetFrom_base, eliasJ5_def, suffixPackets_sdiff]
  ext X; simp only [mem_prefixPackets, Finset.mem_filter]
  exact and_congr_right fun hXv ↦ ⟨fun ⟨⟨u, hu⟩, _⟩ ↦
      (mem_packet.mp (Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2 ▸
        (Finset.mem_inter.mp hu).1)).1,
    fun hsub ↦ ⟨⟨eliasForbidden5, Finset.mem_inter.mpr ⟨mem_packet.mpr ⟨hsub,
        card_eliasForbidden5⟩, Finset.mem_singleton_self _⟩⟩, ⟨X.erase 0, Finset.mem_sdiff.mpr
        ⟨mem_packet_erase (Finset.mem_powersetCard.mp hXv).2 (hsub (by decide)),
         Finset.notMem_singleton.mpr fun e ↦ (Finset.notMem_erase 0 X) (e ▸ by decide)⟩⟩,
      filter_superset_five ▸ isLexPrefix_superset_eliasForbidden5 hXv⟩⟩

/-- Explicit formula `M^6 = C(9, 6)` (`GenBruhat.tex:472-474`). -/
theorem elias_upperBruhatSetFrom_six :
    upperBruhatSetFrom eliasV9 5 eliasJ5 6 = eliasV9.powersetCard 6 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, upperBruhatSetFrom_succ eliasV9 eliasJ5 le_rfl,
    ← lowerBruhatSetFrom_succ eliasV9 eliasJ5 le_rfl, lowerBruhatSetFrom_base,
    upperBruhatSetFrom_base, Finset.sdiff_empty, elias_lowerBruhatSetFrom_six,
    eliasJ5_def, fullPackets_sdiff]
  ext X; simp only [Finset.mem_union, Finset.mem_filter, mem_emptyPackets]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hXv ↦ (em (eliasForbidden5 ⊆ X)).elim
    (fun hs ↦ Or.inl ⟨hXv, hs⟩)
    (fun hs ↦ Or.inr ⟨hXv, Finset.disjoint_singleton_right.mpr fun h ↦ hs (mem_packet.mp h).1⟩)⟩

/-- Explicit formula `L^7 = ∅` (`GenBruhat.tex:478`). -/
theorem elias_lowerBruhatSetFrom_seven : lowerBruhatSetFrom eliasV9 5 eliasJ5 7 = ∅ := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, lowerBruhatSetFrom_succ eliasV9 eliasJ5 (by decide),
    elias_upperBruhatSetFrom_six, Finset.eq_empty_iff_forall_notMem]
  exact fun _ hX ↦ let ⟨_, hu⟩ := (mem_suffixPackets.mp hX).2.2.1; (Finset.mem_sdiff.mp hu).2
    (packet_subset_powersetCard (mem_suffixPackets.mp hX).1 (Finset.mem_sdiff.mp hu).1)

/-- Explicit formula `M^7 = {X ∈ C(9, 7) | ¬ {0, 1, 2, 3, 4} ⊆ X}` (`GenBruhat.tex:480-484`). -/
theorem elias_upperBruhatSetFrom_seven : upperBruhatSetFrom eliasV9 5 eliasJ5 7 =
    (eliasV9.powersetCard 7).filter (¬ eliasForbidden5 ⊆ ·) := by
  have hL6 := elias_lowerBruhatSetFrom_six
  rw [show (7 : ℕ) = 6 + 1 from rfl, upperBruhatSetFrom_succ eliasV9 eliasJ5 (by decide),
    ← lowerBruhatSetFrom_succ eliasV9 eliasJ5 (by decide), elias_lowerBruhatSetFrom_seven,
    Finset.empty_union, elias_upperBruhatSetFrom_six, fullPackets_sdiff, hL6]
  ext X; simp only [mem_emptyPackets, Finset.mem_filter]
  refine and_congr_right fun hXv ↦ ⟨fun hdisj hsub ↦ ?_, fun hnsub ↦ Finset.disjoint_left.mpr
    fun _ hYP hYF ↦ hnsub ((Finset.mem_filter.mp hYF).2.trans (mem_packet.mp hYP).1)⟩
  have hXc := (Finset.mem_powersetCard.mp hXv).2
  obtain ⟨z, hz⟩ := Finset.sdiff_nonempty.mpr fun hXF : X ⊆ eliasForbidden5 ↦ by
    have := Finset.card_le_card hXF; rw [hXc, card_eliasForbidden5] at this; omega
  have heP := mem_packet_erase hXc (Finset.mem_sdiff.mp hz).1
  exact Finset.disjoint_left.mp hdisj heP (Finset.mem_filter.mpr
    ⟨packet_subset_powersetCard hXv heP,
     fun w hw ↦ Finset.mem_erase.mpr ⟨fun e ↦ (Finset.mem_sdiff.mp hz).2 (e ▸ hw), hsub hw⟩⟩)

/-- `M^7` in Elias's example is realizable at rank `7`. -/
theorem elias_upperBruhatSetFrom_seven_isRealizable :
    IsRealizable eliasV9 7 (upperBruhatSetFrom eliasV9 5 eliasJ5 7) := by
  have hsd : (eliasV9.powersetCard 7).filter (¬ eliasForbidden5 ⊆ ·) =
      eliasV9.powersetCard 7 \ (eliasV9.powersetCard 7).filter (eliasForbidden5 ⊆ ·) := by
    ext Y; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  rw [elias_upperBruhatSetFrom_seven, hsd, isRealizable_sdiff_iff]
  exact fun _ hX ↦ Or.inl (isLexPrefix_superset_eliasForbidden5 hX)

/-- Realizable `7`-set `K` (`GenBruhat.tex:487`). -/
def eliasK7 : Finset (Finset (Fin 9)) :=
  {{1, 2, 4, 5, 6, 7, 8}, {1, 3, 4, 5, 6, 7, 8}, {2, 3, 4, 5, 6, 7, 8}}
/-- Unfolding identity for `eliasK7`. -/
theorem eliasK7_def : eliasK7 = ({{1, 2, 4, 5, 6, 7, 8}, {1, 3, 4, 5, 6, 7, 8},
    {2, 3, 4, 5, 6, 7, 8}} : Finset (Finset (Fin 9))) := by rfl

private lemma mem_eliasK7_props {Y : Finset (Fin 9)} (hY : Y ∈ eliasK7) :
    Y.card = 7 ∧ (0 : Fin 9) ∉ Y ∧ (4 : Fin 9) ∈ Y ∧ (5 : Fin 9) ∈ Y := by
  rw [eliasK7_def] at hY
  rcases Finset.mem_insert.mp hY with rfl | hY; · decide
  rcases Finset.mem_insert.mp hY with rfl | hY; · decide
  rw [Finset.mem_singleton.mp hY]; decide

/-- `eliasK7` is a subset of `C(9, 7)`. -/
theorem eliasK7_subset : eliasK7 ⊆ eliasV9.powersetCard 7 :=
  fun _ hY ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_eliasK7_props hY).1⟩

private lemma isLexSuffix_eliasK7 {X : Finset (Fin 9)} (hXv : X ∈ eliasV9.powersetCard 8) :
    IsLexSuffix (packet X 7) eliasK7 := by
  have hXc := (Finset.mem_powersetCard.mp hXv).2; intro u v hu hv huv huK
  by_cases h0X : (0 : Fin 9) ∈ X
  · have hu_eq : u = X.erase 0 := Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_erase.mpr
        ⟨fun e ↦ (mem_eliasK7_props huK).2.1 (e ▸ hz), (mem_packet.mp hu).1 hz⟩)
      (by rw [Finset.card_erase_of_mem h0X, hXc, (mem_packet.mp hu).2])
    have hXne : X.Nonempty := ⟨0, h0X⟩
    have hmin0 : X.min' hXne = 0 := le_antisymm (Finset.min'_le X 0 h0X) (Fin.zero_le _)
    exact (lexLe_erase_min'_of_mem_packet hXc hXne hv).elim
      (fun hlt ↦ absurd (hu_eq.symm ▸ hmin0 ▸ hlt) (lexLt_asymm huv))
      (fun heq ↦ (hu_eq.symm ▸ hmin0 ▸ heq) ▸ huK)
  · have hXeq : X = eliasV9.erase 0 := Finset.eq_of_subset_of_card_le
      (fun z _ ↦ Finset.mem_erase.mpr ⟨fun e ↦ h0X (e ▸ ‹_›), Finset.mem_univ z⟩)
      (by rw [hXc]; decide)
    subst hXeq; obtain ⟨r, hr, rfl⟩ := eq_erase_of_mem_packet hXc hu
    obtain ⟨s, hs, rfl⟩ := eq_erase_of_mem_packet hXc hv
    have hsr : s < r := (erase_lexLt_erase_iff hr hs).mp huv; rw [eliasK7_def] at huK ⊢
    have hr123 : r = 1 ∨ r = 2 ∨ r = 3 := by revert huK; fin_cases r <;> decide
    rcases hr123 with rfl | rfl | rfl <;> (revert hs hsr; fin_cases s <;> decide)

/-- `eliasK7` is a realizable `7`-set (`GenBruhat.tex:486-487`). -/
theorem eliasK7_isRealizable : IsRealizable eliasV9 7 eliasK7 :=
  fun _ hXv ↦ Or.inr (isLexSuffix_eliasK7 hXv)

/-- Strict inclusion `L^7 ⊂ eliasK7` (`GenBruhat.tex:488`). -/
theorem elias_lowerBruhat_ssubset_eliasK7 : lowerBruhatSetFrom eliasV9 5 eliasJ5 7 ⊂ eliasK7 := by
  rw [elias_lowerBruhatSetFrom_seven, Finset.ssubset_iff_subset_ne]
  exact ⟨Finset.empty_subset _, fun h ↦
    Finset.notMem_empty ({1, 2, 4, 5, 6, 7, 8} : Finset (Fin 9)) (h ▸ by simp [eliasK7_def])⟩

/-- Strict inclusion `eliasK7 ⊂ M^7` (`GenBruhat.tex:488`). -/
theorem eliasK7_ssubset_upperBruhat : eliasK7 ⊂ upperBruhatSetFrom eliasV9 5 eliasJ5 7 := by
  rw [elias_upperBruhatSetFrom_seven, Finset.ssubset_iff_subset_ne]
  refine ⟨fun Y hY ↦ Finset.mem_filter.mpr ⟨eliasK7_subset hY,
      fun hs ↦ (mem_eliasK7_props hY).2.1 (hs (by decide))⟩, fun heq ↦ ?_⟩
  let W : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7}
  exact (mem_eliasK7_props (heq ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩,
     fun hs ↦ (by decide : (4 : Fin 9) ∉ W) (hs (by decide))⟩)).2.1 (by decide : (0 : Fin 9) ∈ W)

private lemma mem_suffix_of_witness {M : Finset (Finset (Fin 9))} (hM : IsRealizable eliasV9 7 M)
    {Z : Finset (Fin 9)} (hZv : Z ∈ eliasV9.powersetCard 8) {a b : Fin 9}
    (ha : a ∈ Z) (hb : b ∈ Z) (hab : a < b) (haM : Z.erase a ∈ M) (hbM : Z.erase b ∉ M) :
    Z ∈ suffixPackets eliasV9 7 M := by
  have hZc := (Finset.mem_powersetCard.mp hZv).2
  exact mem_suffixPackets.mpr ⟨hZv, ⟨Z.erase a, Finset.mem_inter.mpr
    ⟨mem_packet_erase hZc ha, haM⟩⟩, ⟨Z.erase b, Finset.mem_sdiff.mpr
      ⟨mem_packet_erase hZc hb, hbM⟩⟩, (hM Z hZv).resolve_left fun hp ↦ hbM
        (hp (mem_packet_erase hZc hb) (mem_packet_erase hZc ha)
          ((erase_lexLt_erase_iff hb ha).mpr hab) haM)⟩

private lemma elias_erase_mem (r : Fin 9) :
    eliasV9.erase r ∈ packet eliasV9 8 ∧ eliasV9.erase r ∈ eliasV9.powersetCard 8 :=
  let hp := mem_packet_erase (by decide : eliasV9.card = 9) (Finset.mem_univ r)
  ⟨hp, packet_subset_powersetCard (Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, by decide⟩) hp⟩

private lemma mem_empty_eliasK7 {Z : Finset (Fin 9)} (hZv : Z ∈ eliasV9.powersetCard 8)
    {x : Fin 9} (hxZ : x ∉ Z) (hxK : ∀ Y ∈ eliasK7, x ∈ Y) : Z ∈ emptyPackets eliasV9 7 eliasK7 :=
  mem_emptyPackets.mpr ⟨hZv, Finset.disjoint_left.mpr fun _ hYP hYK ↦
    hxZ ((mem_packet.mp hYP).1 (hxK _ hYK))⟩

/-- Explicit witness triple `{0,1,2,3,4,6,7,8} <_lex {0,1,2,3,5,6,7,8} <_lex {0,1,2,4,5,6,7,8}`
in `packet eliasV9 8` lying in `K_∅ ∩ M^7_s`, `K_∅ ∩ M^7_F`, and `K_s ∩ M^7_F`
(`GenBruhat.tex:490-493`). -/
theorem elias_bad_triple :
    let A : Finset (Fin 9) := {0, 1, 2, 3, 4, 6, 7, 8}
    let B : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7, 8}
    let C : Finset (Fin 9) := {0, 1, 2, 4, 5, 6, 7, 8}
    let M7 := upperBruhatSetFrom eliasV9 5 eliasJ5 7
    A ∈ packet eliasV9 8 ∧ B ∈ packet eliasV9 8 ∧ C ∈ packet eliasV9 8 ∧ lexLt A B ∧ lexLt B C ∧
      A ∈ emptyPackets eliasV9 7 eliasK7 ∩ suffixPackets eliasV9 7 M7 ∧
      B ∈ emptyPackets eliasV9 7 eliasK7 ∩ fullPackets eliasV9 7 M7 ∧
      C ∈ suffixPackets eliasV9 7 eliasK7 ∩ fullPackets eliasV9 7 M7 := by
  intro A B C; dsimp only
  have hAeq : A = eliasV9.erase 5 := by decide
  have hBeq : B = eliasV9.erase 4 := by decide
  have hCeq : C = eliasV9.erase 3 := by decide
  obtain ⟨hAP, hAv⟩ := hAeq ▸ elias_erase_mem 5; obtain ⟨hBP, hBv⟩ := hBeq ▸ elias_erase_mem 4
  obtain ⟨hCP, hCv⟩ := hCeq ▸ elias_erase_mem 3
  have full_M7 : ∀ {Z}, Z ∈ eliasV9.powersetCard 8 → ¬ eliasForbidden5 ⊆ Z →
      Z ∈ fullPackets eliasV9 7 (upperBruhatSetFrom eliasV9 5 eliasJ5 7) := fun hZv hnsub ↦
    mem_fullPackets.mpr ⟨hZv, fun Y hYP ↦ elias_upperBruhatSetFrom_seven.symm ▸
      Finset.mem_filter.mpr ⟨packet_subset_powersetCard hZv hYP,
        fun hs ↦ hnsub (hs.trans (mem_packet.mp hYP).1)⟩⟩
  refine ⟨hAP, hBP, hCP,
    hAeq ▸ hBeq ▸ (erase_lexLt_erase_iff (Finset.mem_univ _) (Finset.mem_univ _)).mpr (by decide),
    hBeq ▸ hCeq ▸ (erase_lexLt_erase_iff (Finset.mem_univ _) (Finset.mem_univ _)).mpr (by decide),
    Finset.mem_inter.mpr ⟨mem_empty_eliasK7 hAv (by decide) fun _ h ↦ (mem_eliasK7_props h).2.2.2,
      mem_suffix_of_witness elias_upperBruhatSetFrom_seven_isRealizable hAv
        (by decide : (0 : Fin 9) ∈ A) (by decide : (6 : Fin 9) ∈ A) (by decide)
        (by rw [elias_upperBruhatSetFrom_seven, Finset.mem_filter]; exact
          ⟨packet_subset_powersetCard hAv (mem_packet_erase (Finset.mem_powersetCard.mp hAv).2
            (by decide : (0 : Fin 9) ∈ A)), fun hs ↦ (Finset.notMem_erase 0 A) (hs (by decide))⟩)
        (fun hm ↦ by
          rw [elias_upperBruhatSetFrom_seven, Finset.mem_filter] at hm; exact hm.2 (by decide))⟩,
    Finset.mem_inter.mpr ⟨mem_empty_eliasK7 hBv (by decide) fun _ h ↦ (mem_eliasK7_props h).2.2.1,
      full_M7 hBv (by decide)⟩,
    Finset.mem_inter.mpr ⟨mem_suffix_of_witness eliasK7_isRealizable hCv
      (by decide : (0 : Fin 9) ∈ C) (by decide : (8 : Fin 9) ∈ C) (by decide)
      (by rw [eliasK7_def]; decide) (by rw [eliasK7_def]; decide), full_M7 hCv (by decide)⟩⟩

/-- In Ben Elias's counterexample (`GenBruhat.tex:488`), `packet eliasV9 8` has the exact
three-piece segmentation `(K_∅ ∩ M^7_s) <_lex (K_∅ ∩ M^7_F) <_lex (K_s ∩ M^7_F)`. -/
theorem elias_bad_segmentation :
    let P := packet eliasV9 8; let M7 := upperBruhatSetFrom eliasV9 5 eliasJ5 7
    let S₁ := emptyPackets eliasV9 7 eliasK7 ∩ suffixPackets eliasV9 7 M7
    let S₂ := emptyPackets eliasV9 7 eliasK7 ∩ fullPackets eliasV9 7 M7
    let S₃ := suffixPackets eliasV9 7 eliasK7 ∩ fullPackets eliasV9 7 M7
    P ⊆ S₁ ∪ S₂ ∪ S₃ ∧ (P ∩ S₁).Nonempty ∧ (P ∩ S₂).Nonempty ∧ (P ∩ S₃).Nonempty ∧
      (∀ u ∈ P ∩ S₁, ∀ v ∈ P ∩ S₂, lexLt u v) ∧ (∀ u ∈ P ∩ S₂, ∀ v ∈ P ∩ S₃, lexLt u v) := by
  obtain ⟨hA, hB, hC, hAB, hBC, hAm, hBm, hCm⟩ := elias_bad_triple
  exact seg_K0MF_of_triple eliasK7_isRealizable elias_upperBruhatSetFrom_seven_isRealizable
    eliasK7_ssubset_upperBruhat.subset (Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, by decide⟩)
    hA hB hC hAB hBC hAm hBm hCm

/-- `K_s ∪ M^7_s` is not realizable at rank `8` (`GenBruhat.tex:488`). -/
theorem elias_suffix_union_not_isRealizable : ¬ IsRealizable eliasV9 8
    (suffixPackets eliasV9 7 eliasK7 ∪
      suffixPackets eliasV9 7 (upperBruhatSetFrom eliasV9 5 eliasJ5 7)) := by
  intro hreal; obtain ⟨hA, hB, hC, hAB, hBC, hAm, hBm, hCm⟩ := elias_bad_triple
  have hBU := (isRealizable_iff_convex.mp hreal eliasV9
    (Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, by decide⟩) hA hB hC hAB hBC).1
    ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hAm).2,
     Finset.mem_union_left _ (Finset.mem_inter.mp hCm).1⟩
  exact (Finset.mem_union.mp hBU).elim
    (Finset.disjoint_left.mp (disjoint_empty_suffix eliasV9 7 _) (Finset.mem_inter.mp hBm).1)
    (Finset.disjoint_left.mp (disjoint_full_suffix eliasV9 7 _) (Finset.mem_inter.mp hBm).2)

/-- Final claim of Example 5.1 (`GenBruhat.tex:495`): no realizable `2`-set `J₀` on `eliasV9`
produces `L^7 = ∅` and `M^7 = {X ∈ C(9, 7) | ¬ {0, 1, 2, 3, 4} ⊆ X}`. -/
theorem elias_no_realizable_two_set : ¬ ∃ J₀ : Finset (Finset (Fin 9)),
    J₀ ⊆ eliasV9.powersetCard 2 ∧ IsRealizable eliasV9 2 J₀ ∧ lowerBruhatSet eliasV9 J₀ 7 = ∅ ∧
    upperBruhatSet eliasV9 J₀ 7 = upperBruhatSetFrom eliasV9 5 eliasJ5 7 := by
  rintro ⟨J₀, _, hJ₀, hL7, hM7⟩
  have hreal := suffix_union_upperBruhatSet_isRealizable hJ₀ (by decide : 2 ≤ 7)
    eliasK7_isRealizable (hL7 ▸ Finset.empty_subset _) (hM7 ▸ eliasK7_ssubset_upperBruhat.subset)
  rw [hM7] at hreal; exact elias_suffix_union_not_isRealizable hreal

end EliasCounterexample

end Papers.arxiv_2105_15181
