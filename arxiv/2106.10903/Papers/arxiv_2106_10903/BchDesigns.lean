module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Yan, Junling Zhou, "Infinite
   Families of Linear Codes Supporting More t-Designs", arXiv:2106.10903,
   https://arxiv.org/abs/2106.10903, DOI: https://doi.org/10.1109/tit.2022.3156072. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10903.BchCodeWeights
public import Papers.arxiv_2106_10903.EspVariantSeven

/-!
# BCH Weight-7 Complementary Designs, Weight Distributions, and Examples (`arXiv:2106.10903`)

Formalizes Section 4 (`main.tex`, lines 577–730) and the Near MDS
weight-distribution completion of Example 5.3 (`main.tex`, lines 804–812) of Qianqian Yan and
Junling Zhou, *"Infinite Families of Linear Codes Supporting More $t$-Designs"*
(`arXiv:2106.10903`). All public declarations live in `Papers.arxiv_2106_10903`.

## Source correspondence
* `main.tex`, Section 4 (lines 577–730, Lemmas 4.2(iii)–4.8,
  Theorems 4.7, 4.9, Tables 1–2, Examples 4.10–4.11) and Section 5 (lines 804–812, Example 5.3).

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2106_10903

open Finset InformationTheory PaperLib.InformationTheory TauCeti

private abbrev USet (F E : Type*) [Fintype F] [CommMonoid E] :=
  rootsOfUnity (Fintype.card F + 1) E

section SharedHelpers
private lemma card_pow_two_of_le {F : Type*} [Fintype F] {m k : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hk : k ≤ m) : 2 ^ k ≤ Fintype.card F :=
  hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
private lemma even_two_pow_sub_four_eq_twelve_mul {F : Type*} [Fintype F] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hm : Even m) (hm4 : 4 ≤ m) :
    ∃ a : ℕ, Fintype.card F - 4 = 12 * (a + 1) := by
  have hq16 := card_pow_two_of_le hF hm4; obtain ⟨k, rfl⟩ := hm
  have hmod : Fintype.card F % 3 = 1 := by
    rw [hF]; simpa [← two_mul, pow_mul, Nat.ModEq] using Nat.ModEq.pow k (by decide : 4 ≡ 1 [MOD 3])
  have h4 : 4 ∣ Fintype.card F := by
    rw [hF, show k + k = 2 + (k + k - 2) by omega, pow_add]; exact dvd_mul_right _ _
  exact ⟨(Fintype.card F - 4) / 12 - 1, by omega⟩
private lemma cancel_q_sub_one {q a b c : ℕ} (hq : 2 ≤ q)
    (h : (a : ℤ) * ((q : ℤ) - 1) = ((b : ℤ) - (c : ℤ)) * ((q : ℤ) - 1)) : a + c = b := by
  have := mul_right_cancel₀ (by omega : ((q : ℤ) - 1) ≠ 0) h; zify; omega
private lemma chDF (n k : ℕ) : n.choose k = n.descFactorial k / Nat.factorial k :=
  Nat.choose_eq_descFactorial_div_factorial n k
private lemma erase_inter_erase {α : Type*} [DecidableEq α] (B : Finset α) (x y : α) :
    B.erase x ∩ B.erase y = (B.erase x).erase y := by
  ext z; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
private lemma erase_ne_erase {α : Type*} [DecidableEq α] {B : Finset α} {x y : α}
    (hx : x ∈ B) (hxy : x ≠ y) : B.erase x ≠ B.erase y :=
  fun h ↦ Finset.notMem_erase x B (h ▸ Finset.mem_erase.mpr ⟨hxy, hx⟩)
private lemma supportsTDesign_congr_params {ι α : Type*} [Fintype ι] [Zero α]
    {C : Set (ι → α)} {t v₁ v₂ w l₁ l₂ : ℕ} (h : SupportsTDesign C t v₁ w l₁)
    (hv : v₁ = v₂) (hl : l₁ = l₂) : SupportsTDesign C t v₂ w l₂ := by subst hv hl; exact h
private lemma mem_espBlocks_five_of_erase {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] [DecidableEq (USet F E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (USet F E)} (hB7 : B.card = 7) {u x y : USet F E} (hx : x ∈ B) (hy : y ∈ B)
    (hu : u ∈ B) (hxy : x ≠ y) (hux : u ≠ x) (hblk : B.erase u ∈ espBlocks F (E := E) 6 3)
    (h2 : espEval 2 ((B.erase x).erase y) = 0) :
    (B.erase x).erase u ∈ espBlocks F (E := E) 5 2 := by
  have hcx : (B.erase x).card = 6 := by rw [Finset.card_erase_of_mem hx, hB7]
  have hyx := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩; have hux' := Finset.mem_erase.mpr ⟨hux, hu⟩
  have h3 : espEval 3 (B.erase x) = 0 := Finset.insert_erase hyx ▸
    espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF
      (by rw [Finset.card_erase_of_mem hyx, hcx]) h2 (Finset.notMem_erase _ _)
  have h2' := espEval_two_inter_eq_zero_of_card_inter_eq_five hF (mem_espBlocks_iff.mpr ⟨hcx, h3⟩)
    hblk (erase_ne_erase hx hux.symm)
    (by rw [erase_inter_erase, Finset.card_erase_of_mem hux', hcx])
  exact mem_espBlocks_iff.mpr ⟨by rw [Finset.card_erase_of_mem hux', hcx],
    by rwa [erase_inter_erase] at h2'⟩
end SharedHelpers

/-! ### 1. Weight-7 Support Avoidance and Complementary Inclusion -/

section BCHUnitCircle
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
  (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
  {β : rootsOfUnity (Fintype.card F + 1) E}
  (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1))
include hF hE hβ
private lemma mem_wsb_of_supportU [DecidableEq F] {k : ℕ} {c : USet F E → F}
    (hc : c ∈ unitCircleBCHCode hF hE hβ 4) (hk : hammingNorm c = k) :
    supportU c ∈ weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)) k :=
  mem_weightSupportBlocks.mpr ⟨c, hc, hk, (supportU_eq_filter c).symm⟩
private lemma exists_linComb_unitCircleBCHCode_four [DecidableEq (USet F E)]
    {c c₁ : USet F E → F} {B : Finset (USet F E)} (hc : c ∈ unitCircleBCHCode hF hE hβ 4)
    (hc₁ : c₁ ∈ unitCircleBCHCode hF hE hβ 4) (hsupp : supportU c = B)
    (hc₁_sub : supportU c₁ ⊆ B) {u₁ : USet F E} (hu₁ : u₁ ∈ supportU c₁) :
    ∃ c₂ : USet F E → F, c₂ = c - (c u₁ * (c₁ u₁)⁻¹) • c₁ ∧
      c₂ ∈ unitCircleBCHCode hF hE hβ 4 ∧ supportU c₂ ⊆ B.erase u₁ ∧
      ∀ u ∈ B, c₁ u = 0 → c₂ u ≠ 0 := by
  let Cu := unitCircleBCHCode hF hE hβ 4
  refine ⟨_, rfl, Cu.sub_mem hc (Cu.smul_mem _ hc₁), fun u hu ↦ Finset.mem_erase.mpr ⟨fun heq ↦
    (heq ▸ mem_supportU_iff.mp hu) (by simp [mul_assoc, inv_mul_cancel₀ (mem_supportU_iff.mp hu₁)]),
    by_contra fun hn ↦ mem_supportU_iff.mp hu (by simp [by_contra fun h ↦ hn (hsupp ▸
      mem_supportU_iff.mpr h), by_contra fun h ↦ hn (hc₁_sub (mem_supportU_iff.mpr h))])⟩,
    fun u hu hc₁0 ↦ by simpa [hc₁0] using mem_supportU_iff.mp (hsupp ▸ hu)⟩
private lemma linComb_erase_unitCircleBCHCode_four [DecidableEq F] [DecidableEq (USet F E)] {d : ℕ}
    (hd : (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)).hammingMinDist = d)
    {c c₁ : USet F E → F} {B A : Finset (USet F E)} (hc : c ∈ unitCircleBCHCode hF hE hβ 4)
    (hB7 : B.card = 7) (hsupp : supportU c = B) {u₇ : USet F E} (hu₇ : u₇ ∈ B)
    (hc₁ : c₁ ∈ unitCircleBCHCode hF hE hβ 4) (hsupp₁ : supportU c₁ = A)
    (hA_pos : 0 < A.card) (hA_sub : A ⊆ B) (hu₇_not : u₇ ∉ A) :
    ∃ u₁ ∈ B, u₁ ≠ u₇ ∧ (B.erase u₁).card = 6 ∧
      ∃ c₂ ∈ unitCircleBCHCode hF hE hβ 4, supportU c₂ ⊆ B.erase u₁ ∧ c₂ u₇ ≠ 0 ∧
        (∀ u ∈ B, u ∉ A → c₂ u ≠ 0) ∧ d ≤ hammingNorm c₂ ∧ hammingNorm c₂ ≤ 6 := by
  obtain ⟨u₁, hu₁A⟩ := Finset.card_pos.mp hA_pos; have hu₁B := hA_sub hu₁A
  have her₁ : (B.erase u₁).card = 6 := by rw [Finset.card_erase_of_mem hu₁B, hB7]
  obtain ⟨c₂, -, hc₂, hc₂_sub, hc₂_ne⟩ := exists_linComb_unitCircleBCHCode_four hF hE hβ hc hc₁
    hsupp (hsupp₁ ▸ hA_sub) (hsupp₁ ▸ hu₁A)
  have hc₂u₇ := hc₂_ne u₇ hu₇ (by_contra fun h ↦ hu₇_not (hsupp₁ ▸ mem_supportU_iff.mpr h))
  exact ⟨u₁, hu₁B, fun h ↦ hu₇_not (h ▸ hu₁A), her₁, c₂, hc₂, hc₂_sub, hc₂u₇,
    fun u huB huA ↦ hc₂_ne u huB (by_contra fun h ↦ huA (hsupp₁ ▸ mem_supportU_iff.mpr h)),
    hd ▸ Set.hammingMinDist_le_hammingNorm (unitCircleBCHCode hF hE hβ 4).zero_mem hc₂
      (fun h0 ↦ hc₂u₇ (congrFun h0 u₇)),
    (card_supportU_eq_hammingNorm c₂ ▸ Finset.card_le_card hc₂_sub).trans_eq her₁⟩
private lemma absurd_even_weight6_erase [DecidableEq F] [DecidableEq (USet F E)]
    {B : Finset (USet F E)} (hB7 : B.card = 7) {u₁ u₇ : USet F E} (hu₁ : u₁ ∈ B) (hu₇ : u₇ ∈ B)
    (hne : u₁ ≠ u₇) (hblk₇ : B.erase u₇ ∈ espBlocks F (E := E) 6 3) {c₂ : USet F E → F}
    (hc₂ : c₂ ∈ unitCircleBCHCode hF hE hβ 4) (hc₂_sub : supportU c₂ ⊆ B.erase u₁)
    (h6 : hammingNorm c₂ = 6) : False := by
  classical
  have her₁ : (B.erase u₁).card = 6 := by rw [Finset.card_erase_of_mem hu₁, hB7]
  have hmem₆ := (Finset.eq_of_subset_of_card_le hc₂_sub
    (by rw [card_supportU_eq_hammingNorm, h6, her₁])) ▸ mem_wsb_of_supportU hF hE hβ hc₂ h6
  rw [weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff, Finset.mem_sdiff] at hmem₆
  have hu₇_er : u₇ ∈ B.erase u₁ := Finset.mem_erase.mpr ⟨hne.symm, hu₇⟩
  have h20 := espEval_two_inter_eq_zero_of_card_inter_eq_five hF hmem₆.1 hblk₇
    (erase_ne_erase hu₁ hne) (by rw [erase_inter_erase, Finset.card_erase_of_mem hu₇_er, her₁])
  exact hmem₆.2 (mem_espZeroSixBlocks_iff.mpr ⟨her₁, u₇, hu₇_er, by rwa [erase_inter_erase] at h20⟩)

/-- When $m \ge 4$ is even, if a weight-$7$ codeword $c$ of `unitCircleBCHCode hF hE hβ 4` has
support $B$ and $u_7 \in B$ satisfies $\sigma_{6,3}(B \setminus \{u_7\}) = 0$, then no codeword
of `unitCircleBCHCode hF hE hβ 4` has support $B \setminus \{u_7\}$. -/
theorem not_exists_unitCircleBCHCode_four_support_erase_of_even
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] (hm_even : Even m) (hm4 : 4 ≤ m)
    {c : rootsOfUnity (Fintype.card F + 1) E → F} (hc : c ∈ unitCircleBCHCode hF hE hβ 4)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB7 : B.card = 7) (hsupp : supportU c = B)
    {u₇ : rootsOfUnity (Fintype.card F + 1) E} (hu₇ : u₇ ∈ B)
    (hu₇3 : espEval 3 (B.erase u₇) = 0) :
    ¬ ∃ c₁ ∈ unitCircleBCHCode hF hE hβ 4, supportU c₁ = B.erase u₇ := by
  classical
  rintro ⟨c₁, hc₁, hsupp₁⟩
  have her₇ : (B.erase u₇).card = 6 := by rw [Finset.card_erase_of_mem hu₇, hB7]
  obtain ⟨u₁, hu₁B, hu₁₇, her₁, c₂, hc₂, hc₂_sub, hc₂u₇, _, hlo, hhi⟩ :=
    linComb_erase_unitCircleBCHCode_four hF hE hβ (hammingMinDist_unitCircleBCHCode_four_of_even
      hF hE hβ hm4 hm_even) hc hB7 hsupp hu₇ hc₁ hsupp₁ (by omega)
      (Finset.erase_subset u₇ B) (Finset.notMem_erase u₇ B)
  have hblk₇ : B.erase u₇ ∈ espBlocks F (E := E) 6 3 := mem_espBlocks_iff.mpr ⟨her₇, hu₇3⟩
  rcases (by omega : hammingNorm c₂ = 6 ∨ hammingNorm c₂ = 5) with h6 | h5
  · exact absurd_even_weight6_erase hF hE hβ hB7 hu₁B hu₇ hu₁₇ hblk₇ hc₂ hc₂_sub h6
  · obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp (show ((B.erase u₁) \ supportU c₂).card = 1 by
      rw [Finset.card_sdiff_of_subset hc₂_sub, her₁, card_supportU_eq_hammingNorm, h5])
    have hu₂_sd := Finset.mem_sdiff.mp (hu₂_eq ▸ Finset.mem_singleton_self u₂)
    obtain ⟨hu₂₁, hu₂B⟩ := Finset.mem_erase.mp hu₂_sd.1
    have hu₂₇ : u₂ ≠ u₇ := fun h ↦ hu₂_sd.2 (mem_supportU_iff.mpr (h ▸ hc₂u₇))
    have hsupp₂ : supportU c₂ = (B.erase u₁).erase u₂ := by
      rw [← Finset.sdiff_sdiff_eq_self hc₂_sub, hu₂_eq, Finset.sdiff_singleton_eq_erase]
    obtain ⟨hc5, h20⟩ := mem_espBlocks_iff.mp (hsupp₂ ▸
      weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks hF hE hβ ▸
        mem_wsb_of_supportU hF hE hβ hc₂ h5 : (B.erase u₁).erase u₂ ∈ espBlocks F (E := E) 5 2)
    have hle2 := (Finset.card_le_card (show ((B.erase u₁).erase u₂).erase u₇ ⊆
        (B.erase u₁).erase u₇ ∩ (B.erase u₂).erase u₇ from fun z hz ↦ by
      simp only [Finset.mem_inter, Finset.mem_erase] at hz ⊢; tauto)).trans
      (card_inter_le_two_of_mem_espBlocks_five_two hF hE hm_even
        (mem_espBlocks_five_of_erase hF hB7 hu₁B hu₂B hu₇ hu₂₁.symm hu₁₇.symm hblk₇ h20)
        (mem_espBlocks_five_of_erase hF hB7 hu₂B hu₁B hu₇ hu₂₁ hu₂₇.symm hblk₇
          (by rwa [Finset.erase_right_comm])) fun h ↦ Finset.notMem_erase u₁ _ (Finset.erase_subset
          u₇ _ (h.symm ▸ Finset.mem_erase.mpr ⟨hu₁₇, Finset.mem_erase.mpr ⟨hu₂₁.symm, hu₁B⟩⟩)))
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₂₇.symm,
      Finset.mem_erase.mpr ⟨hu₁₇.symm, hu₇⟩⟩), hc5] at hle2; omega

/-- Weight-$7$ codeword supports of `unitCircleBCHCode hF hE hβ 4` avoid
$\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$ and lie in its complementary $7$-block family. -/
theorem weightSupportBlocks_unitCircleBCHCode_four_seven_subset (hm4 : 4 ≤ m) :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 7 ⊆
      (espUBlocks F (E := E) 7 3).complementaryBlocks 7 := by
  classical
  let SCu : Set (USet F E → F) := unitCircleBCHCode hF hE hβ 4
  intro B hB
  refine Finset.mem_complementaryBlocks.mpr ⟨card_mem_weightSupportBlocks hB, fun hBu ↦ ?_⟩
  obtain ⟨c, hc, _, hfilt⟩ := mem_weightSupportBlocks.mp hB
  obtain ⟨hB7, u₇, hu₇, hu₇3⟩ := (mem_espUBlocks_seven_three_iff hF).mp hBu
  have hsupp : supportU c = B := (supportU_eq_filter c).trans hfilt
  have her₇ : (B.erase u₇).card = 6 := by rw [Finset.card_erase_of_mem hu₇, hB7]
  have hblk₇ : B.erase u₇ ∈ espBlocks F (E := E) 6 3 := mem_espBlocks_iff.mpr ⟨her₇, hu₇3⟩
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · have hno : B.erase u₇ ∉ weightSupportBlocks SCu 6 := fun hm ↦
      let ⟨c₁, hc₁, _, hf₁⟩ := mem_weightSupportBlocks.mp hm
      not_exists_unitCircleBCHCode_four_support_erase_of_even hF hE hβ hm_even hm4 hc hB7 hsupp
        hu₇ hu₇3 ⟨c₁, hc₁, (supportU_eq_filter c₁).trans hf₁⟩
    rw [weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff, Finset.mem_sdiff] at hno
    obtain ⟨_, u₆, hu₆_er, hu₆2⟩ := mem_espZeroSixBlocks_iff.mp (by_contra fun hz ↦ hno ⟨hblk₇, hz⟩)
    obtain ⟨hu₆₇, hu₆B⟩ := Finset.mem_erase.mp hu₆_er; let A := (B.erase u₇).erase u₆
    have hA5 : A.card = 5 := by rw [Finset.card_erase_of_mem hu₆_er, her₇]
    obtain ⟨c₁, hc₁, _, hf₁⟩ := mem_weightSupportBlocks.mp (show A ∈ weightSupportBlocks SCu 5 from
      weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks hF hE hβ ▸
        mem_espBlocks_iff.mpr ⟨hA5, hu₆2⟩)
    obtain ⟨u₁, hu₁B, hu₁₇, _, c₂, hc₂, hc₂_sub, hc₂u₇, hc₂_ne, hlo, hhi⟩ :=
      linComb_erase_unitCircleBCHCode_four hF hE hβ (hammingMinDist_unitCircleBCHCode_four_of_even
        hF hE hβ hm4 hm_even) hc hB7 hsupp hu₇ hc₁ ((supportU_eq_filter c₁).trans hf₁) (by omega)
        ((Finset.erase_subset u₆ _).trans (Finset.erase_subset u₇ B))
        (fun h ↦ Finset.notMem_erase u₇ B (Finset.erase_subset u₆ _ h))
    have hc₂u₆ := hc₂_ne u₆ hu₆B (Finset.notMem_erase u₆ _)
    rcases (by omega : hammingNorm c₂ = 5 ∨ hammingNorm c₂ = 6) with h5 | h6
    · have hle2 := (Finset.card_le_card (show supportU c₂ \ {u₆, u₇} ⊆ A ∩ supportU c₂ from
        fun z hz ↦ by
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hz.2.1, Finset.mem_erase.mpr
            ⟨hz.2.2, (Finset.mem_erase.mp (hc₂_sub hz.1)).2⟩⟩, hz.1⟩)).trans
        (card_inter_le_two_of_mem_espBlocks_five_two hF hE hm_even (mem_espBlocks_iff.mpr
          ⟨hA5, hu₆2⟩) (weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks hF hE hβ ▸
          mem_wsb_of_supportU hF hE hβ hc₂ h5) fun h ↦
            Finset.notMem_erase u₆ _ (h ▸ mem_supportU_iff.mpr hc₂u₆))
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr ⟨mem_supportU_iff.mpr hc₂u₆,
        Finset.singleton_subset_iff.mpr (mem_supportU_iff.mpr hc₂u₇)⟩), Finset.card_pair hu₆₇,
        card_supportU_eq_hammingNorm, h5] at hle2; omega
    · exact absurd_even_weight6_erase hF hE hβ hB7 hu₁B hu₇ hu₁₇ hblk₇ hc₂ hc₂_sub h6
  · obtain ⟨c₁, hc₁, _, hf₁⟩ := mem_weightSupportBlocks.mp (show B.erase u₇ ∈
        weightSupportBlocks SCu 6 from
      weightSupportBlocks_unitCircleBCHCode_four_six_of_odd hF hE hβ hm_odd ▸ hblk₇)
    obtain ⟨u₁, hu₁B, hu₁₇, her₁, c₂, hc₂, hc₂_sub, _, _, hlo, hhi⟩ :=
      linComb_erase_unitCircleBCHCode_four hF hE hβ (hammingMinDist_unitCircleBCHCode_four_of_odd
        hF hE hβ hm4 hm_odd) hc hB7 hsupp hu₇ hc₁ ((supportU_eq_filter c₁).trans hf₁) (by omega)
        (Finset.erase_subset u₇ B) (Finset.notMem_erase u₇ B)
    have hblk₁ : B.erase u₁ ∈ espBlocks F (E := E) 6 3 := by
      rw [← weightSupportBlocks_unitCircleBCHCode_four_six_of_odd hF hE hβ hm_odd,
        ← Finset.eq_of_subset_of_card_le hc₂_sub (by rw [card_supportU_eq_hammingNorm]; omega)]
      exact mem_wsb_of_supportU hF hE hβ hc₂ (by omega)
    have hle4 := card_inter_le_four_of_mem_espBlocks_six_three_of_odd hF hE hm_odd hblk₁ hblk₇
      (erase_ne_erase hu₁B hu₁₇)
    rw [erase_inter_erase, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₁₇.symm, hu₇⟩),
      her₁] at hle4; omega

/-- Coordinate-reindexed inclusion of weight-$7$ support blocks of `narrowSenseCyclicBCHCode` into
the complementary $7$-blocks of $\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$. -/
theorem weightSupportBlocks_bchCode_four_seven_subset (hm4 : 4 ≤ m) :
    SteinerTriple.map (bchCoordEquiv hF hE hβ)
        (weightSupportBlocks (narrowSenseCyclicBCHCode F (Fintype.card F + 1)
          (((β : Eˣ) : E)) 4 : Set (Fin (Fintype.card F + 1) → F)) 7) ⊆
      (espUBlocks F (E := E) 7 3).complementaryBlocks 7 := by
  rw [← weightSupportBlocks_image_comp_symm (bchCoordEquiv hF hE hβ),
    ← coe_unitCircleBCHCode_eq_image hF hE hβ 4]
  exact weightSupportBlocks_unitCircleBCHCode_four_seven_subset hF hE hβ hm4

/-! ### 2. Scalar Uniqueness and Weight/Block Count Proportionality -/

/-- For $m \ge 4$ and $d \le i \le 7$ (with $d = 6$ for odd $m$ and $d = 5$ for even $m$), any
two weight-$i$ codewords of `unitCircleBCHCode hF hE hβ 4` sharing the same support are nonzero
scalar multiples of each other. -/
theorem scalar_unique_of_mem_unitCircleBCHCode_four [DecidableEq F] (hm4 : 4 ≤ m)
    {i : ℕ} (hi_lo : (if Odd m then 6 else 5) ≤ i) (hi_hi : i ≤ 7)
    {c c₁ : rootsOfUnity (Fintype.card F + 1) E → F}
    (hc : c ∈ unitCircleBCHCode hF hE hβ 4) (hc₁ : c₁ ∈ unitCircleBCHCode hF hE hβ 4)
    (hwc : hammingNorm c = i) (hwc₁ : hammingNorm c₁ = i) (hsupp : ∀ u, c u ≠ 0 ↔ c₁ u ≠ 0) :
    ∃ α : F, α ≠ 0 ∧ c = α • c₁ := by
  classical
  have hsupp_eq : supportU c = supportU c₁ := by ext u; simp only [mem_supportU_iff, hsupp u]
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by
    have hd5 : 5 ≤ (if Odd m then 6 else 5) := by split_ifs <;> omega
    rw [card_supportU_eq_hammingNorm, hwc]; omega : 0 < (supportU c).card)
  obtain ⟨c₂, hc₂_eq, hc₂, hc₂_sub, _⟩ := exists_linComb_unitCircleBCHCode_four hF hE hβ hc hc₁
    rfl hsupp_eq.symm.subset (hsupp_eq ▸ hu₀)
  by_cases hc₂0 : c₂ = 0
  · exact ⟨c u₀ * (c₁ u₀)⁻¹, mul_ne_zero (mem_supportU_iff.mp hu₀)
      (inv_ne_zero (mem_supportU_iff.mp (hsupp_eq ▸ hu₀))), sub_eq_zero.mp (hc₂_eq ▸ hc₂0)⟩
  exfalso
  have hwt_hi : hammingNorm c₂ ≤ i - 1 :=
    (card_supportU_eq_hammingNorm c₂ ▸ Finset.card_le_card hc₂_sub).trans_eq
      (by rw [Finset.card_erase_of_mem hu₀, card_supportU_eq_hammingNorm, hwc])
  have heq_sub {k : ℕ} (hk : hammingNorm c₂ = k) (hi : k + 1 = i) :
      supportU c₂ = (supportU c).erase u₀ := Finset.eq_of_subset_of_card_le hc₂_sub
    (by rw [card_supportU_eq_hammingNorm, hk, Finset.card_erase_of_mem hu₀,
      card_supportU_eq_hammingNorm, hwc, ← hi]; omega)
  have u7_false (hi7 : i = 7) (h3 : espEval 3 ((supportU c).erase u₀) = 0) : False := by
    subst hi7
    exact (Finset.mem_complementaryBlocks.mp
      (weightSupportBlocks_unitCircleBCHCode_four_seven_subset hF hE hβ hm4
        (mem_wsb_of_supportU hF hE hβ hc hwc))).2
      ((mem_espUBlocks_seven_three_iff hF).mpr ⟨by rw [card_supportU_eq_hammingNorm, hwc],
        u₀, hu₀, h3⟩)
  have wt6_u7 (hi7 : i = 7) (h6 : hammingNorm c₂ = 6) : False := by
    have hmem₆ := (heq_sub h6 (by omega)) ▸ mem_wsb_of_supportU hF hE hβ hc₂ h6
    refine u7_false hi7 ?_
    rcases Nat.even_or_odd m with hm_e | hm_o
    · rw [weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff hF hE hβ,
        Finset.mem_sdiff] at hmem₆; exact (mem_espBlocks_iff.mp hmem₆.1).2
    · rw [weightSupportBlocks_unitCircleBCHCode_four_six_of_odd hF hE hβ hm_o] at hmem₆
      exact (mem_espBlocks_iff.mp hmem₆).2
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · have hwt_lo := (hammingMinDist_unitCircleBCHCode_four_of_even hF hE hβ hm4
      hm_even).symm.trans_le (Set.hammingMinDist_le_hammingNorm
        (unitCircleBCHCode hF hE hβ 4).zero_mem hc₂ hc₂0)
    rcases (by omega : i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl
    · omega
    · have hmem₆ := mem_wsb_of_supportU hF hE hβ hc hwc
      rw [weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff, Finset.mem_sdiff] at hmem₆
      exact hmem₆.2 (mem_espZeroSixBlocks_iff.mpr ⟨by rw [card_supportU_eq_hammingNorm, hwc],
        u₀, hu₀, (mem_espBlocks_iff.mp (by
          rw [← weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks hF hE hβ,
            ← heq_sub (by omega) rfl]
          exact mem_wsb_of_supportU hF hE hβ hc₂ (by omega))).2⟩)
    · rcases (by omega : hammingNorm c₂ = 5 ∨ hammingNorm c₂ = 6) with h5 | h6
      · have h52 := mem_espBlocks_iff.mp
          (weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks hF hE hβ ▸
            mem_wsb_of_supportU hF hE hβ hc₂ h5)
        obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp (show ((supportU c).erase u₀ \
            supportU c₂).card = 1 by rw [Finset.card_sdiff_of_subset hc₂_sub,
              Finset.card_erase_of_mem hu₀, card_supportU_eq_hammingNorm, hwc,
              card_supportU_eq_hammingNorm, h5])
        exact u7_false rfl (by
          rw [← Finset.sdiff_union_of_subset hc₂_sub, hu₁_eq, Finset.singleton_union]
          exact espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF h52.1 h52.2
            (Finset.mem_sdiff.mp (hu₁_eq ▸ Finset.mem_singleton_self u₁)).2)
      · exact wt6_u7 rfl h6
  · have h6i : 6 ≤ i := by simpa [hm_odd] using hi_lo
    have hwt_lo := (hammingMinDist_unitCircleBCHCode_four_of_odd hF hE hβ hm4 hm_odd).symm.trans_le
      (Set.hammingMinDist_le_hammingNorm (unitCircleBCHCode hF hE hβ 4).zero_mem hc₂ hc₂0)
    exact wt6_u7 (by omega) (by omega)

/-- For $m \ge 4$ and $d \le i \le 7$, the weight-$i$ support block count of
`unitCircleBCHCode hF hE hβ 4` multiplied by $|F| - 1$ equals its weight distribution $A_i$. -/
theorem card_weightSupportBlocks_mul_eq_weightDistribution_unitCircleBCHCode_four [DecidableEq F]
    (hm4 : 4 ≤ m) {i : ℕ} (hi_lo : (if Odd m then 6 else 5) ≤ i) (hi_hi : i ≤ 7) :
    #(weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) i) * (Fintype.card F - 1) =
      (unitCircleBCHCode hF hE hβ 4 :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)).weightDistribution i :=
  card_weightSupportBlocks_mul_eq_weightDistribution (by split_ifs at hi_lo <;> omega)
    fun _ hc₁ _ hc₂ hw₁ hw₂ hs ↦
      scalar_unique_of_mem_unitCircleBCHCode_four hF hE hβ hm4 hi_lo hi_hi hc₁ hc₂ hw₁ hw₂ hs

/-- For $m \ge 4$ and $d \le i \le 7$, the weight-$i$ support block count of
`narrowSenseCyclicBCHCode` multiplied by $|F| - 1$ equals its weight distribution $A_i$. -/
theorem card_weightSupportBlocks_mul_eq_weightDistribution_bchCode_four [DecidableEq F]
    (hm4 : 4 ≤ m) {i : ℕ} (hi_lo : (if Odd m then 6 else 5) ≤ i) (hi_hi : i ≤ 7) :
    #(weightSupportBlocks (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
        Set (Fin (Fintype.card F + 1) → F)) i) * (Fintype.card F - 1) =
      (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
        Set (Fin (Fintype.card F + 1) → F)).weightDistribution i := by
  rw [(narrowSenseBCHSupportIso hF hE hβ 4 i).card_blocks_eq,
    (isPermutationEquivalent_bchCode_four_unitCircleBCHCode hF hE hβ).weightDistribution_eq i]
  exact card_weightSupportBlocks_mul_eq_weightDistribution_unitCircleBCHCode_four
    hF hE hβ hm4 hi_lo hi_hi
end BCHUnitCircle

/-! ### 3. Weight Distribution Formulas for $\mathrm{A}^s\mathrm{MDS}$ and NMDS Codes -/

section WeightFormulas
/-- Weight-distribution formula for an $\mathrm{A}^s\mathrm{MDS}$ code ($s \ge 1$) with an
$\mathrm{A}^{s^\bot}\mathrm{MDS}$ dual, expressing $A_{n - d^\bot + r}$ ($1 \le r \le d^\bot$)
in terms of $A_d, \dots, A_{n - d^\bot}$. -/
theorem weightDistribution_card_sub_hammingMinDist_euclideanDual_add_of_hasSingletonDefect
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {s sDual : ℕ}
    (hC : HasSingletonDefect C s) (hs : 1 ≤ s) (hCperp : HasSingletonDefect C.euclideanDual sDual)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    ((C : Set (ι → F)).weightDistribution
        (Fintype.card ι - (C.euclideanDual : Set (ι → F)).hammingMinDist + r) : ℤ) =
      (∑ j ∈ Finset.Icc (C.euclideanDual : Set (ι → F)).hammingMinDist
          (Fintype.card ι - (C : Set (ι → F)).hammingMinDist),
        (j.choose ((C.euclideanDual : Set (ι → F)).hammingMinDist - r) : ℤ) *
          (∑ i ∈ Finset.Icc (C.euclideanDual : Set (ι → F)).hammingMinDist j,
            (-1 : ℤ) ^ (i - (C.euclideanDual : Set (ι → F)).hammingMinDist + r) *
              ((j - (C.euclideanDual : Set (ι → F)).hammingMinDist + r).choose (j - i) : ℤ)) *
          ((C : Set (ι → F)).weightDistribution (Fintype.card ι - j) : ℤ)) +
      ((Fintype.card ι).choose ((C.euclideanDual : Set (ι → F)).hammingMinDist - r) : ℤ) *
        ∑ i ∈ Finset.range r, (-1 : ℤ) ^ i *
          ((Fintype.card ι - (C.euclideanDual : Set (ι → F)).hammingMinDist + r).choose i : ℤ) *
          ((Fintype.card F : ℤ) ^ (Module.finrank F C -
            (C.euclideanDual : Set (ι → F)).hammingMinDist + r - i) - 1) := by
  have hsDual : 1 ≤ sDual := by_contra fun hlt ↦ by
    have h0 : sDual = 0 := by omega
    have hs0 := (hasSingletonDefect_zero_iff_isMDS C).mpr ((isMDS_iff_isMDS_euclideanDual hC.1
      fun htop ↦ hCperp.1 (htop ▸ Submodule.euclideanDual_top_eq_bot)).mpr
      ((hasSingletonDefect_zero_iff_isMDS C.euclideanDual).mp (h0 ▸ hCperp)))
    rw [hasSingletonDefect_def] at hC hs0; omega
  rw [weightDistribution_card_sub_hammingMinDist_euclideanDual_add hC.1 hCperp.1 hr1 hr]
  congr 1; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [finrank_add_sub_hammingMinDist_euclideanDual_add
    (hCperp.hammingMinDist_le_finrank_dual hsDual) (Finset.mem_range.mp hi).le]

/-- Two $\mathrm{A}^s\mathrm{MDS}$ codes with $\mathrm{A}^{s^\bot}\mathrm{MDS}$ duals sharing
dimension, minimum distance, dual minimum distance, and $A_w$ for $d \le w \le n - d^\bot$ have
identical weight distributions everywhere. -/
theorem weightDistribution_eq_of_eq_on_Icc_of_hasSingletonDefect
    {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    {C₁ C₂ : LinearCode F ι} {s₁ sDual₁ s₂ sDual₂ : ℕ}
    (hC₁ : HasSingletonDefect C₁ s₁) (hC₁p : HasSingletonDefect C₁.euclideanDual sDual₁)
    (hC₂ : HasSingletonDefect C₂ s₂) (hC₂p : HasSingletonDefect C₂.euclideanDual sDual₂)
    (hk : Module.finrank F C₁ = Module.finrank F C₂)
    (hd : (C₁ : Set (ι → F)).hammingMinDist = (C₂ : Set (ι → F)).hammingMinDist)
    (hdperp : (C₁.euclideanDual : Set (ι → F)).hammingMinDist =
      (C₂.euclideanDual : Set (ι → F)).hammingMinDist)
    (hmid : ∀ w ∈ Finset.Icc (C₁ : Set (ι → F)).hammingMinDist
        (Fintype.card ι - (C₁.euclideanDual : Set (ι → F)).hammingMinDist),
      (C₁ : Set (ι → F)).weightDistribution w = (C₂ : Set (ι → F)).weightDistribution w)
    (w : ℕ) : (C₁ : Set (ι → F)).weightDistribution w = (C₂ : Set (ι → F)).weightDistribution w :=
  weightDistribution_eq_of_eq_on_Icc hC₁.1 hC₁p.1 hC₂.1 hC₂p.1 hk hd hdperp hmid w

/-- Dodunekov–Landgev weight-distribution formula for a near MDS code: $A_{n - k + s}$
($1 \le s \le k$) is determined explicitly by $A_{n - k}$. -/
theorem nearMDS_weightDistribution_formula
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : IsNearMDS C) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ Module.finrank F C) :
    ((C : Set (ι → F)).weightDistribution
        (Fintype.card ι - Module.finrank F C + s) : ℤ) =
      ((Fintype.card ι).choose (Module.finrank F C - s) : ℤ) *
        (∑ j ∈ Finset.range s, (-1 : ℤ) ^ j *
          ((Fintype.card ι - Module.finrank F C + s).choose j : ℤ) *
          ((Fintype.card F : ℤ) ^ (s - j) - 1)) +
      (-1 : ℤ) ^ s * ((Module.finrank F C).choose s : ℤ) *
        ((C : Set (ι → F)).weightDistribution (Fintype.card ι - Module.finrank F C) : ℤ) :=
  hC.weightDistribution_card_sub_finrank_add hs1 hs
end WeightFormulas

/-! ### 4. Weight-7 Complementary Designs and Tables 1–2 -/

section ComplementaryDesigns
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
  (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
  {β : rootsOfUnity (Fintype.card F + 1) E}
  (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1))
include hF hE hβ

private lemma eq_complementaryBlocks_seven_of_card (hm4 : 4 ≤ m)
    (hcard : #(weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)) 7) +
      (espUBlocks F (E := E) 7 3).card = (Fintype.card F + 1).choose 7) :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)) 7 =
      (espUBlocks F (E := E) 7 3).complementaryBlocks 7 := by
  classical
  exact Finset.eq_of_subset_of_card_le
    (weightSupportBlocks_unitCircleBCHCode_four_seven_subset hF hE hβ hm4)
    (by rw [Finset.card_complementaryBlocks (fun _ hB ↦ (mem_espUBlocks_iff.mp hB).1),
      card_rootsOfUnity_card_add_one hF hE]; omega)

/-- For even $m$, weight-$5$ codewords of `narrowSenseCyclicBCHCode` support a $3$-$(|F| + 1, 5, 1)$
design. -/
theorem supportsTDesign_bchCode_four_five (hm_even : Even m) :
    SupportsTDesign (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
        Set (Fin (Fintype.card F + 1) → F)) 3 (Fintype.card F + 1) 5 1 := by
  rw [supportsTDesign_def, (iso_weightSupportBlocks_bchCode_four_five hF hE hβ).isTDesign_iff]
  exact (isSteinerSystem_espBlocks_five_two hF hE hm_even).isTDesign

/-- For odd $m \ge 5$, weight-$6$ codewords of `narrowSenseCyclicBCHCode` support a
$4$-$(|F| + 1, 6, (|F| - 8)/2)$ design. -/
theorem supportsTDesign_bchCode_four_six_of_odd (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    SupportsTDesign (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
        Set (Fin (Fintype.card F + 1) → F)) 4 (Fintype.card F + 1) 6
      ((Fintype.card F - 8) / 2) := by
  rw [supportsTDesign_def,
    (iso_weightSupportBlocks_bchCode_four_six_of_odd hF hE hβ hm_odd).isTDesign_iff]
  exact isTDesign_espBlocks_six_three_of_odd hF hE hm_odd hm5

/-- For even $m \ge 6$, weight-$6$ codewords of `narrowSenseCyclicBCHCode` support a
$3$-$(|F| + 1, 6, (|F| - 4)(|F| - 16)/6)$ design. -/
theorem supportsTDesign_bchCode_four_six_of_even (hm_even : Even m) (hm6 : 6 ≤ m) :
    SupportsTDesign (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
        Set (Fin (Fintype.card F + 1) → F)) 3 (Fintype.card F + 1) 6
      ((Fintype.card F - 4) * (Fintype.card F - 16) / 6) := by
  classical
  rw [supportsTDesign_def,
    (iso_weightSupportBlocks_bchCode_four_six_eq_sdiff hF hE hβ).isTDesign_iff]
  exact isTDesign_espBlocks_six_three_sdiff_espZeroSixBlocks hF hE hm_even hm6

/-- For odd $m \ge 5$, the weight-$7$ support blocks of `unitCircleBCHCode hF hE hβ 4` coincide
with the complementary $7$-blocks of $\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$. -/
theorem weightSupportBlocks_unitCircleBCHCode_four_seven_of_odd (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 7 =
      (espUBlocks F (E := E) 7 3).complementaryBlocks 7 := by
  classical
  let SCu : Set (USet F E → F) := unitCircleBCHCode hF hE hβ 4
  have hq32 := card_pow_two_of_le hF hm5; have hm4 : 4 ≤ m := by omega
  have hdl := (isNearMDS_unitCircleBCHCode_four hF hE hβ hm4
    hm_odd).weightDistribution_card_sub_finrank_add_one
  rw [card_rootsOfUnity_card_add_one hF hE, finrank_unitCircleBCHCode_four hF hE hm4 hβ,
    show Fintype.card F + 1 - (Fintype.card F - 5) = 6 by omega,
    show Fintype.card F - 5 - 1 = Fintype.card F + 1 - 7 by omega,
    Nat.choose_symm (by omega : 7 ≤ Fintype.card F + 1)] at hdl
  have h6 : (if Odd m then 6 else 5) ≤ 6 := by simp [hm_odd]
  have hA6 := card_weightSupportBlocks_mul_eq_weightDistribution_unitCircleBCHCode_four
    hF hE hβ hm4 h6 (by decide)
  have hA7 := card_weightSupportBlocks_mul_eq_weightDistribution_unitCircleBCHCode_four
    hF hE hβ hm4 (h6.trans (by decide)) le_rfl
  rw [weightSupportBlocks_unitCircleBCHCode_four_six_of_odd hF hE hβ hm_odd] at hA6
  have hcancel := cancel_q_sub_one (by omega : 2 ≤ Fintype.card F) (show
      (#(weightSupportBlocks SCu 7) : ℤ) * ((Fintype.card F : ℤ) - 1) =
        (((Fintype.card F + 1).choose 7 : ℤ) -
          (((Fintype.card F - 5) * #(espBlocks F (E := E) 6 3) : ℕ) : ℤ)) *
        ((Fintype.card F : ℤ) - 1) by
    zify [show 1 ≤ Fintype.card F by omega, show 5 ≤ Fintype.card F by omega] at hA6 hA7 hdl ⊢
    dsimp only [SCu]; rw [hA7, hdl, ← hA6]; ring)
  have hmul6 := (isTDesign_espBlocks_six_three_of_odd hF hE hm_odd hm5).card_mul_choose_eq
  rw [show Nat.choose 6 4 = 15 by decide] at hmul6
  have h2dvd : 2 * ((Fintype.card F - 8) / 2) = Fintype.card F - 8 := by
    have := hF ▸ dvd_pow_self 2 (by omega : m ≠ 0); omega
  have hu7 : (espUBlocks F (E := E) 7 3).card =
      (Fintype.card F - 5) * #(espBlocks F (E := E) 6 3) := by
    rw [card_espUBlocks_seven_three_of_odd hF hE hm_odd hm5, ← h2dvd,
      show (Fintype.card F - 5) * (2 * ((Fintype.card F - 8) / 2)) * (Fintype.card F + 1).choose 4
        = 2 * (Fintype.card F - 5) * (((Fintype.card F - 8) / 2) *
          (Fintype.card F + 1).choose 4) by ring, ← hmul6]
    exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
  exact eq_complementaryBlocks_seven_of_card hF hE hβ hm4 (hu7.symm ▸ hcancel)

/-- For odd $m \ge 5$, the weight-$7$ support blocks of `narrowSenseCyclicBCHCode` are isomorphic
to the complementary $7$-blocks of $\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$. -/
noncomputable def iso_weightSupportBlocks_bchCode_four_seven_of_odd (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    SteinerTriple.Iso (weightSupportBlocks (narrowSenseCyclicBCHCode F (Fintype.card F + 1)
      (((β : Eˣ) : E)) 4 : Set (Fin (Fintype.card F + 1) → F)) 7)
      ((espUBlocks F (E := E) 7 3).complementaryBlocks 7) :=
  (weightSupportBlocks_unitCircleBCHCode_four_seven_of_odd hF hE hβ hm_odd hm5) ▸
    narrowSenseBCHSupportIso hF hE hβ 4 7

/-- For odd $m \ge 5$, weight-$7$ codewords of `narrowSenseCyclicBCHCode` support a
$4$-$(|F| + 1, 7, \binom{|F| - 3}{3} - 7(|F| - 5)(|F| - 8)/6)$ design. -/
theorem supportsTDesign_bchCode_four_seven_of_odd (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    SupportsTDesign (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
        Set (Fin (Fintype.card F + 1) → F)) 4 (Fintype.card F + 1) 7
      ((Fintype.card F - 3).choose 3 - 7 * (Fintype.card F - 5) * (Fintype.card F - 8) / 6) := by
  have hq32 := card_pow_two_of_le hF hm5
  have hlt : 7 * (Fintype.card F - 8) * (Fintype.card F - 5) / 6 <
      (Fintype.card F + 1 - 4).choose (7 - 4) := by
    rw [show Fintype.card F + 1 - 4 = Fintype.card F - 3 by omega, show 7 - 4 = 3 by rfl]
    have hd := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card F - 3) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.reduceAdd, Nat.sub_zero, mul_one] at hd
    rw [show Fintype.card F - 3 - 1 = Fintype.card F - 4 by omega,
      show Fintype.card F - 3 - 2 = Fintype.card F - 5 by omega] at hd
    have hdiv := Nat.div_mul_le_self (7 * (Fintype.card F - 8) * (Fintype.card F - 5)) 6
    zify [show 8 ≤ Fintype.card F by omega, show 3 ≤ Fintype.card F by omega,
      show 4 ≤ Fintype.card F by omega, show 5 ≤ Fintype.card F by omega] at hd hdiv ⊢; nlinarith
  have hcomp := (isTDesign_espUBlocks_seven_three_of_odd hF hE hm_odd hm5).complementaryBlocks hlt
  rw [show Fintype.card F + 1 - 4 = Fintype.card F - 3 by omega, show 7 - 4 = 3 by rfl,
    mul_assoc 7, mul_comm (Fintype.card F - 8), ← mul_assoc 7] at hcomp
  rwa [supportsTDesign_def,
    (iso_weightSupportBlocks_bchCode_four_seven_of_odd hF hE hβ hm_odd hm5).isTDesign_iff]

/-- For even $m \ge 4$, the weight-$7$ support blocks of `unitCircleBCHCode hF hE hβ 4` coincide
with the complementary $7$-blocks of $\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$. -/
theorem weightSupportBlocks_unitCircleBCHCode_four_seven_of_even (hm_even : Even m) (hm4 : 4 ≤ m) :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 7 =
      (espUBlocks F (E := E) 7 3).complementaryBlocks 7 := by
  classical
  let SCu : Set (USet F E → F) := unitCircleBCHCode hF hE hβ 4
  have hq16 := card_pow_two_of_le hF hm4
  have hCu_ne : unitCircleBCHCode hF hE hβ 4 ≠ ⊥ := fun h ↦ by
    have := finrank_unitCircleBCHCode_four hF hE hm4 hβ; rw [h, finrank_bot] at this; omega
  have hCuDual_ne : (unitCircleBCHCode hF hE hβ 4).euclideanDual ≠ ⊥ := fun h ↦ by
    have := finrank_euclideanDual_unitCircleBCHCode_four hF hE hβ hm4
    rw [h, finrank_bot] at this; omega
  have hfw := weightDistribution_card_sub_dualMinDist_add_one hCu_ne hCuDual_ne
  have hIcc : Finset.Icc (Fintype.card F - 5) (Fintype.card F + 1 - 5) =
      {Fintype.card F - 5, Fintype.card F - 4} := by ext x; simp; omega
  rw [card_rootsOfUnity_card_add_one hF hE, finrank_unitCircleBCHCode_four hF hE hm4 hβ,
    hammingMinDist_unitCircleBCHCode_four_of_even hF hE hβ hm4 hm_even,
    hammingMinDist_euclideanDual_unitCircleBCHCode_four hF hE hβ hm4,
    show Fintype.card F + 1 - (Fintype.card F - 5) + 1 = 7 by omega,
    show Fintype.card F - 5 + 1 - (Fintype.card F - 5) = 1 by omega, hIcc,
    Finset.sum_pair (by omega : Fintype.card F - 5 ≠ Fintype.card F - 4),
    ← Nat.choose_symm (by omega : Fintype.card F - 5 - 1 ≤ Fintype.card F + 1),
    ← Nat.choose_symm (by omega : Fintype.card F - 5 - 1 ≤ Fintype.card F - 5),
    ← Nat.choose_symm (by omega : Fintype.card F - 5 - 1 ≤ Fintype.card F - 4),
    show Fintype.card F + 1 - (Fintype.card F - 5 - 1) = 7 by omega,
    show Fintype.card F - 5 - (Fintype.card F - 5 - 1) = 1 by omega,
    show Fintype.card F - 4 - (Fintype.card F - 5 - 1) = 2 by omega, Nat.choose_one_right,
    show Fintype.card F + 1 - (Fintype.card F - 5) = 6 by omega,
    show Fintype.card F + 1 - (Fintype.card F - 4) = 5 by omega] at hfw
  have h5 : (if Odd m then 6 else 5) ≤ 5 := by simp [Nat.not_odd_iff_even.mpr hm_even]
  have hA (i : ℕ) (hi5 : 5 ≤ i) (hi7 : i ≤ 7) :=
    card_weightSupportBlocks_mul_eq_weightDistribution_unitCircleBCHCode_four
      hF hE hβ hm4 (h5.trans hi5) hi7
  have hA5 := hA 5 le_rfl (by decide); have hA6 := hA 6 (by decide) (by decide)
  have hA7 := hA 7 (by decide) le_rfl
  rw [weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks] at hA5
  rw [weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff] at hA6
  have hcancel := cancel_q_sub_one (by omega : 2 ≤ Fintype.card F) (show
      (#(weightSupportBlocks SCu 7) : ℤ) * ((Fintype.card F : ℤ) - 1) =
        (((Fintype.card F + 1).choose 7 : ℤ) - (((Fintype.card F - 5) *
          #(espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E) +
          (Fintype.card F - 4).choose 2 * #(espBlocks F (E := E) 5 2) : ℕ) : ℤ)) *
        ((Fintype.card F : ℤ) - 1) by
    zify [show 1 ≤ Fintype.card F by omega, show 5 ≤ Fintype.card F by omega] at hA5 hA6 hA7 hfw ⊢
    dsimp only [SCu]; rw [hA7, hfw, ← hA5, ← hA6]; ring)
  obtain ⟨a, ha⟩ := even_two_pow_sub_four_eq_twelve_mul hF hm_even hm4
  have hSt := (isSteinerSystem_espBlocks_five_two hF hE hm_even).isTDesign.card_mul_choose_eq
  rw [show Nat.choose 5 3 = 10 by decide, one_mul] at hSt
  have hch2 : (Fintype.card F - 4).choose 2 = 6 * (a + 1) * (Fintype.card F - 5) := by
    rw [Nat.choose_two_right, ha, show 12 * (a + 1) - 1 = Fintype.card F - 5 by omega]
    exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
  have h6sdiff : #(espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E) =
      12 * a * (a + 1) * #(espBlocks F (E := E) 5 2) := by
    rw [card_espBlocks_six_three_sdiff_espZeroSixBlocks hF hE hm_even hm4, ha,
      show Fintype.card F - 16 = 12 * a by omega, ← hSt]
    exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
  have hu7 : (espUBlocks F (E := E) 7 3).card = (Fintype.card F - 5) *
      #(espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E) +
        (Fintype.card F - 4).choose 2 * #(espBlocks F (E := E) 5 2) := by
    rw [h6sdiff, hch2, card_espUBlocks_seven_three_of_even hF hE hm_even hm4, ha,
      show Fintype.card F - 10 = 6 * (2 * a + 1) by omega, ← hSt]
    exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
  exact eq_complementaryBlocks_seven_of_card hF hE hβ hm4 (hu7.symm ▸ hcancel)

/-- For even $m \ge 4$, the weight-$7$ support blocks of `narrowSenseCyclicBCHCode` are isomorphic
to the complementary $7$-blocks of $\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$. -/
noncomputable def iso_weightSupportBlocks_bchCode_four_seven_of_even
    (hm_even : Even m) (hm4 : 4 ≤ m) :
    SteinerTriple.Iso (weightSupportBlocks (narrowSenseCyclicBCHCode F (Fintype.card F + 1)
      (((β : Eˣ) : E)) 4 : Set (Fin (Fintype.card F + 1) → F)) 7)
      ((espUBlocks F (E := E) 7 3).complementaryBlocks 7) :=
  (weightSupportBlocks_unitCircleBCHCode_four_seven_of_even hF hE hβ hm_even hm4) ▸
    narrowSenseBCHSupportIso hF hE hβ 4 7

/-- For even $m \ge 4$, weight-$7$ codewords of `narrowSenseCyclicBCHCode` support a
$3$-$(|F| + 1, 7, \binom{|F| - 2}{4} - 7(|F| - 4)(|F| - 5)(|F| - 10)/24)$ design. -/
theorem supportsTDesign_bchCode_four_seven_of_even (hm_even : Even m) (hm4 : 4 ≤ m) :
    SupportsTDesign (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
        Set (Fin (Fintype.card F + 1) → F)) 3 (Fintype.card F + 1) 7
      ((Fintype.card F - 2).choose 4 -
        7 * (Fintype.card F - 4) * (Fintype.card F - 5) * (Fintype.card F - 10) / 24) := by
  have hq16 := card_pow_two_of_le hF hm4
  have hlt : 7 * (Fintype.card F - 4) * (Fintype.card F - 5) * (Fintype.card F - 10) / 24 <
      (Fintype.card F + 1 - 3).choose (7 - 3) := by
    rw [show Fintype.card F + 1 - 3 = Fintype.card F - 2 by omega, show 7 - 3 = 4 by rfl]
    have hd := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card F - 2) 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.reduceAdd, Nat.sub_zero, mul_one] at hd
    rw [show Fintype.card F - 2 - 1 = Fintype.card F - 3 by omega,
      show Fintype.card F - 2 - 2 = Fintype.card F - 4 by omega,
      show Fintype.card F - 2 - 3 = Fintype.card F - 5 by omega] at hd
    have hdiv := Nat.div_mul_le_self
      (7 * (Fintype.card F - 4) * (Fintype.card F - 5) * (Fintype.card F - 10)) 24
    have h23 : 7 * (Fintype.card F - 10) < (Fintype.card F - 2) * (Fintype.card F - 3) := by
      zify [show 10 ≤ Fintype.card F by omega, show 2 ≤ Fintype.card F by omega,
        show 3 ≤ Fintype.card F by omega]; nlinarith
    nlinarith [hd, hdiv, Nat.mul_lt_mul_of_pos_right h23
      (Nat.mul_pos (by omega) (by omega) : 0 < (Fintype.card F - 4) * (Fintype.card F - 5))]
  have hcomp := (isTDesign_espUBlocks_seven_three_of_even hF hE hm_even hm4).complementaryBlocks hlt
  rw [show Fintype.card F + 1 - 3 = Fintype.card F - 2 by omega, show 7 - 3 = 4 by rfl] at hcomp
  rwa [supportsTDesign_def,
    (iso_weightSupportBlocks_bchCode_four_seven_of_even hF hE hβ hm_even hm4).isTDesign_iff]

end ComplementaryDesigns

/-! ### 5. Concrete Examples ($q = 64$ and $q = 32$) -/

section ConcreteExamples
private lemma hammingNorm_add_card_zeroSet {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] (x : USet F E → F) :
    hammingNorm x + #(zeroSet x) = Fintype.card (USet F E) := by
  have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (USet F E)))
    (fun u ↦ x u ≠ 0)
  rwa [show (Finset.univ.filter fun u ↦ ¬ x u ≠ 0) = zeroSet x by ext u; simp,
    Finset.card_univ] at hp

private lemma bch_weight_of_blocks {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1)) (hm4 : 4 ≤ m)
    (i b w : ℕ) (hi_lo : (if Odd m then 6 else 5) ≤ i) (hi_hi : i ≤ 7)
    (hb : #(weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)) i) = b)
    (hw : b * (Fintype.card F - 1) = w) :
    (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
      Set (Fin (Fintype.card F + 1) → F)).weightDistribution i = w := by
  have hm := card_weightSupportBlocks_mul_eq_weightDistribution_bchCode_four
    hF hE hβ hm4 hi_lo hi_hi
  rw [(narrowSenseBCHSupportIso hF hE hβ 4 i).card_blocks_eq, hb, hw] at hm; exact hm.symm

/-- When $|F| = 64$ and $|E| = 64^2$, `narrowSenseCyclicBCHCode F 65 β 4` is a $[65, 59, 5]$ code
with $A_5 = 275184$, $A_6 = 66044160$, $A_7 = 39476324160$, $A_8 = 18256982332680$,
$A_9 = 7271676138046320$, $A_{10} = 2565751348965796992$, supporting $3$-$(65, 5, 1)$,
$3$-$(65, 6, 480)$, and $3$-$(65, 7, 502090)$ designs. -/
theorem example_bchCode_four_m_eq_six {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E]
    (hF : Fintype.card F = 2 ^ 6) (hE : Fintype.card E = (2 ^ 6) ^ 2)
    {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1)) :
    let C := narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4
    Fintype.card (Fin (Fintype.card F + 1)) = 65 ∧
      Module.finrank F C = 59 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = 5 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 5 = 275184 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 6 = 66044160 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 7 = 39476324160 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 8 = 18256982332680 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 9 = 7271676138046320 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 10 = 2565751348965796992 ∧
      SupportsTDesign (C : Set (Fin (Fintype.card F + 1) → F)) 3 65 5 1 ∧
      SupportsTDesign (C : Set (Fin (Fintype.card F + 1) → F)) 3 65 6 480 ∧
      SupportsTDesign (C : Set (Fin (Fintype.card F + 1) → F)) 3 65 7 502090 := by
  classical
  dsimp only; have hm_even : Even 6 := ⟨3, rfl⟩
  have hq64 : Fintype.card F = 64 := by rw [hF]; decide
  have hqz : (Fintype.card F : ℤ) = 64 := by exact_mod_cast hq64
  let C := narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4
  let SC : Set (Fin (Fintype.card F + 1) → F) := C
  have hlen : Fintype.card (Fin (Fintype.card F + 1)) = 65 := by rw [Fintype.card_fin, hq64]
  have hdim : Module.finrank F C = 59 := by
    rw [finrank_narrowSenseBCHCode_four hF hE (by decide) hβ, hq64]
  have hmin := hammingMinDist_narrowSenseBCHCode_four_of_even hF hE hβ (by decide) hm_even
  have hdual : (C.euclideanDual : Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = 59 := by
    rw [hammingMinDist_euclideanDual_narrowSenseBCHCode_four hF hE hβ (by decide), hq64]
  have hC_ne : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have hCdual_ne : C.euclideanDual ≠ ⊥ := fun h ↦ by
    have := finrank_euclideanDual_narrowSenseBCHCode_four hF hE hβ (by decide)
    rw [h, finrank_bot] at this; omega
  have hA5 : SC.weightDistribution 5 = 275184 :=
    bch_weight_of_blocks hF hE hβ (by decide) 5 4368 275184 (by decide) (by decide) (by
      rw [weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks,
        (isSteinerSystem_espBlocks_five_two hF hE hm_even).isTDesign.card_blocks_eq (by decide),
        hq64, chDF]; decide) (by rw [hq64])
  have hA6 : SC.weightDistribution 6 = 66044160 :=
    bch_weight_of_blocks hF hE hβ (by decide) 6 1048320 66044160 (by decide) (by decide) (by
      rw [weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff,
        card_espBlocks_six_three_sdiff_espZeroSixBlocks hF hE hm_even (by decide), hq64, chDF]
      decide) (by rw [hq64])
  have hIcc : Finset.Icc 59 60 = {59, 60} := by decide
  have hfw (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 4) {v : ℕ} (hv :
      ((Nat.choose 59 r : ℤ) * (-1 : ℤ) ^ r * 66044160 + (Nat.choose 60 (r + 1) : ℤ) *
        ((-1 : ℤ) ^ r * ((r + 1 : ℕ) : ℤ) + (-1 : ℤ) ^ (r + 1)) * 275184) +
      (Nat.choose 65 (6 + r) : ℤ) * ∑ i ∈ Finset.range r, (-1 : ℤ) ^ i *
        ((6 + r).choose i : ℤ) * ((64 : ℤ) ^ (r - i) - 1) = v) :
      SC.weightDistribution (6 + r) = v := by
    have h := weightDistribution_card_sub_hammingMinDist_euclideanDual_add
      hC_ne hCdual_ne hr1 (hdual ▸ by omega : r ≤ _)
    rw [hlen, hdual, hdim, hmin, hqz, show 65 - 59 + r = 6 + r by rfl, show 65 - 5 = 60 by rfl,
      hIcc, Finset.sum_pair (by decide : (59 : ℕ) ≠ 60), Finset.Icc_self, Finset.sum_singleton,
      hIcc, Finset.sum_pair (by decide : (59 : ℕ) ≠ 60), ← Nat.choose_symm (by omega : 59 - r ≤ 59),
      ← Nat.choose_symm (by omega : 59 - r ≤ 60), ← Nat.choose_symm (by omega : 59 - r ≤ 65),
      show 59 - (59 - r) = r by omega, show 60 - (59 - r) = r + 1 by omega,
      show 65 - (59 - r) = 6 + r by omega] at h
    simp only [Nat.sub_self, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one,
      show 60 - 59 + r = r + 1 by omega, show 60 - 59 = 1 by rfl, Nat.choose_one_right,
      show 65 - 59 = 6 by rfl, show 65 - 60 = 5 by rfl, Nat.add_sub_add_left] at h
    change (SC.weightDistribution (6 + r) : ℤ) = _ at h
    rw [show (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 6 = 66044160 from hA6,
      show (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 5 = 275184 from hA5] at h
    exact Nat.cast_injective <| by rw [h, ← hv]; push_cast; ring
  refine ⟨hlen, hdim, hmin, hA5, hA6, hfw 1 (by decide) (by decide) ?_,
    hfw 2 (by decide) (by decide) ?_, hfw 3 (by decide) (by decide) ?_,
    hfw 4 (by decide) (by decide) ?_,
    supportsTDesign_congr_params (supportsTDesign_bchCode_four_five hF hE hβ hm_even)
      (by omega) rfl,
    supportsTDesign_congr_params (supportsTDesign_bchCode_four_six_of_even hF hE hβ hm_even
      (by decide)) (by omega) (by rw [hq64]),
    supportsTDesign_congr_params (supportsTDesign_bchCode_four_seven_of_even hF hE hβ hm_even
      (by decide)) (by omega) (by rw [hq64, chDF]; decide)⟩ <;>
  · simp only [chDF, Finset.sum_range_succ, Finset.sum_range_zero]; decide

/-- When $|F| = 32$ and $|E| = 32^2$, `narrowSenseCyclicBCHCode F 33 β 4` is a $[33, 27, 6]$ code
with $A_6 = 1014816$, $A_7 = 105033456$, $A_8 = 11116421316$, $A_9 = 948713422800$,
$A_{10} = 70662246969600$, supporting $4$-$(33, 6, 12)$ and $4$-$(33, 7, 2898)$ designs. -/
theorem example_bchCode_four_m_eq_five {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E]
    (hF : Fintype.card F = 2 ^ 5) (hE : Fintype.card E = (2 ^ 5) ^ 2)
    {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1)) :
    let C := narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4
    Fintype.card (Fin (Fintype.card F + 1)) = 33 ∧
      Module.finrank F C = 27 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = 6 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 6 = 1014816 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 7 = 105033456 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 8 = 11116421316 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 9 = 948713422800 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).weightDistribution 10 = 70662246969600 ∧
      SupportsTDesign (C : Set (Fin (Fintype.card F + 1) → F)) 4 33 6 12 ∧
      SupportsTDesign (C : Set (Fin (Fintype.card F + 1) → F)) 4 33 7 2898 := by
  dsimp only; have hm_odd : Odd 5 := ⟨2, rfl⟩
  have hq32 : Fintype.card F = 32 := by rw [hF]; decide
  have hqz : (Fintype.card F : ℤ) = 32 := by exact_mod_cast hq32
  let C := narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4
  let SC : Set (Fin (Fintype.card F + 1) → F) := C
  have hlen : Fintype.card (Fin (Fintype.card F + 1)) = 33 := by rw [Fintype.card_fin, hq32]
  have hdim : Module.finrank F C = 27 := by
    rw [finrank_narrowSenseBCHCode_four hF hE (by decide) hβ, hq32]
  have hmin := hammingMinDist_narrowSenseBCHCode_four_of_odd hF hE hβ (by decide) hm_odd
  have hNMDS := isNearMDS_narrowSenseBCHCode_four hF hE hβ (by decide) hm_odd
  have hA6 := bch_weight_of_blocks hF hE hβ (by decide) 6 32736 1014816 (by simp [hm_odd])
    (by decide)
    (by rw [weightSupportBlocks_unitCircleBCHCode_four_six_of_odd hF hE hβ hm_odd,
      (isTDesign_espBlocks_six_three_of_odd hF hE hm_odd le_rfl).card_blocks_eq (by decide),
      hq32, chDF]; decide) (by rw [hq32])
  have hdl (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ 4) {v : ℕ} (hv :
      (Nat.choose 33 (6 + s) : ℤ) * (∑ j ∈ Finset.range s, (-1 : ℤ) ^ j *
        ((6 + s).choose j : ℤ) * ((32 : ℤ) ^ (s - j) - 1)) +
        (-1 : ℤ) ^ s * (Nat.choose 27 s : ℤ) * 1014816 = v) :
      SC.weightDistribution (6 + s) = v := by
    have h := hNMDS.weightDistribution_card_sub_finrank_add hs1 (hdim ▸ by omega)
    rw [hlen, hdim, hqz, hA6, show 33 - 27 = 6 by rfl, show 27 - s = 33 - (6 + s) by omega,
      Nat.choose_symm (by omega : 6 + s ≤ 33)] at h
    exact Nat.cast_injective <| h.trans hv
  refine ⟨hlen, hdim, hmin, hA6, hdl 1 (by decide) (by decide) ?_,
    hdl 2 (by decide) (by decide) ?_, hdl 3 (by decide) (by decide) ?_,
    hdl 4 (by decide) (by decide) ?_,
    supportsTDesign_congr_params (supportsTDesign_bchCode_four_six_of_odd hF hE hβ hm_odd le_rfl)
      (by omega) (by rw [hq32]),
    supportsTDesign_congr_params (supportsTDesign_bchCode_four_seven_of_odd hF hE hβ hm_odd le_rfl)
      (by omega) (by rw [hq32, chDF]; decide)⟩ <;>
  · simp only [chDF, Finset.sum_range_succ, Finset.sum_range_zero]; decide

/-- For odd $m \ge 5$, the trace code `traceCode F (cyclicCode123 F E)` is Near MDS. -/
theorem isNearMDS_traceCode_cyclicCode123 {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    IsNearMDS (traceCode F (cyclicCode123 F E)) := by
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_card_add_one hF hE
  rw [← euclideanDual_unitCircleBCHCode_four_eq_traceCode hF hE hβ]
  exact (isNearMDS_unitCircleBCHCode_four hF hE hβ (by omega) hm_odd).euclideanDual

/-- When $|F| = 32$ and $|E| = 32^2$, `traceCode F (cyclicCode123 F E)` has nonzero weight
counts $A_{27} = 1014816$, $A_{28} = 1268520$, $A_{29} = 20296320$, $A_{30} = 64609952$,
$A_{31} = 210132384$, $A_{32} = 399584823$, and $A_{33} = 376835008$. -/
theorem example_traceCode123_weights_m_eq_five {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hF : Fintype.card F = 2 ^ 5) (hE : Fintype.card E = (2 ^ 5) ^ 2) :
    let C : Set (rootsOfUnity (Fintype.card F + 1) E → F) := traceCode F (cyclicCode123 F E)
    C.weightDistribution 27 = 1014816 ∧
      C.weightDistribution 28 = 1268520 ∧
      C.weightDistribution 29 = 20296320 ∧
      C.weightDistribution 30 = 64609952 ∧
      C.weightDistribution 31 = 210132384 ∧
      C.weightDistribution 32 = 399584823 ∧
      C.weightDistribution 33 = 376835008 := by
  classical
  dsimp only; have hm_odd : Odd 5 := ⟨2, rfl⟩
  have hq32 : Fintype.card F = 32 := by rw [hF]; decide
  have hqz : (Fintype.card F : ℤ) = 32 := by exact_mod_cast hq32
  have hlen : Fintype.card (USet F E) = 33 := by rw [card_rootsOfUnity_card_add_one hF hE, hq32]
  have hdim : Module.finrank F (traceCode F (cyclicCode123 F E)) = 6 :=
    finrank_traceCode_cyclicCode123 hF hE (by decide)
  have hNMDS := isNearMDS_traceCode_cyclicCode123 hF hE hm_odd le_rfl
  let SC : Set (USet F E → F) := traceCode F (cyclicCode123 F E)
  let Fnz : Finset F := (Finset.univ : Finset F).erase 0
  let φ : Finset (USet F E) × F → (USet F E → F) := fun p ↦
    let s := charTwoSqrt123 (espEval 6 p.1)
    traceWord123 F (algebraMap F E p.2 * espEval 2 p.1 / s)
      (algebraMap F E p.2 * espEval 1 p.1 / s) (algebraMap F E p.2 / s)
  have hmem {B : Finset (USet F E)} {τ : F} (hp : (B, τ) ∈ espBlocks F 6 3 ×ˢ Fnz) :
      B ∈ espBlocks F (E := E) 6 3 ∧ τ ≠ 0 := by
    rcases Finset.mem_product.mp hp with ⟨hB, hτ⟩; exact ⟨hB, (Finset.mem_erase.mp hτ).1⟩
  have hFnz : Fnz.card = 31 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq32]
  have hbij : ((espBlocks F (E := E) 6 3) ×ˢ Fnz).card =
      ((Set.toFinite SC).toFinset.filter fun x ↦ hammingNorm x = 27).card := by
    refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
    · rintro ⟨B, τ⟩ hp; obtain ⟨hB, hτ0⟩ := hmem hp
      have hp' := hammingNorm_add_card_zeroSet (φ (B, τ))
      rw [zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hB hτ0,
        (mem_espBlocks_iff.mp hB).1, hlen] at hp'
      exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        ((mem_traceCode_cyclicCode123_iff hF hE).mpr ⟨_, _, _, rfl⟩), by omega⟩
    · rintro ⟨B₁, τ₁⟩ hp₁ ⟨B₂, τ₂⟩ hp₂ heq
      obtain ⟨hB₁, hτ₁⟩ := hmem hp₁; obtain ⟨hB₂, hτ₂⟩ := hmem hp₂
      have hB₁₂ : B₁ = B₂ := (zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hB₁ hτ₁).symm.trans
        ((congrArg zeroSet heq).trans (zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hB₂ hτ₂))
      subst hB₁₂; let s := charTwoSqrt123 (espEval 6 B₁)
      have hs0 := charTwoSqrt123_ne_zero hE
        ((mem_espBlocks_iff.mp hB₁).1 ▸ espEval_card_ne_zero B₁)
      have hsub : traceWord123 F (algebraMap F E (τ₁ - τ₂) * espEval 2 B₁ / s)
          (algebraMap F E (τ₁ - τ₂) * espEval 1 B₁ / s) (algebraMap F E (τ₁ - τ₂) / s) = 0 :=
        funext fun u ↦ by
          have hu := congrFun heq u; simp only [φ, traceWord123_apply, Pi.zero_apply] at hu ⊢
          rw [← sub_eq_zero, ← map_sub] at hu; convert hu using 2; simp only [map_sub]; ring
      have hc : algebraMap F E (τ₁ - τ₂) / s = 0 := by_contra fun hne ↦
        traceWord123_ne_zero hF hE (by decide) (fun h ↦ hne (congrArg (·.2.2) h)) hsub
      exact Prod.ext rfl (sub_eq_zero.mp ((map_eq_zero (algebraMap F E)).mp
        (by have := congrArg (· * s) hc; rwa [div_mul_cancel₀ _ hs0, zero_mul] at this)))
    · intro x hx; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨a, b, c, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hx.1
      have hne : (a, b, c) ≠ (0, 0, 0) := by
        rintro ⟨rfl, rfl, rfl⟩; have hwt := hx.2
        rw [show traceWord123 F (0 : E) 0 0 = 0 from funext fun _ ↦ by simp [traceWord123_apply],
          hammingNorm_zero] at hwt; omega
      have hp := hammingNorm_add_card_zeroSet (traceWord123 F a b c); rw [hlen, hx.2] at hp
      obtain ⟨B, hB, τ, hτ0, ha, hb, hc'⟩ :=
        (card_zeroSet_traceWord123_eq_six_iff hF hE hne).mp (by omega)
      exact ⟨(B, τ), Finset.mem_product.mpr ⟨hB, Finset.mem_erase.mpr ⟨hτ0, Finset.mem_univ _⟩⟩,
        by dsimp only [φ]; rw [← ha, ← hb, ← hc']⟩
  have hA27 : SC.weightDistribution 27 = 1014816 := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _), ← hbij, Finset.card_product, hFnz,
      (isTDesign_espBlocks_six_three_of_odd hF hE hm_odd le_rfl).card_blocks_eq (by decide),
      hq32, chDF]; decide
  have hdl (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ 6) {v : ℕ} (hv :
      (Nat.choose 33 (6 - s) : ℤ) * (∑ j ∈ Finset.range s, (-1 : ℤ) ^ j *
        ((27 + s).choose j : ℤ) * ((32 : ℤ) ^ (s - j) - 1)) +
        (-1 : ℤ) ^ s * (Nat.choose 6 s : ℤ) * 1014816 = v) :
      SC.weightDistribution (27 + s) = v := by
    have h := hNMDS.weightDistribution_card_sub_finrank_add hs1 (hdim ▸ hs)
    dsimp only [SC] at hA27; rw [hlen, hdim, hqz, hA27, show 33 - 6 = 27 by rfl] at h
    exact Nat.cast_injective <| h.trans hv
  refine ⟨hA27, hdl 1 (by decide) (by decide) ?_, hdl 2 (by decide) (by decide) ?_,
    hdl 3 (by decide) (by decide) ?_, hdl 4 (by decide) (by decide) ?_,
    hdl 5 (by decide) (by decide) ?_, hdl 6 (by decide) (by decide) ?_⟩ <;>
  · simp only [chDF, Finset.sum_range_succ, Finset.sum_range_zero]; decide

end ConcreteExamples

end Papers.arxiv_2106_10903
