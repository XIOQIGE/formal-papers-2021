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

public import Papers.arxiv_2106_10903.EspSteiner
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section 2 Designs, Block Intersections, Erratum 1, and $u$-Variants (`arXiv:2106.10903`, §2)

Formalizes Lemmas 2.4–2.8, Corollaries 2.6–2.7, Erratum 1, Theorems 2.9–2.10 (lines 235–311).

## Formalization Notes
* **Erratum 1 (`Lemma 2.8`, line 287)**: At $m = 4$ ($q = 16$), $\lambda = 0$ and
  $\mathcal{B}_{\sigma_{6,3}, 17} \setminus \mathcal{B}^0_{\sigma_{6,3}, 17} = \emptyset$, failing
  `Finset.IsTDesign` ($0 < \lambda$); the $3$-design claim holds for even $m \ge 6$.
-/

public section
namespace Papers.arxiv_2106_10903
open Finset

private abbrev USet (F E : Type*) [Fintype F] [CommMonoid E] :=
  rootsOfUnity (Fintype.card F + 1) E

section SectionTwoHelpers
private lemma card_sdiff_eq_sub {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (S : Finset (USet F E)) :
    (univ \ S).card = Fintype.card F + 1 - S.card := by
  rw [card_sdiff_of_subset (subset_univ S), card_univ, card_rootsOfUnity_card_add_one hF hE]
private lemma card_ge_two_pow_of_le {F : Type*} [Fintype F] {m k : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hk : k ≤ m) :
    2 ^ k ≤ Fintype.card F := hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
private lemma six_dvd_card_sub_four {F : Type*} [Fintype F] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hm : Even m) (hm2 : 2 ≤ m) : 6 ∣ Fintype.card F - 4 := by
  have h4 : 4 ≤ Fintype.card F := by simpa using card_ge_two_pow_of_le hF hm2
  obtain ⟨k, rfl⟩ := hm; have hmod : 2 ^ (k + k) % 3 = 1 := by
    simpa [← two_mul, pow_mul, Nat.ModEq] using Nat.ModEq.pow k (by decide : 4 ≡ 1 [MOD 3])
  have h2 : 2 ∣ Fintype.card F := hF ▸ dvd_pow_self 2 (by omega); omega
private lemma diff_card_one_elim {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) (hc : B.card = A.card + 1) : ∃ x, x ∉ A ∧ B = insert x A := by
  obtain ⟨x, hx⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hAB, hc]; omega)
  exact ⟨x, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2, by
    rw [← sdiff_union_of_subset hAB, hx, singleton_union]⟩
private lemma diff_card_two_elim {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B)
    (hc : B.card = A.card + 2) : ∃ u v, u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ B = insert v (insert u A) := by
  obtain ⟨u, v, huv, h⟩ := card_eq_two.mp (by rw [card_sdiff_of_subset hAB, hc]; omega)
  exact ⟨u, v, huv, (mem_sdiff.mp (h ▸ mem_insert_self u {v})).2,
    (mem_sdiff.mp (h ▸ mem_insert_of_mem (mem_singleton_self v))).2, by
    rw [← sdiff_union_of_subset hAB, h, insert_union, singleton_union, insert_comm]⟩
private lemma card_biUnion_pair_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion fun a ↦ (f a).image fun b ↦ (a, b)).card = ∑ a ∈ s, (f a).card := by
  rw [card_biUnion]
  · exact sum_congr rfl fun a _ ↦ card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2
  · intro x _ y _ hxy; rw [Function.onFun_apply, disjoint_left]; simp only [mem_image]
    rintro ⟨_, _⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact hxy (congrArg Prod.fst (h1.trans h2.symm))
private lemma espPartner_eq_of_insert_eq_zero {F E : Type*} [Fintype F] [Field E] [CharP E 2]
    [DecidableEq (USet F E)] {A : Finset (USet F E)} (hno : espEval 2 A ≠ 0) {u : USet F E}
    (huA : u ∉ A) (h3 : espEval 3 (insert u A) = 0) :
    ((u : Eˣ) : E) = espEval 3 A / espEval 2 A := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, espEval_insert 2 huA, CharTwo.add_eq_zero] at h3
  exact (eq_div_iff hno).mpr (by rw [h3, mul_comm])
private lemma eq_of_espEval_three_insert_eq_zero {F E : Type*} [Fintype F] [Field E] [CharP E 2]
    [DecidableEq (USet F E)] {A : Finset (USet F E)} (hno : espEval 2 A ≠ 0) {x y : USet F E}
    (hx : x ∉ A) (hy : y ∉ A) (h1 : espEval 3 (insert x A) = 0) (h2 : espEval 3 (insert y A) = 0) :
    x = y := unitVal_injective ((espPartner_eq_of_insert_eq_zero hno hx h1).trans
  (espPartner_eq_of_insert_eq_zero hno hy h2).symm)
section Partner
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
private noncomputable def espPartner [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) {E₄ : Finset (USet F E)} (hE₄ : E₄.card = 4)
    (hno : ∀ v ∉ E₄, espEval 2 (insert v E₄) ≠ 0) (u₅ : USet F E) : USet F E :=
  if hu₅ : u₅ ∈ E₄ then u₅ else Classical.choose (exists_rootsOfUnity_iff.mpr
    (div_espEval_three_two_mem_unitCircle hF hE (by rw [card_insert_of_notMem hu₅, hE₄])
      (hno u₅ hu₅)))
private lemma espPartner_val [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) {E₄ : Finset (USet F E)} (hE₄ : E₄.card = 4)
    (hno : ∀ v ∉ E₄, espEval 2 (insert v E₄) ≠ 0) {u₅ : USet F E} (hu₅ : u₅ ∉ E₄) :
    ((espPartner hF hE hE₄ hno u₅ : Eˣ) : E) =
      espEval 3 (insert u₅ E₄) / espEval 2 (insert u₅ E₄) := by
  rw [espPartner, dite_eq_right (fun h ↦ absurd h hu₅)]; exact Classical.choose_spec
    (exists_rootsOfUnity_iff.mpr (div_espEval_three_two_mem_unitCircle hF hE
      (by rw [card_insert_of_notMem hu₅, hE₄]) (hno u₅ hu₅)))
private lemma notMem_espExcludedS_of_partner [DecidableEq (USet F E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (USet F E)} (hE₄ : E₄.card = 4) (hno : ∀ v ∉ E₄, espEval 2 (insert v E₄) ≠ 0)
    {u₅ u₆ : USet F E} (hu₅E₄ : u₅ ∉ E₄) (hu₆_ins : u₆ ∉ insert u₅ E₄)
    (hu₆_rat : ((u₆ : Eˣ) : E) = espEval 3 (insert u₅ E₄) / espEval 2 (insert u₅ E₄)) :
    u₅ ∉ espExcludedS m E₄ := by classical
  rw [mem_espExcludedS_iff, not_or]; refine ⟨?_, hu₅E₄⟩
  rw [← div_espEval_three_two_mem_insert_iff_mem_espExcludedS1 hF hE hE₄ hno hu₅E₄, ← hu₆_rat,
    mem_image]; rintro ⟨v, hv, hv_eq⟩; exact hu₆_ins (unitVal_injective hv_eq ▸ hv)
private lemma espPartner_notMem_excluded [DecidableEq (USet F E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (USet F E)} (hE₄ : E₄.card = 4) (hno : ∀ v ∉ E₄, espEval 2 (insert v E₄) ≠ 0)
    {u₅ : USet F E} (hu₅S : u₅ ∉ espExcludedS m E₄) :
    espPartner hF hE hE₄ hno u₅ ≠ u₅ ∧ espPartner hF hE hE₄ hno u₅ ∉ E₄ ∧
      espPartner hF hE hE₄ hno (espPartner hF hE hE₄ hno u₅) = u₅ ∧
      espPartner hF hE hE₄ hno u₅ ∉ espExcludedS m E₄ ∧
      espEval 3 (insert (espPartner hF hE hE₄ hno u₅) (insert u₅ E₄)) = 0 := by classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hu₅ : u₅ ∉ E₄ := fun hm ↦ hu₅S (mem_espExcludedS_iff.mpr (Or.inr hm))
  let u₆ := espPartner hF hE hE₄ hno u₅; have hu₆_val := espPartner_val hF hE hE₄ hno hu₅
  have hu₆_notMem : u₆ ∉ insert u₅ E₄ := fun hm ↦ hu₅S (mem_espExcludedS_iff.mpr (Or.inl <| by
    rw [← div_espEval_three_two_mem_insert_iff_mem_espExcludedS1 hF hE hE₄ hno hu₅, ← hu₆_val]
    exact mem_image_of_mem _ hm))
  have hne : u₆ ≠ u₅ := fun h ↦ hu₆_notMem (h ▸ mem_insert_self _ _)
  have hu₆E₄ : u₆ ∉ E₄ := fun h ↦ hu₆_notMem (mem_insert_of_mem h)
  have h63 : espEval 3 (insert u₆ (insert u₅ E₄)) = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, espEval_insert 2 hu₆_notMem, hu₆_val,
      div_mul_cancel₀ _ (hno u₅ hu₅), CharTwo.add_self_eq_zero]
  have huE₄ : u₅ ∉ insert u₆ E₄ := mem_insert.not.mpr (not_or.mpr ⟨hne.symm, hu₅⟩)
  have hinv := espPartner_eq_of_insert_eq_zero (hno u₆ hu₆E₄) huE₄ (by rwa [insert_comm])
  exact ⟨hne, hu₆E₄, unitVal_injective ((espPartner_val hF hE hE₄ hno hu₆E₄).trans hinv.symm),
    notMem_espExcludedS_of_partner hF hE hE₄ hno hu₆E₄ huE₄ hinv, h63⟩
end Partner
end SectionTwoHelpers

/-! ### 1. Lemma 2.4 (``): Odd-$m$ $4$-$(q + 1, 6, (q - 8)/2)$ Design -/

section LemmaTwoFour
/-- Lemma 2.4 (``): for $|F| = 2^m$, $|E| = (2^m)^2$ ($m \ge 5$ odd),
$\mathcal{B}_{\sigma_{6,3}, |F|+1}$ forms a $4$-$(|F| + 1, 6, (|F| - 8)/2)$ design. -/
theorem isTDesign_espBlocks_six_three_of_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (espBlocks F (E := E) 6 3).IsTDesign 4 (Fintype.card F + 1) 6
      ((Fintype.card F - 8) / 2) := by classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hq32 : 32 ≤ Fintype.card F := by simpa using card_ge_two_pow_of_le hF hm5
  rw [isTDesign_iff]; refine ⟨card_rootsOfUnity_card_add_one hF hE, by omega,
    fun B hB ↦ (mem_espBlocks_iff.mp hB).1, fun E₄ hE₄ ↦ ?_⟩
  have hno : ∀ v ∉ E₄, espEval 2 (insert v E₄) ≠ 0 := fun v hv ↦
    espEval_two_ne_zero_of_odd hF hE hm_odd (by rw [card_insert_of_notMem hv, hE₄])
  let p := espPartner hF hE hE₄ hno; let R := univ \ espExcludedS m E₄
  have hR : R.card = Fintype.card F - 8 := by
    rw [card_sdiff_eq_sub hF hE, card_espExcludedS hF hE hE₄ hno]; omega
  let φ : USet F E → Finset (USet F E) := fun u ↦ insert u (insert (p u) E₄)
  let Fset := (espBlocks F (E := E) 6 3).filter (E₄ ⊆ ·)
  have hφ : ∀ u ∈ R, φ u ∈ Fset := fun u huR ↦ by
    have huS := (mem_sdiff.mp huR).2
    have huE₄ : u ∉ E₄ := fun hm ↦ huS (mem_espExcludedS_iff.mpr (Or.inr hm))
    obtain ⟨hne, hpuE₄, _, _, h63⟩ := espPartner_notMem_excluded hF hE hE₄ hno huS
    rw [mem_filter, mem_espBlocks_iff]; exact ⟨⟨by rw [card_insert_of_notMem
      (mem_insert.not.mpr (not_or.mpr ⟨hne.symm, huE₄⟩)), card_insert_of_notMem hpuE₄, hE₄],
      by simpa only [φ, insert_comm] using h63⟩, (subset_insert _ _).trans (subset_insert _ _)⟩
  have hfib : ∀ B ∈ Fset, (R.filter (fun u ↦ φ u = B)).card = 2 := fun B hB ↦ by
    obtain ⟨hB6, hB3⟩ := mem_espBlocks_iff.mp (mem_filter.mp hB).1
    obtain ⟨u₅, u₆, h56, hu₅E₄, hu₆E₄, hB_eq⟩ :=
      diff_card_two_elim (mem_filter.mp hB).2 (by rw [hB6, hE₄])
    have hu₆_ins : u₆ ∉ insert u₅ E₄ := mem_insert.not.mpr (not_or.mpr ⟨h56.symm, hu₆E₄⟩)
    have hu₆_rat := espPartner_eq_of_insert_eq_zero (hno u₅ hu₅E₄) hu₆_ins (hB_eq ▸ hB3)
    have hp5 : p u₅ = u₆ :=
      unitVal_injective ((espPartner_val hF hE hE₄ hno hu₅E₄).trans hu₆_rat.symm)
    have hu₅S := notMem_espExcludedS_of_partner hF hE hE₄ hno hu₅E₄ hu₆_ins hu₆_rat
    obtain ⟨_, _, hp6, hu₆S, _⟩ := espPartner_notMem_excluded hF hE hE₄ hno hu₅S
    have heq : R.filter (fun u ↦ φ u = B) = {u₅, u₆} := by
      ext u; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨huR, hφ⟩; have huB : u ∈ B := hφ ▸ mem_insert_self _ _
        have huE₄ : u ∉ E₄ := fun hm ↦ (mem_sdiff.mp huR).2
          (mem_espExcludedS_iff.mpr (Or.inr hm)); rw [hB_eq] at huB
        simp only [mem_insert] at huB; tauto
      · rintro (rfl | rfl)
        exacts [⟨mem_sdiff.mpr ⟨mem_univ _, hu₅S⟩, by dsimp only [φ]; rw [hp5, insert_comm, hB_eq]⟩,
          ⟨mem_sdiff.mpr ⟨mem_univ _, by simpa only [← hp5] using hu₆S⟩,
            by dsimp only [φ]; rw [show p _ = u₅ by simpa only [p, hp5] using hp6, hB_eq]⟩]
    rw [heq, card_pair h56]
  rw [show Fintype.card F - 8 = 2 * Fset.card by rw [← hR, card_eq_sum_card_fiberwise hφ,
    sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm], Nat.mul_div_cancel_left _ (by decide)]
end LemmaTwoFour

/-! ### 2. Lemma 2.5 (``) and Corollary 2.6 (``) -/

section LemmaTwoFiveSix
/-- First block subfamily $\mathcal{T}_1(E_3)$ in Lemma 2.5 and Corollary 2.6(1). -/
noncomputable def espSixThreeT1 (F E : Type*) [Fintype F] [Field E] [Fintype E]
    (E₃ : Finset (rootsOfUnity (Fintype.card F + 1) E)) :
    Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by classical
  exact (espBlocks F (E := E) 6 3).filter
    fun B ↦ E₃ ⊆ B ∧ ∃ u ∈ B \ E₃, B.erase u ∈ espBlocks F (E := E) 5 2
/-- Second block subfamily $\mathcal{T}_2(E_3)$ in Lemma 2.5 and Corollary 2.6(2). -/
noncomputable def espSixThreeT2 (F E : Type*) [Fintype F] [Field E] [Fintype E]
    (E₃ : Finset (rootsOfUnity (Fintype.card F + 1) E)) :
    Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by classical
  exact (espBlocks F (E := E) 6 3).filter
    fun B ↦ E₃ ⊆ B ∧ ∀ u ∈ B \ E₃, B.erase u ∉ espBlocks F (E := E) 5 2
theorem mem_espSixThreeT1_iff {F E : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    {E₃ B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espSixThreeT1 F E E₃ ↔ B ∈ espBlocks F (E := E) 6 3 ∧ E₃ ⊆ B ∧
      ∃ u ∈ B \ E₃, B.erase u ∈ espBlocks F (E := E) 5 2 := by classical
  simp only [espSixThreeT1, mem_filter]; constructor <;>
    rintro ⟨h1, h2, u, hu, huB⟩ <;> exact ⟨h1, h2, u, (by convert hu), (by convert huB)⟩
theorem mem_espSixThreeT2_iff {F E : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    {E₃ B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espSixThreeT2 F E E₃ ↔ B ∈ espBlocks F (E := E) 6 3 ∧ E₃ ⊆ B ∧
      ∀ u ∈ B \ E₃, B.erase u ∉ espBlocks F (E := E) 5 2 := by classical
  simp only [espSixThreeT2, mem_filter]; constructor <;>
    rintro ⟨h1, h2, hu⟩ <;> exact ⟨h1, h2, fun u h ↦ by convert hu u (by convert h)⟩
private lemma disjoint_T1_T2 {F E : Type*} [Fintype F] [Field E] [Fintype E]
    (E₃ : Finset (USet F E)) : Disjoint (espSixThreeT1 F E E₃) (espSixThreeT2 F E E₃) := by
  classical
  rw [disjoint_left]; intro B h1 h2; obtain ⟨_, _, u, hu, huB⟩ := mem_espSixThreeT1_iff.mp h1
  exact (mem_espSixThreeT2_iff.mp h2).2.2 u hu huB
private lemma T1_union_T2 {F E : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] (E₃ : Finset (USet F E)) :
    espSixThreeT1 F E E₃ ∪ espSixThreeT2 F E E₃ = (espBlocks F (E := E) 6 3).filter (E₃ ⊆ ·) := by
  ext B; simp only [mem_union, mem_espSixThreeT1_iff, mem_espSixThreeT2_iff, mem_filter]
  refine ⟨fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩), fun ⟨h1, h2⟩ ↦ ?_⟩
  by_cases hex : ∃ u ∈ B \ E₃, B.erase u ∈ espBlocks F (E := E) 5 2
  exacts [Or.inl ⟨h1, h2, hex⟩, Or.inr ⟨h1, h2, by push Not at hex; exact hex⟩]
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
private lemma exists_unique_five_two_of_even (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {E₃ : Finset (USet F E)} (hE₃ : E₃.card = 3) :
    ∃! A : Finset (USet F E), A ∈ espBlocks F (E := E) 5 2 ∧ E₃ ⊆ A := by classical
  obtain ⟨A, hA⟩ :=
    card_eq_one.mp ((isSteinerSystem_espBlocks_five_two hF hE hm).card_filter_subset_eq hE₃)
  refine ⟨A, mem_filter.mp (hA ▸ mem_singleton_self A), fun B hB ↦ ?_⟩
  have hBm : B ∈ (espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·) := mem_filter.mpr hB
  rw [hA, mem_singleton] at hBm; exact hBm
/-- Corollary 2.6(1) (``, `main.tex` line 271): $|\mathcal{T}_1(E_3)| = |F| - 4$. -/
theorem card_espSixThreeT1 (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (hm : Even m) {E₃ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₃ : E₃.card = 3) :
    (espSixThreeT1 F E E₃).card = Fintype.card F - 4 := by classical
  obtain ⟨A, ⟨hA, hE₃A⟩, hA_uniq⟩ := exists_unique_five_two_of_even hF hE hm hE₃
  obtain ⟨hA5, hA2⟩ := mem_espBlocks_iff.mp hA
  rw [show Fintype.card F - 4 = (univ \ A).card by rw [card_sdiff_eq_sub hF hE, hA5]; omega]
  symm; refine card_bij (fun u _ ↦ insert u A) ?_ ?_ ?_
  · intro u hu; have huA : u ∉ A := (mem_sdiff.mp hu).2
    rw [mem_espSixThreeT1_iff, mem_espBlocks_iff]; exact ⟨⟨by rw [card_insert_of_notMem huA, hA5],
      espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF hA5 hA2 huA⟩,
      hE₃A.trans (subset_insert _ _), u, mem_sdiff.mpr ⟨mem_insert_self _ _,
      fun hm ↦ huA (hE₃A hm)⟩, by rwa [erase_insert huA]⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hd (u : USet F E) (hu : u ∉ A) : (insert u A) \ A = {u} := by
      rw [insert_sdiff_of_notMem _ hu, sdiff_self]; rfl
    exact singleton_injective
      ((hd u₁ (mem_sdiff.mp hu₁).2).symm.trans (heq ▸ hd u₂ (mem_sdiff.mp hu₂).2))
  · intro B hB; obtain ⟨_, hE₃B, u, hu, huB⟩ := mem_espSixThreeT1_iff.mp hB
    have hBu_eq : B.erase u = A :=
      hA_uniq (B.erase u) ⟨huB, subset_erase.mpr ⟨hE₃B, (mem_sdiff.mp hu).2⟩⟩
    exact ⟨u, mem_sdiff.mpr ⟨mem_univ _, hBu_eq ▸ notMem_erase u B⟩,
      by rw [← hBu_eq, insert_erase (mem_sdiff.mp hu).1]⟩
private lemma notMem_five_two_of_six_three [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    {E₃ A : Finset (USet F E)} (hE₃ : E₃.card = 3) (hA : A ∈ espBlocks F (E := E) 5 2)
    (hE₃A : E₃ ⊆ A) (hA_uniq : ∀ C, C ∈ espBlocks F (E := E) 5 2 ∧ E₃ ⊆ C → C = A)
    {u x y : USet F E} (hu : u ∈ A) (huE₃ : u ∉ E₃) (hxA : x ∉ A) (hyA : y ∉ A)
    (hx_ins : x ∉ insert y (insert u E₃))
    (hxy3 : espEval 3 (insert x (insert y (insert u E₃))) = 0) : False := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  obtain ⟨hA5, hA2⟩ := mem_espBlocks_iff.mp hA
  obtain ⟨β, hβ_ins, hA_eq⟩ :=
    diff_card_one_elim (insert_subset hu hE₃A) (by rw [hA5, card_insert_of_notMem huE₃, hE₃])
  have hβA : β ∈ A := hA_eq ▸ mem_insert_self _ _; let B₅ := insert y (insert u E₃)
  have hy_ins : y ∉ insert u E₃ :=
    mem_insert.not.mpr (not_or.mpr ⟨fun h ↦ hyA (h ▸ hu), fun h ↦ hyA (hE₃A h)⟩)
  have hB₅_5 : B₅.card = 5 := by rw [card_insert_of_notMem hy_ins, card_insert_of_notMem huE₃, hE₃]
  have hB₅_ne : espEval 2 B₅ ≠ 0 := fun h2 ↦ hyA <| (hA_uniq B₅ ⟨mem_espBlocks_iff.mpr ⟨hB₅_5, h2⟩,
    (subset_insert _ _).trans (subset_insert _ _)⟩) ▸ mem_insert_self _ _
  have hβB₅ : β ∉ B₅ := mem_insert.not.mpr (not_or.mpr ⟨fun h ↦ hyA (h ▸ hβA), hβ_ins⟩)
  have h2 : espEval 3 (insert β B₅) = 0 := by
    rw [show insert β B₅ = insert y A by rw [hA_eq]; ext z; simp [B₅, or_left_comm]]
    exact espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF hA5 hA2 hyA
  exact hxA ((eq_of_espEval_three_insert_eq_zero hB₅_ne hx_ins hβB₅ hxy3 h2) ▸ hβA)
private lemma T2_pair_card [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) {E₃ A : Finset (USet F E)} (hE₃ : E₃.card = 3)
    (hA5 : A.card = 5) (hA2 : espEval 2 A = 0) (hE₃A : E₃ ⊆ A)
    (hno : ∀ u₄ ∉ A, ∀ v ∉ insert u₄ E₃, espEval 2 (insert v (insert u₄ E₃)) ≠ 0) :
    ((univ \ A).biUnion fun u₄ ↦ (univ \ (A ∪ espExcludedS m (insert u₄ E₃))).image
      fun u₅ ↦ (u₄, u₅)).card = (Fintype.card F - 4) * (Fintype.card F - 10) := by
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_of_le hF hm4
  rw [card_biUnion_pair_image]; have hfiber : ∀ u₄ ∈ univ \ A,
      (univ \ (A ∪ espExcludedS m (insert u₄ E₃))).card = Fintype.card F - 10 := by
    intro u₄ hu₄; have hu₄A : u₄ ∉ A := (mem_sdiff.mp hu₄).2; let E₄ := insert u₄ E₃
    have hE₄ : E₄.card = 4 := by rw [card_insert_of_notMem (fun h ↦ hu₄A (hE₃A h)), hE₃]
    obtain ⟨β, α, hβα, hβE₃, hαE₃, hA_ins⟩ := diff_card_two_elim hE₃A (by rw [hA5, hE₃])
    obtain ⟨hαS, hβS⟩ := notMem_espExcludedS_of_espEval_two_eq_zero hF hE
      (subset_insert _ _) hE₃ hE₄ (hno u₄ hu₄A) hαE₃ hβE₃ hβα.symm (hA_ins ▸ hA2)
    have hunion : A ∪ espExcludedS m E₄ = insert α (insert β (espExcludedS m E₄)) := by
      rw [hA_ins]; ext x; simp only [mem_union, mem_insert]; constructor
      · rintro ((rfl | rfl | hx) | hx); exacts [Or.inl rfl, Or.inr (Or.inl rfl),
          Or.inr (Or.inr (mem_espExcludedS_iff.mpr (Or.inr (mem_insert_of_mem hx)))),
          Or.inr (Or.inr hx)]
      · rintro (rfl | rfl | hx) <;> tauto
    have hcu : (A ∪ espExcludedS m E₄).card = 11 := by
      rw [hunion, card_insert_of_notMem (mem_insert.not.mpr (not_or.mpr ⟨hβα.symm, hαS⟩)),
        card_insert_of_notMem hβS, card_espExcludedS hF hE hE₄ (hno u₄ hu₄A)]
    rw [card_sdiff_eq_sub hF hE, hcu]; omega
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, card_sdiff_eq_sub hF hE, hA5,
    show Fintype.card F + 1 - 5 = Fintype.card F - 4 by omega]
/-- Corollary 2.6(2) (``, `main.tex` line 272): for even $m \ge 4$,
$|\mathcal{T}_2(E_3)| = (|F| - 4)(|F| - 10)/6$. -/
theorem card_espSixThreeT2 (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (hm : Even m) (hm4 : 4 ≤ m) {E₃ : Finset (rootsOfUnity (Fintype.card F + 1) E)}
    (hE₃ : E₃.card = 3) :
    (espSixThreeT2 F E E₃).card = (Fintype.card F - 4) * (Fintype.card F - 10) / 6 := by classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  obtain ⟨A, ⟨hA, hE₃A⟩, hA_uniq⟩ := exists_unique_five_two_of_even hF hE hm hE₃
  obtain ⟨hA5, hA2⟩ := mem_espBlocks_iff.mp hA
  have hno : ∀ u₄ ∉ A, ∀ v ∉ insert u₄ E₃, espEval 2 (insert v (insert u₄ E₃)) ≠ 0 := by
    intro u₄ hu₄ v hv h2; exact hu₄ ((hA_uniq (insert v (insert u₄ E₃)) ⟨mem_espBlocks_iff.mpr
      ⟨by rw [card_insert_of_notMem hv, card_insert_of_notMem (fun h ↦ hu₄ (hE₃A h)), hE₃], h2⟩,
      (subset_insert _ _).trans (subset_insert _ _)⟩) ▸ mem_insert_of_mem (mem_insert_self _ _))
  let P := (univ \ A).biUnion fun u₄ ↦
    (univ \ (A ∪ espExcludedS m (insert u₄ E₃))).image fun u₅ ↦ (u₄, u₅)
  have hP : ∀ u₄ u₅, (u₄, u₅) ∈ P ↔ u₄ ∉ A ∧ u₅ ∉ A ∪ espExcludedS m (insert u₄ E₃) := by
    intro u₄ u₅; simp only [P, mem_biUnion, mem_sdiff, mem_univ, true_and, mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨_, hx, _, hy, hxy, hyu⟩ ↦ ⟨hxy ▸ hx, hxy ▸ hyu ▸ hy⟩,
      fun ⟨h1, h2⟩ ↦ ⟨u₄, h1, u₅, h2, rfl, rfl⟩⟩
  let ψ : USet F E × USet F E → Finset (USet F E) := fun p ↦ if hp : p.1 ∉ A then
    let hE₄ : (insert p.1 E₃).card = 4 := by rw [card_insert_of_notMem (fun h ↦ hp (hE₃A h)), hE₃]
    insert (espPartner hF hE hE₄ (hno p.1 hp) p.2) (insert p.2 (insert p.1 E₃)) else ∅
  have hψ : ∀ p ∈ P, ψ p ∈ espSixThreeT2 F E E₃ := fun ⟨u₄, u₅⟩ hp ↦ by
    obtain ⟨hu₄A, hu₅_un⟩ := (hP u₄ u₅).mp hp
    have hu₅A : u₅ ∉ A := fun h ↦ hu₅_un (mem_union_left _ h)
    have hu₅S : u₅ ∉ espExcludedS m (insert u₄ E₃) := fun h ↦ hu₅_un (mem_union_right _ h)
    have hu₄E₃ : u₄ ∉ E₃ := fun h ↦ hu₄A (hE₃A h); let E₄ := insert u₄ E₃
    have hE₄ : E₄.card = 4 := by rw [card_insert_of_notMem hu₄E₃, hE₃]
    let u₆ := espPartner hF hE hE₄ (hno u₄ hu₄A) u₅
    obtain ⟨h65, hu₆E₄, _, _, h63⟩ := espPartner_notMem_excluded hF hE hE₄ (hno u₄ hu₄A) hu₅S
    have hu₅E₄ : u₅ ∉ E₄ := fun h ↦ hu₅S (mem_espExcludedS_iff.mpr (Or.inr h))
    have hu₆_ins : u₆ ∉ insert u₅ E₄ := mem_insert.not.mpr (not_or.mpr ⟨h65, hu₆E₄⟩)
    have hu₆A : u₆ ∉ A := fun hu₆A ↦ notMem_five_two_of_six_three hF hE₃ hA hE₃A hA_uniq hu₆A
      (fun h ↦ hu₆E₄ (mem_insert_of_mem h)) hu₄A hu₅A
      (mem_insert.not.mpr (not_or.mpr ⟨fun h ↦ hu₅E₄ (h ▸ mem_insert_self _ _),
        mem_insert.not.mpr (not_or.mpr ⟨fun h ↦ hu₄A (h ▸ hu₆A), hu₄E₃⟩)⟩))
      (by rwa [show insert u₄ (insert u₅ (insert u₆ E₃)) = insert u₆ (insert u₅ E₄) by
        ext z; simp [E₄, or_left_comm]])
    have hE₃_sub : E₃ ⊆ insert u₆ (insert u₅ E₄) :=
      (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
    dsimp only [ψ]; rw [dite_eq_left (c := u₄ ∉ A) hu₄A, mem_espSixThreeT2_iff, mem_espBlocks_iff]
    refine ⟨⟨by rw [card_insert_of_notMem hu₆_ins, card_insert_of_notMem hu₅E₄, hE₄], h63⟩,
      hE₃_sub, fun w hw hw_blk ↦ ?_⟩
    have hA_sub : A ⊆ insert u₆ (insert u₅ E₄) := hA_uniq ((insert u₆ (insert u₅ E₄)).erase w)
      ⟨hw_blk, subset_erase.mpr ⟨hE₃_sub, (mem_sdiff.mp hw).2⟩⟩ ▸ erase_subset w _
    obtain ⟨a, ha⟩ :=
      card_pos.mp (by rw [card_sdiff_of_subset hE₃A, hA5, hE₃]; omega : 0 < (A \ E₃).card)
    have haA := (mem_sdiff.mp ha).1; have haE₃ := (mem_sdiff.mp ha).2
    have hmem := hA_sub haA; simp only [mem_insert, E₄] at hmem; rcases hmem with h6 | h5 | h4 | h3
    exacts [hu₆A (h6 ▸ haA), hu₅A (h5 ▸ haA), hu₄A (h4 ▸ haA), haE₃ h3]
  have hfib : ∀ B ∈ espSixThreeT2 F E E₃, (P.filter fun p ↦ ψ p = B).card = 6 := fun B hB ↦ by
    obtain ⟨hB_blk, hE₃B, hno_sub⟩ := mem_espSixThreeT2_iff.mp hB
    obtain ⟨hB6, hB3⟩ := mem_espBlocks_iff.mp hB_blk
    have hdisjA : ∀ x ∈ B \ E₃, x ∉ A := fun u₄ hu₄ hu₄A ↦ by
      obtain ⟨hu₄B, hu₄E₃⟩ := mem_sdiff.mp hu₄; let E₄ := insert u₄ E₃
      have hE₄ : E₄.card = 4 := by rw [card_insert_of_notMem hu₄E₃, hE₃]
      have hE₄B : E₄ ⊆ B := insert_subset hu₄B hE₃B
      obtain ⟨β, hβE₄, hA_eq⟩ := diff_card_one_elim (insert_subset hu₄A hE₃A) (by rw [hA5, hE₄])
      by_cases hβB : β ∈ B
      · obtain ⟨w, hwA, hB_eq⟩ :=
          diff_card_one_elim (hA_eq ▸ insert_subset hβB hE₄B) (by rw [hB6, hA5])
        exact hno_sub w (mem_sdiff.mpr ⟨hB_eq ▸ mem_insert_self _ _, fun h ↦ hwA (hE₃A h)⟩)
          (by rw [hB_eq, erase_insert hwA]; exact hA)
      · obtain ⟨u₅, u₆, h56, hu₅E₄, hu₆E₄, hB_eq⟩ := diff_card_two_elim hE₄B (by rw [hB6, hE₄])
        have hmem56 : ∀ z, z ∈ insert u₅ E₄ → z ≠ β :=
          fun z hz hzb ↦ hβB (hzb ▸ hB_eq ▸ mem_insert_of_mem hz)
        exact notMem_five_two_of_six_three hF hE₃ hA hE₃A hA_uniq hu₄A hu₄E₃
          (hA_eq ▸ mem_insert.not.mpr
            (not_or.mpr ⟨fun h ↦ hβB (h ▸ hB_eq ▸ mem_insert_self _ _), hu₆E₄⟩))
          (hA_eq ▸ mem_insert.not.mpr (not_or.mpr ⟨hmem56 u₅ (mem_insert_self _ _), hu₅E₄⟩))
          (mem_insert.not.mpr (not_or.mpr ⟨h56.symm, hu₆E₄⟩)) (hB_eq ▸ hB3)
    suffices heq : P.filter (fun p ↦ ψ p = B) = (B \ E₃).offDiag by
      rw [heq, offDiag_card, card_sdiff_of_subset hE₃B, hB6, hE₃]
    ext ⟨u₄, u₅⟩; simp only [mem_filter, mem_offDiag, mem_sdiff]; constructor
    · rintro ⟨hp, hψB⟩; obtain ⟨hu₄A, hu₅_un⟩ := (hP u₄ u₅).mp hp
      have hu₄E₃ : u₄ ∉ E₃ := fun h ↦ hu₄A (hE₃A h)
      have hψ_eq : ψ (u₄, u₅) = insert (espPartner hF hE (by rw [card_insert_of_notMem hu₄E₃,
          hE₃]) (hno u₄ hu₄A) u₅) (insert u₅ (insert u₄ E₃)) := dite_eq_left (c := u₄ ∉ A) hu₄A
      have hu₅E₄ : u₅ ∉ insert u₄ E₃ :=
        fun h ↦ hu₅_un (mem_union_right _ (mem_espExcludedS_iff.mpr (Or.inr h)))
      exact ⟨⟨hψB ▸ hψ_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hu₄E₃⟩,
        ⟨hψB ▸ hψ_eq ▸ mem_insert_of_mem (mem_insert_self _ _),
          fun h ↦ hu₅E₄ (mem_insert_of_mem h)⟩, fun h ↦ hu₅E₄ (h ▸ mem_insert_self _ _)⟩
    · rintro ⟨⟨hu₄B, hu₄E₃⟩, ⟨hu₅B, hu₅E₃⟩, h45⟩
      have hu₄A := hdisjA u₄ (mem_sdiff.mpr ⟨hu₄B, hu₄E₃⟩)
      have hu₅A := hdisjA u₅ (mem_sdiff.mpr ⟨hu₅B, hu₅E₃⟩); let E₄ := insert u₄ E₃
      have hE₄ : E₄.card = 4 := by rw [card_insert_of_notMem hu₄E₃, hE₃]
      have hu₅E₄ : u₅ ∉ E₄ := mem_insert.not.mpr (not_or.mpr ⟨h45.symm, hu₅E₃⟩)
      obtain ⟨u₆, hu₆B₅, hB_eq⟩ := diff_card_one_elim
        (insert_subset hu₅B (insert_subset hu₄B hE₃B))
        (by rw [hB6, card_insert_of_notMem hu₅E₄, hE₄])
      have hu₆_rat := espPartner_eq_of_insert_eq_zero (hno u₄ hu₄A u₅ hu₅E₄) hu₆B₅ (hB_eq ▸ hB3)
      have hp5 : espPartner hF hE hE₄ (hno u₄ hu₄A) u₅ = u₆ :=
        unitVal_injective ((espPartner_val hF hE hE₄ (hno u₄ hu₄A) hu₅E₄).trans hu₆_rat.symm)
      refine ⟨(hP u₄ u₅).mpr ⟨hu₄A, mem_union.not.mpr (not_or.mpr ⟨hu₅A,
        notMem_espExcludedS_of_partner hF hE hE₄ (hno u₄ hu₄A) hu₅E₄ hu₆B₅ hu₆_rat⟩)⟩,
        by change dite _ _ _ = B; rw [dite_eq_left (c := u₄ ∉ A) hu₄A]; simp only [hp5]
           exact hB_eq.symm⟩
  rw [show (Fintype.card F - 4) * (Fintype.card F - 10) = 6 * (espSixThreeT2 F E E₃).card by
    rw [← T2_pair_card hF hE hm4 hE₃ hA5 hA2 hE₃A hno, card_eq_sum_card_fiberwise hψ,
      sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm], Nat.mul_div_cancel_left _ (by decide)]
/-- Lemma 2.5 (``): for $|F| = 2^m$, $|E| = (2^m)^2$ ($m \ge 4$ even),
$\mathcal{B}_{\sigma_{6,3}, |F|+1}$ forms a $3$-$(|F| + 1, 6, (|F| - 4)^2 / 6)$ design. -/
theorem isTDesign_espBlocks_six_three_of_even (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    (espBlocks F (E := E) 6 3).IsTDesign 3 (Fintype.card F + 1) 6
      ((Fintype.card F - 4) ^ 2 / 6) := by classical
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_of_le hF hm4
  obtain ⟨k, hk⟩ := six_dvd_card_sub_four hF hm (by omega); have hk2 : 2 ≤ k := by omega
  have hlam : (Fintype.card F - 4) ^ 2 / 6 = 6 * k * k := by
    rw [hk, show (6 * k) ^ 2 = 6 * (6 * k * k) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [isTDesign_iff]; refine ⟨card_rootsOfUnity_card_add_one hF hE,
    by rw [hlam]; nlinarith, fun B hB ↦ (mem_espBlocks_iff.mp hB).1, fun E₃ hE₃ ↦ ?_⟩
  rw [← T1_union_T2 E₃, card_union_of_disjoint (disjoint_T1_T2 E₃),
    card_espSixThreeT1 hF hE hm hE₃, card_espSixThreeT2 hF hE hm hm4 hE₃, hlam, hk,
    show Fintype.card F - 10 = 6 * (k - 1) by omega,
    show 6 * k * (6 * (k - 1)) = 6 * (6 * k * (k - 1)) by ring,
    Nat.mul_div_cancel_left _ (by decide)]; zify [show 1 ≤ k by omega]; ring
end LemmaTwoFiveSix

/-! ### 3. Corollary 2.7 (``): Block-Intersection Bounds -/

section CorollaryTwoSeven
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
/-- Corollary 2.7(1) (``): distinct blocks in $\mathcal{B}_{\sigma_{5,2}, q+1}$
($m$ even) intersect in at most $2$ points. -/
theorem card_inter_le_two_of_mem_espBlocks_five_two
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m)
    {B₁ B₂ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (h1 : B₁ ∈ espBlocks F (E := E) 5 2)
    (h2 : B₂ ∈ espBlocks F (E := E) 5 2) (hne : B₁ ≠ B₂) : (B₁ ∩ B₂).card ≤ 2 :=
  Nat.lt_succ_iff.mp ((isSteinerSystem_espBlocks_five_two hF hE hm).card_inter_lt h1 h2 hne)
/-- Corollary 2.7(2a) (``): distinct blocks in $\mathcal{B}_{\sigma_{6,3}, q+1}$
intersect in at most $5$ points. -/
theorem card_inter_le_five_of_mem_espBlocks_six_three
    {F' E' : Type*} [Fintype F'] [Field E'] [Fintype E']
    [DecidableEq (rootsOfUnity (Fintype.card F' + 1) E')]
    {B₁ B₂ : Finset (rootsOfUnity (Fintype.card F' + 1) E')} (h1 : B₁ ∈ espBlocks F' (E := E') 6 3)
    (h2 : B₂ ∈ espBlocks F' (E := E') 6 3) (hne : B₁ ≠ B₂) : (B₁ ∩ B₂).card ≤ 5 := by
  have h1c := (mem_espBlocks_iff.mp h1).1; have h2c := (mem_espBlocks_iff.mp h2).1
  have hle : (B₁ ∩ B₂).card ≤ 6 := (card_le_card inter_subset_left).trans_eq h1c
  by_contra hlt; have h6 : (B₁ ∩ B₂).card = 6 := by omega
  exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega)))
/-- Corollary 2.7(2b) (``): if $|B_1 \cap B_2| = 5$ for distinct
$B_1, B_2 \in \mathcal{B}_{\sigma_{6,3}, q+1}$, then $\sigma_{5,2}(B_1 \cap B_2) = 0$. -/
theorem espEval_two_inter_eq_zero_of_card_inter_eq_five
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] (hF : Fintype.card F = 2 ^ m)
    {B₁ B₂ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (h1 : B₁ ∈ espBlocks F (E := E) 6 3)
    (h2 : B₂ ∈ espBlocks F (E := E) 6 3) (hne : B₁ ≠ B₂) (h5 : (B₁ ∩ B₂).card = 5) :
    espEval 2 (B₁ ∩ B₂) = 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  obtain ⟨hB₁c, hB₁⟩ := mem_espBlocks_iff.mp h1; obtain ⟨hB₂c, hB₂⟩ := mem_espBlocks_iff.mp h2
  obtain ⟨x, hxI, hB₁_eq⟩ := diff_card_one_elim (A := B₁ ∩ B₂) inter_subset_left (by omega)
  obtain ⟨y, hyI, hB₂_eq⟩ := diff_card_one_elim (A := B₁ ∩ B₂) inter_subset_right (by omega)
  have hxy : x ≠ y := fun h ↦ hne (hB₁_eq.trans (h ▸ hB₂_eq.symm)); by_contra hno
  exact hxy (eq_of_espEval_three_insert_eq_zero hno hxI hyI (hB₁_eq ▸ hB₁) (hB₂_eq ▸ hB₂))
/-- Corollary 2.7(3) (``): when $m$ is odd, distinct blocks in
$\mathcal{B}_{\sigma_{6,3}, q+1}$ intersect in at most $4$ points. -/
theorem card_inter_le_four_of_mem_espBlocks_six_three_of_odd
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m)
    {B₁ B₂ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (h1 : B₁ ∈ espBlocks F (E := E) 6 3)
    (h2 : B₂ ∈ espBlocks F (E := E) 6 3) (hne : B₁ ≠ B₂) : (B₁ ∩ B₂).card ≤ 4 := by
  have hle5 := card_inter_le_five_of_mem_espBlocks_six_three h1 h2 hne
  by_contra h5; have hcard5 : (B₁ ∩ B₂).card = 5 := by omega
  exact espEval_two_ne_zero_of_odd hF hE hm_odd hcard5
    (espEval_two_inter_eq_zero_of_card_inter_eq_five hF h1 h2 hne hcard5)
end CorollaryTwoSeven

/-! ### 4. Lemma 2.8 (``) and Erratum 1 -/

section LemmaTwoEight
open Polynomial
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
/-- Every block in $\mathcal{B}^0_{\sigma_{6,3}, q+1}$ belongs to
$\mathcal{B}_{\sigma_{6,3}, q+1}$. -/
theorem espZeroSixBlocks_subset_espBlocks_six_three (hF : Fintype.card F = 2 ^ m) :
    espZeroSixBlocks F E ⊆ espBlocks F (E := E) 6 3 := by classical
  intro B hB; obtain ⟨hB6, u, huB, hu2⟩ := mem_espZeroSixBlocks_iff.mp hB
  rw [mem_espBlocks_iff]; refine ⟨hB6, ?_⟩; rw [← insert_erase huB]
  exact espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF
    (by rw [card_erase_of_mem huB, hB6]) hu2 (notMem_erase u B)
private lemma card_inter_erase_lt_contradiction [DecidableEq (USet F E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m)
    {A' : Finset (USet F E)} (hA'5 : A'.card = 5) (hA'_blk : A' ∈ espBlocks F (E := E) 5 2)
    {u w : USet F E} (huA' : u ∉ A') (hwu : w ≠ u) (hwB : w ∈ insert u A')
    (hw_blk : (insert u A').erase w ∈ espBlocks F (E := E) 5 2) : False := by
  have hwA' : w ∈ A' := (mem_insert.mp hwB).resolve_left hwu
  have hle := card_inter_le_two_of_mem_espBlocks_five_two hF hE hm hA'_blk hw_blk
    fun heq ↦ huA' (heq ▸ mem_erase.mpr ⟨hwu.symm, mem_insert_self _ _⟩)
  have h4 := card_le_card (fun x hx ↦ mem_inter.mpr ⟨(mem_erase.mp hx).2, mem_erase.mpr
    ⟨(mem_erase.mp hx).1, mem_insert_of_mem (mem_erase.mp hx).2⟩⟩ :
    A'.erase w ⊆ A' ∩ (insert u A').erase w)
  rw [card_erase_of_mem hwA', hA'5] at h4; omega
private lemma card_pairs_espZeroSixBlocks [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) {E₃ : Finset (USet F E)}
    (hE₃ : E₃.card = 3) : ((E₃.product (espBlocks F (E := E) 5 2)).filter
      fun p ↦ p.2 ∩ E₃ = E₃.erase p.1).card = Fintype.card F - 4 := by
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_of_le hF hm4
  obtain ⟨k, hk⟩ := six_dvd_card_sub_four hF hm (by omega)
  have hSt := isSteinerSystem_espBlocks_five_two hF hE hm
  have hsplit : ((E₃.product (espBlocks F (E := E) 5 2)).filter
      fun p ↦ p.2 ∩ E₃ = E₃.erase p.1) = E₃.biUnion fun u ↦
      ((espBlocks F (E := E) 5 2).filter fun A' ↦ A' ∩ E₃ = E₃.erase u).image fun A' ↦ (u, A') := by
    ext ⟨u, A'⟩; simp only [mem_filter, mem_biUnion, mem_image]
    exact ⟨fun ⟨hp, h3⟩ ↦ ⟨u, (mem_product.mp hp).1, A', ⟨(mem_product.mp hp).2, h3⟩, rfl⟩,
      fun ⟨u', hu', A'', ⟨hA'', hi⟩, heq⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨mem_product.mpr ⟨hu', hA''⟩, hi⟩⟩
  rw [hsplit, card_biUnion_pair_image]
  have hfiber : ∀ u ∈ E₃, ((espBlocks F (E := E) 5 2).filter fun A' ↦ A' ∩ E₃ = E₃.erase u).card =
      (Fintype.card F - 1) / 3 - 1 := fun u huE₃ ↦ by
    have hcnt := hSt.isTDesign.card_filter_subset_mul_choose_eq
      (by rw [card_erase_of_mem huE₃, hE₃] : (E₃.erase u).card = 2) (by decide : 2 ≤ 3)
    have hsplit_u : (espBlocks F (E := E) 5 2).filter (E₃.erase u ⊆ ·) =
        (espBlocks F (E := E) 5 2).filter (fun A' ↦ A' ∩ E₃ = E₃.erase u) ∪
          (espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·) := by
      ext A'; simp only [mem_union, mem_filter]; refine ⟨fun ⟨hA', hsub⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases huA' : u ∈ A'
        · exact Or.inr ⟨hA', fun x hx ↦
            if hxu : x = u then hxu ▸ huA' else hsub (mem_erase.mpr ⟨hxu, hx⟩)⟩
        · refine Or.inl ⟨hA', ?_⟩; ext x; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨hxA', hxE₃⟩ ↦ ⟨fun h ↦ huA' (h ▸ hxA'), hxE₃⟩,
            fun ⟨hxne, hxE₃⟩ ↦ ⟨hsub (mem_erase.mpr ⟨hxne, hxE₃⟩), hxE₃⟩⟩
      · exact h.elim (fun ⟨hA', hi⟩ ↦ ⟨hA', fun x hx ↦ (mem_inter.mp (hi.symm ▸ hx)).1⟩)
          fun ⟨hA', hs⟩ ↦ ⟨hA', (erase_subset u E₃).trans hs⟩
    have hdisj_u : Disjoint ((espBlocks F (E := E) 5 2).filter fun A' ↦ A' ∩ E₃ = E₃.erase u)
        ((espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·)) := by
      rw [disjoint_left]; intro A' h1 h2; have hm := congrArg (u ∈ ·) (mem_filter.mp h1).2
      simp [huE₃, (mem_filter.mp h2).2 huE₃] at hm
    have hcu := congrArg card hsplit_u
    rw [card_union_of_disjoint hdisj_u, hSt.card_filter_subset_eq hE₃] at hcu
    have hcnt' : ((espBlocks F (E := E) 5 2).filter (E₃.erase u ⊆ ·)).card * 3 =
        Fintype.card F - 1 := by simpa [show Nat.choose (5 - 2) (3 - 2) = 3 by decide] using hcnt
    omega
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, hE₃, show Fintype.card F - 1 = 3 * (2 * k + 1)
    by omega, Nat.mul_div_cancel_left _ (by decide)]; omega
/-- Lemma 2.8(1) (``): for even $m \ge 4$,
$(U_{|F|+1}(E), \mathcal{B}^0_{\sigma_{6,3}, |F|+1})$ forms a $3$-$(|F|+1, 6, 2(|F|-4))$ design. -/
theorem isTDesign_espZeroSixBlocks (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    (espZeroSixBlocks F E).IsTDesign 3 (Fintype.card F + 1) 6
      (2 * (Fintype.card F - 4)) := by classical
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_of_le hF hm4
  rw [isTDesign_iff]; refine ⟨card_rootsOfUnity_card_add_one hF hE, by omega,
    fun B hB ↦ (mem_espZeroSixBlocks_iff.mp hB).1, fun E₃ hE₃ ↦ ?_⟩
  let Fall := (espZeroSixBlocks F E).filter (E₃ ⊆ ·); let F1 := espSixThreeT1 F E E₃
  have hF1_sub : F1 ⊆ Fall := fun B hB ↦ by
    obtain ⟨hB63, hsub, u, hu, huB⟩ := mem_espSixThreeT1_iff.mp hB
    exact mem_filter.mpr ⟨mem_espZeroSixBlocks_iff.mpr ⟨(mem_espBlocks_iff.mp hB63).1, u,
      (mem_sdiff.mp hu).1, (mem_espBlocks_iff.mp huB).2⟩, hsub⟩
  let F0 := Fall \ F1; let Pairs := (E₃.product (espBlocks F (E := E) 5 2)).filter
    fun p ↦ p.2 ∩ E₃ = E₃.erase p.1
  let pick : ∀ B ∈ F0, USet F E := fun B hB ↦
    (mem_espZeroSixBlocks_iff.mp (mem_filter.mp (mem_sdiff.mp hB).1).1).2.choose
  have hps : ∀ B (hB : B ∈ F0), pick B hB ∈ B ∧ espEval 2 (B.erase (pick B hB)) = 0 := fun B hB ↦
    (mem_espZeroSixBlocks_iff.mp (mem_filter.mp (mem_sdiff.mp hB).1).1).2.choose_spec
  have hF0 : F0.card = Pairs.card := by
    refine card_bij (fun B hB ↦ (pick B hB, B.erase (pick B hB))) ?_ ?_ ?_
    · intro B hB; have hB_not := (mem_sdiff.mp hB).2
      obtain ⟨hB_z, hE₃B⟩ := mem_filter.mp (mem_sdiff.mp hB).1
      obtain ⟨hB6, _⟩ := mem_espZeroSixBlocks_iff.mp hB_z; obtain ⟨huB, hu2⟩ := hps B hB
      have hBu : B.erase (pick B hB) ∈ espBlocks F (E := E) 5 2 :=
        mem_espBlocks_iff.mpr ⟨by rw [card_erase_of_mem huB, hB6], hu2⟩
      have huE₃ : pick B hB ∈ E₃ := by by_contra hu_not; exact hB_not (mem_espSixThreeT1_iff.mpr
        ⟨espZeroSixBlocks_subset_espBlocks_six_three hF hB_z, hE₃B, pick B hB,
          mem_sdiff.mpr ⟨huB, hu_not⟩, hBu⟩)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨huE₃, hBu⟩, ?_⟩; ext x
      simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨⟨hne, _⟩, hx⟩ ↦ ⟨hne, hx⟩, fun ⟨hne, hx⟩ ↦ ⟨⟨hne, hE₃B hx⟩, hx⟩⟩
    · intro B₁ hB₁ B₂ hB₂ heq; obtain ⟨hu_eq, hB_eq⟩ := Prod.mk.inj heq
      rw [← insert_erase (hps B₁ hB₁).1, ← insert_erase (hps B₂ hB₂).1, ← hB_eq, hu_eq]
    · rintro ⟨u, A'⟩ hp; obtain ⟨hprod, hinter⟩ := mem_filter.mp hp
      obtain ⟨huE₃, hA'_blk⟩ := mem_product.mp hprod
      obtain ⟨hA'5, hA'2⟩ := mem_espBlocks_iff.mp hA'_blk
      have huA' : u ∉ A' := fun hm ↦ by have h := congrArg (u ∈ ·) hinter; simp [hm, huE₃] at h
      have hE₃_ins : E₃ ⊆ insert u A' := fun x hx ↦ if hxu : x = u then hxu ▸ mem_insert_self _ _
        else mem_insert_of_mem (mem_inter.mp (hinter ▸ mem_erase.mpr ⟨hxu, hx⟩)).1
      let B := insert u A'; have hB6 : B.card = 6 := by rw [card_insert_of_notMem huA', hA'5]
      have hB_z : B ∈ espZeroSixBlocks F E := mem_espZeroSixBlocks_iff.mpr
        ⟨hB6, u, mem_insert_self _ _, by rwa [erase_insert huA']⟩
      have hB_not1 : B ∉ F1 := fun hB1 ↦ by
        obtain ⟨_, _, v, hv, hvB⟩ := mem_espSixThreeT1_iff.mp hB1
        exact card_inter_erase_lt_contradiction hF hE hm hA'5 hA'_blk huA'
          (fun (h : v = u) ↦ (mem_sdiff.mp hv).2 (h ▸ huE₃)) (mem_sdiff.mp hv).1 hvB
      have hmem : B ∈ F0 := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hB_z, hE₃_ins⟩, hB_not1⟩
      have hw_eq : pick B hmem = u := by
        by_contra hwu; obtain ⟨hpB, hp2⟩ := hps B hmem
        exact card_inter_erase_lt_contradiction hF hE hm hA'5 hA'_blk huA' hwu hpB
          (mem_espBlocks_iff.mpr ⟨by rw [card_erase_of_mem hpB, hB6], hp2⟩)
      exact ⟨B, hmem, Prod.ext hw_eq
        (by change B.erase (pick B hmem) = A'; rw [hw_eq]; exact erase_insert huA')⟩
  rw [show Fall.card = F1.card + F0.card by rw [← card_union_of_disjoint disjoint_sdiff_self_right,
    union_sdiff_of_subset hF1_sub], card_espSixThreeT1 hF hE hm hE₃, hF0,
    card_pairs_espZeroSixBlocks hF hE hm hm4 hE₃]; omega
/-- For all even $m \ge 4$, every $3$-subset lies in $(|F| - 4)(|F| - 16)/6$ blocks of
$\mathcal{B}_{\sigma_{6,3}, q+1} \setminus \mathcal{B}^0_{\sigma_{6,3}, q+1}$. -/
theorem card_filter_subset_espBlocks_six_three_sdiff_espZeroSixBlocks
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m)
    {E₃ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₃ : E₃.card = 3) :
    (((espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E)).filter (E₃ ⊆ ·)).card =
      (Fintype.card F - 4) * (Fintype.card F - 16) / 6 := by
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_of_le hF hm4
  obtain ⟨k, hk⟩ := six_dvd_card_sub_four hF hm (by omega); have hk2 : 2 ≤ k := by omega
  have hsub :=
    filter_subset_filter (E₃ ⊆ ·) (espZeroSixBlocks_subset_espBlocks_six_three hF (E := E))
  have hfilt : (espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E).filter (E₃ ⊆ ·) =
      (espBlocks F (E := E) 6 3).filter (E₃ ⊆ ·) \ (espZeroSixBlocks F E).filter (E₃ ⊆ ·) := by
    ext B; simp only [mem_filter, mem_sdiff]; tauto
  rw [hfilt, card_sdiff_of_subset hsub,
    (isTDesign_espBlocks_six_three_of_even hF hE hm hm4).card_filter_subset_eq hE₃,
    (isTDesign_espZeroSixBlocks hF hE hm hm4).card_filter_subset_eq hE₃, hk,
    show Fintype.card F - 16 = 6 * (k - 2) by omega, show (6 * k) ^ 2 = 6 * (6 * k * k) by ring,
    Nat.mul_div_cancel_left _ (by decide), show 6 * k * (6 * (k - 2)) = 6 * (6 * k * (k - 2))
    by ring, Nat.mul_div_cancel_left _ (by decide)]
  zify [hk2, show 2 * (6 * k) ≤ 6 * k * k by nlinarith]; ring
/-- For all even $m \ge 4$,
$|\mathcal{B}_{\sigma_{6,3}, q+1} \setminus \mathcal{B}^0_{\sigma_{6,3}, q+1}| =
(|F| - 4)(|F| - 16)\binom{|F| + 1}{3}/120$. -/
theorem card_espBlocks_six_three_sdiff_espZeroSixBlocks
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (hm : Even m) (hm4 : 4 ≤ m) :
    (espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E).card =
      (Fintype.card F - 4) * (Fintype.card F - 16) * (Fintype.card F + 1).choose 3 / 120 := by
  let S' := espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E
  let U3 := (univ : Finset (USet F E)).powersetCard 3
  have hdc : ∑ E₃ ∈ U3, (S'.filter (E₃ ⊆ ·)).card = ∑ B ∈ S', (B.powersetCard 3).card := by
    simp only [card_filter]; rw [sum_comm]; refine sum_congr rfl fun B _ ↦ ?_
    rw [← card_filter]; congr 1; ext E₃
    simp only [U3, mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
  have hLHS : ∑ E₃ ∈ U3, (S'.filter (E₃ ⊆ ·)).card =
      (Fintype.card F + 1).choose 3 * ((Fintype.card F - 4) * (Fintype.card F - 16) / 6) := by
    rw [sum_congr rfl fun E₃ hE₃ ↦ card_filter_subset_espBlocks_six_three_sdiff_espZeroSixBlocks
        hF hE hm hm4 (mem_powersetCard.mp hE₃).2,
      sum_const, smul_eq_mul, card_powersetCard, card_univ, card_rootsOfUnity_card_add_one hF hE]
  obtain ⟨k, hk⟩ := six_dvd_card_sub_four hF hm (by omega)
  have h6eq : ((Fintype.card F - 4) * (Fintype.card F - 16) / 6) * (Fintype.card F + 1).choose 3 =
      (Fintype.card F - 4) * (Fintype.card F - 16) * (Fintype.card F + 1).choose 3 / 6 := by
    obtain ⟨q, hq⟩ : 6 ∣ (Fintype.card F - 4) * (Fintype.card F - 16) :=
      hk ▸ dvd_mul_of_dvd_left ⟨k, rfl⟩ _
    rw [hq, Nat.mul_div_cancel_left _ (by decide), mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hRHS : ∑ B ∈ S', (B.powersetCard 3).card = S'.card * 20 := by
    rw [sum_congr rfl fun B hB ↦ by
      rw [card_powersetCard, (mem_espBlocks_iff.mp (mem_sdiff.mp hB).1).1],
      sum_const, smul_eq_mul, show Nat.choose 6 3 = 20 by decide]
  rw [← Nat.mul_div_cancel S'.card (by decide : 0 < 20), ← hRHS, ← hdc, hLHS, mul_comm, h6eq,
    Nat.div_div_eq_div_mul]
/-- Repaired Lemma 2.8(2) (``): for even $m \ge 6$,
$\mathcal{B}_{\sigma_{6,3}, |F|+1} \setminus \mathcal{B}^0_{\sigma_{6,3}, |F|+1}$ forms a
$3$-$(|F| + 1, 6, (|F| - 4)(|F| - 16)/6)$ design. -/
theorem isTDesign_espBlocks_six_three_sdiff_espZeroSixBlocks
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm6 : 6 ≤ m) :
    (espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E).IsTDesign 3 (Fintype.card F + 1) 6
      ((Fintype.card F - 4) * (Fintype.card F - 16) / 6) := by
  have hq64 : 64 ≤ Fintype.card F := by simpa using card_ge_two_pow_of_le hF hm6
  obtain ⟨k, hk⟩ := six_dvd_card_sub_four hF hm (by omega); have hk10 : 10 ≤ k := by omega
  have hlam : 0 < (Fintype.card F - 4) * (Fintype.card F - 16) / 6 := by
    rw [hk, show Fintype.card F - 16 = 6 * (k - 2) by omega, show 6 * k * (6 * (k - 2)) =
      6 * (6 * k * (k - 2)) by ring, Nat.mul_div_cancel_left _ (by decide)]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  rw [isTDesign_iff]; refine ⟨card_rootsOfUnity_card_add_one hF hE, hlam,
    fun B hB ↦ (mem_espBlocks_iff.mp (mem_sdiff.mp hB).1).1, fun E₃ hE₃ ↦
    card_filter_subset_espBlocks_six_three_sdiff_espZeroSixBlocks hF hE hm (by omega) hE₃⟩
/-- **Erratum 1 ($m = 4$ counterexample to Lemma 2.8(2))**: if $|F| = 2^4$ and $|E| = (2^4)^2$,
then $\mathcal{B}_{\sigma_{6,3}, q+1} \setminus \mathcal{B}^0_{\sigma_{6,3}, q+1} = \emptyset$. -/
theorem espBlocks_six_three_sdiff_espZeroSixBlocks_eq_empty_of_four
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] (hF : Fintype.card F = 2 ^ 4)
    (hE : Fintype.card E = (2 ^ 4) ^ 2) : espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E = ∅ := by
  rw [← card_eq_zero, card_espBlocks_six_three_sdiff_espZeroSixBlocks hF hE (by decide) (by decide),
    hF]; decide
/-- **Erratum 1 (Failure of `IsTDesign` at $m = 4$)**: for $|F| = 2^4$ and $|E| = (2^4)^2$,
$\mathcal{B}_{\sigma_{6,3}, q+1} \setminus \mathcal{B}^0_{\sigma_{6,3}, q+1}$ is not a
$3$-$(|F| + 1, 6, l)$ design for any $l$. -/
theorem not_isTDesign_espBlocks_six_three_sdiff_espZeroSixBlocks_of_four
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ 4) (hE : Fintype.card E = (2 ^ 4) ^ 2) (l : ℕ) :
    ¬ (espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E).IsTDesign 3 (Fintype.card F + 1) 6 l := by
  rw [espBlocks_six_three_sdiff_espZeroSixBlocks_eq_empty_of_four hF hE]
  exact not_isTDesign_empty (by rw [card_rootsOfUnity_card_add_one hF hE, hF]; decide)
private noncomputable def gf256Subfield16 : Subfield (GaloisField 2 8) where
  carrier := {x : GaloisField 2 8 | x ^ 16 = x}; zero_mem' := zero_pow (by decide)
  one_mem' := one_pow 16
  add_mem' {a b} ha hb := by
    have h := add_pow_two_pow 4 a b
    rw [show (2 ^ 4 : ℕ) = 16 from rfl] at h; rw [Set.mem_ofPred_eq, h, ha, hb]
  neg_mem' {a} ha := by
    have _ : CharP (GaloisField 2 8) 2 := inferInstance; simpa [CharTwo.neg_eq] using ha
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, mul_pow, ha, hb]
  inv_mem' {a} ha := by rw [Set.mem_ofPred_eq, inv_pow, ha]
/-- **Erratum 1 (Concrete finite-field witness at $m = 4$)**: `gf256Subfield16 ⊆ GaloisField 2 8`
provides a concrete $(F, E)$ with $|F| = 16$, $|E| = 256$ where
$\mathcal{B}_{\sigma_{6,3}, 17} \setminus \mathcal{B}^0_{\sigma_{6,3}, 17} = \emptyset$ and fails
`IsTDesign 3 17 6 l` for all $l \in \mathbb{N}$. -/
theorem exists_counterexample_lemma28_m_eq_four :
    ∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Fintype.card F = 2 ^ 4 ∧ Fintype.card E = (2 ^ 4) ^ 2 ∧
        ∃ _ : DecidableEq (rootsOfUnity (Fintype.card F + 1) E),
          espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E = ∅ ∧
          ∀ l : ℕ, ¬ (espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E).IsTDesign
            3 (Fintype.card F + 1) 6 l := by classical
  have _ : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  have _ : Fintype gf256Subfield16 := Fintype.ofFinite _
  have hE : Fintype.card (GaloisField 2 8) = (2 ^ 4) ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card (p := 2) (n := 8) (by decide)
  have hF : Fintype.card gf256Subfield16 = 2 ^ 4 := by
    let p : Polynomial (GaloisField 2 8) := X ^ 16 - X
    let q : Polynomial (GaloisField 2 8) := X ^ 256 - X
    have hp_sep : p.Separable := by
      simpa [p] using galois_poly_separable (K := GaloisField 2 8) 2 16 (by decide)
    have hq_splits : q.Splits := by
      have hc : Nat.card (GaloisField 2 8) = 256 := by rw [Nat.card_eq_fintype_card, hE]; norm_num
      have hsp := splits_X_pow_nat_card_sub_X (K := GaloisField 2 8); rwa [hc] at hsp
    have hpq : p ∣ q := by
      rw [show p = X * (X ^ 15 - 1) by simp [p]; ring, show q = X * (X ^ 255 - 1) by simp [q]; ring]
      refine mul_dvd_mul_left X ?_
      rw [show (X ^ 255 - 1 : Polynomial (GaloisField 2 8)) = (X ^ 15) ^ 17 - 1 ^ 17 by ring]
      exact sub_dvd_pow_sub_pow _ 1 17
    have hq0 : q ≠ 0 := fun h0 ↦ by
      have hd := congrArg natDegree h0
      rw [show q = X ^ 256 - C 1 * X by simp [q], natDegree_sub_eq_left_of_natDegree_lt (by simp),
        natDegree_X_pow, natDegree_zero] at hd; omega
    have hp_deg : p.natDegree = 16 := by
      dsimp only [p]; rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hp_deg; omega
    let f : gf256Subfield16 → p.roots.toFinset := fun x ↦ ⟨(x : GaloisField 2 8),
      Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr
        (by simp only [IsRoot, p, eval_sub, eval_pow, eval_X, sub_eq_zero]; exact x.2))⟩
    rw [Fintype.card_of_bijective (f := f) ⟨fun _ _ h ↦ Subtype.ext (congrArg
      (fun z : p.roots.toFinset ↦ (z : GaloisField 2 8)) h), fun ⟨y, hy⟩ ↦ ⟨⟨y,
        (by simpa [p, sub_eq_zero] using (mem_roots hp0).mp (Multiset.mem_toFinset.mp hy) :
          y ^ 16 = y)⟩, rfl⟩⟩, Fintype.card_coe, Multiset.toFinset_card_of_nodup
      (nodup_roots hp_sep), ← (hq_splits.of_dvd hq0 hpq).natDegree_eq_card_roots, hp_deg]; norm_num
  exact ⟨gf256Subfield16, GaloisField 2 8, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hF, hE, inferInstance,
    espBlocks_six_three_sdiff_espZeroSixBlocks_eq_empty_of_four hF hE,
    fun l ↦ not_isTDesign_espBlocks_six_three_sdiff_espZeroSixBlocks_of_four hF hE l⟩
end LemmaTwoEight

/-! ### 5. Theorems 2.9 (``) and 2.10 (``): $u$-Variant Equality -/

section TheoremsTwoNineTen
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {m : ℕ}
private lemma espShiftEval_choose_cast {E' : Type*} [Field E'] [CharP E' 2] (n k : ℕ)
    (h : Nat.choose n k % 2 = 0) : ((Nat.choose n k : ℕ) : E') = 0 := by
  rw [CharP.cast_eq_zero_iff E' 2]; exact Nat.dvd_of_mod_eq_zero h
private lemma espShiftEval_five_two_eq (hF : Fintype.card F = 2 ^ m)
    {B : Finset (USet F E)} (hB : B.card = 5) (a : E) : espShiftEval 2 B a = espEval 2 B := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF; rw [espShiftEval_eq_sum 2 B a, hB]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub]
  rw [espShiftEval_choose_cast 5 2 rfl, espShiftEval_choose_cast 4 1 rfl]; simp
private lemma espShiftEval_six_three_eq (hF : Fintype.card F = 2 ^ m)
    {B : Finset (USet F E)} (hB : B.card = 6) (a : E) : espShiftEval 3 B a = espEval 3 B := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF; rw [espShiftEval_eq_sum 3 B a, hB]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub]
  rw [espShiftEval_choose_cast 6 3 rfl, espShiftEval_choose_cast 5 2 rfl,
    espShiftEval_choose_cast 4 1 rfl]; simp
/-- Theorem 2.9 (``, `main.tex` line 294): in characteristic $2$,
$\mathcal{B}^u_{\sigma_{5,2}, q+1} = \mathcal{B}_{\sigma_{5,2}, q+1}$. -/
theorem espUBlocks_five_two_eq_espBlocks [Fintype E] (hF : Fintype.card F = 2 ^ m) :
    espUBlocks F (E := E) 5 2 = espBlocks F (E := E) 5 2 := by
  ext B; rw [mem_espUBlocks_iff, mem_espBlocks_iff]
  refine and_congr_right fun hB5 ↦ ⟨fun ⟨a, ha⟩ ↦ by rwa [espShiftEval_five_two_eq hF hB5] at ha,
    fun h2 ↦ ⟨1, by rwa [espShiftEval_five_two_eq hF hB5]⟩⟩
/-- Theorem 2.9 (``, `main.tex` line 294): for $m \ge 4$ even,
$(U_{|F|+1}(E), \mathcal{B}^u_{\sigma_{5,2}, |F|+1})$ forms a Steiner system $S(3, 5, |F| + 1)$. -/
theorem isSteinerSystem_espUBlocks_five_two [Fintype E] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) :
    (espUBlocks F (E := E) 5 2).IsSteinerDesign 3 5 (Fintype.card F + 1) :=
  espUBlocks_five_two_eq_espBlocks (E := E) hF ▸ isSteinerSystem_espBlocks_five_two hF hE hm
/-- Theorem 2.10 (``, `main.tex` line 301): in characteristic $2$,
$\mathcal{B}^u_{\sigma_{6,3}, q+1} = \mathcal{B}_{\sigma_{6,3}, q+1}$. -/
theorem espUBlocks_six_three_eq_espBlocks [Fintype E] (hF : Fintype.card F = 2 ^ m) :
    espUBlocks F (E := E) 6 3 = espBlocks F (E := E) 6 3 := by
  ext B; rw [mem_espUBlocks_iff, mem_espBlocks_iff]
  refine and_congr_right fun hB6 ↦ ⟨fun ⟨a, ha⟩ ↦ by rwa [espShiftEval_six_three_eq hF hB6] at ha,
    fun h3 ↦ ⟨1, by rwa [espShiftEval_six_three_eq hF hB6]⟩⟩
/-- Theorem 2.10(1) (``, `main.tex` line 303): for even $m \ge 4$,
$\mathcal{B}^u_{\sigma_{6,3}, |F|+1}$ is a $3$-$(|F| + 1, 6, (|F| - 4)^2 / 6)$ design. -/
theorem isTDesign_espUBlocks_six_three_of_even [Fintype E] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    (espUBlocks F (E := E) 6 3).IsTDesign 3 (Fintype.card F + 1) 6
      ((Fintype.card F - 4) ^ 2 / 6) :=
  espUBlocks_six_three_eq_espBlocks (E := E) hF ▸
    isTDesign_espBlocks_six_three_of_even hF hE hm hm4
/-- Theorem 2.10(2) (``, `main.tex` line 305): for odd $m \ge 5$,
$\mathcal{B}^u_{\sigma_{6,3}, |F|+1}$ is a $4$-$(|F| + 1, 6, (|F| - 8) / 2)$ design. -/
theorem isTDesign_espUBlocks_six_three_of_odd [Fintype E] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (espUBlocks F (E := E) 6 3).IsTDesign 4 (Fintype.card F + 1) 6 ((Fintype.card F - 8) / 2) :=
  espUBlocks_six_three_eq_espBlocks (E := E) hF ▸
    isTDesign_espBlocks_six_three_of_odd hF hE hm_odd hm5
end TheoremsTwoNineTen

end Papers.arxiv_2106_10903
