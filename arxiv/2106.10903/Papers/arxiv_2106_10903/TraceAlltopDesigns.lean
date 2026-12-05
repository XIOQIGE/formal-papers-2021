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

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2106_10903.EspVariantFiveSix
public import Papers.arxiv_2106_10903.PglAlltopCount
public import Papers.arxiv_2106_10903.TraceCodeCore

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Trace-Code $t$-Designs and Alltop's $4$-$(q+1, 5, 5)$ Family (`arXiv:2106.10903`, §5)

Formalizes Section 5 of Yan and Zhou (`arXiv:2106.10903`): Theorem 5.2 (``),
Example 5.3, Lemma 5.4 (``), Corollary 5.5, Corollary 5.9 (``),
Lemma 5.12 (``), and Theorem 5.13.
Source: `main.tex`, lines 793–828 and 928–989. Errata: none.
-/

public section
namespace Papers.arxiv_2106_10903
open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise
open Finset InformationTheory PaperLib.InformationTheory Polynomial

private abbrev UCircle (F E : Type*) [Fintype F] [Field E] := rootsOfUnity (Fintype.card F + 1) E
private abbrev uval {n} {K : Type*} [CommMonoid K] (u : rootsOfUnity n K) : K := ((u : Kˣ) : K)

private lemma card_ge_two_pow_td {F : Type*} [Fintype F] {m k : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hk : k ≤ m) : 2 ^ k ≤ Fintype.card F :=
  hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk

private lemma card_of_univ_sdiff_eq {α : Type*} [Fintype α] [DecidableEq α] {q k : ℕ}
    (hc : Fintype.card α = q + 1) {B : Finset α} (h : (univ \ B).card = k) :
    B.card = q + 1 - k := by
  rw [← Finset.sdiff_sdiff_eq_self (subset_univ B), card_sdiff_of_subset (subset_univ _),
    card_univ, hc, h]

private lemma submodule_hammingMinDist_eq {α F : Type*} [Fintype α] [Field F] [DecidableEq F]
    (C0 : Submodule F (α → F)) {d : ℕ} (c₀ : α → F) (hc₀ : c₀ ∈ C0) (hw₀ : hammingNorm c₀ = d)
    (hd0 : 0 < d) (hlb : ∀ c ∈ C0, c ≠ 0 → d ≤ hammingNorm c) :
    (C0 : Set (α → F)).hammingMinDist = d := by
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by subst h0; simp at hw₀; omega
  have hne : C0.toAddSubgroup ≠ ⊥ := fun h0 ↦ hc₀_ne <| by
    simpa using (h0 ▸ (hc₀ : c₀ ∈ C0.toAddSubgroup) : c₀ ∈ (⊥ : AddSubgroup (α → F)))
  exact le_antisymm (hw₀ ▸ Set.hammingMinDist_le_hammingNorm C0.zero_mem hc₀ hc₀_ne)
    ((Set.le_hammingMinDist_iff_hammingNorm hne).mpr hlb)

/-! ### 1. Theorem 5.2 (``), Scalar Uniqueness, and Example 5.3 -/
section TheoremFiveTwo

private lemma supp_of_zeroSet_eq {n : ℕ} {K α : Type*} [Field K] [Fintype K] [Zero α]
    [DecidableEq (rootsOfUnity n K)] {f : rootsOfUnity n K → α} {B : Finset (rootsOfUnity n K)}
    (hz : zeroSet f = univ \ B) (u : rootsOfUnity n K) : u ∈ B ↔ f u ≠ 0 := by
  have hu : u ∈ zeroSet f ↔ f u = 0 := mem_zeroSet_iff
  simp only [hz, mem_sdiff, mem_univ, true_and] at hu; tauto

private lemma traceWord123_zeroSet_compl_of_supp {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m k : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) (hk : k ≤ 6) {a b d : E}
    {B : Finset (UCircle F E)} [DecidableEq (UCircle F E)] (hB : B.card = Fintype.card F - k)
    (hs : ∀ u, u ∈ B ↔ traceWord123 F a b d u ≠ 0) : (a, b, d) ≠ (0, 0, 0) ∧
      zeroSet (traceWord123 F a b d) = univ \ B ∧ #(zeroSet (traceWord123 F a b d)) = k + 1 := by
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm4
  have hz : zeroSet (traceWord123 F a b d) = univ \ B := by ext u; simp [mem_zeroSet_iff, hs u]
  refine ⟨?_, hz, by rw [hz, card_sdiff_of_subset (subset_univ B), card_univ,
    card_rootsOfUnity_card_add_one hF hE, hB]; omega⟩
  rintro ⟨rfl, rfl, rfl⟩
  rw [show B = ∅ by ext u; simpa [traceWord123_apply] using hs u, card_empty] at hB; omega

private lemma traceWord123_zeroSet_of_wt {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] {m k : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) (hk : k ≤ 6) {a b d : E}
    (hw : hammingNorm (traceWord123 F a b d) = Fintype.card F - k) :
    (a, b, d) ≠ (0, 0, 0) ∧ #(zeroSet (traceWord123 F a b d)) = k + 1 := by
  classical
  exact (traceWord123_zeroSet_compl_of_supp hF hE hm4 hk (a := a) (b := b) (d := d)
    (B := univ.filter fun u ↦ traceWord123 F a b d u ≠ 0) hw (by simp)).imp_right And.right

private lemma traceWord123_smul_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (x y s : E) {τ₁ τ₂ : F} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) :
    ∃ α : F, α ≠ 0 ∧ traceWord123 F (algebraMap F E τ₁ * x / s) (algebraMap F E τ₁ * y / s)
      (algebraMap F E τ₁ / s) = α • traceWord123 F (algebraMap F E τ₂ * x / s)
      (algebraMap F E τ₂ * y / s) (algebraMap F E τ₂ / s) := by
  have hτ₂E : algebraMap F E τ₂ ≠ 0 := (_root_.map_ne_zero (algebraMap F E)).mpr hτ₂
  refine ⟨τ₁ / τ₂, div_ne_zero hτ₁ hτ₂, funext fun u ↦ ?_⟩
  have h (w : E) : algebraMap F E τ₁ * w / s = (algebraMap F E τ₁ / algebraMap F E τ₂) *
      (algebraMap F E τ₂ * w / s) := by rw [mul_div_assoc', ← mul_assoc, div_mul_cancel₀ _ hτ₂E]
  rw [Pi.smul_apply, traceWord123_apply, traceWord123_apply, ← LinearMap.map_smul]
  congr 1
  rw [Algebra.smul_def, map_div₀, h x, h y,
    show algebraMap F E τ₁ / s = (algebraMap F E τ₁ / algebraMap F E τ₂) *
      (algebraMap F E τ₂ / s) from by simpa using h 1]
  ring

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}

/-- Weight-$(q - 5)$ supports of $\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$ equal the
supplementary block family of $\mathcal{B}_{\sigma_{6,3}, q+1}$ (`Lemma 5.1(1)`). -/
theorem weightSupportBlocks_traceCode123_card_sub_five (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) :
    weightSupportBlocks (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) (Fintype.card F - 5) =
      (espBlocks F (E := E) 6 3).supplementaryBlocks := by
  classical
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm4
  ext B; rw [mem_weightSupportBlocks_iff, Finset.mem_supplementaryBlocks]
  refine ⟨fun ⟨hB, c, hc, hs⟩ ↦ ?_, fun hcomp ↦ ?_⟩
  · obtain ⟨a, b, d, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hc
    obtain ⟨hne, hz, hzc⟩ := traceWord123_zeroSet_compl_of_supp hF hE hm4 (by decide) hB hs
    obtain ⟨B', hB', τ, hτ0, ha, hb, hc'⟩ := (card_zeroSet_traceWord123_eq_six_iff hF hE hne).mp hzc
    subst ha hb hc'; rwa [← hz, zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hB' hτ0]
  · have h6 : (univ \ B).card = 6 := (mem_espBlocks_iff.mp hcomp).1
    let s := charTwoSqrt123 (espEval 6 (univ \ B))
    exact ⟨by rw [card_of_univ_sdiff_eq (card_rootsOfUnity_card_add_one hF hE) h6]; omega,
      traceWord123 F (algebraMap F E (1 : F) * espEval 2 (univ \ B) / s)
        (algebraMap F E (1 : F) * espEval 1 (univ \ B) / s) (algebraMap F E (1 : F) / s),
      (mem_traceCode_cyclicCode123_iff hF hE).mpr ⟨_, _, _, rfl⟩,
      supp_of_zeroSet_eq (zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hcomp one_ne_zero)⟩

/-- Weight-$(q - 4)$ supports of $\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$ equal the
supplementary block family of $\mathcal{B}^b_{\sigma_{5,3}, q+1}$ (`Lemma 5.1(2)`). -/
theorem weightSupportBlocks_traceCode123_card_sub_four (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) :
    weightSupportBlocks (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) (Fintype.card F - 4) =
      (espBBlocks F (E := E) 5 3).supplementaryBlocks := by
  classical
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm4
  ext B; rw [mem_weightSupportBlocks_iff, Finset.mem_supplementaryBlocks]
  refine ⟨fun ⟨hB, c, hc, hs⟩ ↦ ?_, fun hcomp ↦ ?_⟩
  · obtain ⟨a, b, d, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hc
    obtain ⟨hne, hz, hzc⟩ := traceWord123_zeroSet_compl_of_supp hF hE hm4 (by decide) hB hs
    obtain ⟨B', hB', u_i, hui, hshift, τ, hτ0, ha, hb, hc'⟩ :=
      (card_zeroSet_traceWord123_eq_five_iff hF hE hne).mp hzc
    subst ha hb hc'; rwa [← hz, zeroSet_traceWord123_eq_of_espShiftEval_three_eq_zero hF hE
      (mem_espBBlocks_iff.mp hB').1 hui hshift hτ0]
  · obtain ⟨h5, u_i, hui, hshift⟩ := mem_espBBlocks_iff.mp hcomp
    let s := charTwoSqrt123 (uval u_i * espEval 5 (univ \ B))
    exact ⟨by rw [card_of_univ_sdiff_eq (card_rootsOfUnity_card_add_one hF hE) h5]; omega,
      traceWord123 F (algebraMap F E (1 : F) * (espEval 2 (univ \ B) + uval u_i *
        espEval 1 (univ \ B)) / s) (algebraMap F E (1 : F) * (espEval 1 (univ \ B) + uval u_i) / s)
        (algebraMap F E (1 : F) / s), (mem_traceCode_cyclicCode123_iff hF hE).mpr ⟨_, _, _, rfl⟩,
      supp_of_zeroSet_eq (zeroSet_traceWord123_eq_of_espShiftEval_three_eq_zero hF hE h5 hui hshift
        one_ne_zero)⟩

/-- Weight-$(q - 5)$ codewords of $\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$ support a
supplementary $4$-design of $\mathcal{B}_{\sigma_{6,3}, q+1}$ for odd $m \ge 5$. -/
theorem supportsTDesign_traceCode123_card_sub_five (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    SupportsTDesign (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 4 (Fintype.card F + 1)
      (Fintype.card F - 5) (((Fintype.card F - 8) / 2) * (Fintype.card F - 3).choose 6 /
        (Fintype.card F - 3).choose 2) := by
  have hq32 : 32 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm5
  rw [supportsTDesign_def, weightSupportBlocks_traceCode123_card_sub_five hF hE (by omega)]
  simpa [show Fintype.card F + 1 - 6 = Fintype.card F - 5 by omega,
    show Fintype.card F + 1 - 4 = Fintype.card F - 3 by omega] using
    (isTDesign_espBlocks_six_three_of_odd hF hE hm_odd hm5).supplementaryBlocks (by omega)

/-- **Theorem 5.2** (``, `main.tex` lines 793–803): for odd $m \ge 5$, weight-$(q - 4)$
supports of $\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$ form a
$4$-$(q + 1, q - 4, \binom{q - 4}{4})$ design supplementary to $\mathcal{B}^b_{\sigma_{5,3}, q+1}$.
-/
theorem supportsTDesign_traceCode123_card_sub_four (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    SupportsTDesign (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 4 (Fintype.card F + 1)
      (Fintype.card F - 4) ((Fintype.card F - 4).choose 4) ∧
      Nonempty (SteinerTriple.Iso
        (weightSupportBlocks (traceCode F (cyclicCode123 F E) :
          Set (rootsOfUnity (Fintype.card F + 1) E → F)) (Fintype.card F - 4))
        (espBBlocks F (E := E) 5 3).supplementaryBlocks) ∧
      (espBBlocks F (E := E) 5 3).IsTDesign 4 (Fintype.card F + 1) 5 5 := by
  have hq32 : 32 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm5
  have hB := isTDesign_espBBlocks_five_three_of_odd hF hE hm_odd
  have hw := weightSupportBlocks_traceCode123_card_sub_four hF hE (by omega)
  refine ⟨?_, ⟨hw ▸ SteinerTriple.Iso.refl _⟩, hB⟩; rw [supportsTDesign_def, hw]
  have hdes := hB.supplementaryBlocks (by omega : 4 + 5 ≤ Fintype.card F + 1)
  rwa [show Fintype.card F + 1 - 5 = Fintype.card F - 4 by omega, show 5 * (Fintype.card F + 1 -
    4).choose 5 / (Fintype.card F + 1 - 4).choose (5 - 4) = (Fintype.card F - 4).choose 4 by
    rw [show Fintype.card F + 1 - 4 = Fintype.card F - 3 by omega, show 5 - 4 = 1 by rfl,
      Nat.choose_one_right, mul_comm 5 _, show Fintype.card F - 3 = Fintype.card F - 4 + 1 by
      omega, ← Nat.add_one_mul_choose_eq]; exact Nat.mul_div_right _ (by omega)] at hdes

/-- For odd $m \ge 5$, $\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$ has minimum distance
$q - 5$. -/
theorem hammingMinDist_traceCode_cyclicCode123 [DecidableEq F] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (traceCode F (cyclicCode123 F E) :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)).hammingMinDist = Fintype.card F - 5 := by
  classical
  have hq32 : 32 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm5
  obtain ⟨B, hB⟩ := (supportsTDesign_def _ _ _ _ _ |>.mp
    (supportsTDesign_traceCode123_card_sub_five hF hE hm_odd hm5)).nonempty (by omega)
  obtain ⟨c, hc, hcwt, _⟩ := mem_weightSupportBlocks.mp hB
  refine submodule_hammingMinDist_eq _ c hc hcwt (by omega) fun w hw hw0 ↦ ?_
  obtain ⟨a, b, d, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hw
  refine card_sub_five_le_hammingNorm_traceWord123 hF hE ?_; rintro ⟨rfl, rfl, rfl⟩
  exact hw0 (funext fun _ ↦ by simp [traceWord123_apply])

/-- Scalar uniqueness for weight-$(q - 5)$ codewords of
$\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$. -/
theorem scalar_unique_traceCode123_card_sub_five [DecidableEq F] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m)
    {c₁ c₂ : rootsOfUnity (Fintype.card F + 1) E → F}
    (hc₁ : c₁ ∈ traceCode F (cyclicCode123 F E)) (hc₂ : c₂ ∈ traceCode F (cyclicCode123 F E))
    (hw₁ : hammingNorm c₁ = Fintype.card F - 5) (hw₂ : hammingNorm c₂ = Fintype.card F - 5)
    (hsupp : ∀ u, c₁ u ≠ 0 ↔ c₂ u ≠ 0) : ∃ α : F, α ≠ 0 ∧ c₁ = α • c₂ := by
  obtain ⟨a₁, b₁, d₁, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hc₁
  obtain ⟨a₂, b₂, d₂, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hc₂
  obtain ⟨hne₁, hz₁⟩ := traceWord123_zeroSet_of_wt hF hE hm4 (by decide) hw₁
  obtain ⟨hne₂, hz₂⟩ := traceWord123_zeroSet_of_wt hF hE hm4 (by decide) hw₂
  obtain ⟨B₁, hB₁, τ₁, hτ₁, ha₁, hb₁, hd₁⟩ :=
    (card_zeroSet_traceWord123_eq_six_iff hF hE hne₁).mp hz₁
  obtain ⟨B₂, hB₂, τ₂, hτ₂, ha₂, hb₂, hd₂⟩ :=
    (card_zeroSet_traceWord123_eq_six_iff hF hE hne₂).mp hz₂
  subst ha₁ hb₁ hd₁ ha₂ hb₂ hd₂
  obtain rfl : B₁ = B₂ := (zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hB₁ hτ₁).symm.trans
    ((Finset.ext fun u ↦ by simpa [mem_zeroSet_iff] using not_iff_not.mpr (hsupp u)).trans
      (zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hB₂ hτ₂))
  exact traceWord123_smul_eq (E := E) _ _ _ hτ₁ hτ₂

/-- For odd $m$, scalar uniqueness for weight-$(q - 4)$ codewords of
$\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$. -/
theorem scalar_unique_traceCode123_card_sub_four [DecidableEq F] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm4 : 4 ≤ m)
    {c₁ c₂ : rootsOfUnity (Fintype.card F + 1) E → F}
    (hc₁ : c₁ ∈ traceCode F (cyclicCode123 F E)) (hc₂ : c₂ ∈ traceCode F (cyclicCode123 F E))
    (hw₁ : hammingNorm c₁ = Fintype.card F - 4) (hw₂ : hammingNorm c₂ = Fintype.card F - 4)
    (hsupp : ∀ u, c₁ u ≠ 0 ↔ c₂ u ≠ 0) : ∃ α : F, α ≠ 0 ∧ c₁ = α • c₂ := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  obtain ⟨a₁, b₁, d₁, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hc₁
  obtain ⟨a₂, b₂, d₂, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hc₂
  obtain ⟨hne₁, hz₁⟩ := traceWord123_zeroSet_of_wt hF hE hm4 (by decide) hw₁
  obtain ⟨hne₂, hz₂⟩ := traceWord123_zeroSet_of_wt hF hE hm4 (by decide) hw₂
  obtain ⟨B₁, hB₁, u₁, hu₁, hs₁, τ₁, hτ₁, ha₁, hb₁, hd₁⟩ :=
    (card_zeroSet_traceWord123_eq_five_iff hF hE hne₁).mp hz₁
  obtain ⟨B₂, hB₂, u₂, hu₂, hs₂, τ₂, hτ₂, ha₂, hb₂, hd₂⟩ :=
    (card_zeroSet_traceWord123_eq_five_iff hF hE hne₂).mp hz₂
  have hB₁_5 := (mem_espBBlocks_iff.mp hB₁).1; have hB₂_5 := (mem_espBBlocks_iff.mp hB₂).1
  subst ha₁ hb₁ hd₁ ha₂ hb₂ hd₂
  obtain rfl : B₁ = B₂ := (zeroSet_traceWord123_eq_of_espShiftEval_three_eq_zero hF hE hB₁_5 hu₁
    hs₁ hτ₁).symm.trans ((Finset.ext fun u ↦ by
      simpa [mem_zeroSet_iff] using not_iff_not.mpr (hsupp u)).trans
      (zeroSet_traceWord123_eq_of_espShiftEval_three_eq_zero hF hE hB₂_5 hu₂ hs₂ hτ₂))
  rw [espShiftEval_three_of_card_five_eq hB₁_5, CharTwo.add_eq_zero] at hs₁ hs₂
  obtain rfl : u₁ = u₂ := unitVal_injective
    (mul_right_cancel₀ (espEval_two_ne_zero_of_odd hF hE hm_odd hB₁_5) (hs₁.symm.trans hs₂))
  exact traceWord123_smul_eq (E := E) _ _ _ hτ₁ hτ₂

/-- **Example 5.3** (`main.tex` lines 805–811): for $q = 2^5 = 32$,
$\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$ is a $[33, 6, 27]$ code with $A_{27} = 1014816$,
$A_{28} = 1268520$, supporting a $4$-$(33, 27, 14040)$ design and a $4$-$(33, 28, 20475)$ design. -/
theorem example5_3_traceCode123 [DecidableEq F] (hF : Fintype.card F = 2 ^ 5)
    (hE : Fintype.card E = (2 ^ 5) ^ 2) :
    Fintype.card (rootsOfUnity (Fintype.card F + 1) E) = 33 ∧
      Module.finrank F (traceCode F (cyclicCode123 F E)) = 6 ∧
      (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)).hammingMinDist = 27 ∧
      (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)).weightDistribution 27 = 1014816 ∧
      (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)).weightDistribution 28 = 1268520 ∧
      SupportsTDesign (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 4 33 27 14040 ∧
      SupportsTDesign (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 4 33 28 20475 := by
  have hm_odd : Odd 5 := ⟨2, rfl⟩; have hq32 : Fintype.card F = 32 := by rw [hF]; decide
  have h27 : Fintype.card F - 5 = 27 := hq32 ▸ rfl; have h28 : Fintype.card F - 4 = 28 := hq32 ▸ rfl
  let C0 := traceCode F (cyclicCode123 F E); let C : Set (UCircle F E → F) := C0
  have hdist (w b : ℕ) (hb : #(weightSupportBlocks C w) = b) (hw0 : 0 < w)
      (huniq : ∀ c₁ ∈ C0, ∀ c₂ ∈ C0, hammingNorm c₁ = w → hammingNorm c₂ = w →
        (∀ u, c₁ u ≠ 0 ↔ c₂ u ≠ 0) → ∃ α : F, α ≠ 0 ∧ c₁ = α • c₂) :
      C.weightDistribution w = b * 31 := by
    have hm := card_weightSupportBlocks_mul_eq_weightDistribution (C := C0) hw0 huniq
    change #(weightSupportBlocks C w) * (Fintype.card F - 1) = C.weightDistribution w at hm
    rw [hb, show Fintype.card F - 1 = 31 from hq32 ▸ rfl] at hm
    exact hm.symm
  have hb27 : #(weightSupportBlocks C 27) = 32736 := by
    rw [← h27, show C = _ from rfl, weightSupportBlocks_traceCode123_card_sub_five hF hE
      (by decide), card_supplementaryBlocks, (isTDesign_espBlocks_six_three_of_odd hF hE hm_odd
      le_rfl).card_blocks_eq (by decide), hq32]; decide
  have hb28 : #(weightSupportBlocks C 28) = 40920 := by
    rw [← h28, show C = _ from rfl, weightSupportBlocks_traceCode123_card_sub_four hF hE
      (by decide), card_supplementaryBlocks, (isTDesign_espBBlocks_five_three_of_odd hF hE
      hm_odd).card_blocks_eq (by decide), hq32]; decide
  have hcast {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ} (hS : SupportsTDesign C 4 a₁ a₂ a₃) (h₁ : a₁ = b₁)
      (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) : SupportsTDesign C 4 b₁ b₂ b₃ := h₁ ▸ h₂ ▸ h₃ ▸ hS
  refine ⟨by rw [card_rootsOfUnity_card_add_one hF hE, hq32], finrank_traceCode_cyclicCode123 hF hE
    (by decide : 4 ≤ 5), by rw [hammingMinDist_traceCode_cyclicCode123 hF hE hm_odd le_rfl, h27],
    hdist 27 32736 hb27 (by decide) fun _ hc₁ _ hc₂ hw₁ hw₂ ↦
      scalar_unique_traceCode123_card_sub_five hF hE (by decide) hc₁ hc₂ (hw₁.trans h27.symm)
        (hw₂.trans h27.symm),
    hdist 28 40920 hb28 (by decide) fun _ hc₁ _ hc₂ hw₁ hw₂ ↦
      scalar_unique_traceCode123_card_sub_four hF hE hm_odd (by decide) hc₁ hc₂
        (hw₁.trans h28.symm) (hw₂.trans h28.symm),
    hcast (supportsTDesign_traceCode123_card_sub_five hF hE hm_odd le_rfl)
      (hq32 ▸ rfl) (hq32 ▸ rfl) (by rw [hq32]; decide),
    hcast (supportsTDesign_traceCode123_card_sub_four hF hE hm_odd le_rfl).1
      (hq32 ▸ rfl) (hq32 ▸ rfl) (by rw [hq32]; decide)⟩
end TheoremFiveTwo

/-! ### 2. Lemma 5.4 (``) and Corollary 5.5 -/
section LemmaFiveFourAndCorollaryFiveFive

private abbrev S35 (F : Type*) [Fintype F] : Finset ℕ :=
  {3, 5, Fintype.card F - 2, Fintype.card F - 4}

private lemma espEval_image_two_pow {n k : ℕ} {E : Type*} [Field E] [CharP E 2]
    [DecidableEq (rootsOfUnity n E)] (f : rootsOfUnity n E ↪ rootsOfUnity n E)
    (B : Finset (rootsOfUnity n E)) (l : ℕ) (hf : ∀ u, uval u ^ 2 ^ k = uval (f u)) :
    espEval l (B.image f) = (espEval l B) ^ 2 ^ k := by
  rw [← map_eq_image, espEval_eq_sum_powersetCard, espEval_eq_sum_powersetCard, powersetCard_map,
    sum_map, sum_pow_two_pow]
  exact sum_congr rfl fun I _ ↦ by
    simpa [prod_map, ← prod_pow] using prod_congr rfl fun x (_ : x ∈ I) ↦ (hf x).symm

private lemma espEval_two_sq_add_espEval_one_mul_three_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m) {B : Finset (UCircle F E)}
    (hB4 : B.card = 4) : (∃ a : UCircle F E, espShiftEval 2 B (uval a) = 0) ↔
      (espEval 2 B) ^ 2 + espEval 1 B * espEval 3 B = 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h1ne := espEval_one_ne_zero_of_card_four hF hB4
  have h4ne : espEval 4 B ≠ 0 := hB4 ▸ espEval_card_ne_zero B
  have hrec {l : ℕ} (hl : l ≤ 2) : espEval (4 - l) B = espEval 4 B *
      espEval l B ^ Fintype.card F := by
    simpa [hB4] using espEval_card_sub_eq_mul_pow hF (B := B) (l := l) (by omega)
  have hpow {l : ℕ} (hl : l ≤ 2) : espEval l B ^ (Fintype.card F + 1) =
      espEval (4 - l) B / espEval 4 B * espEval l B := by
    rw [hrec hl, mul_div_cancel_left₀ _ h4ne, ← pow_succ]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hdisc ↦ ?_⟩
  · rw [espShiftEval_two_of_card_four hF hB4, CharTwo.add_eq_zero] at ha
    have hp := congrArg (fun x ↦ espEval 4 B * x ^ (Fintype.card F + 1)) ha
    rw [mul_pow, unitVal_pow_eq_one a, one_mul, hpow (by decide : 1 ≤ 2),
      hpow (by decide : 2 ≤ 2), ← mul_assoc, mul_div_cancel₀ _ h4ne, ← mul_assoc,
      mul_div_cancel₀ _ h4ne] at hp; exact CharTwo.add_eq_zero.mpr (by linear_combination hp)
  · have h3ne : espEval 3 B ≠ 0 :=
      hrec (by decide : 1 ≤ 2) ▸ mul_ne_zero h4ne (by simp [h1ne])
    have h2ne : espEval 2 B ≠ 0 :=
      fun h2 ↦ (mul_eq_zero.mp (by simpa [h2] using hdisc)).elim h1ne h3ne
    obtain ⟨a, ha⟩ := exists_rootsOfUnity_iff.mpr ⟨div_ne_zero h2ne h1ne, by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h1ne), hpow (by decide : 1 ≤ 2),
        hpow (by decide : 2 ≤ 2)]
      field_simp [h4ne]; linear_combination CharTwo.add_eq_zero.mp hdisc⟩
    exact ⟨a, by rw [espShiftEval_two_of_card_four hF hB4]; simpa [uval, ha,
      div_mul_cancel₀ _ h1ne] using CharTwo.add_self_eq_zero (espEval 2 B)⟩

private lemma mem_dual_cyclicCode35_iff {F E : Type*} [Fintype F] [Field E] [Fintype E]
    {f : UCircle F E → E} : f ∈ (cyclicCode35 F E).euclideanDual ↔
      ∀ s ∈ S35 F, ∑ u : UCircle F E, f u * uval u ^ s = 0 := by
  rw [Submodule.mem_euclideanDual]; refine ⟨fun hf s hs ↦ ?_, fun h c hc ↦ ?_⟩
  · have hc : (fun u : UCircle F E ↦ uval u ^ s) ∈ cyclicCode35 F E := by
      rw [mem_cyclicCode35_iff]; simp only [S35, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> [exact ⟨1, 0, 0, 0, fun _ ↦ by ring⟩;
        exact ⟨0, 1, 0, 0, fun _ ↦ by ring⟩; exact ⟨0, 0, 1, 0, fun _ ↦ by ring⟩;
        exact ⟨0, 0, 0, 1, fun _ ↦ by ring⟩]
    simpa [dotProduct, mul_comm] using hf _ hc
  · obtain ⟨a₃, a₅, b₃, b₅, hcu⟩ := mem_cyclicCode35_iff.mp hc
    have ht (s : ℕ) (hs : s ∈ S35 F) : ∑ u : UCircle F E, ((u : Eˣ) : E) ^ s * f u = 0 := by
      simpa [mul_comm] using h s hs
    simp only [dotProduct, hcu, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ht 3 (by simp),
      ht 5 (by simp), ht (Fintype.card F - 2) (by simp), ht (Fintype.card F - 4) (by simp),
      mul_zero, add_zero]

private lemma espEval_four_root {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) {W : Finset (UCircle F E)} (hW4 : W.card = 4)
    {w : UCircle F E} (hw : w ∈ W) : uval w ^ 4 + espEval 1 W * uval w ^ 3 +
      espEval 2 W * uval w ^ 2 + espEval 3 W * uval w + espEval 4 W = 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hpr := prod_add_eq_sum_espEval (uval w) W
  rw [prod_eq_zero hw (CharTwo.add_self_eq_zero _), hW4] at hpr
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, espEval_zero, mul_one,
    Nat.reduceSub, pow_zero, pow_one, one_mul] at hpr; linear_combination -hpr

private lemma espEval_four_moment_rel {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) {W : Finset (UCircle F E)} (hW4 : W.card = 4)
    (y : UCircle F E → E) (j : ℕ) : ∑ w ∈ W, y w * uval w ^ (j + 4) + espEval 1 W *
      ∑ w ∈ W, y w * uval w ^ (j + 3) + espEval 2 W * ∑ w ∈ W, y w * uval w ^ (j + 2) +
      espEval 3 W * ∑ w ∈ W, y w * uval w ^ (j + 1) + espEval 4 W * ∑ w ∈ W, y w * uval w ^ j =
      0 := by
  trans ∑ w ∈ W, (y w * uval w ^ j) * (uval w ^ 4 + espEval 1 W * uval w ^ 3 +
    espEval 2 W * uval w ^ 2 + espEval 3 W * uval w + espEval 4 W)
  · simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by simp [pow_add]; ring
  · exact sum_eq_zero fun w hw ↦ by rw [espEval_four_root hF hW4 hw, mul_zero]

private lemma moments_vanish_of_card_le {n : ℕ} {E : Type*} [Field E] [CharP E 2]
    {W : Finset (rootsOfUnity n E)} {y : rootsOfUnity n E → E} {k : ℕ} (hk : W.card ≤ k)
    (hm : ∀ j < k, ∑ w ∈ W, y w * uval w ^ j = 0) {w₀ : rootsOfUnity n E} (hw₀ : w₀ ∈ W) :
    y w₀ = 0 := by
  classical
  have hpos := card_pos.mpr ⟨w₀, hw₀⟩; let P : E[X] := ∏ v ∈ W.erase w₀, (X + C (uval v))
  have hdeg : P.natDegree < k := by
    have h1 : P.natDegree ≤ ∑ _ ∈ W.erase w₀, 1 :=
      (natDegree_prod_le _ _).trans_eq (sum_congr rfl fun v _ ↦ natDegree_X_add_C (uval v))
    simp [card_erase_of_mem hw₀] at h1; omega
  have hsumP : ∑ w ∈ W, y w * P.eval (uval w) = 0 := by
    simp only [fun x : E ↦ eval_eq_sum_range' hdeg x, mul_sum]; rw [sum_comm]
    exact sum_eq_zero fun j hj ↦ by simp only [mul_left_comm (y _) (P.coeff _), ← mul_sum,
      hm j (mem_range.mp hj), mul_zero]
  have hterm : ∑ w ∈ W, y w * P.eval (uval w) = y w₀ * P.eval (uval w₀) := by
    rw [← add_sum_erase _ _ hw₀, add_eq_left]; exact sum_eq_zero fun w hw ↦ mul_eq_zero_of_right
      _ (by dsimp [P]; rw [eval_prod]; exact prod_eq_zero hw (by simp [CharTwo.add_self_eq_zero]))
  rw [hterm] at hsumP; refine (mul_eq_zero.mp hsumP).resolve_right ?_; dsimp [P]; rw [eval_prod]
  exact prod_ne_zero_iff.mpr fun v hv h0 ↦
    (mem_erase.mp hv).1 (unitVal_injective (CharTwo.add_eq_zero.mp (by simpa using h0))).symm

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}

/-- **Lemma 5.4** (``, `main.tex` lines 814–819): for $|F| = 2^m$,
$\mathcal{B}^u_{\sigma_{4,2}, q+1} = \mathcal{B}_{\sigma_{4,2}^2 + \sigma_{4,1}\sigma_{4,3}, q+1}$.
-/
theorem espUBlocks_four_two_eq_symmPolyBlocks (hF : Fintype.card F = 2 ^ m) :
    espUBlocks F (E := E) 4 2 = symmPolyBlocks F 4
      ((MvPolynomial.esymm (Fin 4) E 2) ^ 2 +
        MvPolynomial.esymm (Fin 4) E 1 * MvPolynomial.esymm (Fin 4) E 3) := by
  classical
  ext B; rw [mem_espUBlocks_iff, mem_symmPolyBlocks_iff]; refine and_congr_right fun hB4 ↦ ?_
  have hev (emb : Fin 4 ↪ B) : MvPolynomial.eval (fun i ↦ uval (emb i).1)
      ((MvPolynomial.esymm (Fin 4) E 2) ^ 2 + MvPolynomial.esymm (Fin 4) E 1 *
        MvPolynomial.esymm (Fin 4) E 3) = (espEval 2 B) ^ 2 + espEval 1 B * espEval 3 B := by
    simp only [map_add, map_pow, map_mul, mvPolynomial_eval_esymm_emb _ hB4 emb]
  obtain ⟨e₀⟩ := Fintype.truncEquivFinOfCardEq (by simp [hB4] : Fintype.card B = 4)
  exact (espEval_two_sq_add_espEval_one_mul_three_iff hF hB4).trans
    ⟨fun h emb ↦ (hev emb).trans h, fun h ↦ (hev e₀.symm.toEmbedding).symm.trans (h _)⟩

/-- $(\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{3,5\}}))^\perp = \mathcal{C}_{\{3,5\}}^\perp|_F$. -/
theorem euclideanDual_traceCode_cyclicCode35_eq_subfieldSubcode :
    (traceCode F (cyclicCode35 F E)).euclideanDual =
      subfieldSubcode F (cyclicCode35 F E).euclideanDual :=
  euclideanDual_traceCode_of_finite F (cyclicCode35 F E)

private noncomputable def sqUnitEquiv (hF : Fintype.card F = 2 ^ m) : UCircle F E ≃ UCircle F E :=
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  Equiv.ofBijective (fun u ↦ u ^ 2) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u₁ u₂ h ↦
    unitVal_injective (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [add_sq', two_mul, CharTwo.add_self_eq_zero, zero_mul, add_zero, show uval u₁ ^ 2 =
        uval u₂ ^ 2 by simpa [uval] using congrArg uval h, CharTwo.add_self_eq_zero]))), rfl⟩)

private lemma sqUnitEquiv_apply (hF : Fintype.card F = 2 ^ m) (u : UCircle F E) :
    uval (sqUnitEquiv (E := E) hF u) = uval u ^ 2 := by simp [sqUnitEquiv, uval]

private lemma espDisc_image_sq (hF : Fintype.card F = 2 ^ m) (B : Finset (UCircle F E)) :
    (espEval 2 (by classical exact B.image (sqUnitEquiv (E := E) hF))) ^ 2 +
      espEval 1 (by classical exact B.image (sqUnitEquiv (E := E) hF)) *
        espEval 3 (by classical exact B.image (sqUnitEquiv (E := E) hF)) =
      ((espEval 2 B) ^ 2 + espEval 1 B * espEval 3 B) ^ 2 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hi (l : ℕ) : espEval l (B.image (sqUnitEquiv (E := E) hF)) = (espEval l B) ^ 2 := by
    simpa using espEval_image_two_pow (k := 1) (sqUnitEquiv (E := E) hF).toEmbedding B l
      fun u ↦ by simp [sqUnitEquiv_apply]
  rw [hi, hi, hi, ← mul_pow]; simpa using (add_pow_two_pow 1 _ _).symm

private lemma dual35_to_sq_moments (hF : Fintype.card F = 2 ^ m) (hm4 : 4 ≤ m)
    {B : Finset (UCircle F E)} {f : UCircle F E → E} (hf0 : ∀ u ∉ B, f u = 0)
    (hsum : ∀ s ∈ S35 F, ∑ u : UCircle F E, f u * uval u ^ s = 0) :
    let sqU := sqUnitEquiv (E := E) hF; let W := by classical exact B.image sqU
    let y : UCircle F E → E := fun w ↦ f (sqU.symm w) * uval (sqU.symm w) ^ (Fintype.card F - 4)
    ∀ j ∈ ({0, 1, 4, 5} : Finset ℕ), ∑ w ∈ W, y w * uval w ^ j = 0 := by
  classical
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm4
  intro sqU W y j hj
  have hconv s (hs : s ∈ S35 F) : ∑ u ∈ B, f u * uval u ^ s = 0 := by
    have h0 := hsum s hs; rwa [← sum_subset (subset_univ B) fun u _ hu ↦ by simp [hf0 u hu]] at h0
  rw [sum_image (fun _ _ _ _ h ↦ sqU.injective h), show ∑ u ∈ B, y (sqU u) * uval (sqU u) ^ j =
    ∑ u ∈ B, f u * (uval u ^ (Fintype.card F - 4) * uval u ^ (2 * j)) from sum_congr rfl fun _ _ ↦
      by simp only [y, sqU.symm_apply_apply]; rw [sqUnitEquiv_apply, ← pow_mul]; ring]
  have hhi s (hk : Fintype.card F - 4 + 2 * j = Fintype.card F + 1 + s) (hs : s ∈ S35 F) :
      ∑ u ∈ B, f u * (uval u ^ (Fintype.card F - 4) * uval u ^ (2 * j)) = 0 := by
    convert hconv s hs using 2 with u; rw [← pow_add, hk, pow_add, unitVal_pow_eq_one u, one_mul]
  simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl
  · simpa using hconv (Fintype.card F - 4) (by simp)
  · convert hconv (Fintype.card F - 2) (by simp) using 2 with u
    rw [← pow_add, show Fintype.card F - 4 + 2 * 1 = Fintype.card F - 2 by omega]
  exacts [hhi 3 (by omega) (by simp), hhi 5 (by omega) (by simp)]

private lemma dual35_vanish (hF : Fintype.card F = 2 ^ m) (hm4 : 4 ≤ m)
    {B : Finset (UCircle F E)} {f : UCircle F E → E} (hf0 : ∀ u ∉ B, f u = 0)
    (hsum : ∀ s ∈ S35 F, ∑ u : UCircle F E, f u * uval u ^ s = 0)
    (hcond : B.card ≤ 3 ∨ (B.card = 4 ∧ (espEval 2 B) ^ 2 + espEval 1 B * espEval 3 B ≠ 0))
    (u : UCircle F E) : f u = 0 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  by_cases huB : u ∈ B; swap; · exact hf0 u huB
  let sqU := sqUnitEquiv (E := E) hF; let W := B.image sqU
  let y : UCircle F E → E := fun w ↦ f (sqU.symm w) * uval (sqU.symm w) ^ (Fintype.card F - 4)
  have hm := dual35_to_sq_moments hF hm4 hf0 hsum; let S (k : ℕ) := ∑ w ∈ W, y w * uval w ^ k
  have hS0 : S 0 = 0 := hm 0 (by simp); have hS1 : S 1 = 0 := hm 1 (by simp)
  have hS4 : S 4 = 0 := hm 4 (by simp); have hS5 : S 5 = 0 := hm 5 (by simp)
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hy_zero : ∀ w ∈ W, y w = 0 := by
    rcases hcond with hB3 | ⟨hB4, hdisc⟩
    · have hW3 : W.card ≤ 3 := (card_image_of_injective B sqU.injective).symm ▸ hB3
      rcases (by omega : W.card ≤ 2 ∨ W.card = 3) with hW2 | hW3'
      · exact fun w hw ↦ moments_vanish_of_card_le hW2 (fun j hj ↦ by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl; exacts [hS0, hS1]) hw
      · obtain ⟨w₁, w₂, w₃, h12, h13, h23, hWeq⟩ := card_eq_three.mp hW3'
        let a₁ := uval w₁; let a₂ := uval w₂; let a₃ := uval w₃; let s₁ := a₁ + a₂ + a₃
        let s₂ := a₁ * a₂ + a₂ * a₃ + a₃ * a₁; let s₃ := a₁ * a₂ * a₃
        have hmom (k : ℕ) : S (k + 3) + s₁ * S (k + 2) + s₂ * S (k + 1) + s₃ * S k = 0 := by
          simp only [S, mul_sum, ← sum_add_distrib]; refine sum_eq_zero fun w hw ↦ ?_
          have hz : (uval w + a₁) * (uval w + a₂) * (uval w + a₃) = 0 := by
            rw [hWeq] at hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> simp [a₁, a₂, a₃, CharTwo.add_self_eq_zero]
          simp only [pow_add]; linear_combination (y w * uval w ^ k) * hz
        have hr0 : S 3 + s₁ * S 2 = 0 := by have h := hmom 0; rw [hS1, hS0] at h; simpa using h
        have hr2 : s₂ * S 3 + s₃ * S 2 = 0 := by
          have h := hmom 2; rw [hS5, hS4] at h; simpa using h
        have hS2 : S 2 = 0 := (mul_eq_zero.mp (show (s₁ * s₂ + s₃) * S 2 = 0 by
          linear_combination hr2 - s₂ * hr0 + (s₁ * s₂ * S 2) * h20)).resolve_left <|
          (by linear_combination -(a₁ * a₂ * a₃) * h20 : (a₁ + a₂) * (a₂ + a₃) * (a₃ + a₁) =
            s₁ * s₂ + s₃) ▸ mul_ne_zero (mul_ne_zero (mt CharTwo.add_eq_zero.mp
            (unitVal_injective.ne h12)) (mt CharTwo.add_eq_zero.mp (unitVal_injective.ne h23)))
            (mt CharTwo.add_eq_zero.mp (unitVal_injective.ne h13).symm)
        exact fun w hw ↦ moments_vanish_of_card_le hW3 (fun j hj ↦ by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl; exacts [hS0, hS1, hS2]) hw
    · have hW4 : W.card = 4 := (card_image_of_injective B sqU.injective).trans hB4
      have hdiscW : (espEval 2 W) ^ 2 + espEval 1 W * espEval 3 W ≠ 0 :=
        (espDisc_image_sq hF B).symm ▸ pow_ne_zero 2 hdisc
      have hr0 : espEval 1 W * S 3 + espEval 2 W * S 2 = 0 := by
        have h := espEval_four_moment_rel hF hW4 y 0; dsimp only [S] at hS4 hS1 hS0 ⊢
        rw [show (0 + 4 : ℕ) = 4 by rfl, hS4, hS1, hS0] at h; simpa using h
      have hr1 : espEval 2 W * S 3 + espEval 3 W * S 2 = 0 := by
        have h := espEval_four_moment_rel hF hW4 y 1; dsimp only [S] at hS5 hS4 hS1 ⊢
        rw [show (1 + 4 : ℕ) = 5 by rfl, show (1 + 3 : ℕ) = 4 by rfl, hS5, hS4, hS1] at h
        simpa using h
      have hcan {x : E} (hx : ((espEval 2 W) ^ 2 + espEval 1 W * espEval 3 W) * x = 0) : x = 0 :=
        (mul_eq_zero.mp hx).resolve_left hdiscW
      have hS2 : S 2 = 0 := hcan (by linear_combination espEval 1 W * hr1 + espEval 2 W * hr0 -
        (espEval 1 W * espEval 2 W * S 3) * h20)
      have hS3 : S 3 = 0 := hcan (by linear_combination espEval 2 W * hr1 + espEval 3 W * hr0 -
        (espEval 2 W * espEval 3 W * S 2) * h20)
      exact fun w hw ↦ moments_vanish_of_card_le hW4.le (fun j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        exacts [hS0, hS1, hS2, hS3]) hw
  have hyu := hy_zero (sqU u) (mem_image_of_mem _ huB)
  dsimp only [y] at hyu; rw [sqU.symm_apply_apply] at hyu
  exact (mul_eq_zero.mp hyu).resolve_right (pow_ne_zero _ (unitVal_ne_zero u))

omit [Algebra F E] in
private lemma exists_units_pow_card_sub_one_eq (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) (μ : UCircle F E) :
    ∃ lam : Eˣ, lam ^ (Fintype.card F - 1) = (μ : Eˣ) := by
  classical
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm4
  let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
  let _ : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  let ψ : Eˣ →* Eˣ := powMonoidHom (Fintype.card F - 1)
  have hmul : (Fintype.card F - 1) * (Fintype.card F + 1) = Fintype.card Eˣ := by
    rw [Fintype.card_units, hE, ← hF]
    zify [show 1 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
  have hrange : ψ.range ≤ rootsOfUnity (Fintype.card F + 1) E := fun _ ⟨_, h⟩ ↦
    h ▸ by rw [mem_rootsOfUnity, powMonoidHom_apply, ← pow_mul, hmul, pow_card_eq_one]
  have hcard_r : Nat.card ψ.range = Fintype.card F + 1 := by
    have h1 := Subgroup.card_mul_index ψ.ker
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv,
      Nat.card_eq_fintype_card (α := Eˣ), ← hmul] at h1
    have hle : Nat.card ψ.ker ≤ Fintype.card F - 1 :=
      (rootsOfUnity_eq_ker (M := E) (k := Fintype.card F - 1)).symm ▸ card_rootsOfUnity _ _
    have hle2 : Nat.card ψ.range ≤ Fintype.card F + 1 := (Subgroup.card_le_of_le hrange).trans
      (card_rootsOfUnity_card_add_one hF hE ▸ Nat.card_eq_fintype_card (α := UCircle F E)).le
    nlinarith [show 1 ≤ Fintype.card F - 1 by omega]
  have hbij : Function.Bijective (fun x : ψ.range ↦ (⟨x.1, hrange x.2⟩ : UCircle F E)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦ Subtype.ext (congrArg
      (fun u : UCircle F E ↦ (u : Eˣ)) h), by rw [← Nat.card_eq_fintype_card, hcard_r,
      card_rootsOfUnity_card_add_one hF hE]⟩
  obtain ⟨⟨_, hmem⟩, heq⟩ := hbij.2 μ; exact (congrArg (fun u : UCircle F E ↦ (u : Eˣ)) heq) ▸ hmem

private lemma sum_pow_card_mul_unit_zero (hF : Fintype.card F = 2 ^ m) (hm4 : 4 ≤ m)
    (z : UCircle F E → E) (hz : ∀ s ∈ S35 F, ∑ u : UCircle F E, z u * uval u ^ s = 0) :
    ∀ s ∈ S35 F, ∑ u : UCircle F E, z u ^ Fintype.card F * uval u ^ s = 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm4
  have step {s t : ℕ} (hsum : t + s = Fintype.card F + 1)
      (ht : ∑ u : UCircle F E, z u * uval u ^ t = 0) :
      ∑ u : UCircle F E, z u ^ Fintype.card F * uval u ^ s = 0 := by
    have hp := sum_pow_two_pow m (univ : Finset (UCircle F E)) (fun u ↦ z u * uval u ^ t)
    have hup (u : UCircle F E) : (uval u ^ t) ^ Fintype.card F = uval u ^ s :=
      mul_right_cancel₀ (pow_ne_zero t (unitVal_ne_zero u)) <| by
        rw [← pow_mul, ← pow_add, show t * Fintype.card F + t = (Fintype.card F + 1) * t by ring,
          pow_mul, unitVal_pow_eq_one u, one_pow, ← pow_add, add_comm s t, hsum,
          unitVal_pow_eq_one u]
    rw [ht, zero_pow (pow_ne_zero m (by decide : 2 ≠ 0)), ← hF] at hp
    simpa only [mul_pow, hup] using hp.symm
  intro s hs; simp only [S35, mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl
  exacts [step (t := Fintype.card F - 2) (by omega) (hz _ (by simp)),
    step (t := Fintype.card F - 4) (by omega) (hz _ (by simp)),
    step (t := 3) (by omega) (hz 3 (by simp)), step (t := 5) (by omega) (hz 5 (by simp))]

private lemma exists_word_dual35_of_card_four (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) {B : Finset (UCircle F E)}
    (hB4 : B.card = 4) (hdisc : (espEval 2 B) ^ 2 + espEval 1 B * espEval 3 B = 0) :
    ∃ c ∈ (traceCode F (cyclicCode35 F E)).euclideanDual, ∀ u, c u ≠ 0 ↔ u ∈ B := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm4
  let sqU := sqUnitEquiv (E := E) hF; let W := B.image sqU
  have hW4 : W.card = 4 := (card_image_of_injective B sqU.injective).trans hB4
  have hdiscW : (espEval 2 W) ^ 2 + espEval 1 W * espEval 3 W = 0 := by
    rw [espDisc_image_sq, hdisc, zero_pow (by decide)]
  let σ₁ := espEval 1 W; let σ₂ := espEval 2 W; let σ₃ := espEval 3 W; let σ₄ := espEval 4 W
  have hσ₁ : σ₁ ≠ 0 := espEval_one_ne_zero_of_card_four hF hW4
  let y : UCircle F E → E := fun w ↦
    if w ∈ W then (σ₁ * uval w + σ₁ ^ 2 + σ₂) / ∏ v ∈ W.erase w, (uval w + uval v) else 0
  have hden0 (w : UCircle F E) : ∏ v ∈ W.erase w, (uval w + uval v) ≠ 0 := prod_ne_zero_iff.mpr
    fun v hv h0 ↦ (mem_erase.mp hv).1 (unitVal_injective (CharTwo.add_eq_zero.mp h0)).symm
  have hLag (P : E[X]) (fW : UCircle F E → E) (hdeg : P.natDegree ≤ 3)
      (hP : ∀ w ∈ W, P.eval (uval w) = fW w * ∏ v ∈ W.erase w, (uval w + uval v)) :
      ∑ w ∈ W, fW w = P.coeff 3 := by
    have hL := Lagrange.coeff_eq_sum (Function.Injective.injOn unitVal_injective) (by
      rw [hW4]; exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg))
    rw [hW4] at hL; rw [hL]; refine sum_congr rfl fun w hw ↦ ?_
    rw [hP w hw, prod_congr rfl fun _ _ ↦ CharTwo.sub_eq_add _ _,
      mul_div_cancel_right₀ _ (hden0 w)]
  have hLj (j : ℕ) (hj : j ≤ 2) : ∑ w ∈ W, y w * uval w ^ j = if j = 2 then σ₁ else 0 := by
    have hL := hLag (C σ₁ * X ^ (j + 1) + C (σ₁ ^ 2 + σ₂) * X ^ j) (fun w ↦ y w * uval w ^ j)
      ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
        ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))) fun w hw ↦ by
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, y, ite_eq_left hw]
        field_simp [hden0 w]; ring
    rw [hL, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp
  have hS0 : ∑ w ∈ W, y w = 0 := by simpa using hLj 0 (by decide)
  have hS1 : ∑ w ∈ W, y w * uval w = 0 := by simpa using hLj 1 (by decide)
  have hS2 : ∑ w ∈ W, y w * uval w ^ 2 = σ₁ := (hLj 2 (by decide)).trans (ite_eq_left rfl)
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hS3 : ∑ w ∈ W, y w * uval w ^ 3 = σ₂ := by
    let P : E[X] :=
      C σ₂ * X ^ 3 + C (σ₁ * σ₂) * X ^ 2 + C (σ₁ * σ₃) * X ^ 1 + C (σ₁ * σ₄) * X ^ 0
    have hs := hLag P (fun w ↦ y w * uval w ^ 3) (by dsimp [P]; compute_degree!) fun w hw ↦ by
      simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_one, pow_zero, mul_one, y,
        ite_eq_left hw]; rw [mul_right_comm _ (uval w ^ 3), div_mul_cancel₀ _ (hden0 w)]
      linear_combination -(σ₁ * espEval_four_root hF hW4 hw) +
        (σ₁ * σ₂ * uval w ^ 2 + σ₁ * σ₃ * uval w + σ₁ * σ₄) * h20
    rw [coeff_add, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow] at hs; simpa using hs
  have hS4 : ∑ w ∈ W, y w * uval w ^ 4 = 0 := by
    have hr := espEval_four_moment_rel hF hW4 y 0
    simp only [Nat.zero_add, pow_zero, mul_one, pow_one, hS3, hS2, hS1, hS0, mul_zero,
      add_zero] at hr; linear_combination hr - σ₁ * σ₂ * h20
  have hS5 : ∑ w ∈ W, y w * uval w ^ 5 = 0 := by
    have hr := espEval_four_moment_rel hF hW4 y 1
    simp only [pow_one, hS4, hS3, hS2, hS1, mul_zero, add_zero] at hr
    linear_combination hr - hdiscW
  let z : UCircle F E → E := fun u ↦ if u ∈ B then y (sqU u) * uval u ^ 5 else 0
  have hz0_off : ∀ u ∉ B, z u = 0 := fun _ hu ↦ ite_eq_right hu
  have hz_sum : ∀ s ∈ S35 F, ∑ u : UCircle F E, z u * uval u ^ s = 0 := fun s hs ↦ by
    rw [← sum_subset (subset_univ B) fun u _ hu ↦ by simp [hz0_off u hu]]
    have hmap {k : ℕ} (hk : ∀ u : UCircle F E, uval u ^ (5 + s) = uval (sqU u) ^ k) :
        ∑ u ∈ B, z u * uval u ^ s = ∑ w ∈ W, y w * uval w ^ k := by
      dsimp [W]; rw [sum_image (fun _ _ _ _ h ↦ sqU.injective h)]
      exact sum_congr rfl fun u hu ↦ by simp only [z, ite_eq_left hu, mul_assoc, ← pow_add, hk u]
    simp only [S35, mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl
    · exact (hmap (k := 4) fun _ ↦ by rw [sqUnitEquiv_apply, ← pow_mul]).trans hS4
    · exact (hmap (k := 5) fun _ ↦ by rw [sqUnitEquiv_apply, ← pow_mul]).trans hS5
    · exact (hmap (k := 1) fun u ↦ by rw [sqUnitEquiv_apply, pow_one, show 5 + (Fintype.card F -
        2) = Fintype.card F + 1 + 2 by omega, pow_add, unitVal_pow_eq_one, one_mul]).trans
        (by simpa using hS1)
    · exact (hmap (k := 0) fun u ↦ by rw [sqUnitEquiv_apply, pow_zero, show 5 + (Fintype.card F -
        4) = Fintype.card F + 1 by omega, unitVal_pow_eq_one]).trans (by simpa using hS0)
  have hvan {u : UCircle F E} (hu : u ∈ B) (g : UCircle F E → E) (hgu : g u = 0)
      (hg0 : ∀ v ∉ B, g v = 0) (hs : ∀ s ∈ S35 F, ∑ v : UCircle F E, g v * uval v ^ s = 0)
      (v : UCircle F E) : g v = 0 := dual35_vanish hF hm4 (fun w hw ↦ if hwB : w ∈ B then
    (by_contra fun hne ↦ hw (mem_erase.mpr ⟨hne, hwB⟩) : w = u) ▸ hgu else hg0 w hwB) hs
    (Or.inl (by rw [card_erase_of_mem hu, hB4])) v
  have hz_ne : ∀ u ∈ B, z u ≠ 0 := fun u hu hzu ↦ hσ₁ <| hS2.symm.trans <| by
    have hz_all := hvan hu z hzu hz0_off hz_sum
    dsimp [W]; rw [sum_image (fun _ _ _ _ h ↦ sqU.injective h)]; refine sum_eq_zero fun v hv ↦ ?_
    have hzv := hz_all v; simp only [z, ite_eq_left hv] at hzv
    rw [(mul_eq_zero.mp hzv).resolve_right (pow_ne_zero 5 (unitVal_ne_zero v)), zero_mul]
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (by rw [hB4]; decide : 0 < B.card)
  let μ : E := z u₀ ^ Fintype.card F / z u₀
  have hμ0 : μ ≠ 0 := div_ne_zero (pow_ne_zero _ (hz_ne u₀ hu₀)) (hz_ne u₀ hu₀)
  have hzq (u : UCircle F E) : z u ^ Fintype.card F = μ * z u := CharTwo.add_eq_zero.mp <|
    hvan hu₀ (fun u ↦ z u ^ Fintype.card F + μ * z u) (by simp only [μ, div_mul_cancel₀ _
      (hz_ne u₀ hu₀), CharTwo.add_self_eq_zero]) (fun u hu ↦ by simp [hz0_off u hu,
      zero_pow Fintype.card_ne_zero]) (fun s hs ↦ by simp only [add_mul, sum_add_distrib,
        mul_assoc, ← mul_sum, sum_pow_card_mul_unit_zero hF hm4 z hz_sum s hs, hz_sum s hs,
        mul_zero, add_zero]) u
  have hμ_pow : μ ^ (Fintype.card F + 1) = 1 := mul_right_cancel₀ (hz_ne u₀ hu₀) <| by
    have hsq : (z u₀ ^ Fintype.card F) ^ Fintype.card F = z u₀ := by
      rw [← pow_mul, ← sq, hF, ← hE, FiniteField.pow_card]
    rw [pow_succ, mul_assoc, ← hzq u₀, ← mul_pow, ← hzq u₀, hsq, one_mul]
  obtain ⟨μu, hμu⟩ := exists_rootsOfUnity_iff.mpr ⟨hμ0, hμ_pow⟩
  obtain ⟨lam, hlam⟩ := exists_units_pow_card_sub_one_eq hF hE hm4 μu⁻¹
  have hlamq : (lam : E) ^ Fintype.card F * μ = (lam : E) := by
    have hlam' : (lam : E) ^ (Fintype.card F - 1) = μ⁻¹ := by
      simpa [hμu] using congrArg (fun x : Eˣ ↦ (x : E)) hlam
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card F)]
    rw [pow_succ, hlam', mul_assoc, mul_comm (lam : E) μ, ← mul_assoc, inv_mul_cancel₀ hμ0, one_mul]
  have hcE_mem (u : UCircle F E) : ∃ x : F, algebraMap F E x = (lam : E) * z u :=
    (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap ((lam : E) * z u)).mp
      (by rw [mul_pow, hzq u, ← mul_assoc, hlamq])
  choose c hc using hcE_mem; refine ⟨c, ?_, fun u ↦ ?_⟩
  · rw [euclideanDual_traceCode_cyclicCode35_eq_subfieldSubcode, mem_subfieldSubcode,
      mem_dual_cyclicCode35_iff]
    intro s hs; simp_rw [hc, mul_assoc, ← mul_sum, hz_sum s hs, mul_zero]
  · rw [← (algebraMap F E).injective.ne_iff, map_zero, hc u, mul_ne_zero_iff]
    exact ⟨fun h ↦ by_contra fun hn ↦ h.2 (hz0_off u hn), fun hu ↦ ⟨Units.ne_zero lam, hz_ne u hu⟩⟩

/-- Weight-$4$ supports of $(\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{3,5\}}))^\perp$ equal
$\mathcal{B}^u_{\sigma_{4,2}, q+1}$ (`Corollary 5.5`). -/
theorem weightSupportBlocks_dual_traceCode35_four (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) :
    weightSupportBlocks ((traceCode F (cyclicCode35 F E)).euclideanDual :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 4 = espUBlocks F (E := E) 4 2 := by
  classical
  ext B; rw [mem_weightSupportBlocks_iff, mem_espUBlocks_iff]; constructor
  · rintro ⟨hB4, c, hc, hs⟩; change c ∈ (traceCode F (cyclicCode35 F E)).euclideanDual at hc
    rw [euclideanDual_traceCode_cyclicCode35_eq_subfieldSubcode, mem_subfieldSubcode] at hc
    have hdisc : (espEval 2 B) ^ 2 + espEval 1 B * espEval 3 B = 0 := by
      by_contra hne; obtain ⟨u₀, hu₀⟩ := card_pos.mp (by rw [hB4]; decide : 0 < B.card)
      exact (hs u₀).mp hu₀ ((map_eq_zero (algebraMap F E)).mp (dual35_vanish hF hm4 (fun u hu ↦ by
        rw [map_eq_zero (algebraMap F E)]; exact not_not.mp fun h0 ↦ hu ((hs u).mpr h0))
        (mem_dual_cyclicCode35_iff.mp hc) (Or.inr ⟨hB4, hne⟩) u₀))
    exact ⟨hB4, (espEval_two_sq_add_espEval_one_mul_three_iff hF hB4).mpr hdisc⟩
  · rintro ⟨hB4, a, ha⟩; obtain ⟨c, hc, hsupp⟩ := exists_word_dual35_of_card_four hF hE hm4 hB4
      ((espEval_two_sq_add_espEval_one_mul_three_iff hF hB4).mp ⟨a, ha⟩)
    exact ⟨hB4, c, hc, fun u ↦ (hsupp u).symm⟩

/-- **Corollary 5.5** (`main.tex` lines 820–827): for even $m \ge 4$,
$(\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{3,5\}}))^\perp$ has minimum distance $4$ and weight-$4$
supports isomorphic to $\mathcal{B}^u_{\sigma_{4,2}, q+1}$, a $3$-$(q + 1, 4, 2)$ design. -/
theorem supportsTDesign_dual_traceCode35_four [DecidableEq F] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    ((traceCode F (cyclicCode35 F E)).euclideanDual :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)).hammingMinDist = 4 ∧
      Nonempty (SteinerTriple.Iso
        (weightSupportBlocks ((traceCode F (cyclicCode35 F E)).euclideanDual :
          Set (rootsOfUnity (Fintype.card F + 1) E → F)) 4)
        (espUBlocks F (E := E) 4 2)) ∧
      SupportsTDesign ((traceCode F (cyclicCode35 F E)).euclideanDual :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 3 (Fintype.card F + 1) 4 2 := by
  classical
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_td hF hm4
  have hw := weightSupportBlocks_dual_traceCode35_four hF hE hm4
  have hdes := isTDesign_espUBlocks_four_two hF hE hm
  obtain ⟨B, hB⟩ := hdes.nonempty (by omega)
  obtain ⟨c₀, hc₀, hc₀w, _⟩ := mem_weightSupportBlocks.mp (hw.symm ▸ hB)
  refine ⟨submodule_hammingMinDist_eq _ c₀ hc₀ hc₀w (by decide) fun c hc hc0 ↦ ?_,
    ⟨hw ▸ SteinerTriple.Iso.refl _⟩, by rw [supportsTDesign_def, hw]; exact hdes⟩
  by_contra hlt
  rw [euclideanDual_traceCode_cyclicCode35_eq_subfieldSubcode, mem_subfieldSubcode] at hc
  exact hc0 <| funext fun u ↦ (map_eq_zero (algebraMap F E)).mp <| dual35_vanish hF hm4
    (B := univ.filter fun u ↦ c u ≠ 0) (f := fun i ↦ algebraMap F E (c i)) (fun v hv ↦ by
      simp only [mem_filter, mem_univ, true_and, not_not] at hv; rw [hv, map_zero])
    (mem_dual_cyclicCode35_iff.mp hc) (Or.inl (by change hammingNorm c ≤ 3; omega)) u
end LemmaFiveFourAndCorollaryFiveFive

/-! ### 3. Corollary 5.9 (``), Lemma 5.12 (``), and Theorem 5.13 -/
section AlltopIsomorphism
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}

/-- **Corollary 5.9** (``, `main.tex` lines 928–934): for $m \ge 4$,
$\mathcal{B}^b_{\sigma_{5,3}, q+1}$ is invariant under the action of $\mathrm{Stab}_{U_{q+1}}$. -/
theorem espBBlocks_five_three_invariant (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm4 : 4 ≤ m) (g : stabUnitCircle F E)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB : B ∈ espBBlocks F (E := E) 5 3) :
    (by classical exact B.image (g • ·)) ∈ espBBlocks F (E := E) 5 3 := by
  classical
  have hw := weightSupportBlocks_traceCode123_card_sub_four hF hE hm4
  have himg := mem_weightSupportBlocks_traceCode_cyclicCode123_image_smul hF hE g (by
    rwa [hw, mem_supplementaryBlocks, Finset.sdiff_sdiff_eq_self (subset_univ B)] :
      univ \ B ∈ weightSupportBlocks (traceCode F (cyclicCode123 F E) :
        Set (UCircle F E → F)) (Fintype.card F - 4))
  have hswap : (univ \ B).image (g • ·) = univ \ B.image (g • ·) := by
    ext u; simp only [mem_sdiff, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨v, hv, hvu⟩ ⟨w, hw, hwu⟩ ↦ hv (MulAction.injective g (hwu.trans hvu.symm) ▸ hw),
      fun h ↦ ⟨g⁻¹ • u, fun hg ↦ h ⟨g⁻¹ • u, hg, smul_inv_smul g u⟩, smul_inv_smul g u⟩⟩
  rw [hw, mem_supplementaryBlocks, hswap, Finset.sdiff_sdiff_eq_self (subset_univ _)] at himg
  convert himg

/-- Pullback of Alltop's short-orbit block family `alltopBlocks F` along
`(unitCircleEquivProjLine hF hE).symm` to the unit circle $U_{q+1}(E)$. -/
noncomputable def alltopUnitCircleBlocks (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) : Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) :=
  SteinerTriple.map (unitCircleEquivProjLine hF hE).symm (alltopBlocks F)

/-- Definitional expansion of `alltopUnitCircleBlocks`. -/
theorem alltopUnitCircleBlocks_def (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) : alltopUnitCircleBlocks hF hE =
      SteinerTriple.map (unitCircleEquivProjLine hF hE).symm (alltopBlocks F) := by rfl

/-- A $5$-subset $B \subseteq U_{q+1}(E)$ belongs to `alltopUnitCircleBlocks hF hE` iff it is
stabilized by a non-identity element of $\mathrm{Stab}_{U_{q+1}}$. -/
theorem mem_alltopUnitCircleBlocks (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ alltopUnitCircleBlocks hF hE ↔ B.card = 5 ∧ ∃ f : stabUnitCircle F E, f ≠ 1 ∧
      (by classical exact B.image (f • ·)) = B := by
  classical
  let e := unitCircleEquivProjLine hF hE; let φ := stabUnitCircleMulEquivPGL hF hE
  have hmap (f : stabUnitCircle F E) :
      (B.map e.toEmbedding).image (φ f • ·) = (B.image (f • ·)).map e.toEmbedding := by
    ext p; simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨f • u, ⟨u, hu, rfl⟩,
      unitCircleEquivProjLine_smul _ _ _ _⟩, by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨e u,
      ⟨u, hu, rfl⟩, (unitCircleEquivProjLine_smul hF hE f u).symm⟩⟩
  rw [alltopUnitCircleBlocks_def, SteinerTriple.mem_map_iff, Equiv.symm_symm, mem_alltopBlocks,
    card_map]
  refine and_congr_right fun _ ↦ ⟨fun ⟨fP, hfP1, hfPB⟩ ↦ ?_, fun ⟨f, hf1, hfB⟩ ↦ ?_⟩
  · refine ⟨φ.symm fP, fun h1 ↦ hfP1 (by simpa using congrArg φ h1), Finset.map_injective
      e.toEmbedding <| (φ.apply_symm_apply fP ▸ hmap (φ.symm fP)).symm.trans hfPB⟩
  · exact ⟨φ f, fun h1 ↦ hf1 (φ.injective (h1.trans (map_one φ).symm)), by rw [hmap]; congr 1⟩

/-- For odd $m$, `alltopUnitCircleBlocks hF hE` has $\binom{q + 1}{4}$ blocks. -/
theorem card_alltopUnitCircleBlocks (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) :
    (alltopUnitCircleBlocks hF hE).card = (Fintype.card F + 1).choose 4 := by
  rw [alltopUnitCircleBlocks_def, SteinerTriple.card_map, card_alltopBlocks hF hm_odd]

/-- For odd $m \ge 5$, $\mathcal{B}^b_{\sigma_{5,3}, q+1} = \mathrm{alltopUnitCircleBlocks}$. -/
theorem espBBlocks_five_three_eq_alltopUnitCircleBlocks (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    espBBlocks F (E := E) 5 3 = alltopUnitCircleBlocks hF hE := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hsub : alltopUnitCircleBlocks hF hE ⊆ espBBlocks F (E := E) 5 3 := by
    intro B hB; obtain ⟨hB5, f, hf1, hBf⟩ := (mem_alltopUnitCircleBlocks hF hE).mp hB
    obtain ⟨h, α, β, _, _, _, _, hA_eq⟩ :=
      exists_stabUnitCircle_image_eq_of_card_five_fixed hF hE hm_odd hB5 hf1 hBf
    let A : Finset (UCircle F E) := {α, α⁻¹, β, β⁻¹, 1}
    have hA5 : A.card = 5 :=
      (card_image_of_injective _ (MulAction.injective h)).symm.trans (hA_eq ▸ hB5)
    have hAinv : A.image (·⁻¹) = A := by
      ext u; simp only [A, mem_image, mem_insert, mem_singleton]
      exact ⟨fun ⟨_, hv, hv'⟩ ↦ by rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [← hv'],
        fun hu ↦ ⟨u⁻¹, by rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp, inv_inv u⟩⟩
    have hesp_q (l : ℕ) : (espEval l A) ^ Fintype.card F = espEval l A := by
      simpa [hAinv, hF] using (espEval_image_two_pow (k := m) ⟨(·⁻¹), inv_injective⟩ A l fun u ↦
        by simpa [uval, hF] using unitVal_pow_card_eq_inv u).symm
    have he5 : espEval 5 A = 1 := CharTwo.add_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [add_sq', two_mul, CharTwo.add_self_eq_zero, zero_mul, add_zero, one_pow, sq]
      nth_rw 1 [← hesp_q 5]; rw [← pow_succ, show espEval 5 A ^ (Fintype.card F + 1) = 1 by
        simpa [hA5] using espEval_card_pow_eq_one A, CharTwo.add_self_eq_zero]
    have he32 : espEval 3 A = espEval 2 A := by
      have hr := espEval_card_sub_eq_mul_pow hF (B := A) (l := 2) (by omega)
      rwa [hA5, show 5 - 2 = 3 by rfl, he5, one_mul, hesp_q 2] at hr
    rw [← hA_eq]; exact espBBlocks_five_three_invariant hF hE (by omega) h (mem_espBBlocks_iff.mpr
      ⟨hA5, 1, by simp, by rw [espShiftEval_three_of_card_five_eq hA5]; simp [he32,
        CharTwo.add_self_eq_zero]⟩)
  have hcb := (isTDesign_espBBlocks_five_three_of_odd hF hE hm_odd).card_blocks_eq (by decide)
  rw [show Nat.choose 5 4 = 5 by decide, Nat.mul_div_cancel_left _ (by decide)] at hcb
  exact (eq_of_subset_of_card_le hsub (by rw [hcb, card_alltopUnitCircleBlocks hF hE hm_odd])).symm

/-- **Lemma 5.12** (``, `main.tex` lines 977–981): for odd $m \ge 5$,
$(U_{q+1}, \mathcal{B}^b_{\sigma_{5,3}, q+1})$ is isomorphic to Alltop's $4$-$(q + 1, 5, 5)$ design
`alltopBlocks F`. -/
noncomputable def iso_espBBlocks_five_three_alltopBlocks (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    SteinerTriple.Iso (espBBlocks F (E := E) 5 3) (alltopBlocks F) where
  toEquiv := unitCircleEquivProjLine hF hE
  map_mem_iff {B} := by rw [espBBlocks_five_three_eq_alltopUnitCircleBlocks hF hE hm_odd hm5,
    alltopUnitCircleBlocks_def, SteinerTriple.mem_map_iff]; rfl

/-- **Theorem 5.13** (`main.tex` lines 983–988): for odd $m \ge 5$, weight-$(q - 4)$ supports of
$\mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$ form a $4$-$(q + 1, q - 4, \binom{q - 4}{4})$
design whose supplementary design is isomorphic to Alltop's $4$-$(q + 1, 5, 5)$ design
`alltopBlocks F`. -/
theorem traceCode123_supports_supplementary_alltop (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    SupportsTDesign (traceCode F (cyclicCode123 F E) :
        Set (rootsOfUnity (Fintype.card F + 1) E → F)) 4 (Fintype.card F + 1)
      (Fintype.card F - 4) ((Fintype.card F - 4).choose 4) ∧
      Nonempty (SteinerTriple.Iso
        (weightSupportBlocks (traceCode F (cyclicCode123 F E) :
          Set (rootsOfUnity (Fintype.card F + 1) E → F)) (Fintype.card F - 4)).supplementaryBlocks
        (alltopBlocks F)) ∧
      (alltopBlocks F).IsTDesign 4 (Fintype.card F + 1) 5 5 := by
  have h52 := supportsTDesign_traceCode123_card_sub_four hF hE hm_odd hm5
  obtain ⟨iso₁⟩ := h52.2.1; have iso₂ := iso_espBBlocks_five_three_alltopBlocks hF hE hm_odd hm5
  have hsup := iso₁.supplementary; rw [Finset.supplementaryBlocks_supplementaryBlocks] at hsup
  exact ⟨h52.1, ⟨hsup.trans iso₂⟩, iso₂.isTDesign_iff.mp h52.2.2⟩
end AlltopIsomorphism

/-- For $|F| = 2^m$ with odd $m \ge 5$, `alltopBlocks F` forms a $4$-$(q + 1, 5, 5)$ design. -/
theorem isTDesign_alltopBlocks {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (alltopBlocks F).IsTDesign 4 (Fintype.card F + 1) 5 5 := by
  have _ : CharP F 2 := charP_two_of_card_eq_two_pow hF
  have hns : ¬ Function.Surjective (fun x : F ↦ x ^ 2 + x) := mt Finite.injective_iff_surjective.mpr
    fun hinj ↦ (zero_ne_one : (0 : F) ≠ 1) <| hinj (by simp [CharTwo.add_self_eq_zero])
  simp only [Function.Surjective, not_forall, not_exists] at hns; obtain ⟨c, hc⟩ := hns
  let P : F[X] := X ^ 2 + X + C c
  have hPdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPdeg; omega
  have hPirr : Irreducible P := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by simp [hPdeg]) fun x hx ↦ hc x (CharTwo.add_eq_zero.mp (by simpa [P, IsRoot] using hx))
  let _ : Fact (Irreducible P) := ⟨hPirr⟩; let E' := AdjoinRoot P
  have _ : Module.Finite F E' := (AdjoinRoot.powerBasis hP0).finite
  have _ : Finite E' := Module.finite_of_finite F; let _ : Fintype E' := Fintype.ofFinite E'
  have hE' : Fintype.card E' = (2 ^ m) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E'),
      Nat.card_eq_fintype_card, hF, (AdjoinRoot.powerBasis hP0).finrank.trans hPdeg]
  exact (iso_espBBlocks_five_three_alltopBlocks hF hE' hm_odd hm5).isTDesign_iff.mp
    (isTDesign_espBBlocks_five_three_of_odd hF hE' hm_odd)

end Papers.arxiv_2106_10903
