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

public import Papers.arxiv_2106_10903.EspPreliminaries

/-!
# Designs from Variants of Elementary Symmetric Polynomials of Degrees 4–6 (`arXiv:2106.10903`)

Formalizes Section 3, Theorems 3.1, 3.3, 3.5, 3.6 and Remark 3.4 of Qianqian Yan and Junling Zhou,
*"Infinite Families of Linear Codes Supporting More $t$-Designs"* (`arXiv:2106.10903`), on
$t$-designs supported by the $u$-, $b$-, and $\overline{b}$-variants of $\sigma_{4,2}$,
$\sigma_{5,3}$, and $\sigma_{6,2}$ over $U_{|F|+1}(E)$ for $|F| = 2^m$ and $|E| = (2^m)^2$:

1. **Theorem 3.1** (``): `espUBlocks F (E := E) 4 2` forms a $3$-$(q + 1, 4, 2)$ design
   for even $m$.
2. **Theorem 3.3 & Remark 3.4** (``): for odd $m$, `espBBlocks F (E := E) 5 3` forms a
   $4$-$(q + 1, 5, 5)$ design, `espUBlocks F (E := E) 5 3` is the complete $4$-$(q + 1, 5, q - 3)$
   design (for $m \ge 5$), and `espBarBBlocks F (E := E) 5 3` forms a $4$-$(q + 1, 5, q - 8)$ design
   (for $m \ge 5$); weighting each $B \in \mathcal{B}^b_{\sigma_{5,3}, q+1}$ with
   $\sigma_{5,2}(B) = 0$ by $5$ and others by $1$ yields constant $4$-subset count $5$ (Remark 3.4).
3. **Theorem 3.5 & Erratum 2** (``): for even $m \ge 4$, `espBarBBlocks F (E := E) 5 3`
   forms a $3$-$(q + 1, 5, (q - 4)(q - 6)/2)$ design of cardinality
   $(q - 4)(q - 6)\binom{q + 1}{3}/20$, disproving the paper's $(q^2 - 10q + 26)/2$ index at $m = 4$
   ($60 \ne 61$) with a concrete `GaloisField 2 8` witness.
4. **Theorem 3.6** (``): `espBBlocks F (E := E) 6 2 = espZeroSixBlocks F E` and forms a
   $3$-$(q + 1, 6, 2(q - 4))$ design for even $m \ge 4$.

## Main declarations

- `espShiftEval_two_of_card_four`, `mem_espUBlocks_four_two_iff`, `isTDesign_espUBlocks_four_two`
- `espShiftEval_three_of_card_five`, `isTDesign_espBBlocks_five_three_of_odd`,
  `isTDesign_espBarBBlocks_five_three_of_odd`, `espUBlocks_five_three_eq_powersetCard_of_odd`,
  `isTDesign_espUBlocks_five_three_of_odd`, `sum_espBBlocks_five_three_weight`
- `espBlocks_five_two_subset_espBBlocks_five_three`, `mem_espBarBBlocks_five_three_iff`,
  `isTDesign_espBarBBlocks_five_three_of_even`, `card_espBarBBlocks_five_three_of_even`,
  `not_isTDesign_espBarBBlocks_five_three_paper_lambda_of_four`,
  `exists_counterexample_theorem35_m_eq_four`
- `espShiftEval_two_of_card_six`, `espBBlocks_six_two_eq_espZeroSixBlocks`,
  `isTDesign_espBBlocks_six_two`

## Source correspondence

* `main.tex`, Section 3 (lines 317–404).

## Formalization Notes

* **Erratum 2 (`Theorem 3.5`, line 369)**: for even $m \ge 4$, the repaired $3$-design index of
  $\mathcal{B}^{\overline{b}}_{\sigma_{5,3}, q+1}$ is $(q - 4)(q - 6)/2$ rather than
  $(q^2 - 10q + 26)/2$ (smaller by $1$ because the unique $B_0 \in \mathcal{B}_{\sigma_{5,2}, q+1}$
  containing $E_3$ lies in $\mathcal{B}^b_{\sigma_{5,3}, q+1}$ and is excluded from
  $\mathcal{B}^{\overline{b}}_{\sigma_{5,3}, q+1}$). Verified at $m = 4$ ($q = 16$, $60 \ne 61$).
-/

public section

namespace Papers.arxiv_2106_10903

open Finset

private abbrev USet (F E : Type*) [Fintype F] [CommMonoid E] :=
  rootsOfUnity (Fintype.card F + 1) E

section Helpers

private lemma choose_cast_eq_zero {E' : Type*} [Field E'] [CharP E' 2] (n k : ℕ)
    (h : Nat.choose n k % 2 = 0) : ((Nat.choose n k : ℕ) : E') = 0 := by
  rw [CharP.cast_eq_zero_iff E' 2]; exact Nat.dvd_of_mod_eq_zero h

private lemma choose_cast_eq_one {E' : Type*} [Field E'] [CharP E' 2] (n k : ℕ)
    (h : Nat.choose n k % 2 = 1) : ((Nat.choose n k : ℕ) : E') = 1 := by
  have hdiv : n.choose k = 1 + 2 * (n.choose k / 2) := by omega
  rw [hdiv]; push_cast; rw [CharTwo.two_eq_zero]; ring

private lemma card_ge_two_pow_local {F : Type*} [Fintype F] {m k : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hk : k ≤ m) : 2 ^ k ≤ Fintype.card F :=
  hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk

private lemma six_dvd_card_sub_four_local {F : Type*} [Fintype F] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hm : Even m) (hm2 : 2 ≤ m) : 6 ∣ Fintype.card F - 4 := by
  have h4 : 4 ≤ Fintype.card F := by simpa using card_ge_two_pow_local hF hm2
  obtain ⟨k, rfl⟩ := hm
  have hmod : 2 ^ (k + k) % 3 = 1 := by
    simpa [← two_mul, pow_mul, Nat.ModEq] using Nat.ModEq.pow k (by decide : 4 ≡ 1 [MOD 3])
  have h2 : 2 ∣ Fintype.card F := hF ▸ dvd_pow_self 2 (by omega)
  omega

private lemma diff_card_one_local {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) (hc : B.card = A.card + 1) : ∃ x, x ∉ A ∧ B = insert x A := by
  obtain ⟨x, hx⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hAB, hc]; omega)
  exact ⟨x, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2,
    by rw [← sdiff_union_of_subset hAB, hx, singleton_union]⟩

private lemma diff_card_two_local {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B)
    (hc : B.card = A.card + 2) :
    ∃ u v, u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ B = insert v (insert u A) := by
  obtain ⟨u, v, huv, h⟩ := card_eq_two.mp (by rw [card_sdiff_of_subset hAB, hc]; omega)
  exact ⟨u, v, huv, (mem_sdiff.mp (h ▸ mem_insert_self u {v})).2,
    (mem_sdiff.mp (h ▸ mem_insert_of_mem (mem_singleton_self v))).2,
    by rw [← sdiff_union_of_subset hAB, h, insert_union, singleton_union, insert_comm]⟩

private lemma card_biUnion_pair_local {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion fun a ↦ (f a).image fun b ↦ (a, b)).card = ∑ a ∈ s, (f a).card := by
  rw [card_biUnion]
  · exact sum_congr rfl fun a _ ↦ card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2
  · intro x _ y _ hxy; rw [Function.onFun_apply, disjoint_left]; simp only [mem_image]
    rintro ⟨_, _⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact hxy (congrArg Prod.fst (h1.trans h2.symm))

private lemma eq_of_subset_espBlocks_six_three {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B A₁ A₂ : Finset (USet F E)} (hB5 : B.card = 5) (hB2 : espEval 2 B ≠ 0)
    (h1 : A₁ ∈ espBlocks F (E := E) 6 3) (h2 : A₂ ∈ espBlocks F (E := E) 6 3)
    (hBA₁ : B ⊆ A₁) (hBA₂ : B ⊆ A₂) : A₁ = A₂ := by
  classical
  by_contra hne
  have hsub : B ⊆ A₁ ∩ A₂ := subset_inter hBA₁ hBA₂
  have hle5 := card_inter_le_five_of_mem_espBlocks_six_three h1 h2 hne
  have h5le := hB5 ▸ card_le_card hsub
  have hinter5 : (A₁ ∩ A₂).card = 5 := by omega
  have heqI : B = A₁ ∩ A₂ := eq_of_subset_of_card_le hsub (by omega)
  exact hB2 (heqI ▸ espEval_two_inter_eq_zero_of_card_inter_eq_five hF h1 h2 hne hinter5)

end Helpers

/-! ### 1. Theorem 3.1 (``): $3$-$(q + 1, 4, 2)$ Design from
$\mathcal{B}^u_{\sigma_{4,2}}$ -/

section TheoremThreeOne

/-- Shift formula for $4$-subsets in characteristic $2$:
$\sigma_{4,2}(B - a) = \sigma_{4,2}(B) + a \sigma_{4,1}(B)$. -/
theorem espShiftEval_two_of_card_four {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB : B.card = 4) (a : E) :
    espShiftEval 2 B a = espEval 2 B + a * espEval 1 B := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  rw [espShiftEval_eq_sum 2 B a, hB]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub]
  rw [choose_cast_eq_zero 4 2 rfl, choose_cast_eq_one 3 1 rfl, choose_cast_eq_one 2 0 rfl]
  simp [CharTwo.neg_eq, add_comm]

/-- Membership characterization for $\mathcal{B}^u_{\sigma_{4,2}, |F|+1}$ (`main.tex` line 330):
$B \in \mathcal{B}^u_{\sigma_{4,2}, |F|+1}$ iff $|B| = 4$ and there exists $a \notin B$ such that
$B \cup \{a\} \in \mathcal{B}_{\sigma_{5,2}, |F|+1}$. -/
theorem mem_espUBlocks_four_two_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espUBlocks F (E := E) 4 2 ↔
      B.card = 4 ∧ ∃ a ∉ B, insert a B ∈ espBlocks F (E := E) 5 2 := by
  rw [mem_espUBlocks_iff]
  refine and_congr_right fun hB4 ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    rw [espShiftEval_two_of_card_four hF hB4] at ha
    have haB : a ∉ B := fun hm ↦ espEval_two_add_mul_espEval_one_ne_zero_of_mem hF hB4 hm ha
    refine ⟨a, haB, mem_espBlocks_iff.mpr ⟨by rw [card_insert_of_notMem haB, hB4], ?_⟩⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, espEval_insert 1 haB]; exact ha
  · rintro ⟨a, haB, hB_blk⟩
    have h2 := (mem_espBlocks_iff.mp hB_blk).2
    rw [show (2 : ℕ) = 1 + 1 from rfl, espEval_insert 1 haB] at h2
    exact ⟨a, by rw [espShiftEval_two_of_card_four hF hB4]; exact h2⟩

/-- **Theorem 3.1** (``, `main.tex` line 317): for $|F| = 2^m$ and $|E| = (2^m)^2$
with $m$ even, $(U_{|F|+1}(E), \mathcal{B}^u_{\sigma_{4,2}, |F|+1})$ forms a
$3$-$(|F| + 1, 4, 2)$ design. -/
theorem isTDesign_espUBlocks_four_two {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (hm : Even m) :
    (espUBlocks F (E := E) 4 2).IsTDesign 3 (Fintype.card F + 1) 4 2 := by
  classical
  have hSt := isSteinerSystem_espBlocks_five_two hF hE hm
  rw [isTDesign_iff]
  refine ⟨card_rootsOfUnity_card_add_one hF hE, by decide,
    fun B hB ↦ (mem_espUBlocks_iff.mp hB).1, fun E₃ hE₃ ↦ ?_⟩
  obtain ⟨A, hA_eq⟩ := card_eq_one.mp (hSt.card_filter_subset_eq hE₃)
  obtain ⟨hA_blk, hE₃A⟩ := mem_filter.mp (hA_eq ▸ mem_singleton_self A)
  have hA5 : A.card = 5 := (mem_espBlocks_iff.mp hA_blk).1
  obtain ⟨α, β, hαβ, hαE₃, hβE₃, hA_ins⟩ := diff_card_two_local hE₃A (by rw [hA5, hE₃])
  have hαA : α ∈ A := hA_ins ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hβA : β ∈ A := hA_ins ▸ mem_insert_self _ _
  have hfilt : (espUBlocks F (E := E) 4 2).filter (E₃ ⊆ ·) = {A.erase α, A.erase β} := by
    ext B; simp only [mem_filter, mem_insert, mem_singleton, mem_espUBlocks_four_two_iff hF]
    constructor
    · rintro ⟨⟨_, a, haB, ha_blk⟩, hE₃B⟩
      have hmem : insert a B ∈ (espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·) :=
        mem_filter.mpr ⟨ha_blk, hE₃B.trans (subset_insert _ _)⟩
      rw [hA_eq, mem_singleton] at hmem
      have haA : a ∈ A := hmem ▸ mem_insert_self _ _
      have haE₃ : a ∉ E₃ := fun hm ↦ haB (hE₃B hm)
      have hB_eq : B = A.erase a := by rw [← hmem, erase_insert haB]
      rw [hA_ins, mem_insert, mem_insert] at haA
      rcases haA with rfl | rfl | ha_in
      exacts [Or.inr hB_eq, Or.inl hB_eq, absurd ha_in haE₃]
    · rintro (rfl | rfl)
      · exact ⟨⟨by rw [card_erase_of_mem hαA, hA5], α, notMem_erase α A,
          by rwa [insert_erase hαA]⟩, subset_erase.mpr ⟨hE₃A, hαE₃⟩⟩
      · exact ⟨⟨by rw [card_erase_of_mem hβA, hA5], β, notMem_erase β A,
          by rwa [insert_erase hβA]⟩, subset_erase.mpr ⟨hE₃A, hβE₃⟩⟩
  have hne : A.erase α ≠ A.erase β := fun h ↦ by
    have hm : β ∈ A.erase α := mem_erase.mpr ⟨hαβ.symm, hβA⟩
    rw [h] at hm; exact notMem_erase β A hm
  rw [hfilt, card_pair hne]

end TheoremThreeOne

/-! ### 2. Theorem 3.3 (``) and Remark 3.4: Designs from $\sigma_{5,3}$ Variants -/

section TheoremThreeThree

/-- Shift formula for $5$-subsets in characteristic $2$:
$\sigma_{5,3}(B - a) = \sigma_{5,3}(B) + a \sigma_{5,2}(B)$. -/
theorem espShiftEval_three_of_card_five {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB : B.card = 5) (a : E) :
    espShiftEval 3 B a = espEval 3 B + a * espEval 2 B := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  rw [espShiftEval_eq_sum 3 B a, hB]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub]
  rw [choose_cast_eq_zero 5 3 rfl, choose_cast_eq_zero 4 2 rfl, choose_cast_eq_one 3 1 rfl,
    choose_cast_eq_one 2 0 rfl]
  simp [CharTwo.neg_eq, add_comm]

private lemma card_filter_espBBlocks_five_three_of_forall {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq (USet F E)] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) {E₄ : Finset (USet F E)}
    (hE₄ : E₄.card = 4) (hno : ∀ v ∉ E₄, espEval 2 (insert v E₄) ≠ 0) :
    ((espBBlocks F (E := E) 5 3).filter (E₄ ⊆ ·)).card = 5 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hdisj := disjoint_espExcludedS1 hF hE hE₄
  conv_rhs => rw [← card_espExcludedS1 hF hE hE₄ hno]
  symm; refine card_bij (fun u _ ↦ insert u E₄) ?_ ?_ ?_
  · intro u hu
    have huE₄ : u ∉ E₄ := Finset.disjoint_left.mp hdisj hu
    have hB5 : (insert u E₄).card = 5 := by rw [card_insert_of_notMem huE₄, hE₄]
    have hmem := (div_espEval_three_two_mem_insert_iff_mem_espExcludedS1 hF hE hE₄ hno huE₄).mpr hu
    rcases mem_image.mp hmem with ⟨a, ha_ins, ha_eq⟩
    refine mem_filter.mpr ⟨mem_espBBlocks_iff.mpr ⟨hB5, a, ha_ins, ?_⟩, subset_insert u E₄⟩
    rw [espShiftEval_three_of_card_five hF hB5, ha_eq, div_mul_cancel₀ _ (hno u huE₄),
      CharTwo.add_self_eq_zero]
  · intro u₁ hu₁ u₂ hu₂ heq
    have hs1 : (insert u₁ E₄) \ E₄ = {u₁} := by
      rw [insert_sdiff_of_notMem _ (Finset.disjoint_left.mp hdisj hu₁), sdiff_self]; rfl
    have hs2 : (insert u₂ E₄) \ E₄ = {u₂} := by
      rw [insert_sdiff_of_notMem _ (Finset.disjoint_left.mp hdisj hu₂), sdiff_self]; rfl
    exact singleton_injective (hs1.symm.trans (heq ▸ hs2))
  · intro B hB
    obtain ⟨hB_blk, hE₄B⟩ := mem_filter.mp hB
    obtain ⟨hB5, a, haB, ha_shift⟩ := mem_espBBlocks_iff.mp hB_blk
    obtain ⟨u, huE₄, rfl⟩ := diff_card_one_local hE₄B (by rw [hB5, hE₄])
    rw [espShiftEval_three_of_card_five hF hB5, CharTwo.add_eq_zero] at ha_shift
    have ha_rat : espEval 3 (insert u E₄) / espEval 2 (insert u E₄) = ((a : Eˣ) : E) :=
      (div_eq_iff (hno u huE₄)).mpr (by rw [ha_shift, mul_comm])
    refine ⟨u, (div_espEval_three_two_mem_insert_iff_mem_espExcludedS1 hF hE hE₄ hno huE₄).mp
      (ha_rat ▸ mem_image_of_mem _ haB), rfl⟩

/-- **Theorem 3.3(1)** (``, `main.tex` line 345): for $|F| = 2^m$ and $|E| = (2^m)^2$
with $m$ odd, $(U_{|F|+1}(E), \mathcal{B}^b_{\sigma_{5,3}, |F|+1})$ forms a
$4$-$(|F| + 1, 5, 5)$ design. -/
theorem isTDesign_espBBlocks_five_three_of_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) :
    (espBBlocks F (E := E) 5 3).IsTDesign 4 (Fintype.card F + 1) 5 5 := by
  classical
  rw [isTDesign_iff]
  refine ⟨card_rootsOfUnity_card_add_one hF hE, by decide,
    fun B hB ↦ (mem_espBBlocks_iff.mp hB).1, fun E₄ hE₄ ↦ ?_⟩
  exact card_filter_espBBlocks_five_three_of_forall hF hE hE₄ fun v hv ↦
    espEval_two_ne_zero_of_odd hF hE hm_odd (by rw [card_insert_of_notMem hv, hE₄])

/-- Every $5$-subset with $\sigma_{5,2}(B) = 0$ belongs to $\mathcal{B}^b_{\sigma_{5,3}, |F|+1}$.
-/
theorem espBlocks_five_two_subset_espBBlocks_five_three {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m) :
    espBlocks F (E := E) 5 2 ⊆ espBBlocks F (E := E) 5 3 := by
  intro B hB
  obtain ⟨hB5, hB2⟩ := mem_espBlocks_iff.mp hB
  have hB3 : espEval 3 B = 0 := by
    have hrec := espEval_card_sub_eq_mul_pow hF (B := B) (l := 2) (by omega)
    rw [hB5, hB2, zero_pow Fintype.card_ne_zero, mul_zero] at hrec; exact hrec
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < B.card)
  refine mem_espBBlocks_iff.mpr ⟨hB5, a, ha, ?_⟩
  rw [espShiftEval_three_of_card_five hF hB5, hB3, hB2, mul_zero, add_zero]

/-- Membership characterization for $\mathcal{B}^{\overline{b}}_{\sigma_{5,3}, |F|+1}$
(`main.tex` line 372): $B \in \mathcal{B}^{\overline{b}}_{\sigma_{5,3}, |F|+1}$ iff $|B| = 5$,
$\sigma_{5,2}(B) \ne 0$, and there exists $a \notin B$ such that
$B \cup \{a\} \in \mathcal{B}_{\sigma_{6,3}, |F|+1}$. -/
theorem mem_espBarBBlocks_five_three_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espBarBBlocks F (E := E) 5 3 ↔
      B.card = 5 ∧ espEval 2 B ≠ 0 ∧ ∃ a ∉ B, insert a B ∈ espBlocks F (E := E) 6 3 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  rw [mem_espBarBBlocks_iff, mem_espUBlocks_iff, mem_espBBlocks_iff]
  constructor
  · rintro ⟨⟨hB5, a, ha_shift⟩, hnotB⟩
    have hB2 : espEval 2 B ≠ 0 := fun h2 ↦ hnotB ⟨hB5, (mem_espBBlocks_iff.mp
      (espBlocks_five_two_subset_espBBlocks_five_three hF (mem_espBlocks_iff.mpr ⟨hB5, h2⟩))).2⟩
    have haB : a ∉ B := fun hm ↦ hnotB ⟨hB5, a, hm, ha_shift⟩
    rw [espShiftEval_three_of_card_five hF hB5] at ha_shift
    refine ⟨hB5, hB2, a, haB, mem_espBlocks_iff.mpr ⟨by rw [card_insert_of_notMem haB, hB5], ?_⟩⟩
    rw [show (3 : ℕ) = 2 + 1 from rfl, espEval_insert 2 haB]; exact ha_shift
  · rintro ⟨hB5, hB2, a, haB, hA⟩
    have hA3 := (mem_espBlocks_iff.mp hA).2
    rw [show (3 : ℕ) = 2 + 1 from rfl, espEval_insert 2 haB] at hA3
    refine ⟨⟨hB5, a, by rw [espShiftEval_three_of_card_five hF hB5]; exact hA3⟩, ?_⟩
    rintro ⟨_, b, hbB, hb_shift⟩
    rw [espShiftEval_three_of_card_five hF hB5, CharTwo.add_eq_zero] at hb_shift
    rw [CharTwo.add_eq_zero] at hA3
    have hab : ((a : Eˣ) : E) = ((b : Eˣ) : E) :=
      mul_right_cancel₀ hB2 (by linear_combination -hA3 + hb_shift)
    exact haB (unitVal_injective hab ▸ hbB)

/-- **Theorem 3.3(2)** (``, `main.tex` line 346): for $|F| = 2^m$ and $|E| = (2^m)^2$
with odd $m \ge 5$, $(U_{|F|+1}(E), \mathcal{B}^{\overline{b}}_{\sigma_{5,3}, |F|+1})$ forms a
$4$-$(|F| + 1, 5, |F| - 8)$ design. -/
theorem isTDesign_espBarBBlocks_five_three_of_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (espBarBBlocks F (E := E) 5 3).IsTDesign 4 (Fintype.card F + 1) 5 (Fintype.card F - 8) := by
  classical
  have hq32 : 32 ≤ Fintype.card F := by simpa using card_ge_two_pow_local hF hm5
  have hq_even : 2 ∣ Fintype.card F - 8 := by
    obtain ⟨_, _⟩ : 2 ∣ Fintype.card F := hF ▸ dvd_pow_self 2 (by omega); omega
  have h63 := isTDesign_espBlocks_six_three_of_odd hF hE hm_odd hm5
  rw [isTDesign_iff]
  refine ⟨card_rootsOfUnity_card_add_one hF hE, by omega,
    fun B hB ↦ (mem_espUBlocks_iff.mp (mem_espBarBBlocks_iff.mp hB).1).1, fun E₄ hE₄ ↦ ?_⟩
  let S63 := (espBlocks F (E := E) 6 3).filter (E₄ ⊆ ·)
  let Pairs := S63.biUnion fun A ↦ (A \ E₄).image fun x ↦ (A, x)
  have hPairs_card : Pairs.card = Fintype.card F - 8 := by
    rw [card_biUnion_pair_local]
    have hconst : ∀ A ∈ S63, (A \ E₄).card = 2 := fun A hA ↦ by
      rw [card_sdiff_of_subset (mem_filter.mp hA).2,
        (mem_espBlocks_iff.mp (mem_filter.mp hA).1).1, hE₄]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, h63.card_filter_subset_eq hE₄]
    obtain ⟨k, hk⟩ := hq_even
    rw [show Fintype.card F - 8 = 2 * k from hk, Nat.mul_div_cancel_left _ (by decide), mul_comm]
  rw [← hPairs_card]; symm; refine card_bij (fun p _ ↦ p.1.erase p.2) ?_ ?_ ?_
  · intro p hp
    rcases mem_biUnion.mp hp with ⟨A, hA', hx_img⟩; rcases mem_image.mp hx_img with ⟨x, hx', rfl⟩
    obtain ⟨hA_blk, hE₄A⟩ := mem_filter.mp hA'; obtain ⟨hxA, hxE₄⟩ := mem_sdiff.mp hx'
    have hB5 : (A.erase x).card = 5 := by
      rw [card_erase_of_mem hxA, (mem_espBlocks_iff.mp hA_blk).1]
    exact mem_filter.mpr ⟨(mem_espBarBBlocks_five_three_iff hF).mpr ⟨hB5,
      espEval_two_ne_zero_of_odd hF hE hm_odd hB5, x, notMem_erase x A,
      by rwa [insert_erase hxA]⟩, subset_erase.mpr ⟨hE₄A, hxE₄⟩⟩
  · intro p₁ h1 p₂ h2 heq
    rcases mem_biUnion.mp h1 with ⟨A₁, hA₁', hx₁_img⟩
    rcases mem_image.mp hx₁_img with ⟨x₁, hx₁', rfl⟩
    rcases mem_biUnion.mp h2 with ⟨A₂, hA₂', hx₂_img⟩
    rcases mem_image.mp hx₂_img with ⟨x₂, hx₂', rfl⟩
    have hA₁_blk := (mem_filter.mp hA₁').1; have hA₂_blk := (mem_filter.mp hA₂').1
    have hx₁A₁ := (mem_sdiff.mp hx₁').1
    have hB5 : (A₁.erase x₁).card = 5 := by
      rw [card_erase_of_mem hx₁A₁, (mem_espBlocks_iff.mp hA₁_blk).1]
    have hAeq := eq_of_subset_espBlocks_six_three hF hB5
      (espEval_two_ne_zero_of_odd hF hE hm_odd hB5) hA₁_blk hA₂_blk
      (erase_subset _ _) (heq ▸ erase_subset _ _)
    subst hAeq
    have hx_eq : x₁ = x₂ := by
      by_contra hne; exact notMem_erase x₁ A₁ (heq ▸ mem_erase.mpr ⟨hne, hx₁A₁⟩)
    exact congrArg (A₁, ·) hx_eq
  · intro B hB
    obtain ⟨hB_bar, hE₄B⟩ := mem_filter.mp hB
    obtain ⟨_, _, a, haB, hA_blk⟩ := (mem_espBarBBlocks_five_three_iff hF).mp hB_bar
    exact ⟨(insert a B, a), mem_biUnion.mpr ⟨insert a B,
      mem_filter.mpr ⟨hA_blk, hE₄B.trans (subset_insert _ _)⟩,
      mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_insert_self _ _, fun hm ↦ haB (hE₄B hm)⟩)⟩,
      erase_insert haB⟩

/-- **Theorem 3.3(3a)** (``, `main.tex` line 343): for odd $m$, every $5$-subset of
$U_{|F|+1}(E)$ belongs to $\mathcal{B}^u_{\sigma_{5,3}, |F|+1}$. -/
theorem espUBlocks_five_three_eq_powersetCard_of_odd {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) :
    espUBlocks F (E := E) 5 3 =
      (univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard 5 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  ext B; rw [mem_espUBlocks_iff, mem_powersetCard]; simp only [subset_univ, true_and]
  refine ⟨fun h ↦ h.1, fun hB5 ↦ ⟨hB5, ?_⟩⟩
  have hB2 := espEval_two_ne_zero_of_odd hF hE hm_odd hB5
  obtain ⟨a, ha⟩ := exists_rootsOfUnity_iff.mpr (div_espEval_three_two_mem_unitCircle hF hE hB5 hB2)
  exact ⟨a, by rw [espShiftEval_three_of_card_five hF hB5, ha, div_mul_cancel₀ _ hB2,
    CharTwo.add_self_eq_zero]⟩

/-- **Theorem 3.3(3b)** (``, `main.tex` line 343): for odd $m \ge 5$,
$(U_{|F|+1}(E), \mathcal{B}^u_{\sigma_{5,3}, |F|+1})$ is a complete $4$-$(|F| + 1, 5, |F| - 3)$
design. -/
theorem isTDesign_espUBlocks_five_three_of_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (espUBlocks F (E := E) 5 3).IsTDesign 4 (Fintype.card F + 1) 5 (Fintype.card F - 3) := by
  have hq32 : 32 ≤ Fintype.card F := by simpa using card_ge_two_pow_local hF hm5
  have hc := card_rootsOfUnity_card_add_one hF hE
  rw [espUBlocks_five_three_eq_powersetCard_of_odd hF hE hm_odd]
  have h := isTDesign_powersetCard_univ (V := rootsOfUnity (Fintype.card F + 1) E)
    (t := 4) (k := 5) (by decide) (by rw [hc]; omega)
  rwa [hc, show Fintype.card F + 1 - 4 = Fintype.card F - 3 by omega, Nat.choose_one_right] at h

/-- **Remark 3.4** (`main.tex` lines 364–366): for any $|F| = 2^m$, $|E| = (2^m)^2$, and $4$-subset
$E_4$, weighting each block $B \in \mathcal{B}^b_{\sigma_{5,3}, |F|+1}$ containing $E_4$ by $5$ when
$\sigma_{5,2}(B) = 0$ and by $1$ otherwise sums to $5$ (applied in the source for even $m \ge 4$ to
obtain a non-simple $4$-$(q + 1, 5, 5)$ design). -/
theorem sum_espBBlocks_five_three_weight {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] [DecidableEq E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4) :
    ∑ B ∈ (espBBlocks F (E := E) 5 3).filter (E₄ ⊆ ·), (if espEval 2 B = 0 then 5 else 1) =
      5 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  by_cases hex : ∃ u₅ ∉ E₄, espEval 2 (insert u₅ E₄) = 0
  · obtain ⟨u₅, hu₅, hu₅_2⟩ := hex
    let B₀ := insert u₅ E₄
    have hB₀_card : B₀.card = 5 := by rw [card_insert_of_notMem hu₅, hE₄]
    have hB₀_mem : B₀ ∈ (espBBlocks F (E := E) 5 3).filter (E₄ ⊆ ·) :=
      mem_filter.mpr ⟨espBlocks_five_two_subset_espBBlocks_five_three hF
        (mem_espBlocks_iff.mpr ⟨hB₀_card, hu₅_2⟩), subset_insert u₅ E₄⟩
    have hB₀_3 : espEval 3 B₀ = 0 := by
      have hrec := espEval_card_sub_eq_mul_pow hF (B := B₀) (l := 2) (by omega)
      rw [hB₀_card, hu₅_2, zero_pow Fintype.card_ne_zero, mul_zero] at hrec; exact hrec
    have he2 : espEval 2 E₄ = (u₅.1 : E) * espEval 1 E₄ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, espEval_insert 1 hu₅] at hu₅_2
      exact CharTwo.add_eq_zero.mp hu₅_2
    have he3 : espEval 3 E₄ = (u₅.1 : E) ^ 2 * espEval 1 E₄ := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, espEval_insert 2 hu₅, he2] at hB₀_3
      exact CharTwo.add_eq_zero.mp (by linear_combination hB₀_3)
    have hfilt : (espBBlocks F (E := E) 5 3).filter (E₄ ⊆ ·) = {B₀} := by
      ext B; rw [mem_singleton]; refine ⟨fun hB ↦ ?_, fun hEq ↦ hEq ▸ hB₀_mem⟩
      obtain ⟨hB_blk, hE₄B⟩ := mem_filter.mp hB
      obtain ⟨hB5, a, haB, ha_shift⟩ := mem_espBBlocks_iff.mp hB_blk
      obtain ⟨v, hvE₄, rfl⟩ := diff_card_one_local hE₄B (by rw [hB5, hE₄])
      rw [espShiftEval_three_of_card_five hF hB5, show (3 : ℕ) = 2 + 1 from rfl,
        espEval_insert 2 hvE₄, show (2 : ℕ) = 1 + 1 from rfl, espEval_insert 1 hvE₄,
        he3, he2] at ha_shift
      have hfac : ((u₅.1 : E) + (a.1 : E)) * ((u₅.1 : E) + (v.1 : E)) * espEval 1 E₄ = 0 := by
        linear_combination ha_shift
      have hv_eq : v = u₅ := by
        by_contra hne
        have hau : (u₅.1 : E) + (a.1 : E) ≠ 0 := fun h0 ↦ by
          have hau_eq : a = u₅ := unitVal_injective (CharTwo.add_eq_zero.mp h0).symm
          rw [hau_eq, mem_insert] at haB; exact haB.elim (Ne.symm hne) hu₅
        have huv0 : (u₅.1 : E) + (v.1 : E) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
            (espEval_one_ne_zero_of_card_four hF hE₄))).resolve_left hau
        exact hne (unitVal_injective (CharTwo.add_eq_zero.mp huv0).symm)
      rw [hv_eq]
    rw [hfilt, sum_singleton]; split_ifs with h0
    · rfl
    · exact absurd hu₅_2 h0
  · push Not at hex
    have hconst : ∀ B ∈ (espBBlocks F (E := E) 5 3).filter (E₄ ⊆ ·),
        (if espEval 2 B = 0 then 5 else 1) = 1 := fun B hB ↦ by
      obtain ⟨hB_blk, hE₄B⟩ := mem_filter.mp hB
      obtain ⟨v, hvE₄, rfl⟩ :=
        diff_card_one_local hE₄B (by rw [(mem_espBBlocks_iff.mp hB_blk).1, hE₄])
      split_ifs with h0
      · exact absurd h0 (hex v hvE₄)
      · rfl
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_one,
      card_filter_espBBlocks_five_three_of_forall hF hE hE₄ hex]

end TheoremThreeThree

/-! ### 3. Theorem 3.5 (``) and Erratum 2: Even-$m$ $\overline{b}$-Variant Design -/

section TheoremThreeFive

private lemma card_espBarBBlocks_filter_T1 {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] [DecidableEq (USet F E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {E₃ : Finset (USet F E)}
    (hE₃ : E₃.card = 3) :
    (((espBarBBlocks F (E := E) 5 3).filter (E₃ ⊆ ·)).filter
      fun B ↦ ∃ A ∈ espSixThreeT1 F E E₃, B ⊆ A).card = 2 * (Fintype.card F - 4) := by
  classical
  have hSt := isSteinerSystem_espBlocks_five_two hF hE hm
  obtain ⟨B₀, hB₀_eq⟩ := card_eq_one.mp (hSt.card_filter_subset_eq hE₃)
  obtain ⟨hB₀_blk, hE₃B₀⟩ := mem_filter.mp (hB₀_eq ▸ mem_singleton_self B₀)
  obtain ⟨hB₀_5, hB₀_2⟩ := mem_espBlocks_iff.mp hB₀_blk
  let Pairs := (B₀ \ E₃) ×ˢ (univ \ B₀)
  have hPairs_card : Pairs.card = 2 * (Fintype.card F - 4) := by
    dsimp only [Pairs]
    rw [card_product, card_sdiff_of_subset hE₃B₀, hE₃, card_sdiff_of_subset (subset_univ B₀),
      card_univ, card_rootsOfUnity_card_add_one hF hE, hB₀_5]; omega
  rw [← hPairs_card]; symm; refine card_bij (fun p _ ↦ insert p.2 (B₀.erase p.1)) ?_ ?_ ?_
  · rintro ⟨w, α⟩ hp
    obtain ⟨hw, hα⟩ := mem_product.mp hp; obtain ⟨hwB₀, hwE₃⟩ := mem_sdiff.mp hw
    have hαB₀ : α ∉ B₀ := (mem_sdiff.mp hα).2
    let B := insert α (B₀.erase w)
    have hB5 : B.card = 5 := by
      rw [card_insert_of_notMem (fun h ↦ hαB₀ (erase_subset _ _ h)),
        card_erase_of_mem hwB₀, hB₀_5]
    have hB2_ne : espEval 2 B ≠ 0 := fun h2 ↦ by
      have hle2 := card_inter_le_two_of_mem_espBlocks_five_two hF hE hm
        (mem_espBlocks_iff.mpr ⟨hB5, h2⟩) hB₀_blk (fun h ↦ hαB₀ (h ▸ mem_insert_self _ _))
      have h4le : 4 ≤ (B ∩ B₀).card := by
        simpa [card_erase_of_mem hwB₀, hB₀_5] using
          card_le_card (subset_inter (subset_insert α (B₀.erase w)) (erase_subset w B₀))
      omega
    have hwB : w ∉ B :=
      mem_insert.not.mpr (not_or.mpr ⟨fun h ↦ hαB₀ (h ▸ hwB₀), notMem_erase w B₀⟩)
    have hins_eq : insert w B = insert α B₀ := by
      dsimp only [B]; rw [insert_comm, insert_erase hwB₀]
    have hA_blk : insert α B₀ ∈ espBlocks F (E := E) 6 3 := mem_espBlocks_iff.mpr
      ⟨by rw [card_insert_of_notMem hαB₀, hB₀_5],
        espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF hB₀_5 hB₀_2 hαB₀⟩
    have hA_T1 : insert α B₀ ∈ espSixThreeT1 F E E₃ := mem_espSixThreeT1_iff.mpr
      ⟨hA_blk, hE₃B₀.trans (subset_insert _ _), α,
        mem_sdiff.mpr ⟨mem_insert_self _ _, fun h ↦ hαB₀ (hE₃B₀ h)⟩,
        by rwa [erase_insert hαB₀]⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_espBarBBlocks_five_three_iff hF).mpr
      ⟨hB5, hB2_ne, w, hwB, hins_eq ▸ hA_blk⟩,
      (subset_erase.mpr ⟨hE₃B₀, hwE₃⟩).trans (subset_insert _ _)⟩,
      insert α B₀, hA_T1, hins_eq ▸ subset_insert w B⟩
  · rintro ⟨w₁, α₁⟩ h1 ⟨w₂, α₂⟩ h2 heq
    obtain ⟨hw₁, hα₁⟩ := mem_product.mp h1; obtain ⟨hw₂, hα₂⟩ := mem_product.mp h2
    have hw₁B₀ := (mem_sdiff.mp hw₁).1; have hw₂B₀ := (mem_sdiff.mp hw₂).1
    have hα₁B₀ : α₁ ∉ B₀ := (mem_sdiff.mp hα₁).2; have hα₂B₀ : α₂ ∉ B₀ := (mem_sdiff.mp hα₂).2
    have hs (w α : USet F E) (hα : α ∉ B₀) : insert α (B₀.erase w) \ B₀ = {α} := by
      ext x; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      exact ⟨fun ⟨hx, hxB⟩ ↦ hx.resolve_right (fun h ↦ hxB h.2), fun h ↦ ⟨Or.inl h, h ▸ hα⟩⟩
    have ht (w α : USet F E) (hw : w ∈ B₀) (hα : α ∉ B₀) :
        B₀ \ insert α (B₀.erase w) = {w} := by
      ext x; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      refine ⟨fun ⟨hxB, hnx⟩ ↦ by by_contra hne; exact hnx (Or.inr ⟨hne, hxB⟩), fun h ↦ ?_⟩
      subst h; exact ⟨hw, fun hx ↦ hx.elim (fun h1 ↦ hα (h1 ▸ hw)) (fun h2 ↦ h2.1 rfl)⟩
    exact Prod.ext
      (singleton_injective ((ht w₁ α₁ hw₁B₀ hα₁B₀).symm.trans
        (congrArg (B₀ \ ·) heq |>.trans (ht w₂ α₂ hw₂B₀ hα₂B₀))))
      (singleton_injective ((hs w₁ α₁ hα₁B₀).symm.trans
        (congrArg (· \ B₀) heq |>.trans (hs w₂ α₂ hα₂B₀))))
  · intro B hB
    obtain ⟨hB_filt, A, hA_T1, hBA⟩ := mem_filter.mp hB
    obtain ⟨hB_bar, hE₃B⟩ := mem_filter.mp hB_filt
    obtain ⟨hB5, hB2_ne, _⟩ := (mem_espBarBBlocks_five_three_iff hF).mp hB_bar
    obtain ⟨_, hE₃A, α, hα_diff, hAα_blk⟩ := mem_espSixThreeT1_iff.mp hA_T1
    obtain ⟨hαA, hαE₃⟩ := mem_sdiff.mp hα_diff
    have hAα_eq : A.erase α = B₀ := by
      have hmem : A.erase α ∈ (espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·) :=
        mem_filter.mpr ⟨hAα_blk, subset_erase.mpr ⟨hE₃A, hαE₃⟩⟩
      rwa [hB₀_eq, mem_singleton] at hmem
    have hαB₀ : α ∉ B₀ := hAα_eq ▸ notMem_erase α A
    have hA_eq : A = insert α B₀ := by rw [← hAα_eq, insert_erase hαA]
    have hαB : α ∈ B := by
      by_contra hα_not
      have hsub : B ⊆ B₀ := fun x hx ↦
        (mem_insert.mp (hA_eq ▸ hBA hx)).resolve_left (fun h ↦ hα_not (by rw [← h]; exact hx))
      exact hB2_ne ((eq_of_subset_of_card_le hsub (by rw [hB5, hB₀_5])) ▸ hB₀_2)
    have hBa_sub : B.erase α ⊆ B₀ := fun x hx ↦
      (mem_insert.mp (hA_eq ▸ hBA (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    obtain ⟨w, hw_not, hw_eq⟩ :=
      diff_card_one_local hBa_sub (by rw [hB₀_5, card_erase_of_mem hαB, hB5])
    have hwB₀ : w ∈ B₀ := hw_eq ▸ mem_insert_self _ _
    have hwE₃ : w ∉ E₃ := fun hm ↦ hw_not (mem_erase.mpr ⟨fun h ↦ hαE₃ (h ▸ hm), hE₃B hm⟩)
    exact ⟨(w, α), mem_product.mpr ⟨mem_sdiff.mpr ⟨hwB₀, hwE₃⟩, mem_sdiff.mpr ⟨mem_univ _, hαB₀⟩⟩,
      by rw [hw_eq, erase_insert hw_not, insert_erase hαB]⟩

private lemma card_espBarBBlocks_filter_T2 {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] [DecidableEq (USet F E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) {E₃ : Finset (USet F E)}
    (hE₃ : E₃.card = 3) :
    (((espBarBBlocks F (E := E) 5 3).filter (E₃ ⊆ ·)).filter
      fun B ↦ ∃ A ∈ espSixThreeT2 F E E₃, B ⊆ A).card =
      3 * ((Fintype.card F - 4) * (Fintype.card F - 10) / 6) := by
  classical
  let Pairs := (espSixThreeT2 F E E₃).biUnion fun A ↦ (A \ E₃).image fun u ↦ (A, u)
  have hPairs_card : Pairs.card = 3 * ((Fintype.card F - 4) * (Fintype.card F - 10) / 6) := by
    rw [card_biUnion_pair_local]
    have hconst : ∀ A ∈ espSixThreeT2 F E E₃, (A \ E₃).card = 3 := fun A hA ↦ by
      obtain ⟨hA_blk, hE₃A, _⟩ := mem_espSixThreeT2_iff.mp hA
      rw [card_sdiff_of_subset hE₃A, (mem_espBlocks_iff.mp hA_blk).1, hE₃]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, card_espSixThreeT2 hF hE hm hm4 hE₃, mul_comm]
  rw [← hPairs_card]; symm; refine card_bij (fun p _ ↦ p.1.erase p.2) ?_ ?_ ?_
  · intro p hp
    rcases mem_biUnion.mp hp with ⟨A, hA', hu_img⟩; rcases mem_image.mp hu_img with ⟨u, hu', rfl⟩
    obtain ⟨hA_blk, hE₃A, hno_sub⟩ := mem_espSixThreeT2_iff.mp hA'
    obtain ⟨huA, huE₃⟩ := mem_sdiff.mp hu'
    have hB5 : (A.erase u).card = 5 := by
      rw [card_erase_of_mem huA, (mem_espBlocks_iff.mp hA_blk).1]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_espBarBBlocks_five_three_iff hF).mpr ⟨hB5,
      fun h2 ↦ hno_sub u hu' (mem_espBlocks_iff.mpr ⟨hB5, h2⟩), u, notMem_erase u A,
      by rwa [insert_erase huA]⟩, subset_erase.mpr ⟨hE₃A, huE₃⟩⟩, A, hA', erase_subset u A⟩
  · intro p₁ h1 p₂ h2 heq
    rcases mem_biUnion.mp h1 with ⟨A₁, hA₁', hu₁_img⟩
    rcases mem_image.mp hu₁_img with ⟨u₁, hu₁', rfl⟩
    rcases mem_biUnion.mp h2 with ⟨A₂, hA₂', hu₂_img⟩
    rcases mem_image.mp hu₂_img with ⟨u₂, hu₂', rfl⟩
    obtain ⟨hA₁_blk, _, hno₁⟩ := mem_espSixThreeT2_iff.mp hA₁'
    have hA₂_blk := (mem_espSixThreeT2_iff.mp hA₂').1; have hu₁A₁ := (mem_sdiff.mp hu₁').1
    have hB5 : (A₁.erase u₁).card = 5 := by
      rw [card_erase_of_mem hu₁A₁, (mem_espBlocks_iff.mp hA₁_blk).1]
    have hAeq := eq_of_subset_espBlocks_six_three hF hB5
      (fun h2 ↦ hno₁ u₁ hu₁' (mem_espBlocks_iff.mpr ⟨hB5, h2⟩)) hA₁_blk hA₂_blk
      (erase_subset _ _) (heq ▸ erase_subset _ _)
    subst hAeq
    have hu_eq : u₁ = u₂ := by
      by_contra hne; exact notMem_erase u₁ A₁ (heq ▸ mem_erase.mpr ⟨hne, hu₁A₁⟩)
    exact congrArg (A₁, ·) hu_eq
  · intro B hB
    obtain ⟨hB_filt, A, hA_T2, hBA⟩ := mem_filter.mp hB
    obtain ⟨hB_bar, hE₃B⟩ := mem_filter.mp hB_filt
    obtain ⟨hB5, _⟩ := (mem_espBarBBlocks_five_three_iff hF).mp hB_bar
    have hA_blk := (mem_espSixThreeT2_iff.mp hA_T2).1
    obtain ⟨u, huB, hA_eq⟩ := diff_card_one_local hBA (by rw [(mem_espBlocks_iff.mp hA_blk).1, hB5])
    exact ⟨(A, u), mem_biUnion.mpr ⟨A, hA_T2, mem_image_of_mem _
      (mem_sdiff.mpr ⟨hA_eq ▸ mem_insert_self _ _, fun hm ↦ huB (hE₃B hm)⟩)⟩,
      by rw [hA_eq, erase_insert huB]⟩

/-- **Repaired Theorem 3.5** (``, `main.tex` line 369): for $|F| = 2^m$ and
$|E| = (2^m)^2$ with even $m \ge 4$, $(U_{|F|+1}(E), \mathcal{B}^{\overline{b}}_{\sigma_{5,3},
|F|+1})$ forms a $3$-$(|F| + 1, 5, (|F| - 4)(|F| - 6)/2)$ design. -/
theorem isTDesign_espBarBBlocks_five_three_of_even {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    (espBarBBlocks F (E := E) 5 3).IsTDesign 3 (Fintype.card F + 1) 5
      ((Fintype.card F - 4) * (Fintype.card F - 6) / 2) := by
  classical
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_local hF hm4
  obtain ⟨k, hk⟩ := six_dvd_card_sub_four_local hF hm (by omega); have hk2 : 2 ≤ k := by omega
  have hlam : (Fintype.card F - 4) * (Fintype.card F - 6) / 2 = 6 * k * (3 * k - 1) := by
    rw [hk, show Fintype.card F - 6 = 2 * (3 * k - 1) by omega,
      show 6 * k * (2 * (3 * k - 1)) = 2 * (6 * k * (3 * k - 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [isTDesign_iff]
  refine ⟨card_rootsOfUnity_card_add_one hF hE,
    by rw [hlam]; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega),
    fun B hB ↦ (mem_espUBlocks_iff.mp (mem_espBarBBlocks_iff.mp hB).1).1, fun E₃ hE₃ ↦ ?_⟩
  let Fall := (espBarBBlocks F (E := E) 5 3).filter (E₃ ⊆ ·)
  let B1 := Fall.filter fun B ↦ ∃ A ∈ espSixThreeT1 F E E₃, B ⊆ A
  let B2 := Fall.filter fun B ↦ ∃ A ∈ espSixThreeT2 F E E₃, B ⊆ A
  have hunion : B1 ∪ B2 = Fall := by
    ext B; simp only [B1, B2, Fall, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1), fun ⟨hB_bar, hE₃B⟩ ↦ ?_⟩
    obtain ⟨_, _, a, _, hA_blk⟩ := (mem_espBarBBlocks_five_three_iff hF).mp hB_bar
    by_cases hex : ∃ u ∈ (insert a B) \ E₃, (insert a B).erase u ∈ espBlocks F (E := E) 5 2
    · exact Or.inl ⟨⟨hB_bar, hE₃B⟩, insert a B,
        mem_espSixThreeT1_iff.mpr ⟨hA_blk, hE₃B.trans (subset_insert _ _), hex⟩, subset_insert _ _⟩
    · push Not at hex
      exact Or.inr ⟨⟨hB_bar, hE₃B⟩, insert a B,
        mem_espSixThreeT2_iff.mpr ⟨hA_blk, hE₃B.trans (subset_insert _ _), hex⟩, subset_insert _ _⟩
  have hdisj : Disjoint B1 B2 := by
    rw [disjoint_left]; intro B hB1 hB2
    obtain ⟨hB_filt, A₁, hA₁, hBA₁⟩ := mem_filter.mp hB1
    obtain ⟨_, A₂, hA₂, hBA₂⟩ := mem_filter.mp hB2
    obtain ⟨hB5, hB2_ne, _⟩ := (mem_espBarBBlocks_five_three_iff hF).mp (mem_filter.mp hB_filt).1
    have hAeq := eq_of_subset_espBlocks_six_three hF hB5 hB2_ne
      (mem_espSixThreeT1_iff.mp hA₁).1 (mem_espSixThreeT2_iff.mp hA₂).1 hBA₁ hBA₂
    subst hAeq
    obtain ⟨_, _, u, hu, huB⟩ := mem_espSixThreeT1_iff.mp hA₁
    exact (mem_espSixThreeT2_iff.mp hA₂).2.2 u hu huB
  change Fall.card = _
  rw [← hunion, card_union_of_disjoint hdisj,
    card_espBarBBlocks_filter_T1 hF hE hm hE₃,
    card_espBarBBlocks_filter_T2 hF hE hm hm4 hE₃, hlam, hk,
    show Fintype.card F - 10 = 6 * (k - 1) by omega,
    show 6 * k * (6 * (k - 1)) = 6 * (6 * k * (k - 1)) by ring,
    Nat.mul_div_cancel_left _ (by decide)]
  have h3k : 1 ≤ 3 * k := by omega
  zify [h3k, show 1 ≤ k by omega]; ring

/-- Block count for `espBarBBlocks F (E := E) 5 3` when $m \ge 4$ is even:
$|\mathcal{B}^{\overline{b}}_{\sigma_{5,3}, q+1}| = (q - 4)(q - 6)\binom{q + 1}{3}/20$. -/
theorem card_espBarBBlocks_five_three_of_even {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    (espBarBBlocks F (E := E) 5 3).card =
      (Fintype.card F - 4) * (Fintype.card F - 6) * (Fintype.card F + 1).choose 3 / 20 := by
  have hcnt := (isTDesign_espBarBBlocks_five_three_of_even hF hE hm hm4).card_blocks_eq
    (by decide : 3 ≤ 5)
  have hq16 : 16 ≤ Fintype.card F := by simpa using card_ge_two_pow_local hF hm4
  obtain ⟨t, ht⟩ : 2 ∣ Fintype.card F := hF ▸ dvd_pow_self 2 (by omega)
  have ht2 : 2 ≤ t := by omega
  have ht4 : 4 ≤ 2 * t := by omega
  have ht6 : 6 ≤ 2 * t := by omega
  have hr : (Fintype.card F - 4) * (Fintype.card F - 6) = 2 * ((t - 2) * (Fintype.card F - 6)) := by
    rw [ht]; zify [ht2, ht4, ht6]; ring
  rw [hcnt, show Nat.choose 5 3 = 10 by decide, hr, Nat.mul_div_cancel_left _ (by decide),
    show 2 * ((t - 2) * (Fintype.card F - 6)) * (Fintype.card F + 1).choose 3 =
      2 * ((t - 2) * (Fintype.card F - 6) * (Fintype.card F + 1).choose 3) by ring,
    show (20 : ℕ) = 2 * 10 by decide, Nat.mul_div_mul_left _ _ (by decide), mul_assoc]

/-- **Erratum 2 ($m = 4$ counterexample to Theorem 3.5)**: when $|F| = 2^4$ and $|E| = (2^4)^2$,
$\mathcal{B}^{\overline{b}}_{\sigma_{5,3}, 17}$ is NOT a $3$-$(17, 5, (q^2 - 10q + 26)/2)$ design,
since every $3$-subset lies in $60$ blocks rather than $61$. -/
theorem not_isTDesign_espBarBBlocks_five_three_paper_lambda_of_four {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hF : Fintype.card F = 2 ^ 4) (hE : Fintype.card E = (2 ^ 4) ^ 2) :
    ¬ (espBarBBlocks F (E := E) 5 3).IsTDesign 3 (Fintype.card F + 1) 5
      ((Fintype.card F ^ 2 - 10 * Fintype.card F + 26) / 2) := by
  classical
  intro hbad
  have htrue := isTDesign_espBarBBlocks_five_three_of_even hF hE (by decide) (by decide)
  have hcard17 : (univ : Finset (USet F E)).card = 17 := by
    rw [card_univ, card_rootsOfUnity_card_add_one hF hE, hF]; norm_num
  obtain ⟨E₃, -, hE₃⟩ :=
    exists_subset_card_eq (s := (univ : Finset (USet F E))) (n := 3) (by rw [hcard17]; decide)
  have h60 := htrue.card_filter_subset_eq hE₃
  have h61 := hbad.card_filter_subset_eq hE₃
  conv_rhs at h60 => rw [hF]
  conv_rhs at h61 => rw [hF]
  omega

/-- **Erratum 2 (Concrete finite-field witness at $m = 4$)**: the concrete size-$16$ subfield of
`GaloisField 2 8` from `exists_counterexample_lemma28_m_eq_four` provides $(F, E)$ with
$|F| = 16$ and $|E| = 256$ where $\mathcal{B}^{\overline{b}}_{\sigma_{5,3}, 17}$ is a
$3$-$(17, 5, 60)$ design and fails the paper's $3$-$(17, 5, 61)$ index. -/
theorem exists_counterexample_theorem35_m_eq_four :
    ∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Fintype.card F = 2 ^ 4 ∧ Fintype.card E = (2 ^ 4) ^ 2 ∧
        (espBarBBlocks F (E := E) 5 3).IsTDesign 3 (Fintype.card F + 1) 5
          ((Fintype.card F - 4) * (Fintype.card F - 6) / 2) ∧
        ¬ (espBarBBlocks F (E := E) 5 3).IsTDesign 3 (Fintype.card F + 1) 5
          ((Fintype.card F ^ 2 - 10 * Fintype.card F + 26) / 2) := by
  obtain ⟨F, E, _, _, _, _, _, hF, hE, _⟩ := exists_counterexample_lemma28_m_eq_four
  exact ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hF, hE,
    isTDesign_espBarBBlocks_five_three_of_even hF hE (by decide) (by decide),
    not_isTDesign_espBarBBlocks_five_three_paper_lambda_of_four hF hE⟩

end TheoremThreeFive

/-! ### 4. Theorem 3.6 (``): $3$-$(q + 1, 6, 2(q - 4))$ Design from
$\mathcal{B}^b_{\sigma_{6,2}}$ -/

section TheoremThreeSix

/-- Shift formula for $6$-subsets at an element $a \in B$ in characteristic $2$:
$\sigma_{6,2}(B - a) = \sigma_{5,2}(B \setminus \{a\})$. -/
theorem espShiftEval_two_of_card_six {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB : B.card = 6)
    {a : rootsOfUnity (Fintype.card F + 1) E} (ha : a ∈ B) :
    espShiftEval 2 B (((a : Eˣ) : E)) = espEval 2 (B.erase a) := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hshift : espShiftEval 2 B ((a : Eˣ) : E) =
      espEval 2 B + ((a : Eˣ) : E) * espEval 1 B + ((a : Eˣ) : E) ^ 2 := by
    rw [espShiftEval_eq_sum 2 B ((a : Eˣ) : E), hB]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub]
    rw [choose_cast_eq_one 6 2 rfl, choose_cast_eq_one 5 1 rfl, choose_cast_eq_one 4 0 rfl]
    simp [CharTwo.neg_eq]; ring
  rw [hshift, espEval_eq_erase_add_mul 1 ha, espEval_eq_erase_add_mul 0 ha, espEval_zero]
  linear_combination (((a : Eˣ) : E) * espEval 1 (B.erase a) + ((a : Eˣ) : E) ^ 2) *
    (CharTwo.two_eq_zero : (2 : E) = 0)

/-- Equality $\mathcal{B}^b_{\sigma_{6,2}, |F|+1} = \mathcal{B}^0_{\sigma_{6,3}, |F|+1}$
(`main.tex` line 397). -/
theorem espBBlocks_six_two_eq_espZeroSixBlocks {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m) :
    espBBlocks F (E := E) 6 2 = espZeroSixBlocks F E := by
  classical
  ext B; rw [mem_espBBlocks_iff, mem_espZeroSixBlocks_iff]
  refine and_congr_right fun hB6 ↦ exists_congr fun a ↦ and_congr_right fun ha ↦ ?_
  rw [espShiftEval_two_of_card_six hF hB6 ha]

/-- **Theorem 3.6** (``, `main.tex` line 382): for $|F| = 2^m$ and $|E| = (2^m)^2$
with even $m \ge 4$, $(U_{|F|+1}(E), \mathcal{B}^b_{\sigma_{6,2}, |F|+1})$ forms a
$3$-$(|F| + 1, 6, 2(|F| - 4))$ design. -/
theorem isTDesign_espBBlocks_six_two {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (hm : Even m) (hm4 : 4 ≤ m) :
    (espBBlocks F (E := E) 6 2).IsTDesign 3 (Fintype.card F + 1) 6 (2 * (Fintype.card F - 4)) :=
  espBBlocks_six_two_eq_espZeroSixBlocks (E := E) hF ▸
    isTDesign_espZeroSixBlocks hF hE hm hm4

end TheoremThreeSix

end Papers.arxiv_2106_10903
