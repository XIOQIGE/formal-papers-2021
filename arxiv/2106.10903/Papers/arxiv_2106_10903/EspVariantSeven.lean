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
# Weight-7 $u$-Variant and Zero-Variant ESP Designs (`arXiv:2106.10903`, §3)

Formalizes Section 3 Part 2 (`main.tex`, lines 405–566): Lemma 3.7
(``), Theorem 3.8 (``), Theorem 3.9 (``), Eq. ``, and
Theorem 3.11 (``).

## Formalization Notes

None in this module.
-/

public section
namespace Papers.arxiv_2106_10903
open Finset

private abbrev USet (F E : Type*) [Fintype F] [CommMonoid E] :=
  rootsOfUnity (Fintype.card F + 1) E

section SharedHelpers
private lemma diff_card_two_elim {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B)
    (hc : B.card = A.card + 2) : ∃ u v, u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ B = insert v (insert u A) := by
  obtain ⟨u, v, huv, h⟩ := card_eq_two.mp (by rw [card_sdiff_of_subset hAB, hc]; omega)
  exact ⟨u, v, huv, (mem_sdiff.mp (h ▸ mem_insert_self u {v})).2, (mem_sdiff.mp (h ▸
    mem_insert_of_mem (mem_singleton_self v))).2, by rw [← sdiff_union_of_subset hAB, h,
    insert_union, singleton_union, insert_comm]⟩
private lemma card_erase_sub_inter_absurd {α : Type*} [DecidableEq α] {A₁ A₂ : Finset α}
    (h6 : A₁.card = 6) (hle4 : (A₁ ∩ A₂).card ≤ 4) (x : α) (h : ∀ y ∈ A₁.erase x, y ∈ A₂) :
    False := by
  have := pred_card_le_card_erase (s := A₁) (a := x); have := card_le_card (fun y hy ↦
    mem_inter.mpr ⟨(mem_erase.mp hy).2, h y hy⟩ : A₁.erase x ⊆ A₁ ∩ A₂); omega
private lemma mem_espBlocks_six_erase {F E : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] {B : Finset (USet F E)} (hB7 : B.card = 7) {x : USet F E}
    (hx : x ∈ B) (hx3 : espEval 3 (B.erase x) = 0) : B.erase x ∈ espBlocks F (E := E) 6 3 :=
  mem_espBlocks_iff.mpr ⟨by rw [card_erase_of_mem hx, hB7], hx3⟩
private lemma mem_espBlocks_five_erase_two {F E : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] {B : Finset (USet F E)} (hB7 : B.card = 7) {x y : USet F E}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) (h2 : espEval 2 ((B.erase x).erase y) = 0) :
    (B.erase x).erase y ∈ espBlocks F (E := E) 5 2 := mem_espBlocks_iff.mpr ⟨by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hB7], h2⟩
private noncomputable def extendByOne {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Finset α)) : Finset (Finset α) := S.biUnion fun A ↦ (univ \ A).image (insert · A)
private lemma mem_extendByOne {α : Type*} [Fintype α] [DecidableEq α] {S : Finset (Finset α)}
    {B : Finset α} : B ∈ extendByOne S ↔ ∃ A ∈ S, ∃ u ∉ A, B = insert u A := by
  simp only [extendByOne, mem_biUnion, mem_image, mem_sdiff, mem_univ, true_and, eq_comm]
private lemma card_extendByOne {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    (hc : Fintype.card α = q + 1) {S : Finset (Finset α)} (h6 : ∀ A ∈ S, A.card = 6)
    (hinter : ∀ A₁ ∈ S, ∀ A₂ ∈ S, A₁ ≠ A₂ → (A₁ ∩ A₂).card ≤ 4) :
    (extendByOne S).card = S.card * (q - 5) := by
  have hdisj : (S : Set (Finset α)).PairwiseDisjoint fun A ↦ (univ \ A).image (insert · A) := by
    intro A₁ hA₁ A₂ hA₂ hne; rw [Function.onFun_apply, disjoint_left]; simp only [mem_image]
    rintro B ⟨u₁, _, rfl⟩ ⟨u₂, _, heq⟩
    exact card_erase_sub_inter_absurd (h6 A₁ hA₁) (hinter A₁ hA₁ A₂ hA₂ hne) u₂ fun y hy ↦
      (mem_insert.mp (heq.symm ▸ mem_insert_of_mem (mem_erase.mp hy).2)).resolve_left
        (mem_erase.mp hy).1
  have hfib : ∀ A ∈ S, ((univ \ A).image (insert · A)).card = q - 5 := fun A hA ↦ by
    have hinj : Set.InjOn (insert · A) ((univ \ A : Finset α) : Set α) := fun u₁ h1 u₂ _ heq ↦
      (mem_insert.mp (show u₁ ∈ insert u₂ A from (show insert u₁ A = insert u₂ A from heq) ▸
        mem_insert_self u₁ A)).resolve_right (mem_sdiff.mp (mem_coe.mp h1)).2
    rw [card_image_of_injOn hinj, card_sdiff_of_subset (subset_univ A), card_univ, hc, h6 A hA]
    omega
  rw [extendByOne, card_biUnion hdisj, sum_congr rfl hfib, sum_const, smul_eq_mul]
private lemma card_filter_erase_not_mem_of_isTDesign {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset (Finset α)} {t v l lam : ℕ} (hD : S.IsTDesign t v l lam) (ht : 1 ≤ t)
    (htl : t ≤ l) (hlv : l ≤ v) {E : Finset α} (hE : E.card = t) {k : α} (hk : k ∈ E) :
    ((S.filter fun A ↦ E.erase k ⊆ A ∧ k ∉ A).image (insert k)).card * (l + 1 - t) =
      lam * (v - l) := by
  have hsplit : S.filter (E.erase k ⊆ ·) =
      S.filter (fun A ↦ E.erase k ⊆ A ∧ k ∉ A) ∪ S.filter (E ⊆ ·) := by
    ext A; simp only [mem_union, mem_filter]; exact ⟨fun ⟨hA, hs⟩ ↦ if hkA : k ∈ A then
      Or.inr ⟨hA, fun x hx ↦ if hxk : x = k then hxk ▸ hkA else hs (mem_erase.mpr ⟨hxk, hx⟩)⟩
      else Or.inl ⟨hA, hs, hkA⟩, fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1⟩)
      (fun h ↦ ⟨h.1, (erase_subset k E).trans h.2⟩)⟩
  have hsum : (S.filter fun A ↦ E.erase k ⊆ A ∧ k ∉ A).card + (S.filter (E ⊆ ·)).card =
      (S.filter (E.erase k ⊆ ·)).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun A h1 h2 ↦
      (mem_filter.mp h1).2.2 ((mem_filter.mp h2).2 hk)), ← hsplit]
  have hcnt := hD.card_filter_subset_mul_choose_eq
    (by rw [card_erase_of_mem hk, hE] : (E.erase k).card = t - 1) (by omega)
  simp only [show t - (t - 1) = 1 by omega, Nat.choose_one_right, show l - (t - 1) = l + 1 - t
    by omega, show v - (t - 1) = v + 1 - t by omega] at hcnt
  have hinj : Set.InjOn (insert k) ((S.filter fun A ↦ E.erase k ⊆ A ∧ k ∉ A : Finset (Finset α)) :
      Set (Finset α)) := fun _ h1 _ h2 h ↦ by
    rw [← erase_insert (mem_filter.mp (mem_coe.mp h1)).2.2, h,
      erase_insert (mem_filter.mp (mem_coe.mp h2)).2.2]
  rw [card_image_of_injOn hinj]; rw [hD.card_filter_subset_eq hE] at hsum
  have hmul : (S.filter fun A ↦ E.erase k ⊆ A ∧ k ∉ A).card * (l + 1 - t) + lam * (l + 1 - t) =
      lam * (v + 1 - t) := by rw [← add_mul, hsum, hcnt]
  rw [show v + 1 - t = (v - l) + (l + 1 - t) by omega, mul_add] at hmul; omega
private lemma card_union_three_disjoint {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (A ∪ B ∪ C).card = A.card + B.card + C.card := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAC, hBC⟩), card_union_of_disjoint hAB]
private lemma odd_two_pow_sub_params {F : Type*} [Fintype F] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ Fintype.card F - 8 = 2 * r ∧ Fintype.card F - 5 = 3 * s := by
  have hq32 : 32 ≤ Fintype.card F := hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm5
  obtain ⟨k, rfl⟩ := hm_odd; have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    simpa [pow_succ', pow_mul, Nat.ModEq] using Nat.ModEq.mul_left 2
      (Nat.ModEq.pow k (by decide : 4 ≡ 1 [MOD 3]))
  have h2 : 2 ∣ Fintype.card F := hF ▸ dvd_pow_self 2 (by omega); rw [← hF] at hmod
  exact ⟨(Fintype.card F - 8) / 2, (Fintype.card F - 5) / 3, by omega, by omega, by omega, by omega⟩
private lemma even_two_pow_sub_four_eq_twelve_mul {F : Type*} [Fintype F] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hm : Even m) (hm4 : 4 ≤ m) :
    ∃ a : ℕ, Fintype.card F - 4 = 12 * (a + 1) := by
  have hq16 : 16 ≤ Fintype.card F := hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm4
  obtain ⟨k, rfl⟩ := hm; have hmod : 2 ^ (k + k) % 3 = 1 := by
    simpa [← two_mul, pow_mul, Nat.ModEq] using Nat.ModEq.pow k (by decide : 4 ≡ 1 [MOD 3])
  have h4 : 4 ∣ Fintype.card F := by
    rw [hF, show k + k = 2 + (k + k - 2) by omega, pow_add]; exact dvd_mul_right _ _
  rw [← hF] at hmod; exact ⟨(Fintype.card F - 4) / 12 - 1, by omega⟩
private lemma pair_eq_of_espEval_two {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq (USet F E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {B : Finset (USet F E)} (hB7 : B.card = 7)
    {a₁ b₁ a₂ b₂ : USet F E} (ha₁ : a₁ ∈ B) (hb₁ : b₁ ∈ B) (hab₁ : a₁ ≠ b₁) (ha₂ : a₂ ∈ B)
    (hb₂ : b₂ ∈ B) (hab₂ : a₂ ≠ b₂) (h1 : espEval 2 ((B.erase a₁).erase b₁) = 0)
    (h2 : espEval 2 ((B.erase a₂).erase b₂) = 0) : ({a₁, b₁} : Finset (USet F E)) = {a₂, b₂} := by
  let A₁ := (B.erase a₁).erase b₁; let A₂ := (B.erase a₂).erase b₂
  have hb₁' := mem_espBlocks_five_erase_two hB7 ha₁ hb₁ hab₁ h1
  have hb₂' := mem_espBlocks_five_erase_two hB7 ha₂ hb₂ hab₂ h2
  have h1c : A₁.card = 5 := (mem_espBlocks_iff.mp hb₁').1
  have h3le : 3 ≤ ((A₁.erase a₂).erase b₂).card := by
    have := pred_card_le_card_erase (s := A₁) (a := a₂)
    have := pred_card_le_card_erase (s := A₁.erase a₂) (a := b₂); omega
  have hsub : ((A₁.erase a₂).erase b₂).card ≤ (A₁ ∩ A₂).card := card_le_card fun x hx ↦ by
    have hx₁ := erase_subset a₂ A₁ (erase_subset b₂ _ hx)
    exact mem_inter.mpr ⟨hx₁, mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_erase.mpr
      ⟨(mem_erase.mp (mem_erase.mp hx).2).1, erase_subset a₁ B (erase_subset b₁ _ hx₁)⟩⟩⟩
  have hEq : A₁ = A₂ := by
    by_contra hne; have hle : (A₁ ∩ A₂).card ≤ 2 :=
      card_inter_le_two_of_mem_espBlocks_five_two hF hE hm hb₁' hb₂' hne; omega
  have hsdiff (a b : USet F E) (ha : a ∈ B) (hb : b ∈ B) : B \ (B.erase a).erase b = {a, b} := by
    ext x; simp only [mem_sdiff, mem_erase, mem_insert, mem_singleton]
    by_cases x = a <;> by_cases x = b <;> simp_all
  rw [← hsdiff a₁ b₁ ha₁ hb₁, ← hsdiff a₂ b₂ ha₂ hb₂]; exact congrArg (B \ ·) hEq
private lemma pair_disjoint_pred {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq (USet F E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {B : Finset (USet F E)} (hB7 : B.card = 7)
    {P : USet F E → Prop} {a₁ b₁ a₂ b₂ : USet F E} (ha₁ : a₁ ∈ B) (hb₁ : b₁ ∈ B) (hab₁ : a₁ ≠ b₁)
    (ha₂ : a₂ ∈ B) (hb₂ : b₂ ∈ B) (hab₂ : a₂ ≠ b₂) (h1 : espEval 2 ((B.erase a₁).erase b₁) = 0)
    (h2 : espEval 2 ((B.erase a₂).erase b₂) = 0) (hp : P a₁) (hnp : ¬ P a₂ ∧ ¬ P b₂) : False := by
  rcases Or.imp_right mem_singleton.mp (mem_insert.mp ((pair_eq_of_espEval_two hF hE hm hB7 ha₁ hb₁
    hab₁ ha₂ hb₂ hab₂ h1 h2) ▸ mem_insert_self a₁ {b₁})) with rfl | rfl
  exacts [hnp.1 hp, hnp.2 hp]
private lemma espEval_three_erase_of_espEval_two_erase_pair {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [DecidableEq (USet F E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (USet F E)} (hB7 : B.card = 7) {x y : USet F E} (hx : x ∈ B) (hy : y ∈ B)
    (hxy : x ≠ y) (h2 : espEval 2 ((B.erase x).erase y) = 0) : espEval 3 (B.erase y) = 0 := by
  have hA5 : ((B.erase x).erase y).card = 5 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hB7]
  rw [← insert_erase (mem_erase.mpr ⟨hxy, hx⟩), erase_right_comm]
  exact espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF hA5 h2
    (fun h ↦ notMem_erase x B (mem_of_mem_erase h))
private lemma espEval_two_erase_pair_of_espEval_three {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] [DecidableEq (USet F E)] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) {B : Finset (USet F E)} (hB7 : B.card = 7) {x y : USet F E}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) (hx3 : espEval 3 (B.erase x) = 0)
    (hy3 : espEval 3 (B.erase y) = 0) : espEval 2 ((B.erase x).erase y) = 0 := by
  have _ : Fintype E := Fintype.ofFinite E
  have hi : B.erase x ∩ B.erase y = (B.erase x).erase y := by ext z; simp [mem_erase]; tauto
  have h5 : (B.erase x ∩ B.erase y).card = 5 := by
    rw [hi, card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hB7]
  simpa [hi] using espEval_two_inter_eq_zero_of_card_inter_eq_five hF
    (mem_espBlocks_six_erase hB7 hx hx3) (mem_espBlocks_six_erase hB7 hy hy3) (fun h ↦
    notMem_erase y B (h ▸ mem_erase.mpr ⟨hxy.symm, hy⟩)) h5
end SharedHelpers

/-! ### 1. Shifted ESP Expansion and Characterization of $\mathcal{B}^u_{\sigma_{7,3}, q+1}$ -/

section LemmaThreeSeven
/-- Expansion of $\sigma_{7,3}(B - a)$ in characteristic $2$ for $|B| = 7$. -/
theorem espShiftEval_three_of_card_seven {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB : B.card = 7) (a : E) :
    espShiftEval 3 B a = a ^ 3 + a ^ 2 * espEval 1 B + a * espEval 2 B + espEval 3 B := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF; rw [espShiftEval_eq_sum 3 B a, hB]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub, espEval_zero,
    mul_one, CharTwo.neg_eq, show Nat.choose 7 3 = 35 by decide, show Nat.choose 6 2 = 15 by
    decide, show Nat.choose 5 1 = 5 by decide, show Nat.choose 4 0 = 1 by decide]
  linear_combination (a * espEval 2 B * 2 + a ^ 2 * espEval 1 B * 7 + a ^ 3 * 17) *
    (CharTwo.two_eq_zero : (2 : E) = 0)
/-- For $|B| = 7$ in characteristic $2$ and $a \in B$, $\sigma_{7,3}(B - a) = \sigma_{6,3}(B
\setminus \{a\})$. -/
theorem espShiftEval_three_of_card_seven_of_mem {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) {B : Finset (rootsOfUnity (Fintype.card F + 1) E)}
    (hB : B.card = 7) {a : rootsOfUnity (Fintype.card F + 1) E} (ha : a ∈ B) :
    espShiftEval 3 B (((a : Eˣ) : E)) = espEval 3 (B.erase a) := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  rw [espShiftEval_three_of_card_seven hF hB, espEval_eq_erase_add_mul 0 ha,
    espEval_eq_erase_add_mul 1 ha, espEval_eq_erase_add_mul 2 ha, espEval_zero]
  linear_combination (((a : Eˣ) : E) ^ 3 + ((a : Eˣ) : E) ^ 2 * espEval 1 (B.erase a) +
    ((a : Eˣ) : E) * espEval 2 (B.erase a)) * (CharTwo.two_eq_zero : (2 : E) = 0)
/-- Characterization of $\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$ for $|F| = 2^m$ (Lemma 3.7). -/
theorem mem_espUBlocks_seven_three_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espUBlocks F (E := E) 7 3 ↔ B.card = 7 ∧ ∃ a ∈ B, espEval 3 (B.erase a) = 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF; rw [mem_espUBlocks_iff]
  refine and_congr_right fun hB7 ↦ ⟨?_, fun ⟨a, haB, ha3⟩ ↦
    ⟨a, by rwa [espShiftEval_three_of_card_seven_of_mem hF hB7 haB]⟩⟩
  rintro ⟨a, ha0⟩; let x : E := ((a : Eˣ) : E); have hx0 : x ≠ 0 := unitVal_ne_zero a
  have hshift : x ^ 3 + x ^ 2 * espEval 1 B + x * espEval 2 B + espEval 3 B = 0 := by
    rwa [← espShiftEval_three_of_card_seven hF hB7 x]
  have hrec (l : ℕ) (hl : l ≤ 7) : espEval (7 - l) B = espEval 7 B * (espEval l B) ^
      Fintype.card F := by
    simpa [hB7] using espEval_card_sub_eq_mul_pow hF (B := B) (l := l) (by omega)
  have hpow0 : (x ^ 3 + x ^ 2 * espEval 1 B + x * espEval 2 B + espEval 3 B) ^ (2 ^ m) = 0 := by
    rw [hshift, zero_pow (pow_ne_zero m (by decide))]
  rw [add_pow_two_pow, add_pow_two_pow, add_pow_two_pow, ← hF, mul_pow, mul_pow,
    pow_right_comm x 3, pow_right_comm x 2, unitVal_pow_card_eq_inv a] at hpow0
  have hhi : x ^ 3 * espEval 4 B + x ^ 2 * espEval 5 B + x * espEval 6 B + espEval 7 B = 0 := by
    have hmul := congrArg (x ^ 3 * espEval 7 B * ·) hpow0; rw [mul_zero] at hmul
    rw [← hmul, hrec 1 (by decide), hrec 2 (by decide), hrec 3 (by decide)]; field_simp; ring
  have hprod : ∏ u ∈ B, (x + ((u : Eˣ) : E)) = 0 := by
    rw [prod_add_eq_sum_espEval x B, hB7]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub, espEval_zero,
      mul_one, pow_zero, pow_one, one_mul]; linear_combination x ^ 4 * hshift + hhi
  obtain ⟨u, huB, hu0⟩ := Finset.prod_eq_zero_iff.mp hprod
  have haB : a ∈ B := (unitVal_injective (CharTwo.add_eq_zero.mp hu0)) ▸ huB
  exact ⟨a, haB, (espShiftEval_three_of_card_seven_of_mem hF hB7 haB).symm.trans ha0⟩
end LemmaThreeSeven

/-! ### 2. Odd-$m$ $4$-Design for $\mathcal{B}^u_{\sigma_{7,3}, q+1}$ -/

section TheoremThreeEight
/-- For $|F| = 2^m$ and $|E| = (2^m)^2$ with odd $m \ge 5$,
$\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$ forms a $4$-$(|F| + 1, 7, 7(|F| - 8)(|F| - 5)/6)$ design.
-/
theorem isTDesign_espUBlocks_seven_three_of_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (espUBlocks F (E := E) 7 3).IsTDesign 4 (Fintype.card F + 1) 7
      (7 * (Fintype.card F - 8) * (Fintype.card F - 5) / 6) := by classical
  obtain ⟨r, s, hr, hs, hq8, hq5⟩ := odd_two_pow_sub_params hF hm_odd hm5
  have hlam : 7 * (Fintype.card F - 8) * (Fintype.card F - 5) / 6 = 7 * r * s := by
    rw [hq8, hq5, show 7 * (2 * r) * (3 * s) = 6 * (7 * r * s) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hlam, isTDesign_iff]; refine ⟨card_rootsOfUnity_card_add_one hF hE, by positivity,
    fun B hB ↦ (mem_espUBlocks_iff.mp hB).1, fun E₄ hE₄ ↦ ?_⟩
  let Fall := (espUBlocks F (E := E) 7 3).filter (E₄ ⊆ ·)
  let B1 := Fall.filter fun B ↦ ∃ a ∈ B \ E₄, espEval 3 (B.erase a) = 0
  let B2 := Fall.filter fun B ↦ ∃ a ∈ E₄, espEval 3 (B.erase a) = 0
  have hunion : B1 ∪ B2 = Fall := by
    ext B; simp only [mem_union, mem_filter, B1, B2, Fall, mem_espUBlocks_seven_three_iff hF]
    refine ⟨fun h ↦ h.elim (·.1) (·.1), fun ⟨⟨hB7, a, haB, ha3⟩, hsub⟩ ↦ if ha : a ∈ E₄ then
      Or.inr ⟨⟨⟨hB7, a, haB, ha3⟩, hsub⟩, a, ha, ha3⟩ else
      Or.inl ⟨⟨⟨hB7, a, haB, ha3⟩, hsub⟩, a, mem_sdiff.mpr ⟨haB, ha⟩, ha3⟩⟩
  have hdisj : Disjoint B1 B2 := disjoint_left.mpr fun B hB1 hB2 ↦ by
    obtain ⟨hBF, a₁, ha₁, ha₁3⟩ := mem_filter.mp hB1; obtain ⟨hBm, hsub⟩ := mem_filter.mp hBF
    obtain ⟨_, a₂, ha₂, ha₂3⟩ := mem_filter.mp hB2; have hB7 := (mem_espUBlocks_iff.mp hBm).1
    have hle4 := card_inter_le_four_of_mem_espBlocks_six_three_of_odd hF hE hm_odd
      (mem_espBlocks_six_erase hB7 (mem_sdiff.mp ha₁).1 ha₁3) (mem_espBlocks_six_erase hB7
      (hsub ha₂) ha₂3) fun h ↦ notMem_erase a₂ B (h ▸ mem_erase.mpr ⟨fun h ↦
      (mem_sdiff.mp ha₁).2 (h.symm ▸ ha₂), hsub ha₂⟩)
    exact card_erase_sub_inter_absurd (by rw [card_erase_of_mem (mem_sdiff.mp ha₁).1, hB7]) hle4
      a₂ fun y hy ↦ mem_erase.mpr ⟨(mem_erase.mp hy).1, (mem_erase.mp (mem_erase.mp hy).2).2⟩
  have hD63 := isTDesign_espBlocks_six_three_of_odd hF hE hm_odd hm5
  have hB1_eq : B1 = extendByOne ((espBlocks F (E := E) 6 3).filter (E₄ ⊆ ·)) := by
    ext B; simp only [B1, Fall, mem_filter, mem_extendByOne, mem_espUBlocks_seven_three_iff hF]
    refine ⟨fun ⟨⟨⟨hB7, _⟩, hE₄B⟩, u, hu, hu3⟩ ↦ ⟨B.erase u, ⟨mem_espBlocks_six_erase hB7
      (mem_sdiff.mp hu).1 hu3, subset_erase.mpr ⟨hE₄B, (mem_sdiff.mp hu).2⟩⟩, u, notMem_erase u B,
      (insert_erase (mem_sdiff.mp hu).1).symm⟩, ?_⟩
    rintro ⟨A, ⟨hA_blk, hE₄A⟩, u, huA, rfl⟩
    have hu3 : espEval 3 ((insert u A).erase u) = 0 := by
      rw [erase_insert huA]; exact (mem_espBlocks_iff.mp hA_blk).2
    exact ⟨⟨⟨by rw [card_insert_of_notMem huA, (mem_espBlocks_iff.mp hA_blk).1], u,
      mem_insert_self _ _, hu3⟩, hE₄A.trans (subset_insert _ _)⟩, u, mem_sdiff.mpr
      ⟨mem_insert_self _ _, fun hm ↦ huA (hE₄A hm)⟩, hu3⟩
  have hB1 : B1.card = r * (3 * s) := by
    rw [hB1_eq, card_extendByOne (card_rootsOfUnity_card_add_one hF hE) (fun A hA ↦
      (mem_espBlocks_iff.mp (mem_filter.mp hA).1).1) (fun _ h1 _ h2 hne ↦
      card_inter_le_four_of_mem_espBlocks_six_three_of_odd hF hE hm_odd (mem_filter.mp h1).1
        (mem_filter.mp h2).1 hne), hD63.card_filter_subset_eq hE₄, hq8, hq5, show 2 * r / 2 = r
      by omega]
  let S₂ := fun a ↦ ((espBlocks F (E := E) 6 3).filter fun A ↦ E₄.erase a ⊆ A ∧ a ∉ A).image
    (insert a)
  have hB2_eq : B2 = E₄.biUnion S₂ := by
    ext B; simp only [B2, Fall, S₂, mem_biUnion, mem_image, mem_filter,
      mem_espUBlocks_seven_three_iff hF]
    refine ⟨fun ⟨⟨⟨hB7, _⟩, hE₄B⟩, a, haE₄, ha3⟩ ↦ ⟨a, haE₄, B.erase a, ⟨mem_espBlocks_six_erase
      hB7 (hE₄B haE₄) ha3, erase_subset_erase a hE₄B, notMem_erase a B⟩, insert_erase (hE₄B
      haE₄)⟩, ?_⟩
    rintro ⟨a, haE₄, A, ⟨hA_blk, hsub, haA⟩, rfl⟩
    have ha3 : espEval 3 ((insert a A).erase a) = 0 := by
      rw [erase_insert haA]; exact (mem_espBlocks_iff.mp hA_blk).2
    exact ⟨⟨⟨by rw [card_insert_of_notMem haA, (mem_espBlocks_iff.mp hA_blk).1], a,
      mem_insert_self _ _, ha3⟩, fun x hx ↦ if hxa : x = a then hxa ▸ mem_insert_self _ _
      else mem_insert_of_mem (hsub (mem_erase.mpr ⟨hxa, hx⟩))⟩, a, haE₄, ha3⟩
  have hB2_disj : (E₄ : Set (USet F E)).PairwiseDisjoint S₂ := fun a₁ _ a₂ ha₂ hne ↦ by
    rw [Function.onFun_apply, disjoint_left]; simp only [S₂, mem_image]
    rintro B ⟨A₁, h1, rfl⟩ ⟨A₂, h2, heq⟩; obtain ⟨hA₁, hsub₁, _⟩ := mem_filter.mp h1
    obtain ⟨hA₂, _, ha₂A₂⟩ := mem_filter.mp h2
    have hle4 := card_inter_le_four_of_mem_espBlocks_six_three_of_odd hF hE hm_odd hA₁ hA₂
      (fun h ↦ ha₂A₂ (h ▸ hsub₁ (mem_erase.mpr ⟨hne.symm, ha₂⟩)))
    exact card_erase_sub_inter_absurd (mem_espBlocks_iff.mp hA₁).1 hle4 a₂ fun y hy ↦
      (mem_insert.mp (heq ▸ mem_insert_of_mem (mem_erase.mp hy).2)).resolve_left
        (mem_erase.mp hy).1
  have hB2 : B2.card = 4 * (r * s) := by
    have hfib : ∀ a ∈ E₄, (S₂ a).card = r * s := fun a ha ↦ by
      have hcnt := card_filter_erase_not_mem_of_isTDesign hD63 (by decide) (by decide) (by omega)
        hE₄ ha
      rw [hq8, show 2 * r / 2 = r by omega, show Fintype.card F + 1 - 6 = 3 * s by omega] at hcnt
      change (S₂ a).card * 3 = r * (3 * s) at hcnt; rw [mul_comm 3 s] at hcnt
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (by simpa [mul_assoc] using hcnt)
    rw [hB2_eq, card_biUnion hB2_disj, sum_congr rfl hfib, sum_const, smul_eq_mul, hE₄]
  change Fall.card = 7 * r * s; rw [← hunion, card_union_of_disjoint hdisj, hB1, hB2]; ring
end TheoremThreeEight

/-! ### 3. Even-$m$ Designs and Block Counts (``, ``, ``) -/

section EvenThreeDesigns
private noncomputable def u7Filter {F E : Type*} [Fintype F] [Field E] [Fintype E]
    (P : Finset (USet F E) → Prop) : Finset (Finset (USet F E)) := by
  classical exact ((univ : Finset (USet F E)).powersetCard 7).filter P
private lemma mem_u7Filter {F E : Type*} [Fintype F] [Field E] [Fintype E]
    {P : Finset (USet F E) → Prop} {B : Finset (USet F E)} : B ∈ u7Filter P ↔ B.card = 7 ∧ P B :=
  by classical simp only [u7Filter, mem_filter, mem_powersetCard_univ]
private noncomputable def b1Set (F E : Type*) [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] (E₃ : Finset (USet F E)) := u7Filter fun B ↦ E₃ ⊆ B ∧ ∃ u ∈ B \ E₃,
  espEval 3 (B.erase u) = 0 ∧ ∃ v ∈ (B \ E₃).erase u, espEval 2 ((B.erase u).erase v) = 0
private noncomputable def b3Set (F E : Type*) [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] (E₃ : Finset (USet F E)) := u7Filter fun B ↦ E₃ ⊆ B ∧ ∃ u ∈ B \ E₃,
  espEval 3 (B.erase u) = 0 ∧ ∀ v ∈ (B \ E₃).erase u, espEval 2 ((B.erase u).erase v) ≠ 0
private noncomputable def b4Set (F E : Type*) [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] (E₃ : Finset (USet F E)) := u7Filter fun B ↦ E₃ ⊆ B ∧ ∃ k ∈ E₃,
  espEval 3 (B.erase k) = 0 ∧ ∀ v ∈ B \ E₃, espEval 2 ((B.erase k).erase v) ≠ 0
private noncomputable def t1Set (F E : Type*) [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] (E₃ : Finset (USet F E)) (k : USet F E) :=
  u7Filter fun B ↦ E₃ ⊆ B ∧ espEval 3 (B.erase k) = 0
private noncomputable def t2Set (F E : Type*) [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] (E₃ : Finset (USet F E)) (k : USet F E) :=
  u7Filter fun B ↦ E₃ ⊆ B ∧ ∃ u ∈ B \ E₃, espEval 2 ((B.erase k).erase u) = 0
private noncomputable def aijSet (F E : Type*) [Fintype F] [Field E] [Fintype E]
    [DecidableEq (USet F E)] (E₃ : Finset (USet F E)) (i j : USet F E) :=
  u7Filter fun B ↦ E₃ ⊆ B ∧ espEval 2 ((B.erase i).erase j) = 0

section SubfamilyLemmas
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
private lemma mem_b3Set_of_erase_pair_eq_zero [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {E₃ B : Finset (USet F E)} (hB7 : B.card = 7)
    (hE₃B : E₃ ⊆ B) {k u : USet F E} (hk : k ∈ E₃) (huB : u ∈ B) (huE₃ : u ∉ E₃)
    (h52 : espEval 2 ((B.erase k).erase u) = 0) : B ∈ b3Set F E E₃ :=
  mem_u7Filter.mpr ⟨hB7, hE₃B, u, mem_sdiff.mpr ⟨huB, huE₃⟩,
    espEval_three_erase_of_espEval_two_erase_pair hF hB7 (hE₃B hk) huB (fun h ↦ huE₃ (h ▸ hk)) h52,
    fun _ hw h0 ↦ pair_disjoint_pred hF hE hm hB7 (hE₃B hk) huB (fun h ↦ huE₃ (h ▸ hk)) huB
      (mem_sdiff.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1.symm h52 h0 (P := (· ∈ E₃)) hk
      ⟨huE₃, (mem_sdiff.mp (mem_erase.mp hw).2).2⟩⟩
private lemma disjoint_b1_b3 [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    {E₃ : Finset (USet F E)} : Disjoint (b1Set F E E₃) (b3Set F E E₃) :=
  disjoint_left.mpr fun B h1 h3 ↦ by
    obtain ⟨hB7, _, u₁, hu₁, hu₁3, u₂, hu₂, hu₂2⟩ := mem_u7Filter.mp h1
    obtain ⟨_, _, uᵢ, huᵢ, huᵢ3, hno⟩ := mem_u7Filter.mp h3
    have hne : uᵢ ≠ u₁ := fun h ↦ hno u₂ (h ▸ hu₂) (h ▸ hu₂2)
    exact hno u₁ (mem_erase.mpr ⟨hne.symm, hu₁⟩) (espEval_two_erase_pair_of_espEval_three hF hB7
      (mem_sdiff.mp huᵢ).1 (mem_sdiff.mp hu₁).1 hne huᵢ3 hu₁3)
private lemma disjoint_of_diff_and_b4 [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    {E₃ B : Finset (USet F E)} (hB7 : B.card = 7) {u : USet F E} (huB : u ∈ B) (huE₃ : u ∉ E₃)
    (hu3 : espEval 3 (B.erase u) = 0) (h4 : B ∈ b4Set F E E₃) : False := by
  obtain ⟨_, hE₃B, k, hkE₃, hk3, hno⟩ := mem_u7Filter.mp h4
  exact hno u (mem_sdiff.mpr ⟨huB, huE₃⟩) (espEval_two_erase_pair_of_espEval_three hF hB7
    (hE₃B hkE₃) huB (fun h ↦ huE₃ (h ▸ hkE₃)) hk3 hu3)
private lemma card_b1Set [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {E₃ : Finset (USet F E)} (hE₃ : E₃.card = 3)
    {a : ℕ} (ha : Fintype.card F - 4 = 12 * (a + 1)) :
    (b1Set F E E₃).card = 6 * (a + 1) * (Fintype.card F - 5) := by
  obtain ⟨A, hA_eq⟩ := card_eq_one.mp
    ((isSteinerSystem_espBlocks_five_two hF hE hm).card_filter_subset_eq hE₃)
  obtain ⟨⟨hA5, hA2⟩, hE₃A⟩ := And.imp_left mem_espBlocks_iff.mp
    (mem_filter.mp (hA_eq ▸ mem_singleton_self A))
  have hset : b1Set F E E₃ = ((univ : Finset (USet F E)).powersetCard 7).filter (A ⊆ ·) := by
    ext B; simp only [b1Set, mem_u7Filter, mem_filter, mem_powersetCard_univ]
    refine ⟨fun ⟨hB7, hE₃B, u, hu, _, v, hv, hv2⟩ ↦ ?_, fun ⟨hB7, hAB⟩ ↦ ?_⟩
    · have hA' : (B.erase u).erase v ∈ (espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·) := mem_filter.mpr
        ⟨mem_espBlocks_five_erase_two hB7 (mem_sdiff.mp hu).1 (mem_sdiff.mp (mem_erase.mp hv).2).1
          (mem_erase.mp hv).1.symm hv2, subset_erase.mpr ⟨subset_erase.mpr
          ⟨hE₃B, (mem_sdiff.mp hu).2⟩, (mem_sdiff.mp (mem_erase.mp hv).2).2⟩⟩
      rw [hA_eq, mem_singleton] at hA'
      exact ⟨hB7, hA' ▸ (erase_subset v (B.erase u)).trans (erase_subset u B)⟩
    · obtain ⟨u, v, huv, huA, hvA, hB_eq⟩ := diff_card_two_elim hAB (by rw [hB7, hA5])
      have hBv : B.erase v = insert u A := by
        rw [hB_eq, erase_insert (mem_insert.not.mpr (not_or.mpr ⟨huv.symm, hvA⟩))]
      exact ⟨hB7, hE₃A.trans hAB, v, mem_sdiff.mpr ⟨hB_eq ▸ mem_insert_self _ _, fun hm ↦ hvA
        (hE₃A hm)⟩, hBv ▸ espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF hA5 hA2 huA, u,
        mem_erase.mpr ⟨huv, mem_sdiff.mpr ⟨hB_eq ▸ mem_insert_of_mem (mem_insert_self _ _),
        fun hm ↦ huA (hE₃A hm)⟩⟩, by rw [hBv, erase_insert huA, hA2]⟩
  rw [hset, card_filter_powersetCard_subset A univ 7 (subset_univ A) (by rw [hA5]; decide),
    card_univ, card_rootsOfUnity_card_add_one hF hE, hA5,
    show Fintype.card F + 1 - 5 = Fintype.card F - 4 by omega, show 7 - 5 = 2 by decide,
    Nat.choose_two_right, ha, show 12 * (a + 1) - 1 = Fintype.card F - 5 by omega,
    show 12 * (a + 1) * (Fintype.card F - 5) = 2 * (6 * (a + 1) * (Fintype.card F - 5)) by ring,
    Nat.mul_div_cancel_left _ (by decide)]
private lemma card_b3Set [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) {E₃ : Finset (USet F E)}
    (hE₃ : E₃.card = 3) {a : ℕ} (ha : Fintype.card F - 4 = 12 * (a + 1)) :
    (b3Set F E E₃).card = 12 * (a + 1) * (2 * a + 1) * (Fintype.card F - 5) := by
  have hset : b3Set F E E₃ = extendByOne (espSixThreeT2 F E E₃) := by
    ext B; simp only [b3Set, mem_u7Filter, mem_extendByOne]
    refine ⟨fun ⟨hB7, hE₃B, u, hu, hu3, hno⟩ ↦ ⟨B.erase u, mem_espSixThreeT2_iff.mpr
      ⟨mem_espBlocks_six_erase hB7 (mem_sdiff.mp hu).1 hu3, subset_erase.mpr ⟨hE₃B,
        (mem_sdiff.mp hu).2⟩, fun w hw hw_blk ↦ hno w (mem_erase.mpr ⟨fun h ↦ notMem_erase u B
          (h ▸ (mem_sdiff.mp hw).1), mem_sdiff.mpr ⟨erase_subset u B (mem_sdiff.mp hw).1,
          (mem_sdiff.mp hw).2⟩⟩) (mem_espBlocks_iff.mp hw_blk).2⟩, u, notMem_erase u B,
      (insert_erase (mem_sdiff.mp hu).1).symm⟩, ?_⟩
    rintro ⟨B', hB', u, huB', rfl⟩; obtain ⟨hBb, hE₃B, hno⟩ := mem_espSixThreeT2_iff.mp hB'
    have hB6 := (mem_espBlocks_iff.mp hBb).1; refine ⟨by rw [card_insert_of_notMem huB', hB6],
      hE₃B.trans (subset_insert _ _), u, mem_sdiff.mpr ⟨mem_insert_self _ _, fun hm ↦ huB'
      (hE₃B hm)⟩, by rw [erase_insert huB']; exact (mem_espBlocks_iff.mp hBb).2, fun _ hw h0 ↦ ?_⟩
    have hwB' := (mem_insert.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).resolve_left
      (mem_erase.mp hw).1
    rw [erase_insert huB'] at h0; exact hno _ (mem_sdiff.mpr ⟨hwB', (mem_sdiff.mp (mem_erase.mp
      hw).2).2⟩) (mem_espBlocks_iff.mpr ⟨by rw [card_erase_of_mem hwB', hB6], h0⟩)
  have hinter : ∀ B₁ ∈ espSixThreeT2 F E E₃, ∀ B₂ ∈ espSixThreeT2 F E E₃,
      B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 4 := fun B₁ h1 B₂ h2 hne ↦ by
    obtain ⟨hB₁, _, hno₁⟩ := mem_espSixThreeT2_iff.mp h1
    obtain ⟨hB₂, hE₃B₂, _⟩ := mem_espSixThreeT2_iff.mp h2; have hB₁6 := (mem_espBlocks_iff.mp hB₁).1
    have hle5 := card_inter_le_five_of_mem_espBlocks_six_three hB₁ hB₂ hne
    by_contra h5; have hcard5 : (B₁ ∩ B₂).card = 5 := by omega
    obtain ⟨u, hu⟩ := card_pos.mp
      (by rw [card_sdiff_of_subset (inter_subset_left : B₁ ∩ B₂ ⊆ B₁), hcard5, hB₁6]; omega)
    have hu₁ := (mem_sdiff.mp hu).1; have hu₂ : u ∉ B₂ := fun h ↦ (mem_sdiff.mp hu).2
      (mem_inter.mpr ⟨hu₁, h⟩)
    have hinter_eq : B₁ ∩ B₂ = B₁.erase u := eq_of_subset_of_card_le (subset_erase.mpr
      ⟨inter_subset_left, fun h ↦ hu₂ (mem_inter.mp h).2⟩) (by rw [card_erase_of_mem hu₁, hB₁6,
      hcard5])
    have h52 := espEval_two_inter_eq_zero_of_card_inter_eq_five hF hB₁ hB₂ hne hcard5
    rw [hinter_eq] at h52; exact hno₁ u (mem_sdiff.mpr ⟨hu₁, fun h ↦ hu₂ (hE₃B₂ h)⟩)
      (mem_espBlocks_iff.mpr ⟨by rw [card_erase_of_mem hu₁, hB₁6], h52⟩)
  rw [hset, card_extendByOne (card_rootsOfUnity_card_add_one hF hE) (fun B' hB' ↦
    (mem_espBlocks_iff.mp (mem_espSixThreeT2_iff.mp hB').1).1) hinter, card_espSixThreeT2 hF hE hm
    hm4 hE₃, ha, show Fintype.card F - 10 = 6 * (2 * a + 1) by omega, show 12 * (a + 1) * (6 *
    (2 * a + 1)) = 6 * (12 * (a + 1) * (2 * a + 1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
private lemma card_t1Set [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) {E₃ : Finset (USet F E)}
    (hE₃ : E₃.card = 3) {k : USet F E} (hk : k ∈ E₃) {a : ℕ}
    (ha : Fintype.card F - 4 = 12 * (a + 1)) :
    (t1Set F E E₃ k).card = 6 * (a + 1) ^ 2 * (Fintype.card F - 5) := by
  have hD63 := isTDesign_espBlocks_six_three_of_even hF hE hm hm4
  let Src := (espBlocks F (E := E) 6 3).filter fun B' ↦ E₃.erase k ⊆ B' ∧ k ∉ B'
  have hset : t1Set F E E₃ k = Src.image (insert k) := by
    ext B; simp only [t1Set, mem_u7Filter, Src, mem_image, mem_filter]
    refine ⟨fun ⟨hB7, hE₃B, hk3⟩ ↦ ⟨B.erase k, ⟨mem_espBlocks_six_erase hB7 (hE₃B hk) hk3,
      erase_subset_erase k hE₃B, notMem_erase k B⟩, insert_erase (hE₃B hk)⟩, ?_⟩
    rintro ⟨B', ⟨hBb, hsub, hkB'⟩, rfl⟩; exact ⟨by rw [card_insert_of_notMem hkB',
      (mem_espBlocks_iff.mp hBb).1], fun x hx ↦ if hxk : x = k then hxk ▸ mem_insert_self _ _
      else mem_insert_of_mem (hsub (mem_erase.mpr ⟨hxk, hx⟩)), by rw [erase_insert hkB']; exact
      (mem_espBlocks_iff.mp hBb).2⟩
  have hcnt := card_filter_erase_not_mem_of_isTDesign hD63 (by decide) (by decide) (by omega) hE₃ hk
  have hlam : (Fintype.card F - 4) ^ 2 / 6 = 24 * (a + 1) ^ 2 := by
    rw [ha, show (12 * (a + 1)) ^ 2 = 6 * (24 * (a + 1) ^ 2) by ring, Nat.mul_div_cancel_left _
      (by decide)]
  rw [hlam, show Fintype.card F + 1 - 6 = Fintype.card F - 5 by omega, show 24 * (a + 1) ^ 2 *
    (Fintype.card F - 5) = (6 * (a + 1) ^ 2 * (Fintype.card F - 5)) * 4 by ring] at hcnt
  rw [hset]; exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hcnt
private lemma card_t2Set [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {E₃ : Finset (USet F E)} (hE₃ : E₃.card = 3)
    {k : USet F E} (hk : k ∈ E₃) {a : ℕ} (ha : Fintype.card F - 4 = 12 * (a + 1)) :
    (t2Set F E E₃ k).card = 4 * (a + 1) * (Fintype.card F - 5) := by
  have hSt := isSteinerSystem_espBlocks_five_two hF hE hm
  let Outer := (espBlocks F (E := E) 5 2).filter fun A' ↦ E₃.erase k ⊆ A' ∧ k ∉ A'
  let S := Outer.image (insert k)
  have hset : t2Set F E E₃ k = extendByOne S := by
    ext B; simp only [t2Set, mem_u7Filter, S, Outer, mem_filter, mem_extendByOne, mem_image]
    refine ⟨fun ⟨hB7, hE₃B, u, hu, hu2⟩ ↦ ?_, ?_⟩
    · have huB := (mem_sdiff.mp hu).1; have huk : u ≠ k := fun h ↦ (mem_sdiff.mp hu).2 (h ▸ hk)
      exact ⟨B.erase u, ⟨(B.erase k).erase u, ⟨mem_espBlocks_five_erase_two hB7 (hE₃B hk) huB
        huk.symm hu2, subset_erase.mpr ⟨erase_subset_erase k hE₃B, fun h ↦ (mem_sdiff.mp hu).2
        (mem_of_mem_erase h)⟩, fun hm ↦ notMem_erase k B (erase_subset u (B.erase k) hm)⟩,
        by rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨huk.symm, hE₃B hk⟩)]⟩, u,
        notMem_erase u B, (insert_erase huB).symm⟩
    · rintro ⟨B', ⟨A', ⟨hA_blk, hsub, hkA'⟩, rfl⟩, u, hu_ins, rfl⟩
      have hE₃_sub : E₃ ⊆ insert k A' := fun x hx ↦ if hxk : x = k then hxk ▸ mem_insert_self _ _
        else mem_insert_of_mem (hsub (mem_erase.mpr ⟨hxk, hx⟩))
      refine ⟨by rw [card_insert_of_notMem hu_ins, card_insert_of_notMem hkA',
        (mem_espBlocks_iff.mp hA_blk).1], hE₃_sub.trans (subset_insert _ _), u, mem_sdiff.mpr
        ⟨mem_insert_self _ _, fun hm ↦ hu_ins (hE₃_sub hm)⟩, ?_⟩
      rw [erase_right_comm, erase_insert hu_ins, erase_insert hkA']
      exact (mem_espBlocks_iff.mp hA_blk).2
  have h6 : ∀ B' ∈ S, B'.card = 6 := fun B' hB' ↦ by
    obtain ⟨A', hA', rfl⟩ := mem_image.mp hB'
    rw [card_insert_of_notMem (mem_filter.mp hA').2.2,
      (mem_espBlocks_iff.mp (mem_filter.mp hA').1).1]
  have hinter : ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 4 := fun B₁ h1 B₂ h2 hne ↦ by
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp h1; obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp h2
    have hle2 := card_inter_le_two_of_mem_espBlocks_five_two hF hE hm (mem_filter.mp hA₁).1
      (mem_filter.mp hA₂).1 (fun h ↦ hne (congrArg (insert k) h))
    rw [← insert_inter_distrib]; exact (card_insert_le _ _).trans (by omega)
  have hcnt := card_filter_erase_not_mem_of_isTDesign hSt.isTDesign (by decide) (by decide)
    (by omega) hE₃ hk
  rw [one_mul, show Fintype.card F + 1 - 5 = 12 * (a + 1) by omega] at hcnt
  have hS : S.card = 4 * (a + 1) := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3)
    (by simpa [S, show 12 * (a + 1) = (4 * (a + 1)) * 3 by ring] using hcnt)
  rw [hset, card_extendByOne (card_rootsOfUnity_card_add_one hF hE) h6 hinter, hS]
private lemma card_aijSet [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {E₃ : Finset (USet F E)} (hE₃ : E₃.card = 3)
    {i j : USet F E} (hi : i ∈ E₃) (hj : j ∈ E₃) (hij : i ≠ j) {a : ℕ}
    (ha : Fintype.card F - 4 = 12 * (a + 1)) :
    (aijSet F E E₃ i j).card = (a + 1) * (Fintype.card F - 5) := by
  have hSt := isSteinerSystem_espBlocks_five_two hF hE hm
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩),
    card_erase_of_mem hi, hE₃] : ((E₃.erase i).erase j).card = 1)
  have hzm : z ∈ (E₃.erase i).erase j := hz_eq ▸ mem_singleton_self z
  have hzj := (mem_erase.mp hzm).1; have hzi := (mem_erase.mp (mem_erase.mp hzm).2).1
  have hzE₃ := (mem_erase.mp (mem_erase.mp hzm).2).2; have hE₃_eq : E₃ = {i, j, z} := by
    rw [← insert_erase hi, ← insert_erase (mem_erase.mpr ⟨hij.symm, hj⟩), hz_eq]
  let P := (espBlocks F (E := E) 5 2).filter (z ∈ ·); let Src := (P.filter (i ∉ ·)).filter (j ∉ ·)
  have hset : aijSet F E E₃ i j = Src.image (fun A' ↦ insert i (insert j A')) := by
    ext B; simp only [aijSet, mem_u7Filter, Src, P, mem_image, mem_filter]
    refine ⟨fun ⟨hB7, hE₃B, hij2⟩ ↦ ⟨(B.erase i).erase j, ⟨⟨⟨mem_espBlocks_five_erase_two hB7
      (hE₃B hi) (hE₃B hj) hij hij2, mem_erase.mpr ⟨hzj, mem_erase.mpr ⟨hzi, hE₃B hzE₃⟩⟩⟩,
      fun hm ↦ notMem_erase i B (erase_subset j (B.erase i) hm)⟩, notMem_erase j _⟩,
      by rw [insert_erase (mem_erase.mpr ⟨hij.symm, hE₃B hj⟩), insert_erase (hE₃B hi)]⟩, ?_⟩
    rintro ⟨A', ⟨⟨⟨hA_blk, hzA'⟩, hiA'⟩, hjA'⟩, rfl⟩
    have hi_ins : i ∉ insert j A' := mem_insert.not.mpr (not_or.mpr ⟨hij, hiA'⟩)
    refine ⟨by rw [card_insert_of_notMem hi_ins, card_insert_of_notMem hjA',
      (mem_espBlocks_iff.mp hA_blk).1], ?_, ?_⟩
    · rw [hE₃_eq, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), mem_insert_of_mem
        (mem_insert_of_mem hzA')⟩
    · rw [erase_insert hi_ins, erase_insert hjA']; exact (mem_espBlocks_iff.mp hA_blk).2
  have hinj : Set.InjOn (fun A' ↦ insert i (insert j A')) (Src : Set (Finset (USet F E))) :=
    fun _ h1 _ h2 heq ↦ by
      dsimp only at heq; have hi₁ := (mem_filter.mp (mem_filter.mp (mem_coe.mp h1)).1).2
      have hi₂ := (mem_filter.mp (mem_filter.mp (mem_coe.mp h2)).1).2
      rw [← erase_insert (mem_filter.mp (mem_coe.mp h1)).2, ← erase_insert (mem_insert.not.mpr
        (not_or.mpr ⟨hij, hi₁⟩)), heq, erase_insert (mem_insert.not.mpr (not_or.mpr ⟨hij, hi₂⟩)),
        erase_insert (mem_filter.mp (mem_coe.mp h2)).2]
  have hP_card : P.card = (3 * a + 4) * (4 * a + 5) := by
    have hcnt := hSt.isTDesign.card_filter_subset_mul_choose_eq (card_singleton z) (by decide)
    simp only [Nat.reduceSub, Nat.choose_two_right, show 4 * 3 / 2 = 6 by decide,
      show Fintype.card F + 1 - 1 = Fintype.card F by omega, one_mul] at hcnt
    rw [show Fintype.card F * (Fintype.card F - 1) / 2 = ((3 * a + 4) * (4 * a + 5)) * 6 by
      rw [show Fintype.card F - 1 = 3 * (4 * a + 5) by omega, show Fintype.card F = 4 * (3 * a + 4)
        by omega, show 4 * (3 * a + 4) * (3 * (4 * a + 5)) = 2 * (((3 * a + 4) * (4 * a + 5)) * 6)
        by ring, Nat.mul_div_cancel_left _ (by decide)]] at hcnt
    rw [show P = (espBlocks F (E := E) 5 2).filter ({z} ⊆ ·) by ext; simp [P]]
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 6) hcnt
  have hpair_cnt (w : USet F E) (hw : z ≠ w) : (P.filter (w ∈ ·)).card = 4 * a + 5 := by
    have hcnt := hSt.isTDesign.card_filter_subset_mul_choose_eq (card_pair hw) (by decide)
    simp only [Nat.reduceSub, Nat.choose_one_right, show Fintype.card F + 1 - 2 = Fintype.card F - 1
      by omega, one_mul] at hcnt
    rw [show P.filter (w ∈ ·) = (espBlocks F (E := E) 5 2).filter ({z, w} ⊆ ·) by
      ext A'; simp only [P, mem_filter, insert_subset_iff, singleton_subset_iff]; tauto]; omega
  have h1 := card_union_add_card_inter (P.filter (i ∈ ·)) (P.filter (j ∈ ·))
  have hD : Disjoint (P.filter (i ∈ ·) ∪ P.filter (j ∈ ·)) Src := disjoint_left.mpr fun _ h1 h2 ↦
    by simp only [Src, mem_union, mem_filter] at h1 h2; tauto
  have h2 := card_union_of_disjoint hD
  rw [show P.filter (i ∈ ·) ∪ P.filter (j ∈ ·) ∪ Src = P by
    ext; simp [Src, mem_union, mem_filter]; tauto] at h2
  rw [show P.filter (i ∈ ·) ∩ P.filter (j ∈ ·) = (espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·) by
    ext; simp [P, mem_inter, mem_filter, hE₃_eq, insert_subset_iff, singleton_subset_iff]; tauto,
    hSt.card_filter_subset_eq hE₃, hpair_cnt i hzi, hpair_cnt j hzj] at h1
  have halg : (a + 1) * (Fintype.card F - 5) + ((4 * a + 5) + (4 * a + 5)) = (3 * a + 4) *
      (4 * a + 5) + 1 := by rw [show Fintype.card F - 5 = 12 * a + 11 by omega]; ring
  rw [hset, card_image_of_injOn hinj]; omega
private lemma t2Set_subset_t1Set [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    {E₃ : Finset (USet F E)} {k : USet F E} (hk : k ∈ E₃) : t2Set F E E₃ k ⊆ t1Set F E E₃ k :=
  fun _ hB ↦ let ⟨hB7, hE₃B, u, hu, _⟩ := mem_u7Filter.mp hB
  mem_u7Filter.mpr ⟨hB7, hE₃B, espEval_three_erase_of_espEval_two_erase_pair hF hB7
    (mem_sdiff.mp hu).1 (hE₃B hk) (fun h ↦ (mem_sdiff.mp hu).2 (h.symm ▸ hk))
    (by rwa [erase_right_comm])⟩
private lemma tSet_inter_eq_aijSet [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) {E₃ : Finset (USet F E)} {i j : USet F E}
    (hi : i ∈ E₃) (hj : j ∈ E₃) (hij : i ≠ j) :
    (t1Set F E E₃ i \ t2Set F E E₃ i) ∩ (t1Set F E E₃ j \ t2Set F E E₃ j) = aijSet F E E₃ i j := by
  ext B; simp only [mem_inter, mem_sdiff, t1Set, t2Set, aijSet, mem_u7Filter]
  refine ⟨fun ⟨⟨⟨hB7, hE₃B, hi3⟩, _⟩, ⟨_, _, hj3⟩, _⟩ ↦ ⟨hB7, hE₃B,
    espEval_two_erase_pair_of_espEval_three hF hB7 (hE₃B hi) (hE₃B hj) hij hi3 hj3⟩,
    fun ⟨hB7, hE₃B, hij2⟩ ↦ ?_⟩
  have hno {x y : USet F E} (hx : x ∈ E₃) (hy : y ∈ E₃) (hxy : x ≠ y)
      (hxy2 : espEval 2 ((B.erase x).erase y) = 0) :
      ¬ (B.card = 7 ∧ E₃ ⊆ B ∧ ∃ u ∈ B \ E₃, espEval 2 ((B.erase x).erase u) = 0) :=
    fun ⟨_, _, u, hu, hu2⟩ ↦ pair_disjoint_pred hF hE hm hB7 (hE₃B hy) (hE₃B hx) hxy.symm (hE₃B hx)
      (mem_sdiff.mp hu).1 (fun h ↦ (mem_sdiff.mp hu).2 (h ▸ hx)) (by rwa [erase_right_comm]) hu2
      (P := (· ∈ E₃ \ {x})) (mem_sdiff.mpr ⟨hy, by simp [hxy.symm]⟩)
      ⟨fun h ↦ (mem_sdiff.mp h).2 (mem_singleton.mpr rfl),
        fun h ↦ (mem_sdiff.mp hu).2 (mem_sdiff.mp h).1⟩
  exact ⟨⟨⟨hB7, hE₃B, espEval_three_erase_of_espEval_two_erase_pair hF hB7 (hE₃B hj) (hE₃B hi)
    hij.symm (by rwa [erase_right_comm])⟩, by simpa only [mem_sdiff] using hno hi hj hij hij2⟩,
    ⟨⟨hB7, hE₃B, espEval_three_erase_of_espEval_two_erase_pair hF hB7 (hE₃B hi) (hE₃B hj) hij
    hij2⟩, by simpa only [mem_sdiff] using hno hj hi hij.symm (by rwa [erase_right_comm])⟩⟩
private lemma card_b4Set [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) {E₃ : Finset (USet F E)}
    (hE₃ : E₃.card = 3) {a : ℕ} (ha : Fintype.card F - 4 = 12 * (a + 1)) :
    (b4Set F E E₃).card = 3 * (a + 1) * (Fintype.card F - 5) * (6 * a + 1) := by
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hE₃_eq⟩ := card_eq_three.mp hE₃
  obtain ⟨hu₁, hu₂, hu₃⟩ : u₁ ∈ E₃ ∧ u₂ ∈ E₃ ∧ u₃ ∈ E₃ := by rw [hE₃_eq]; simp
  let T₁ := t1Set F E E₃ u₁ \ t2Set F E E₃ u₁; let T₂ := t1Set F E E₃ u₂ \ t2Set F E E₃ u₂
  let T₃ := t1Set F E E₃ u₃ \ t2Set F E E₃ u₃
  have hunion : b4Set F E E₃ = T₁ ∪ T₂ ∪ T₃ := by
    ext B; simp only [T₁, T₂, T₃, b4Set, t1Set, t2Set, mem_u7Filter, mem_union, mem_sdiff]
    refine ⟨fun ⟨hB7, hE₃B, k, hk, hk3, hno⟩ ↦ ?_, fun h ↦ ?_⟩
    · simp only [hE₃_eq, mem_insert, mem_singleton] at hk; rcases hk with rfl | rfl | rfl
      exacts [Or.inl (Or.inl ⟨⟨hB7, hE₃B, hk3⟩, fun ⟨_, _, u, hu, h2⟩ ↦ hno u hu h2⟩), Or.inl
        (Or.inr ⟨⟨hB7, hE₃B, hk3⟩, fun ⟨_, _, u, hu, h2⟩ ↦ hno u hu h2⟩), Or.inr ⟨⟨hB7, hE₃B, hk3⟩,
        fun ⟨_, _, u, hu, h2⟩ ↦ hno u hu h2⟩]
    · rcases h with (h | h) | h; exacts [⟨h.1.1, h.1.2.1, u₁, hu₁, h.1.2.2, fun v hv h2 ↦ h.2
        ⟨h.1.1, h.1.2.1, v, hv, h2⟩⟩, ⟨h.1.1, h.1.2.1, u₂, hu₂, h.1.2.2, fun v hv h2 ↦ h.2 ⟨h.1.1,
        h.1.2.1, v, hv, h2⟩⟩, ⟨h.1.1, h.1.2.1, u₃, hu₃, h.1.2.2, fun v hv h2 ↦ h.2 ⟨h.1.1, h.1.2.1,
        v, hv, h2⟩⟩]
  have h12_eq := tSet_inter_eq_aijSet hF hE hm hu₁ hu₂ h12
  have h13_eq := tSet_inter_eq_aijSet hF hE hm hu₁ hu₃ h13
  have h23_eq := tSet_inter_eq_aijSet hF hE hm hu₂ hu₃ h23
  have h123 : (T₁ ∩ T₃) ∩ (T₂ ∩ T₃) = ∅ := eq_empty_iff_forall_notMem.mpr fun B hB ↦ by
    obtain ⟨hB7, hE₃B, _⟩ := mem_u7Filter.mp (h12_eq ▸ mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp
      hB).1).1, (mem_inter.mp (mem_inter.mp hB).2).1⟩)
    obtain ⟨_, _, h2_13⟩ := mem_u7Filter.mp (h13_eq ▸ (mem_inter.mp hB).1)
    exact pair_disjoint_pred hF hE hm hB7 (hE₃B hu₂) (hE₃B hu₁) h12.symm (hE₃B hu₁) (hE₃B hu₃) h13
      (by rwa [erase_right_comm]) h2_13 (P := (· = u₂)) rfl ⟨h12, h23.symm⟩
  have h1 := card_union_add_card_inter (T₁ ∪ T₂) T₃; have h2 := card_union_add_card_inter T₁ T₂
  have h3 := card_union_add_card_inter (T₁ ∩ T₃) (T₂ ∩ T₃)
  rw [union_inter_distrib_right, ← hunion] at h1; rw [h123, card_empty, add_zero] at h3
  dsimp only [T₁, T₂, T₃] at h1 h2 h3; rw [h13_eq, h23_eq] at h1 h3; rw [h12_eq] at h2
  have hT_card (k : USet F E) (hk : k ∈ E₃) : (t1Set F E E₃ k \ t2Set F E E₃ k).card =
      2 * (a + 1) * (Fintype.card F - 5) * (3 * a + 1) := by
    have hadd := card_sdiff_add_card_eq_card (t2Set_subset_t1Set hF hk)
    rw [card_t1Set hF hE hm hm4 hE₃ hk ha, card_t2Set hF hE hm hE₃ hk ha] at hadd
    have halg : 2 * (a + 1) * (Fintype.card F - 5) * (3 * a + 1) + 4 * (a + 1) *
        (Fintype.card F - 5) = 6 * (a + 1) ^ 2 * (Fintype.card F - 5) := by ring
    omega
  rw [hT_card u₃ hu₃] at h1; rw [hT_card u₁ hu₁, hT_card u₂ hu₂] at h2
  rw [card_aijSet hF hE hm hE₃ hu₁ hu₃ h13 ha, card_aijSet hF hE hm hE₃ hu₂ hu₃ h23 ha] at h3
  rw [card_aijSet hF hE hm hE₃ hu₁ hu₂ h12 ha] at h2
  have halg : 3 * (a + 1) * (Fintype.card F - 5) * (6 * a + 1) + 3 * ((a + 1) * (Fintype.card F -
      5)) = 3 * (2 * (a + 1) * (Fintype.card F - 5) * (3 * a + 1)) := by ring
  omega
end SubfamilyLemmas

/-- For $|F| = 2^m$ and $|E| = (2^m)^2$ with even $m \ge 4$,
$\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$ forms a $3$-$(|F| + 1, 7, 7(|F| - 4)(|F| - 5)(|F| - 10)/24)$
design. -/
theorem isTDesign_espUBlocks_seven_three_of_even {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    (espUBlocks F (E := E) 7 3).IsTDesign 3 (Fintype.card F + 1) 7
      (7 * (Fintype.card F - 4) * (Fintype.card F - 5) * (Fintype.card F - 10) / 24) := by
  classical
  obtain ⟨a, ha⟩ := even_two_pow_sub_four_eq_twelve_mul hF hm hm4
  have hlam : 7 * (Fintype.card F - 4) * (Fintype.card F - 5) * (Fintype.card F - 10) / 24 =
      21 * (a + 1) * (Fintype.card F - 5) * (2 * a + 1) := by
    rw [ha, show Fintype.card F - 10 = 6 * (2 * a + 1) by omega, show 7 * (12 * (a + 1)) *
      (Fintype.card F - 5) * (6 * (2 * a + 1)) = 24 * (21 * (a + 1) * (Fintype.card F - 5) *
      (2 * a + 1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [hlam, isTDesign_iff]; refine ⟨card_rootsOfUnity_card_add_one hF hE, Nat.mul_pos (Nat.mul_pos
    (by positivity) (by omega)) (by positivity), fun B hB ↦ (mem_espUBlocks_iff.mp hB).1,
    fun E₃ hE₃ ↦ ?_⟩
  let Fall := (espUBlocks F (E := E) 7 3).filter (E₃ ⊆ ·)
  have hunion : b1Set F E E₃ ∪ b3Set F E E₃ ∪ b4Set F E E₃ = Fall := by
    ext B; simp only [Fall, b1Set, b3Set, b4Set, mem_u7Filter, mem_union, mem_filter,
      mem_espUBlocks_seven_three_iff hF]
    refine ⟨?_, fun ⟨⟨hB7, x, hxB, hx3⟩, hE₃B⟩ ↦ ?_⟩
    · rintro ((⟨h7, hE, u, hu, h3, _⟩ | ⟨h7, hE, u, hu, h3, _⟩) | ⟨h7, hE, k, hk, h3, _⟩)
      exacts [⟨⟨h7, u, (mem_sdiff.mp hu).1, h3⟩, hE⟩, ⟨⟨h7, u, (mem_sdiff.mp hu).1, h3⟩, hE⟩,
        ⟨⟨h7, k, hE hk, h3⟩, hE⟩]
    · by_cases hxE₃ : x ∈ E₃
      · by_cases hex : ∃ v ∈ B \ E₃, espEval 2 ((B.erase x).erase v) = 0
        · obtain ⟨v, hv, hv2⟩ := hex; exact Or.inl (Or.inr (mem_u7Filter.mp
            (mem_b3Set_of_erase_pair_eq_zero hF hE hm hB7 hE₃B hxE₃ (mem_sdiff.mp hv).1
            (mem_sdiff.mp hv).2 hv2)))
        · push Not at hex; exact Or.inr ⟨hB7, hE₃B, x, hxE₃, hx3, hex⟩
      · by_cases hex : ∃ v ∈ (B \ E₃).erase x, espEval 2 ((B.erase x).erase v) = 0
        · exact Or.inl (Or.inl ⟨hB7, hE₃B, x, mem_sdiff.mpr ⟨hxB, hxE₃⟩, hx3, hex⟩)
        · push Not at hex; exact Or.inl (Or.inr ⟨hB7, hE₃B, x, mem_sdiff.mpr ⟨hxB, hxE₃⟩, hx3, hex⟩)
  have hdisj (S : Finset (Finset (USet F E))) (hS : ∀ {B}, B ∈ S → ∃ u ∈ B \ E₃, B.card = 7 ∧
      espEval 3 (B.erase u) = 0) : Disjoint S (b4Set F E E₃) := disjoint_left.mpr fun _ h h4 ↦
    let ⟨u, hu, h7, hu3⟩ := hS h; disjoint_of_diff_and_b4 hF h7 (mem_sdiff.mp hu).1
      (mem_sdiff.mp hu).2 hu3 h4
  have h14 := hdisj (b1Set F E E₃) fun h ↦ let ⟨h7, _, u, hu, hu3, _⟩ := mem_u7Filter.mp h
    ⟨u, hu, h7, hu3⟩
  have h34 := hdisj (b3Set F E E₃) fun h ↦ let ⟨h7, _, u, hu, hu3, _⟩ := mem_u7Filter.mp h
    ⟨u, hu, h7, hu3⟩
  change Fall.card = 21 * (a + 1) * (Fintype.card F - 5) * (2 * a + 1)
  rw [← hunion, card_union_three_disjoint (disjoint_b1_b3 hF) h14 h34, card_b1Set hF hE hm hE₃ ha,
    card_b3Set hF hE hm hm4 hE₃ ha, card_b4Set hF hE hm hm4 hE₃ ha]; ring
/-- Total block count of $\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$ for even $m \ge 4$. -/
theorem card_espUBlocks_seven_three_of_even {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    (espUBlocks F (E := E) 7 3).card = (Fintype.card F - 4) * (Fintype.card F - 5) *
      (Fintype.card F - 10) * (Fintype.card F + 1).choose 3 / 120 := by
  obtain ⟨a, ha⟩ := even_two_pow_sub_four_eq_twelve_mul hF hm hm4
  have hc := (isTDesign_espUBlocks_seven_three_of_even hF hE hm hm4).card_blocks_eq (by decide)
  let K := 3 * (a + 1) * (Fintype.card F - 5) * (2 * a + 1)
  have h24 : (Fintype.card F - 4) * (Fintype.card F - 5) * (Fintype.card F - 10) = 24 * K := by
    rw [ha, show Fintype.card F - 10 = 6 * (2 * a + 1) by omega]; dsimp only [K]; ring
  rw [hc, h24, show 7 * (Fintype.card F - 4) * (Fintype.card F - 5) * (Fintype.card F - 10) = 24 *
    (7 * K) by rw [mul_assoc 7, mul_assoc 7, h24]; ring, Nat.mul_div_cancel_left _ (by decide),
    show Nat.choose 7 3 = 7 * 5 by decide, mul_assoc 7 K, Nat.mul_div_mul_left _ _ (by decide),
    mul_assoc 24 K, show (120 : ℕ) = 24 * 5 by decide, Nat.mul_div_mul_left _ _ (by decide)]
/-- Total block count of $\mathcal{B}^u_{\sigma_{7,3}, |F|+1}$ for odd $m \ge 5$. -/
theorem card_espUBlocks_seven_three_of_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (espUBlocks F (E := E) 7 3).card =
      (Fintype.card F - 5) * (Fintype.card F - 8) * (Fintype.card F + 1).choose 4 / 30 := by
  obtain ⟨r, s, _, _, hq8, hq5⟩ := odd_two_pow_sub_params hF hm_odd hm5
  have hc := (isTDesign_espUBlocks_seven_three_of_odd hF hE hm_odd hm5).card_blocks_eq (by decide)
  let K := r * s; have h6 : (Fintype.card F - 5) * (Fintype.card F - 8) = 6 * K := by
    rw [hq5, hq8]; dsimp only [K]; ring
  have h7 : 7 * (Fintype.card F - 8) * (Fintype.card F - 5) = 6 * (7 * K) := by
    rw [mul_assoc 7, mul_comm (Fintype.card F - 8), h6]; ring
  rw [hc, h7, Nat.mul_div_cancel_left _ (by decide), show Nat.choose 7 4 = 7 * 5 by decide,
    mul_assoc 7 K, Nat.mul_div_mul_left _ _ (by decide), h6, mul_assoc 6 K,
    show (30 : ℕ) = 6 * 5 by decide, Nat.mul_div_mul_left _ _ (by decide)]
/-- For $|F| = 2^m$ and $|E| = (2^m)^2$ with even $m \ge 4$,
$\mathcal{B}^0_{\sigma_{7,3}, |F|+1}$ forms a $3$-$(|F| + 1, 7, 7(|F| - 5)(|F| - 4)/4)$ design. -/
theorem isTDesign_espZeroSevenBlocks {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) (hm4 : 4 ≤ m) :
    (espZeroSevenBlocks F E).IsTDesign 3 (Fintype.card F + 1) 7
      (7 * (Fintype.card F - 5) * (Fintype.card F - 4) / 4) := by classical
  obtain ⟨a, ha⟩ := even_two_pow_sub_four_eq_twelve_mul hF hm hm4
  have hlam : 7 * (Fintype.card F - 5) * (Fintype.card F - 4) / 4 =
      21 * (a + 1) * (Fintype.card F - 5) := by
    rw [ha, show 7 * (Fintype.card F - 5) * (12 * (a + 1)) = 4 * (21 * (a + 1) *
      (Fintype.card F - 5)) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [hlam, isTDesign_iff]; refine ⟨card_rootsOfUnity_card_add_one hF hE,
    Nat.mul_pos (by positivity) (by omega), fun B hB ↦ (mem_espZeroSevenBlocks_iff.mp hB).1,
    fun E₃ hE₃ ↦ ?_⟩
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hE₃_eq⟩ := card_eq_three.mp hE₃
  obtain ⟨hu₁, hu₂, hu₃⟩ : u₁ ∈ E₃ ∧ u₂ ∈ E₃ ∧ u₃ ∈ E₃ := by rw [hE₃_eq]; simp
  let Fall := (espZeroSevenBlocks F E).filter (E₃ ⊆ ·); let C1 := b1Set F E E₃
  let C2 := E₃.biUnion (t2Set F E E₃)
  let C3 := aijSet F E E₃ u₁ u₂ ∪ aijSet F E E₃ u₁ u₃ ∪ aijSet F E E₃ u₂ u₃
  have hunion : C1 ∪ C2 ∪ C3 = Fall := by
    ext B; simp only [Fall, C1, C2, C3, b1Set, t2Set, aijSet, mem_u7Filter, mem_union, mem_biUnion,
      mem_filter, mem_espZeroSevenBlocks_iff]
    refine ⟨?_, fun ⟨⟨hB7, x, hxB, y, hyB, hxy, hxy2⟩, hE₃B⟩ ↦ ?_⟩
    · rintro ((⟨h7, hE, u, hu, _, v, hv, hv2⟩ | ⟨k, hk, h7, hE, u, hu, hu2⟩) | ((⟨h7, hE, h⟩ |
        ⟨h7, hE, h⟩) | ⟨h7, hE, h⟩)); exacts [⟨⟨h7, u, (mem_sdiff.mp hu).1, v, (mem_sdiff.mp
        (mem_erase.mp hv).2).1, (mem_erase.mp hv).1.symm, hv2⟩, hE⟩, ⟨⟨h7, k, hE hk, u,
        (mem_sdiff.mp hu).1, fun e ↦ (mem_sdiff.mp hu).2 (e ▸ hk), hu2⟩, hE⟩, ⟨⟨h7, u₁, hE hu₁,
        u₂, hE hu₂, h12, h⟩, hE⟩, ⟨⟨h7, u₁, hE hu₁, u₃, hE hu₃, h13, h⟩, hE⟩, ⟨⟨h7, u₂, hE hu₂,
        u₃, hE hu₃, h23, h⟩, hE⟩]
    · have hC3 {p q : USet F E} (hp : p ∈ E₃) (hq : q ∈ E₃) (hpq : p ≠ q)
          (h2 : espEval 2 ((B.erase p).erase q) = 0) :
          ((B.card = 7 ∧ E₃ ⊆ B ∧ espEval 2 ((B.erase u₁).erase u₂) = 0) ∨
          (B.card = 7 ∧ E₃ ⊆ B ∧ espEval 2 ((B.erase u₁).erase u₃) = 0)) ∨
          (B.card = 7 ∧ E₃ ⊆ B ∧ espEval 2 ((B.erase u₂).erase u₃) = 0) := by
        simp only [hE₃_eq, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        exacts [absurd rfl hpq, Or.inl (Or.inl ⟨hB7, hE₃B, h2⟩), Or.inl (Or.inr ⟨hB7, hE₃B, h2⟩),
          Or.inl (Or.inl ⟨hB7, hE₃B, by rwa [erase_right_comm]⟩), absurd rfl hpq,
          Or.inr ⟨hB7, hE₃B, h2⟩, Or.inl (Or.inr ⟨hB7, hE₃B, by rwa [erase_right_comm]⟩),
          Or.inr ⟨hB7, hE₃B, by rwa [erase_right_comm]⟩, absurd rfl hpq]
      by_cases hxE₃ : x ∈ E₃ <;> by_cases hyE₃ : y ∈ E₃
      · exact Or.inr (hC3 hxE₃ hyE₃ hxy hxy2)
      · exact Or.inl (Or.inr ⟨x, hxE₃, hB7, hE₃B, y, mem_sdiff.mpr ⟨hyB, hyE₃⟩, hxy2⟩)
      · exact Or.inl (Or.inr ⟨y, hyE₃, hB7, hE₃B, x, mem_sdiff.mpr ⟨hxB, hxE₃⟩,
          by rwa [erase_right_comm]⟩)
      · exact Or.inl (Or.inl ⟨hB7, hE₃B, y, mem_sdiff.mpr ⟨hyB, hyE₃⟩,
          espEval_three_erase_of_espEval_two_erase_pair hF hB7 hxB hyB hxy hxy2, x,
          mem_erase.mpr ⟨hxy, mem_sdiff.mpr ⟨hxB, hxE₃⟩⟩, by rwa [erase_right_comm]⟩)
  have hC3_ex {B : Finset (USet F E)} (h3 : B ∈ C3) :
      E₃ ⊆ B ∧ ∃ i ∈ E₃, ∃ j ∈ E₃, i ≠ j ∧ espEval 2 ((B.erase i).erase j) = 0 := by
    simp only [C3, aijSet, mem_u7Filter, mem_union] at h3; rcases h3 with (h | h) | h
    exacts [⟨h.2.1, u₁, hu₁, u₂, hu₂, h12, h.2.2⟩, ⟨h.2.1, u₁, hu₁, u₃, hu₃, h13, h.2.2⟩,
      ⟨h.2.1, u₂, hu₂, u₃, hu₃, h23, h.2.2⟩]
  have hC1_disj {S : Finset (Finset (USet F E))} (hS : ∀ {B}, B ∈ S → ∃ a ∈ E₃, ∃ b ∈ B,
      a ≠ b ∧ espEval 2 ((B.erase a).erase b) = 0) : Disjoint C1 S :=
    disjoint_left.mpr fun B h1 hs ↦
      let ⟨h7, hE₃B, u, hu, _, v, hv, hv2⟩ := mem_u7Filter.mp h1
      let ⟨a, ha, b, hb, hab, hab2⟩ := hS hs
      pair_disjoint_pred hF hE hm h7 (hE₃B ha) hb hab (mem_sdiff.mp hu).1
        (mem_sdiff.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1.symm hab2 hv2 (P := (· ∈ E₃))
        ha ⟨(mem_sdiff.mp hu).2, (mem_sdiff.mp (mem_erase.mp hv).2).2⟩
  have hC12 : Disjoint C1 C2 := hC1_disj fun h2 ↦ let ⟨k, hk, hBk⟩ := mem_biUnion.mp h2
    let ⟨_, _, w, hw, hw2⟩ := mem_u7Filter.mp hBk; ⟨k, hk, w, (mem_sdiff.mp hw).1, fun h ↦
    (mem_sdiff.mp hw).2 (h ▸ hk), hw2⟩
  have hC13 : Disjoint C1 C3 := hC1_disj fun h3 ↦
    let ⟨hE₃B, i, hi, j, hj, hij, hij2⟩ := hC3_ex h3; ⟨i, hi, j, hE₃B hj, hij, hij2⟩
  have hC23 : Disjoint C2 C3 := disjoint_left.mpr fun B h2 h3 ↦ by
    obtain ⟨k, hk, hBk⟩ := mem_biUnion.mp h2; obtain ⟨h7, hE₃B, w, hw, hw2⟩ := mem_u7Filter.mp hBk
    obtain ⟨_, i, hi, j, hj, hij, hij2⟩ := hC3_ex h3
    exact pair_disjoint_pred hF hE hm h7 (mem_sdiff.mp hw).1 (hE₃B hk) (fun h ↦
      (mem_sdiff.mp hw).2 (h.symm ▸ hk)) (hE₃B hi) (hE₃B hj) hij (by rwa [erase_right_comm]) hij2
      (P := (· ∉ E₃)) (mem_sdiff.mp hw).2 ⟨not_not.mpr hi, not_not.mpr hj⟩
  have hC2_disj : (E₃ : Set (USet F E)).PairwiseDisjoint (t2Set F E E₃) := fun k₁ hk₁ k₂ _ hne ↦
    disjoint_left.mpr fun B h1 h2 ↦
      let ⟨h7, hE₃B, w₁, hw₁, hw₁2⟩ := mem_u7Filter.mp h1
      let ⟨_, _, w₂, hw₂, hw₂2⟩ := mem_u7Filter.mp h2
      pair_disjoint_pred hF hE hm h7 (hE₃B hk₁) (mem_sdiff.mp hw₁).1 (fun h ↦
        (mem_sdiff.mp hw₁).2 (h ▸ hk₁)) (hE₃B ‹_›) (mem_sdiff.mp hw₂).1 (fun h ↦
        (mem_sdiff.mp hw₂).2 (h ▸ ‹_›)) hw₁2 hw₂2 (P := (· = k₁)) rfl ⟨hne.symm, fun h ↦
        (mem_sdiff.mp hw₂).2 (h ▸ hk₁)⟩
  have hA_disj {i₁ j₁ i₂ j₂ : USet F E} (hi₁ : i₁ ∈ E₃) (hj₁ : j₁ ∈ E₃) (hij₁ : i₁ ≠ j₁)
      (hi₂ : i₂ ∈ E₃) (hj₂ : j₂ ∈ E₃) (hij₂ : i₂ ≠ j₂) (x : USet F E) (hx1 : x = i₁ ∨ x = j₁)
      (hx2 : x ≠ i₂ ∧ x ≠ j₂) : Disjoint (aijSet F E E₃ i₁ j₁) (aijSet F E E₃ i₂ j₂) :=
    disjoint_left.mpr fun B h1 h2 ↦ by
      obtain ⟨h7, hE₃B, h1'⟩ := mem_u7Filter.mp h1; obtain ⟨_, _, h2'⟩ := mem_u7Filter.mp h2
      have hm' : x ∈ ({i₁, j₁} : Finset (USet F E)) := by simp [hx1]
      rw [pair_eq_of_espEval_two hF hE hm h7 (hE₃B hi₁) (hE₃B hj₁) hij₁ (hE₃B hi₂) (hE₃B hj₂)
        hij₂ h1' h2'] at hm'; simp [hx2] at hm'
  have hC2_card : C2.card = 12 * (a + 1) * (Fintype.card F - 5) := by rw [card_biUnion hC2_disj,
    sum_congr rfl fun k hk ↦ card_t2Set hF hE hm hE₃ hk ha, sum_const, hE₃, smul_eq_mul]; ring
  have hC3_card : C3.card = 3 * (a + 1) * (Fintype.card F - 5) := by
    rw [card_union_three_disjoint (hA_disj hu₁ hu₂ h12 hu₁ hu₃ h13 u₂ (.inr rfl) ⟨h12.symm, h23⟩)
        (hA_disj hu₁ hu₂ h12 hu₂ hu₃ h23 u₁ (.inl rfl) ⟨h12, h13⟩)
        (hA_disj hu₁ hu₃ h13 hu₂ hu₃ h23 u₁ (.inl rfl) ⟨h12, h13⟩),
      card_aijSet hF hE hm hE₃ hu₁ hu₂ h12 ha, card_aijSet hF hE hm hE₃ hu₁ hu₃ h13 ha,
      card_aijSet hF hE hm hE₃ hu₂ hu₃ h23 ha]; ring
  change Fall.card = 21 * (a + 1) * (Fintype.card F - 5); rw [← hunion, card_union_three_disjoint
    hC12 hC13 hC23, card_b1Set hF hE hm hE₃ ha, hC2_card, hC3_card]; ring
end EvenThreeDesigns
end Papers.arxiv_2106_10903
