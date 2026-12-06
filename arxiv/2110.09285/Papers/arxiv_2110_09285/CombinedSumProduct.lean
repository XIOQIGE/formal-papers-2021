module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Nonstandard proof of
   combined sum and product structure in IP$^{*}$ sets", arXiv:2110.09285 (v1),
   https://arxiv.org/abs/2110.09285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09285.NonstandardSemigroup

/-!
# Nonstandard Proof of Combined Sum and Product Structure in $\mathrm{IP}^*$ Sets

This module formalizes Section 2 ("Our results") and the main theorem of Sayan Goswami,
*"Nonstandard proof of combined sum and product structure in $\mathrm{IP}^*$ sets"*
(`arXiv:2110.09285v1`), under standard Lean axioms:

1. **Dilate preservation of $u$-idempotents and $\mathrm{IP}^*$ preimages
   (`const_mul_mem_starSet_of_isIPStar`, `isIPStar_leftPreimageSet`)**:
   For every additive $\mathrm{IP}^*$ set $A \subseteq \mathbb{N}_+$, every $n \in \mathbb{N}_+$,
   and every additive $u$-idempotent $\alpha \in {}^*\mathbb{N}_+$, $n \cdot \alpha$ is an additive
   $u$-idempotent and hence $n \cdot \alpha \in {}^* A$; consequently $n^{-1} A = \{m \in
   \mathbb{N}_+ \mid n \cdot m \in A\}$ belongs to $\mathcal{U}_\alpha$ for every additive
   $u$-idempotent $\alpha$, so $n^{-1} A$ is an additive $\mathrm{IP}^*$ set (along with the
   general distributive-semigroup and $0$-inclusive $\mathbb{N}$ formulations).
2. **Nonstandard iterated-ultrapower block steps (`exists_first_block_of_isAddUIdempotent`,
   `exists_second_block_of_isAddUIdempotent`, `exists_next_block_of_isAddUIdempotent`)**:
   Downward and upward transfer across ${}^*\mathbb{N}_+$ and ${}^{**}\mathbb{N}_+$ using
   $\alpha \sim \alpha + {}^*\alpha$, $t + {}^*\alpha \in {}^{**} A$,
   $t + \alpha + {}^*\alpha \in {}^{**} A$, and $s \cdot \alpha \in {}^* A$ to construct strictly
   ordered finite index blocks $H_1, H_2, \dots, H_{m+1}$ maintaining
   $\mathrm{FS}\langle y_i \rangle_{i=1}^{m+1} \cup \mathrm{FP}\langle y_i \rangle_{i=1}^{m+1}
   \subseteq A$, $t' + \alpha \in {}^* A$, and $s' \cdot \alpha \in {}^* A$.
3. **Combined finite sums and products in an ordered sum subsystem
   (`exists_isOrderedSumSubsystem_fs_union_fp_subset`,
   `exists_isSumSubsystem_fs_union_fp_subset`)**:
   For every sequence $x : \mathbb{N} \to \mathbb{N}_+$ and every additive $\mathrm{IP}^*$ set
   $A \subseteq \mathbb{N}_+$, there exists an ordered sum subsystem $y$ of $x$ ($\max H_n <
   \min H_{n+1}$, $y_n = \sum_{t \in H_n} x_t$) such that $\mathrm{FS}(y) \cup \mathrm{FP}(y)
   \subseteq A$, together with its `Hindman.IsSumSubsystem` corollary.

## Main declarations

- `Papers.arxiv_2110_09285.const_mul_mem_starSet_of_isIPStar_distrib`
- `Papers.arxiv_2110_09285.const_mul_mem_starSet_of_isIPStar`
- `Papers.arxiv_2110_09285.const_mul_mem_starSet_of_isIPStar_nat`
- `Papers.arxiv_2110_09285.isIPStar_leftPreimageSet_of_distrib`
- `Papers.arxiv_2110_09285.isIPStar_leftPreimageSet`
- `Papers.arxiv_2110_09285.isIPStar_leftPreimageSet_nat`
- `Papers.arxiv_2110_09285.exists_first_block_of_isAddUIdempotent`
- `Papers.arxiv_2110_09285.exists_second_block_of_isAddUIdempotent`
- `Papers.arxiv_2110_09285.exists_next_block_of_isAddUIdempotent`
- `Papers.arxiv_2110_09285.exists_isOrderedSumSubsystem_fs_union_fp_subset`
- `Papers.arxiv_2110_09285.exists_isSumSubsystem_fs_union_fp_subset`

## Source correspondence

`main.tex` (`arXiv:2110.09285v1`, Section 1 & Section 2):
- Lines 68–76 (Theorem 1, main theorem) and lines 203–323 (nonstandard proof):
  `exists_first_block_of_isAddUIdempotent`, `exists_second_block_of_isAddUIdempotent`,
  `exists_next_block_of_isAddUIdempotent`, `exists_isOrderedSumSubsystem_fs_union_fp_subset`,
  `exists_isSumSubsystem_fs_union_fp_subset`.
- Lines 181–195 (Lemma 6, nonstandard proof that $n^{-1} A$ is $\mathrm{IP}^*$):
  `isIPStar_leftPreimageSet_of_distrib`, `isIPStar_leftPreimageSet`,
  `isIPStar_leftPreimageSet_nat`.
- Lines 197–201 (Fact 7, $n\alpha \in {}^* A$ for every $\mathrm{IP}^*$ set $A$,
  $n \in \mathbb{N}$, and additive $u$-idempotent $\alpha$):
  `const_mul_mem_starSet_of_isIPStar_distrib`, `const_mul_mem_starSet_of_isIPStar`,
  `const_mul_mem_starSet_of_isIPStar_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_09285

open Filter Set
open scoped Finset PaperLib.UltrafilterSemigroup

/-! ### 1. Dilates of Additive $u$-Idempotents and $\mathrm{IP}^*$ Left-Translation Preimages -/

/-- In any structure $(S, +, \cdot)$ where multiplication distributes over addition from the left,
if $A \subseteq S$ is an additive $\mathrm{IP}^*$ set and $\alpha \in {}^* S$ is an additive
$u$-idempotent, then ${}^* n \cdot \alpha \in {}^* A$ for every $n \in S$. -/
theorem const_mul_mem_starSet_of_isIPStar_distrib {I : Type*} {U : Ultrafilter I}
    {S : Type*} [AddSemigroup S] [Mul S] [LeftDistribClass S]
    {A : Set S} (hA : A.IsIPStar) (n : S) {α : Germ (U : Filter I) S}
    (hα : U.IsAddUIdempotent α) :
    (n : Germ (U : Filter I) S) * α ∈ U.starSet A :=
  (hα.const_mul n).mem_starSet_of_isIPStar hA

/-- For every additive $\mathrm{IP}^*$ set $A \subseteq \mathbb{N}_+$, every $n \in \mathbb{N}_+$,
and every additive $u$-idempotent $\alpha \in {}^*\mathbb{N}_+$, one has
$n \cdot \alpha \in {}^* A$. -/
theorem const_mul_mem_starSet_of_isIPStar {I : Type*} {U : Ultrafilter I}
    {A : Set ℕ+} (hA : A.IsIPStar) (n : ℕ+) {α : Germ (U : Filter I) ℕ+}
    (hα : U.IsAddUIdempotent α) :
    (n : Germ (U : Filter I) ℕ+) * α ∈ U.starSet A :=
  const_mul_mem_starSet_of_isIPStar_distrib hA n hα

/-- Zero-inclusive natural-number analogue: for every additive $\mathrm{IP}^*$ set
$A \subseteq \mathbb{N}$, every $n \in \mathbb{N}$, and every additive $u$-idempotent
$\alpha \in {}^*\mathbb{N}$, one has $n \cdot \alpha \in {}^* A$. -/
theorem const_mul_mem_starSet_of_isIPStar_nat {I : Type*} {U : Ultrafilter I}
    {A : Set ℕ} (hA : A.IsIPStar) (n : ℕ) {α : Germ (U : Filter I) ℕ}
    (hα : U.IsAddUIdempotent α) :
    (n : Germ (U : Filter I) ℕ) * α ∈ U.starSet A :=
  const_mul_mem_starSet_of_isIPStar_distrib hA n hα

/-- Nonstandard $u$-idempotent proof that in any left-distributive bisemigroup $(S, +, \cdot)$, if
$A \subseteq S$ is an additive $\mathrm{IP}^*$ set, then the multiplicative left-translation
preimage $n^{-1} A = \{m \in S \mid n \cdot m \in A\}$ is an additive $\mathrm{IP}^*$ set for every
$n \in S$. -/
theorem isIPStar_leftPreimageSet_of_distrib {S : Type*} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] {A : Set S} (hA : A.IsIPStar) (n : S) :
    (Set.leftPreimageSet n A).IsIPStar := by
  let U : Ultrafilter (Ultrafilter.SaturatedIndex S) := Ultrafilter.saturatedUltrafilter S
  have hU : U.IsSaturatedUltrapower S := Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter S
  rw [hU.isIPStar_iff_forall_isAddUIdempotent]
  intro α hα
  have hnα_idem : U.IsAddUIdempotent ((n : Germ (U : Filter _) S) * α) := hα.const_mul n
  have hnα_mem : A ∈ U.generatedUltrafilter ((n : Germ (U : Filter _) S) * α) :=
    (U.mem_generatedUltrafilter_iff).mpr (hnα_idem.mem_starSet_of_isIPStar hA)
  have hpre_mem : Set.leftPreimageSet n A ∈ U.generatedUltrafilter α :=
    (mem_generatedUltrafilter_leftPreimageSet_iff U n α A).mpr hnα_mem
  exact (U.mem_generatedUltrafilter_iff).mp hpre_mem

/-- Nonstandard $u$-idempotent proof that for every additive $\mathrm{IP}^*$ set
$A \subseteq \mathbb{N}_+$ and every $n \in \mathbb{N}_+$, the dilate preimage
$n^{-1} A = \{m \in \mathbb{N}_+ \mid n \cdot m \in A\}$ is an additive $\mathrm{IP}^*$ set in
$(\mathbb{N}_+, +)$. -/
theorem isIPStar_leftPreimageSet {A : Set ℕ+} (hA : A.IsIPStar) (n : ℕ+) :
    (Set.leftPreimageSet n A).IsIPStar :=
  isIPStar_leftPreimageSet_of_distrib hA n

/-- Zero-inclusive natural-number analogue: for every additive $\mathrm{IP}^*$ set
$A \subseteq \mathbb{N}$ and every $n \in \mathbb{N}$, $n^{-1} A = \{m \in \mathbb{N} \mid
n \cdot m \in A\}$ is an additive $\mathrm{IP}^*$ set in $(\mathbb{N}, +)$. -/
theorem isIPStar_leftPreimageSet_nat {A : Set ℕ} (hA : A.IsIPStar) (n : ℕ) :
    (Set.leftPreimageSet n A).IsIPStar :=
  isIPStar_leftPreimageSet_of_distrib hA n

/-! ### 2. Tail Finite Sums and Nonstandard Iterated-Ultrapower Inductive Steps -/

private lemma fs_drop_pnat_exists_finset_min_ge {x : Stream' ℕ+} {M : ℕ} {y : ℕ+}
    (hy : Hindman.FS (x.drop M) y) :
    ∃ (H : Finset ℕ) (hne : H.Nonempty),
      M ≤ H.min' hne ∧ ∑ t ∈ H, (x.get t : ℕ) = (y : ℕ) := by
  obtain ⟨K, hKne, hKsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hy
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ M + k, fun _ _ h ↦ Nat.add_left_cancel h⟩
  refine ⟨K.map emb, hKne.map, ?_, ?_⟩
  · refine Finset.le_min' (K.map emb) hKne.map M fun t ht ↦ ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp ht
    exact Nat.le_add_right M k
  · rw [Finset.sum_map, ← hKsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (x.get (M + k) : ℕ) = ((x.drop M).get k : ℕ)
    rw [Stream'.get_drop]

/-- Base step ($m = 1$) of the nonstandard combined sum-product construction: given an additive
$\mathrm{IP}^*$ set $A \subseteq \mathbb{N}_+$ and an additive $u$-idempotent
$\alpha \in {}^*\mathrm{FS}(x)$, $\alpha \in {}^* A$ and
$\alpha + {}^*\alpha \in {}^{**} A$, so downward transfer yields a nonempty finite block
$H_1 \subseteq \mathbb{N}$ and $y_1 = \sum_{t \in H_1} x_t$ with $y_1 \in A$ and
$y_1 + \alpha \in {}^* A$. -/
theorem exists_first_block_of_isAddUIdempotent {I : Type*} {U : Ultrafilter I}
    (x : Stream' ℕ+) {A : Set ℕ+} (hA : A.IsIPStar)
    {α : Germ (U : Filter I) ℕ+} (hα : U.IsAddUIdempotent α)
    (hα_fs : α ∈ U.starSet {s : ℕ+ | Hindman.FS x s}) :
    ∃ (H₁ : Finset ℕ) (_ : H₁.Nonempty) (y₁ : ℕ+),
      ∑ t ∈ H₁, (x.get t : ℕ) = (y₁ : ℕ) ∧
      y₁ ∈ A ∧
      (y₁ : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A := by
  have hαA : α ∈ U.starSet A := hα.mem_starSet_of_isIPStar hA
  have hα2A : Ultrafilter.starLift U U α + Ultrafilter.starDiag U U α ∈
      U.starSet (U.starSet A) :=
    hα.starLift_add_starDiag_mem_starSet_iff.mpr hαA
  have hα_shift : α ∈ U.starSet {y : ℕ+ | (y : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} :=
    (starLift_add_starDiag_mem_iff_mem_starSet U).mp hα2A
  have hmem : α ∈ U.starSet
      ({s : ℕ+ | Hindman.FS x s} ∩
        (A ∩ {y : ℕ+ | (y : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A})) := by
    rw [U.starSet_inter, U.starSet_inter]
    exact ⟨hα_fs, hαA, hα_shift⟩
  obtain ⟨y₁, hy₁_fs, hy₁_A, hy₁_α⟩ := (exists_mem_starSet_iff U).mp ⟨α, hmem⟩
  obtain ⟨H₁, hH₁, hsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hy₁_fs
  exact ⟨H₁, hH₁, y₁, hsum, hy₁_A, hy₁_α⟩

/-- Explicit second-block step ($m = 1 \to 2$) of the nonstandard construction: from $y_1 \in A$
and $y_1 + \alpha \in {}^* A$, upward transfer and $u$-idempotence give
$y_1 + {}^*\alpha \in {}^{**} A$, $\alpha + {}^*\alpha \in {}^{**} A$,
$y_1 + \alpha + {}^*\alpha \in {}^{**} A$, and $y_1 \cdot \alpha \in {}^* A$, whence downward
transfer produces $H_2$ with $\max H_1 < \min H_2$ and $y_2 = \sum_{t \in H_2} x_t$ satisfying all
seven two-term sum, product, and nonstandard-shift conditions. -/
theorem exists_second_block_of_isAddUIdempotent {I : Type*} {U : Ultrafilter I}
    (x : Stream' ℕ+) {A : Set ℕ+} (hA : A.IsIPStar)
    {α : Germ (U : Filter I) ℕ+} (hα : U.IsAddUIdempotent α)
    (hα_drop : ∀ M : ℕ, α ∈ U.starSet {s : ℕ+ | Hindman.FS (x.drop M) s})
    {H₁ : Finset ℕ} (hH₁ : H₁.Nonempty) {y₁ : ℕ+}
    (hy₁_A : y₁ ∈ A) (hy₁_α : (y₁ : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A) :
    ∃ (H₂ : Finset ℕ) (hH₂ : H₂.Nonempty) (y₂ : ℕ+),
      H₁.max' hH₁ < H₂.min' hH₂ ∧
      ∑ t ∈ H₂, (x.get t : ℕ) = (y₂ : ℕ) ∧
      y₁ ∈ A ∧ y₂ ∈ A ∧ y₁ + y₂ ∈ A ∧
      (y₁ : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A ∧
      (y₂ : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A ∧
      ((y₁ + y₂ : ℕ+) : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A ∧
      y₁ * y₂ ∈ A := by
  have hαA : α ∈ U.starSet A := hα.mem_starSet_of_isIPStar hA
  have hy₁_starDiag :
      Ultrafilter.starLift U U (y₁ : Germ (U : Filter I) ℕ+) + Ultrafilter.starDiag U U α ∈
        U.starSet (U.starSet A) :=
    (const_add_starDiag_mem_starSet_starSet_iff U y₁).mpr hy₁_α
  have hα2A : Ultrafilter.starLift U U α + Ultrafilter.starDiag U U α ∈
      U.starSet (U.starSet A) :=
    hα.starLift_add_starDiag_mem_starSet_iff.mpr hαA
  have hy₁_α2A :
      Ultrafilter.starLift U U (y₁ : Germ (U : Filter I) ℕ+) +
        Ultrafilter.starLift U U α + Ultrafilter.starDiag U U α ∈
        U.starSet (U.starSet A) :=
    (hα.const_add_starLift_add_starDiag_mem_starSet_iff y₁).mpr hy₁_α
  have hy₁_mul_α : (y₁ : Germ (U : Filter I) ℕ+) * α ∈ U.starSet A :=
    const_mul_mem_starSet_of_isIPStar hA y₁ hα
  have hS_add : α ∈ U.starSet {z : ℕ+ | y₁ + z ∈ A} := by
    have heq : (y₁ : Germ (U : Filter I) ℕ+) + α = Germ.map (fun z : ℕ+ ↦ y₁ + z) α :=
      Germ.inductionOn α fun _ ↦ rfl
    change α ∈ U.starSet ((fun z : ℕ+ ↦ y₁ + z) ⁻¹' A)
    rw [U.starSet_preimage, Set.mem_preimage, ← heq]
    exact hy₁_α
  have hS_α : α ∈ U.starSet {z : ℕ+ | (z : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} :=
    (starLift_add_starDiag_mem_iff_mem_starSet U).mp hα2A
  have hS_y₁_α :
      α ∈ U.starSet {z : ℕ+ | ((y₁ + z : ℕ+) : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} := by
    have hstep :
        Ultrafilter.starLift U U ((y₁ : Germ (U : Filter I) ℕ+) + α) +
            Ultrafilter.starDiag U U α ∈
          U.starSet (U.starSet A) := by
      simpa only [Ultrafilter.starLift_add] using hy₁_α2A
    have hmap : ((y₁ : Germ (U : Filter I) ℕ+) + α) = Germ.map (fun z : ℕ+ ↦ y₁ + z) α :=
      Germ.inductionOn α fun _ ↦ rfl
    have hmem' :
        Germ.map (fun z : ℕ+ ↦ y₁ + z) α ∈
          U.starSet {w : ℕ+ | (w : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} := by
      rw [← hmap]
      exact (starLift_add_starDiag_mem_iff_mem_starSet U).mp hstep
    change α ∈ U.starSet ((fun z : ℕ+ ↦ y₁ + z) ⁻¹'
      {w : ℕ+ | (w : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A})
    rwa [U.starSet_preimage, Set.mem_preimage]
  have hS_mul : α ∈ U.starSet {z : ℕ+ | y₁ * z ∈ A} := by
    have heq : (y₁ : Germ (U : Filter I) ℕ+) * α = Germ.map (fun z : ℕ+ ↦ y₁ * z) α :=
      Germ.inductionOn α fun _ ↦ rfl
    change α ∈ U.starSet ((fun z : ℕ+ ↦ y₁ * z) ⁻¹' A)
    rw [U.starSet_preimage, Set.mem_preimage, ← heq]
    exact hy₁_mul_α
  let target : Set ℕ+ :=
    {s : ℕ+ | Hindman.FS (x.drop (H₁.max' hH₁ + 1)) s} ∩
    A ∩
    {z : ℕ+ | y₁ + z ∈ A} ∩
    {z : ℕ+ | (z : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} ∩
    {z : ℕ+ | ((y₁ + z : ℕ+) : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} ∩
    {z : ℕ+ | y₁ * z ∈ A}
  have hα_target : α ∈ U.starSet target := by
    dsimp only [target]
    simp only [U.starSet_inter, Set.mem_inter_iff]
    exact ⟨⟨⟨⟨⟨hα_drop (H₁.max' hH₁ + 1), hαA⟩, hS_add⟩, hS_α⟩, hS_y₁_α⟩, hS_mul⟩
  obtain ⟨y₂, ⟨⟨⟨⟨⟨hy₂_drop, hy₂_A⟩, hy₁y₂_A⟩, hy₂_α⟩, hy₁y₂_α⟩, hy₁y₂_mul⟩⟩ :=
    (exists_mem_starSet_iff U).mp ⟨α, hα_target⟩
  obtain ⟨H₂, hH₂, hmin, hsum₂⟩ := fs_drop_pnat_exists_finset_min_ge hy₂_drop
  have hy₁_still_α : (y₁ : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A :=
    (const_add_starDiag_mem_starSet_starSet_iff U y₁).mp hy₁_starDiag
  exact ⟨H₂, hH₂, y₂, Nat.lt_of_succ_le hmin, hsum₂, hy₁_A, hy₂_A, hy₁y₂_A, hy₁_still_α,
    hy₂_α, hy₁y₂_α, hy₁y₂_mul⟩

/-- General inductive step ($m \to m + 1$) of the nonstandard combined sum-product construction:
given $m = r + 1$ strictly ordered blocks $(H_i)_{i < r+1}$ and $y_i = \sum_{t \in H_i} x_t$ with
$\mathrm{FSFin}(y) \cup \mathrm{FPFin}(y) \subseteq A$, $t + \alpha \in {}^* A$ for all
$t \in \mathrm{FSFin}(y)$, and $s \cdot \alpha \in {}^* A$ for all $s \in \mathrm{FPFin}(y)$,
transfer across ${}^*\mathbb{N}_+$ and ${}^{**}\mathbb{N}_+$ produces $H_{r+1}$ with
$\max H_r < \min H_{r+1}$ and $y_{r+1} = \sum_{t \in H_{r+1}} x_t$ extending all invariants to
`Fin.snoc y y_{r+1}`. -/
theorem exists_next_block_of_isAddUIdempotent {I : Type*} {U : Ultrafilter I}
    (x : Stream' ℕ+) {A : Set ℕ+} (hA : A.IsIPStar)
    {α : Germ (U : Filter I) ℕ+} (hα : U.IsAddUIdempotent α)
    (hα_drop : ∀ M : ℕ, α ∈ U.starSet {s : ℕ+ | Hindman.FS (x.drop M) s})
    {r : ℕ} {H : Fin (r + 1) → Finset ℕ} (hne : ∀ i : Fin (r + 1), (H i).Nonempty)
    {y : Fin (r + 1) → ℕ+}
    (hFS_A : ∀ t : ℕ+, Hindman.FSFin y t → t ∈ A)
    (hFP_A : ∀ s : ℕ+, Hindman.FPFin y s → s ∈ A)
    (hFS_α : ∀ t : ℕ+, Hindman.FSFin y t → (t : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A)
    (hFP_α : ∀ s : ℕ+, Hindman.FPFin y s → (s : Germ (U : Filter I) ℕ+) * α ∈ U.starSet A) :
    ∃ (H_next : Finset ℕ) (hne_next : H_next.Nonempty) (y_next : ℕ+),
      (H (Fin.last r)).max' (hne (Fin.last r)) < H_next.min' hne_next ∧
      ∑ t ∈ H_next, (x.get t : ℕ) = (y_next : ℕ) ∧
      (∀ t' : ℕ+, Hindman.FSFin (Fin.snoc (α := fun _ ↦ ℕ+) y y_next) t' → t' ∈ A) ∧
      (∀ s' : ℕ+, Hindman.FPFin (Fin.snoc (α := fun _ ↦ ℕ+) y y_next) s' → s' ∈ A) ∧
      (∀ t' : ℕ+, Hindman.FSFin (Fin.snoc (α := fun _ ↦ ℕ+) y y_next) t' →
        (t' : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A) ∧
      (∀ s' : ℕ+, Hindman.FPFin (Fin.snoc (α := fun _ ↦ ℕ+) y y_next) s' →
        (s' : Germ (U : Filter I) ℕ+) * α ∈ U.starSet A) := by
  classical
  let fsSet : Finset ℕ+ := (Hindman.finite_setOf_fsFin y).toFinset
  let fpSet : Finset ℕ+ := (Hindman.finite_setOf_fpFin y).toFinset
  have hαA : α ∈ U.starSet A := hα.mem_starSet_of_isIPStar hA
  have hFS_starDiag : ∀ t ∈ fsSet,
      Ultrafilter.starLift U U (t : Germ (U : Filter I) ℕ+) + Ultrafilter.starDiag U U α ∈
        U.starSet (U.starSet A) := fun t ht ↦
    (const_add_starDiag_mem_starSet_starSet_iff U t).mpr
      (hFS_α t ((Set.Finite.mem_toFinset _).mp ht))
  have hα2A : Ultrafilter.starLift U U α + Ultrafilter.starDiag U U α ∈
      U.starSet (U.starSet A) :=
    hα.starLift_add_starDiag_mem_starSet_iff.mpr hαA
  have hFS_α2A : ∀ t ∈ fsSet,
      Ultrafilter.starLift U U (t : Germ (U : Filter I) ℕ+) +
        Ultrafilter.starLift U U α + Ultrafilter.starDiag U U α ∈
        U.starSet (U.starSet A) := fun t ht ↦
    (hα.const_add_starLift_add_starDiag_mem_starSet_iff t).mpr
      (hFS_α t ((Set.Finite.mem_toFinset _).mp ht))
  have hα_shift : α ∈ U.starSet {z : ℕ+ | (z : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} :=
    (starLift_add_starDiag_mem_iff_mem_starSet U).mp hα2A
  have hα_t_add : ∀ t ∈ fsSet, α ∈ U.starSet {z : ℕ+ | t + z ∈ A} := by
    intro t ht
    have ht_α : (t : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A :=
      (const_add_starDiag_mem_starSet_starSet_iff U t).mp (hFS_starDiag t ht)
    have heq : (t : Germ (U : Filter I) ℕ+) + α = Germ.map (fun z : ℕ+ ↦ t + z) α :=
      Germ.inductionOn α fun _ ↦ rfl
    change α ∈ U.starSet ((fun z : ℕ+ ↦ t + z) ⁻¹' A)
    rw [U.starSet_preimage, Set.mem_preimage, ← heq]
    exact ht_α
  have hα_t_add_α : ∀ t ∈ fsSet,
      α ∈ U.starSet {z : ℕ+ | ((t + z : ℕ+) : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} := by
    intro t ht
    have hstep :
        Ultrafilter.starLift U U ((t : Germ (U : Filter I) ℕ+) + α) +
            Ultrafilter.starDiag U U α ∈
          U.starSet (U.starSet A) := by
      simpa only [Ultrafilter.starLift_add] using hFS_α2A t ht
    have hmap : ((t : Germ (U : Filter I) ℕ+) + α) = Germ.map (fun z : ℕ+ ↦ t + z) α :=
      Germ.inductionOn α fun _ ↦ rfl
    have hmem' :
        Germ.map (fun z : ℕ+ ↦ t + z) α ∈
          U.starSet {w : ℕ+ | (w : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} := by
      rw [← hmap]
      exact (starLift_add_starDiag_mem_iff_mem_starSet U).mp hstep
    change α ∈ U.starSet ((fun z : ℕ+ ↦ t + z) ⁻¹'
      {w : ℕ+ | (w : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A})
    rwa [U.starSet_preimage, Set.mem_preimage]
  have hα_s_mul : ∀ s ∈ fpSet, α ∈ U.starSet {z : ℕ+ | s * z ∈ A} := by
    intro s hs
    have hs_α : (s : Germ (U : Filter I) ℕ+) * α ∈ U.starSet A :=
      hFP_α s ((Set.Finite.mem_toFinset _).mp hs)
    have heq : (s : Germ (U : Filter I) ℕ+) * α = Germ.map (fun z : ℕ+ ↦ s * z) α :=
      Germ.inductionOn α fun _ ↦ rfl
    change α ∈ U.starSet ((fun z : ℕ+ ↦ s * z) ⁻¹' A)
    rw [U.starSet_preimage, Set.mem_preimage, ← heq]
    exact hs_α
  let M : ℕ := (H (Fin.last r)).max' (hne (Fin.last r)) + 1
  let target : Set ℕ+ :=
    {z : ℕ+ | Hindman.FS (x.drop M) z} ∩
    A ∩
    {z : ℕ+ | (z : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A} ∩
    (⋂ t ∈ fsSet, {z : ℕ+ | t + z ∈ A}) ∩
    (⋂ t ∈ fsSet, {z : ℕ+ | ((t + z : ℕ+) : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A}) ∩
    (⋂ s ∈ fpSet, {z : ℕ+ | s * z ∈ A})
  have hα_target : α ∈ U.starSet target := by
    dsimp only [target]
    simp only [U.starSet_inter, U.starSet_biInter_finset, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨⟨⟨⟨⟨hα_drop M, hαA⟩, hα_shift⟩, hα_t_add⟩, hα_t_add_α⟩, hα_s_mul⟩
  obtain ⟨y_next, hmem_target⟩ := (exists_mem_starSet_iff U).mp ⟨α, hα_target⟩
  dsimp only [target] at hmem_target
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hmem_target
  rcases hmem_target with
    ⟨⟨⟨⟨⟨hy_drop, hy_A⟩, hy_α⟩, ht_y_A⟩, ht_y_α⟩, hs_y_A⟩
  obtain ⟨H_next, hne_next, hmin_ge, hsum_next⟩ := fs_drop_pnat_exists_finset_min_ge hy_drop
  refine ⟨H_next, hne_next, y_next, Nat.lt_of_succ_le hmin_ge, hsum_next, ?_, ?_, ?_, ?_⟩
  · intro t' ht'
    rw [Hindman.fsFin_snoc_iff] at ht'
    rcases ht' with rfl | ht' | ⟨t, ht, rfl⟩
    · exact hy_A
    · exact hFS_A t' ht'
    · exact ht_y_A t ((Set.Finite.mem_toFinset _).mpr ht)
  · intro s' hs'
    rw [Hindman.fpFin_snoc_iff] at hs'
    rcases hs' with rfl | hs' | ⟨s, hs, rfl⟩
    · exact hy_A
    · exact hFP_A s' hs'
    · exact hs_y_A s ((Set.Finite.mem_toFinset _).mpr hs)
  · intro t' ht'
    rw [Hindman.fsFin_snoc_iff] at ht'
    rcases ht' with rfl | ht' | ⟨t, ht, rfl⟩
    · exact hy_α
    · exact (const_add_starDiag_mem_starSet_starSet_iff U t').mp
        (hFS_starDiag t' ((Set.Finite.mem_toFinset _).mpr ht'))
    · exact ht_y_α t ((Set.Finite.mem_toFinset _).mpr ht)
  · intro s' _
    exact const_mul_mem_starSet_of_isIPStar hA s' hα

/-! ### 3. Main Theorem: Combined Sums and Products in an Ordered Sum Subsystem -/

private abbrev PrefixTuple {I : Type*} (U : Ultrafilter I) (x : Stream' ℕ+)
    (A : Set ℕ+) (α : Germ (U : Filter I) ℕ+) (r : ℕ) :=
  { p : (Fin (r + 1) → Finset ℕ) × (Fin (r + 1) → ℕ+) //
    (∀ i : Fin (r + 1), (p.1 i).Nonempty) ∧
    (∀ i j : Fin (r + 1), i < j → ∀ a ∈ p.1 i, ∀ b ∈ p.1 j, a < b) ∧
    (∀ i : Fin (r + 1), ∑ t ∈ p.1 i, (x.get t : ℕ) = (p.2 i : ℕ)) ∧
    (∀ t : ℕ+, Hindman.FSFin p.2 t → t ∈ A) ∧
    (∀ s : ℕ+, Hindman.FPFin p.2 s → s ∈ A) ∧
    (∀ t : ℕ+, Hindman.FSFin p.2 t → (t : Germ (U : Filter I) ℕ+) + α ∈ U.starSet A) ∧
    (∀ s : ℕ+, Hindman.FPFin p.2 s → (s : Germ (U : Filter I) ℕ+) * α ∈ U.starSet A) }

private noncomputable def buildPrefixTuple {I : Type*} {U : Ultrafilter I}
    (x : Stream' ℕ+) {A : Set ℕ+} (hA : A.IsIPStar)
    {α : Germ (U : Filter I) ℕ+} (hα : U.IsAddUIdempotent α)
    (hα_drop : ∀ M : ℕ, α ∈ U.starSet {s : ℕ+ | Hindman.FS (x.drop M) s}) :
    ∀ r : ℕ, PrefixTuple U x A α r
  | 0 => by
      have hex := exists_first_block_of_isAddUIdempotent x hA hα (hα_drop 0)
      let H₁ := Classical.choose hex
      have hex₁ := Classical.choose_spec hex
      let hH₁ := Classical.choose hex₁
      have hex₂ := Classical.choose_spec hex₁
      let y₁ := Classical.choose hex₂
      obtain ⟨hsum₁, hy₁_A, hy₁_α⟩ := Classical.choose_spec hex₂
      refine ⟨((fun _ ↦ H₁), (fun _ ↦ y₁)), fun _ ↦ hH₁,
        fun _ _ hij ↦ False.elim (by omega), fun _ ↦ hsum₁, ?_, ?_, ?_, ?_⟩
      · intro t ht
        cases ht with
        | head _ => exact hy₁_A
        | of_tail _ h' => exact False.elim (Hindman.not_fsFin_zero _ _ h')
        | cons _ h' => exact False.elim (Hindman.not_fsFin_zero _ _ h')
      · intro s hs
        cases hs with
        | head _ => exact hy₁_A
        | of_tail _ h' => exact False.elim (Hindman.not_fpFin_zero _ _ h')
        | cons _ h' => exact False.elim (Hindman.not_fpFin_zero _ _ h')
      · intro t ht
        cases ht with
        | head _ => exact hy₁_α
        | of_tail _ h' => exact False.elim (Hindman.not_fsFin_zero _ _ h')
        | cons _ h' => exact False.elim (Hindman.not_fsFin_zero _ _ h')
      · intro s _
        exact const_mul_mem_starSet_of_isIPStar hA s hα
  | r + 1 => by
      let prev := buildPrefixTuple x hA hα hα_drop r
      obtain ⟨hne, hlt, hsum, hFS_A, hFP_A, hFS_α, hFP_α⟩ := prev.2
      have hex := exists_next_block_of_isAddUIdempotent x hA hα hα_drop
        hne hFS_A hFP_A hFS_α hFP_α
      let H_next := Classical.choose hex
      have hex₁ := Classical.choose_spec hex
      let hne_next := Classical.choose hex₁
      have hex₂ := Classical.choose_spec hex₁
      let y_next := Classical.choose hex₂
      obtain ⟨hlt_next, hsum_next, hFS_A', hFP_A', hFS_α', hFP_α'⟩ := Classical.choose_spec hex₂
      let H' : Fin (r + 2) → Finset ℕ := Fin.snoc (α := fun _ ↦ Finset ℕ) prev.1.1 H_next
      let y' : Fin (r + 2) → ℕ+ := Fin.snoc (α := fun _ ↦ ℕ+) prev.1.2 y_next
      refine ⟨(H', y'), ?_, ?_, ?_, hFS_A', hFP_A', hFS_α', hFP_α'⟩
      · intro i
        refine i.lastCases ?_ fun j ↦ ?_
        · dsimp only [H']; rw [Fin.snoc_last]; exact hne_next
        · dsimp only [H']; rw [Fin.snoc_castSucc]; exact hne j
      · intro i j
        refine j.lastCases ?_ fun j₀ ↦ ?_
        · refine i.lastCases (fun hbad ↦ absurd rfl (ne_of_lt hbad)) fun i₀ _ a ha b hb ↦ ?_
          dsimp only [H'] at ha hb
          rw [Fin.snoc_castSucc] at ha
          rw [Fin.snoc_last] at hb
          rcases eq_or_lt_of_le (Fin.le_last i₀) with rfl | hi_lt
          · exact lt_of_le_of_lt (Finset.le_max' _ a ha)
              (lt_of_lt_of_le hlt_next (Finset.min'_le _ b hb))
          · obtain ⟨c, hc⟩ := hne (Fin.last r)
            exact lt_trans (hlt i₀ (Fin.last r) hi_lt a ha c hc)
              (lt_of_le_of_lt (Finset.le_max' _ c hc)
                (lt_of_lt_of_le hlt_next (Finset.min'_le _ b hb)))
        · refine i.lastCases (fun hbad ↦ absurd (Fin.castSucc_lt_last j₀) (not_lt_of_gt hbad))
            fun i₀ hij' a ha b hb ↦ ?_
          dsimp only [H'] at ha hb
          rw [Fin.snoc_castSucc] at ha hb
          exact hlt i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij') a ha b hb
      · intro i
        refine i.lastCases ?_ fun j ↦ ?_
        · dsimp only [H', y']; rw [Fin.snoc_last, Fin.snoc_last]; exact hsum_next
        · dsimp only [H', y']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hsum j

private lemma buildPrefixTuple_H_castLE {I : Type*} {U : Ultrafilter I}
    (x : Stream' ℕ+) {A : Set ℕ+} (hA : A.IsIPStar)
    {α : Germ (U : Filter I) ℕ+} (hα : U.IsAddUIdempotent α)
    (hα_drop : ∀ M : ℕ, α ∈ U.starSet {s : ℕ+ | Hindman.FS (x.drop M) s})
    {n r : ℕ} (hle : n ≤ r) :
    (buildPrefixTuple x hA hα hα_drop r).1.1 ⟨n, Nat.lt_succ_of_le hle⟩ =
      (buildPrefixTuple x hA hα hα_drop n).1.1 (Fin.last n) := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hcast : (⟨n, Nat.lt_succ_of_le (Nat.le_succ_of_le hm)⟩ : Fin (m + 2)) =
        (⟨n, Nat.lt_succ_of_le hm⟩ : Fin (m + 1)).castSucc := rfl
    rw [hcast]
    change Fin.snoc (α := fun _ ↦ Finset ℕ) (buildPrefixTuple x hA hα hα_drop m).1.1 _
      (⟨n, Nat.lt_succ_of_le hm⟩ : Fin (m + 1)).castSucc = _
    rw [Fin.snoc_castSucc, ih]

private lemma buildPrefixTuple_y_castLE {I : Type*} {U : Ultrafilter I}
    (x : Stream' ℕ+) {A : Set ℕ+} (hA : A.IsIPStar)
    {α : Germ (U : Filter I) ℕ+} (hα : U.IsAddUIdempotent α)
    (hα_drop : ∀ M : ℕ, α ∈ U.starSet {s : ℕ+ | Hindman.FS (x.drop M) s})
    {n r : ℕ} (hle : n ≤ r) :
    (buildPrefixTuple x hA hα hα_drop r).1.2 ⟨n, Nat.lt_succ_of_le hle⟩ =
      (buildPrefixTuple x hA hα hα_drop n).1.2 (Fin.last n) := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hcast : (⟨n, Nat.lt_succ_of_le (Nat.le_succ_of_le hm)⟩ : Fin (m + 2)) =
        (⟨n, Nat.lt_succ_of_le hm⟩ : Fin (m + 1)).castSucc := rfl
    rw [hcast]
    change Fin.snoc (α := fun _ ↦ ℕ+) (buildPrefixTuple x hA hα hα_drop m).1.2 _
      (⟨n, Nat.lt_succ_of_le hm⟩ : Fin (m + 1)).castSucc = _
    rw [Fin.snoc_castSucc, ih]

/-- **Combined Finite Sums and Products in an Ordered Sum Subsystem** (nonstandard proof):
for every sequence $x : \mathbb{N} \to \mathbb{N}_+$ and every additive $\mathrm{IP}^*$ set
$A \subseteq \mathbb{N}_+$, there exists an ordered sum subsystem $y : \mathbb{N} \to \mathbb{N}_+$
of $x$ ($\max H_n < \min H_{n+1}$ and $y_n = \sum_{t \in H_n} x_t$) such that
$\mathrm{FS}(y) \cup \mathrm{FP}(y) \subseteq A$. -/
theorem exists_isOrderedSumSubsystem_fs_union_fp_subset
    (x : Stream' ℕ+) {A : Set ℕ+} (hA : A.IsIPStar) :
    ∃ y : Stream' ℕ+, IsOrderedSumSubsystem x y ∧
      ({s : ℕ+ | Hindman.FS y s} ∪ {s : ℕ+ | Hindman.FP y s}) ⊆ A := by
  let U : Ultrafilter (Ultrafilter.SaturatedIndex ℕ+) := Ultrafilter.saturatedUltrafilter ℕ+
  have hU : U.IsSaturatedUltrapower ℕ+ := Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter ℕ+
  obtain ⟨α, hα, hα_drop⟩ := hU.exists_isAddUIdempotent_forall_drop_fs x
  let chain := buildPrefixTuple x hA hα hα_drop
  let H : ℕ → Finset ℕ := fun n ↦ (chain n).1.1 (Fin.last n)
  let y : Stream' ℕ+ := fun n ↦ (chain n).1.2 (Fin.last n)
  refine ⟨y, isOrderedSumSubsystem_iff_forall_lt.mpr
    ⟨H, fun n ↦ (chain n).2.1 (Fin.last n), fun n a ha b hb ↦ ?_,
      fun n ↦ (chain n).2.2.2.1 (Fin.last n)⟩, ?_⟩
  · have ha' : a ∈ (chain (n + 1)).1.1 ⟨n, Nat.lt_succ_of_le (Nat.le_succ n)⟩ := by
      rwa [buildPrefixTuple_H_castLE x hA hα hα_drop (Nat.le_succ n)]
    exact (chain (n + 1)).2.2.1 ⟨n, Nat.lt_succ_of_le (Nat.le_succ n)⟩ (Fin.last (n + 1))
      (Fin.lt_def.mpr (Nat.lt_succ_self n)) a ha' b hb
  · rintro z (hz_fs | hz_fp)
    · obtain ⟨r, hr⟩ := Hindman.fs_iff_exists_fsFin.mp hz_fs
      rcases r with _ | m
      · exact False.elim (Hindman.not_fsFin_zero _ _ hr)
      · have hprefix : (fun i : Fin (m + 1) ↦ y.get i) = (chain m).1.2 := by
          funext i
          change (chain i.1).1.2 (Fin.last i.1) = (chain m).1.2 ⟨i.1, i.2⟩
          exact (buildPrefixTuple_y_castLE x hA hα hα_drop (Nat.le_of_lt_succ i.2)).symm
        rw [hprefix] at hr
        exact (chain m).2.2.2.2.1 z hr
    · obtain ⟨r, hr⟩ := Hindman.fp_iff_exists_fpFin.mp hz_fp
      rcases r with _ | m
      · exact False.elim (Hindman.not_fpFin_zero _ _ hr)
      · have hprefix : (fun i : Fin (m + 1) ↦ y.get i) = (chain m).1.2 := by
          funext i
          change (chain i.1).1.2 (Fin.last i.1) = (chain m).1.2 ⟨i.1, i.2⟩
          exact (buildPrefixTuple_y_castLE x hA hα hα_drop (Nat.le_of_lt_succ i.2)).symm
        rw [hprefix] at hr
        exact (chain m).2.2.2.2.2.1 z hr

/-- Corollary stated directly on `Hindman.IsSumSubsystem`: every additive $\mathrm{IP}^*$ set in
$\mathbb{N}_+$ contains $\mathrm{FS}(y) \cup \mathrm{FP}(y)$ for a sum subsystem $y$ of any
sequence $x : \mathbb{N} \to \mathbb{N}_+$. -/
theorem exists_isSumSubsystem_fs_union_fp_subset
    (x : Stream' ℕ+) {A : Set ℕ+} (hA : A.IsIPStar) :
    ∃ y : Stream' ℕ+, Hindman.IsSumSubsystem x y ∧
      ({s : ℕ+ | Hindman.FS y s} ∪ {s : ℕ+ | Hindman.FP y s}) ⊆ A := by
  obtain ⟨y, hy_ord, hy_sub⟩ := exists_isOrderedSumSubsystem_fs_union_fp_subset x hA
  exact ⟨y, hy_ord.toIsSumSubsystem, hy_sub⟩

end Papers.arxiv_2110_09285
