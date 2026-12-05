module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Recurrent Sums and
   Partition Identities", arXiv:2101.09089 (v1), https://arxiv.org/abs/2101.09089, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.167-199. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09089.Defs

/-!
# Inversion Formulas for Recurrent Sums

This module formalizes Section 3 of Roudy El Haddad, *Recurrent Sums and Partition Identities*
(`arXiv:2101.09089v1`), establishing summation-order inversion formulas for two sequences and for
general order-$m$ recurrent sums, pulling the innermost summation to the outermost position, and
partial inversion of the $p$ innermost summations out of $m$ nested summations.

## Main declarations

- `Papers.arxiv_2101_09089.sum_Icc_mul_sum_Icc_comm`,
  `Papers.arxiv_2101_09089.same_sum_Icc_mul_sum_Icc_comm`: order-2 summation interchange over
  triangular intervals $q \le N_1 \le N_2 \le n$.
- `Papers.arxiv_2101_09089.recurrentSum_eq_invRecurrentSum`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_eq_invRecurrentSum`: full summation inversion
  equating `recurrentSum` and `invRecurrentSum` for arbitrary order $m$.
- `Papers.arxiv_2101_09089.recurrentSum_pull_innermost`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_pull_innermost`: pulling the innermost summation
  variable $N_1$ to the outermost position.
- `Papers.arxiv_2101_09089.recurrentSum_partial_inversion`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_partial_inversion`: partial inversion of the $p$
  innermost summations inside an order-$m$ recurrent sum ($p \le m$).
- `Papers.arxiv_2101_09089.recurrentSum_pull_innermost_to`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_pull_innermost_to`: pulling the innermost summation
  variable to the $p$-th position ($1 \le p \le m$).

## Source correspondence

- `Recurrent_Sums.tex` (`arXiv:2101.09089v1`):
  - Section 3 (``), Theorems 3.1–3.5 and Corollaries 3.1–3.5
    (L454–652).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_09089

variable {R : Type*} [CommSemiring R]

/-- Summation-order interchange for two sequences on `[q, n]`:
$\sum_{N_2=q}^n b_{N_2} \sum_{N_1=q}^{N_2} a_{N_1} =
\sum_{N_1=q}^n a_{N_1} \sum_{N_2=N_1}^n b_{N_2}$. -/
theorem sum_Icc_mul_sum_Icc_comm (a b : ℕ → R) (q n : ℕ) :
    (∑ N₂ ∈ Finset.Icc q n, b N₂ * ∑ N₁ ∈ Finset.Icc q N₂, a N₁) =
      ∑ N₁ ∈ Finset.Icc q n, a N₁ * ∑ N₂ ∈ Finset.Icc N₁ n, b N₂ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨N₂, N₁⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.2.1, le_trans hp.2.2 hp.1.2⟩, ⟨hp.2.2, hp.1.2⟩⟩
  · rintro ⟨N₂, N₁⟩ _ ⟨M₂, M₁⟩ _ h
    cases h
    rfl
  · rintro ⟨N₁, N₂⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact ⟨⟨N₂, N₁⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hp.1.1 hp.2.1, hp.2.2⟩,
      Finset.mem_Icc.mpr ⟨hp.1.1, hp.2.1⟩⟩, rfl⟩
  · rintro ⟨N₂, N₁⟩ _
    exact mul_comm (b N₂) (a N₁)

/-- Equal-sequence summation-order interchange on `[q, n]`:
$\sum_{N_2=q}^n a_{N_2} \sum_{N_1=q}^{N_2} a_{N_1} =
\sum_{N_1=q}^n a_{N_1} \sum_{N_2=N_1}^n a_{N_2}$. -/
theorem same_sum_Icc_mul_sum_Icc_comm (a : ℕ → R) (q n : ℕ) :
    (∑ N₂ ∈ Finset.Icc q n, a N₂ * ∑ N₁ ∈ Finset.Icc q N₂, a N₁) =
      ∑ N₁ ∈ Finset.Icc q n, a N₁ * ∑ N₂ ∈ Finset.Icc N₁ n, a N₂ :=
  sum_Icc_mul_sum_Icc_comm a a q n

private def mergeLastSeq (a : ℕ → ℕ → R) (m n : ℕ) : ℕ → ℕ → R :=
  fun k N ↦
    if k = m + 1 then a (m + 1) N * ∑ M ∈ Finset.Icc N n, a (m + 2) M else a k N

private theorem invRecurrentSum_mergeLastSeq (a : ℕ → ℕ → R) (m q n : ℕ) :
    invRecurrentSum (mergeLastSeq a m n) (m + 1) q n = invRecurrentSum a (m + 2) q n := by
  induction m generalizing a q with
  | zero =>
    rw [invRecurrentSum_one, invRecurrentSum_two]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    simp [mergeLastSeq]
  | succ m ih =>
    rw [invRecurrentSum_succ, invRecurrentSum_succ]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    have h1 : mergeLastSeq a (m + 1) n 1 N = a 1 N := by
      simp [mergeLastSeq]
    have hshift : (fun i ↦ mergeLastSeq a (m + 1) n (i + 1)) =
        mergeLastSeq (fun i ↦ a (i + 1)) m n := by
      funext k M
      simp [mergeLastSeq]
    rw [h1, hshift, ih (fun i ↦ a (i + 1)) N]

/-- Full summation-order inversion formula for recurrent sums of arbitrary order `m`:
$\sum_{N_m=q}^n a_{(m);N_m} \cdots \sum_{N_1=q}^{N_2} a_{(1);N_1} =
\sum_{N_1=q}^n a_{(1);N_1} \sum_{N_2=N_1}^n a_{(2);N_2} \cdots
\sum_{N_m=N_{m-1}}^n a_{(m);N_m}$. -/
theorem recurrentSum_eq_invRecurrentSum (a : ℕ → ℕ → R) (m q n : ℕ) :
    recurrentSum a m q n = invRecurrentSum a m q n := by
  induction m generalizing a q n with
  | zero =>
    simp
  | succ m ih =>
    cases m with
    | zero =>
      rw [recurrentSum_one, invRecurrentSum_one]
    | succ m =>
      rw [recurrentSum_succ]
      have hstep :
          (∑ N₂ ∈ Finset.Icc q n, a (m + 2) N₂ * recurrentSum a (m + 1) q N₂) =
            ∑ N₂ ∈ Finset.Icc q n,
              a (m + 2) N₂ * ∑ N₁ ∈ Finset.Icc q N₂, a (m + 1) N₁ * recurrentSum a m q N₁ := by
        refine Finset.sum_congr rfl fun N₂ _ ↦ ?_
        rw [recurrentSum_succ]
      rw [hstep, sum_Icc_mul_sum_Icc_comm (fun N₁ ↦ a (m + 1) N₁ * recurrentSum a m q N₁)
        (a (m + 2)) q n]
      have hmerge :
          (∑ N₁ ∈ Finset.Icc q n,
              (a (m + 1) N₁ * recurrentSum a m q N₁) * ∑ N₂ ∈ Finset.Icc N₁ n, a (m + 2) N₂) =
            recurrentSum (mergeLastSeq a m n) (m + 1) q n := by
        rw [recurrentSum_succ]
        refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
        have h1 : mergeLastSeq a m n (m + 1) N₁ =
            a (m + 1) N₁ * ∑ N₂ ∈ Finset.Icc N₁ n, a (m + 2) N₂ := by
          simp [mergeLastSeq]
        have h2 : recurrentSum a m q N₁ = recurrentSum (mergeLastSeq a m n) m q N₁ := by
          refine recurrentSum_congr fun k hk M _ ↦ ?_
          have hkm : k ≠ m + 1 := by
            have hk' := Finset.mem_Icc.mp hk
            omega
          simp [mergeLastSeq, hkm]
        rw [h1, ← h2, mul_right_comm]
      rw [hmerge, ih (mergeLastSeq a m n) q n, invRecurrentSum_mergeLastSeq]

/-- Equal-sequence full summation-order inversion formula of arbitrary order `m`. -/
theorem sameRecurrentSum_eq_invRecurrentSum (a : ℕ → R) (m q n : ℕ) :
    sameRecurrentSum a m q n = invRecurrentSum (fun _ ↦ a) m q n := by
  rw [sameRecurrentSum_def, recurrentSum_eq_invRecurrentSum]

/-- Pulling the innermost summation variable $N_1$ to the outermost position while preserving the
remaining `m` recurrent summations on `[N₁, n]`. -/
theorem recurrentSum_pull_innermost (a : ℕ → ℕ → R) (m q n : ℕ) :
    recurrentSum a (m + 1) q n =
      ∑ N₁ ∈ Finset.Icc q n, a 1 N₁ * recurrentSum (fun i ↦ a (i + 1)) m N₁ n := by
  rw [recurrentSum_eq_invRecurrentSum, invRecurrentSum_succ]
  refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
  rw [← recurrentSum_eq_invRecurrentSum]

/-- Equal-sequence formula pulling the innermost summation variable to the outermost position:
$\hat{R}_{m+1, q, n} = \sum_{N_1=q}^n a_{N_1} \hat{R}_{m, N_1, n}$. -/
theorem sameRecurrentSum_pull_innermost (a : ℕ → R) (m q n : ℕ) :
    sameRecurrentSum a (m + 1) q n =
      ∑ N₁ ∈ Finset.Icc q n, a N₁ * sameRecurrentSum a m N₁ n := by
  rw [sameRecurrentSum_def, recurrentSum_pull_innermost]
  refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
  rw [← sameRecurrentSum_def]

/-- Partial summation-order inversion inverting only the `p` innermost summations of an order-`m`
recurrent sum (`p ≤ m`). -/
theorem recurrentSum_partial_inversion (a : ℕ → ℕ → R) {m p : ℕ} (hpm : p ≤ m) (q n : ℕ) :
    recurrentSum a m q n =
      outerRecurrentSum (fun i ↦ a (i + p)) q (fun N ↦ invRecurrentSum a p q N) (m - p) n := by
  rw [← outerRecurrentSum_recurrentSum a hpm q n]
  exact outerRecurrentSum_congr_inner fun N _ _ ↦ recurrentSum_eq_invRecurrentSum a p q N

/-- Equal-sequence partial summation-order inversion of the `p` innermost summations (`p ≤ m`). -/
theorem sameRecurrentSum_partial_inversion (a : ℕ → R) {m p : ℕ} (hpm : p ≤ m) (q n : ℕ) :
    sameRecurrentSum a m q n =
      outerRecurrentSum (fun _ ↦ a) q (fun N ↦ invRecurrentSum (fun _ ↦ a) p q N) (m - p) n := by
  rw [sameRecurrentSum_def, recurrentSum_partial_inversion _ hpm q n]

/-- Partial innermost-pull formula moving the innermost summation variable $N_1$ to the `p`-th
position from the inside for `1 ≤ p` and `p ≤ m`. -/
theorem recurrentSum_pull_innermost_to (a : ℕ → ℕ → R) {m p : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m)
    (q n : ℕ) :
    recurrentSum a m q n =
      outerRecurrentSum (fun i ↦ a (i + p)) q
        (fun N ↦ ∑ N₁ ∈ Finset.Icc q N,
          a 1 N₁ * recurrentSum (fun i ↦ a (i + 1)) (p - 1) N₁ N)
        (m - p) n := by
  rw [recurrentSum_partial_inversion a hpm q n]
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Nat.add_sub_cancel]
  refine outerRecurrentSum_congr_inner fun N _ _ ↦ ?_
  rw [← recurrentSum_eq_invRecurrentSum, recurrentSum_pull_innermost]

/-- Equal-sequence partial innermost-pull formula moving the innermost summation variable to the
`p`-th position from the inside for `1 ≤ p` and `p ≤ m`. -/
theorem sameRecurrentSum_pull_innermost_to (a : ℕ → R) {m p : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m)
    (q n : ℕ) :
    sameRecurrentSum a m q n =
      outerRecurrentSum (fun _ ↦ a) q
        (fun N ↦ ∑ N₁ ∈ Finset.Icc q N, a N₁ * sameRecurrentSum a (p - 1) N₁ N)
        (m - p) n := by
  rw [sameRecurrentSum_def, recurrentSum_pull_innermost_to _ hp hpm q n]
  refine outerRecurrentSum_congr_inner fun N _ _ ↦ ?_
  refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
  rw [← sameRecurrentSum_def]

end Papers.arxiv_2101_09089

end
