module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Growth rate of a stochastic
   growth process driven by an exponential Ornstein-Uhlenbeck process", arXiv:2106.11874 (v1),
   https://arxiv.org/abs/2106.11874, DOI: https://doi.org/10.1063/5.0065342. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11874.StochasticGrowth
public import Papers.arxiv_2106_11874.VariationalFunctional

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Asymptotic Lyapunov Exponent Limit for Exponential Ornstein–Uhlenbeck Growth

Proves the variational formula $\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}[x_n] =
\sup_{g \in \mathcal{G}} \Lambda[g]$ under standard Lean axioms via block coarse-graining,
binary-entropy binomial bounds, Jensen's inequality on block intervals, and uniform continuity of
the interaction kernel on $[0, 1]^2$.

Main declarations: `tendsto_lyapunov_of_kernel`, `tendsto_lyapunov_stationaryOU` (Theorem 1,
``), `tendsto_lyapunov_zeroInitOU` (Remark 2, ``),
`landauFunctional_smul_kernel`, `lyapunovSup_smul_kernel` (Section 6, ``),
and `exists_stationaryOU_scaling`. Formalizes Section 3, Section 6, and Appendix A
(`paper.tex`, `arXiv:2106.11874v1`).
Source discrepancies: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace Papers.arxiv_2106_11874

section Preliminaries

private abbrev KernelBound (K : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1, |K y z| ≤ B
private abbrev KernelOsc (K : ℝ → ℝ → ℝ) (M : ℕ) (ε : ℝ) : Prop :=
  ∀ y₁ y₂ z₁ z₂ : ℝ, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
    z₁ ∈ Set.Icc (0 : ℝ) 1 → z₂ ∈ Set.Icc (0 : ℝ) 1 →
    |y₁ - y₂| ≤ 2 / (M : ℝ) → |z₁ - z₂| ≤ 2 / (M : ℝ) → |K y₁ z₁ - K y₂ z₂| ≤ ε

private lemma integral_ouGrowthProcess_ge_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsGaussianProcess Z P) (hmean : ∀ s, P[Z s] = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (τ : ℝ≥0) (n : ℕ) : 1 ≤ ∫ ω, ouGrowthProcess ρ Z P τ n ω ∂P := by
  rw [integral_ouGrowthProcess_eq_powerset hZ hmean ρ τ n]
  simpa using Finset.single_le_sum (f := fun u : Finset ℕ ↦ ρ ^ u.card * Real.exp
    (∑ i ∈ u, ∑ j ∈ u with i < j, cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P]))
    (fun _ _ ↦ by positivity) (Finset.empty_mem_powerset (Finset.range n))
private lemma exists_kernel_bound {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) :
    ∃ B : ℝ, 0 ≤ B ∧ KernelBound K B :=
  let ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK.continuousOn
  ⟨max M 0, le_max_right _ _, fun y hy z hz ↦ (hM (y, z) ⟨hy, hz⟩).trans (le_max_left _ _)⟩
private lemma exists_block_partition_mesh {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ KernelOsc K M ε := by
  have huc : UniformContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK.continuousOn
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨max N 1, le_max_right _ _, fun y₁ y₂ z₁ z₂ hy₁ hy₂ hz₁ hz₂ hdy hdz ↦ ?_⟩
  have hM_pos : (0 : ℝ) < max N 1 := (by exact_mod_cast (le_max_right N 1 : 1 ≤ max N 1))
  have hM_gt : 2 / δ < ((max N 1 : ℕ) : ℝ) := hN.trans_le (by exact_mod_cast le_max_left N 1)
  have h2M_lt : 2 / ((max N 1 : ℕ) : ℝ) < δ :=
    (div_lt_iff₀ hM_pos).mpr (by linarith [(div_lt_iff₀ hδ).mp hM_gt])
  have hlt : dist (y₁, z₁) (y₂, z₂) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hdy.trans_lt h2M_lt,
      by simpa [Real.dist_eq] using hdz.trans_lt h2M_lt⟩
  simpa [Real.dist_eq] using (hdist (y₁, z₁) ⟨hy₁, hz₁⟩ (y₂, z₂) ⟨hy₂, hz₂⟩ hlt).le
private lemma sum_lt_kernel_eq {K : ℝ → ℝ → ℝ} (hK_symm : ∀ y z, K y z = K z y)
    (β : ℝ) (n : ℕ) (u : Finset ℕ) :
    ∑ i ∈ u, ∑ j ∈ u with i < j, (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n) =
      (β / (n : ℝ)) * ∑ i ∈ u, ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n) -
        (β / (n : ℝ)) * ∑ i ∈ u, K ((i : ℝ) / n) ((i : ℝ) / n) := by
  classical
  let f : ℕ → ℕ → ℝ := fun i j ↦ K ((i : ℝ) / n) ((j : ℝ) / n)
  have hrow : ∀ i ∈ u, ∑ j ∈ u, f i j =
      f i i + (∑ j ∈ u with i < j, f i j) + ∑ j ∈ u with j < i, f i j := fun i hi ↦ by
    have her : u.erase i = (u.filter fun j ↦ i < j) ∪ (u.filter fun j ↦ j < i) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      by_cases hj : j ∈ u <;> simp [hj]; omega
    have hdj : Disjoint (u.filter fun j ↦ i < j) (u.filter fun j ↦ j < i) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
    rw [← Finset.add_sum_erase u (f i) hi, her, Finset.sum_union hdj, add_assoc]
  have hswap : (∑ i ∈ u, ∑ j ∈ u with j < i, f i j) = ∑ i ∈ u, ∑ j ∈ u with i < j, f i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;> simp [hij, f, hK_symm]
  have hsum : ∑ i ∈ u, ∑ j ∈ u, f i j =
      (∑ i ∈ u, f i i) + 2 * ∑ i ∈ u, ∑ j ∈ u with i < j, f i j := by
    rw [Finset.sum_congr rfl hrow]; simp_rw [Finset.sum_add_distrib]
    rw [add_assoc, hswap, two_mul]
  simp_rw [← Finset.mul_sum]; change (2 * β / (n : ℝ)) * _ = _; rw [hsum]; ring
private lemma powerset_cov_sub_kernel_le {K : ℝ → ℝ → ℝ}
    (hK_symm : ∀ y z, K y z = K z y) {B : ℝ} (hB : KernelBound K B)
    {β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {τ : ℝ≥0}
    {n : ℕ} (hn : 1 ≤ n) {Cn : ℝ}
    (hcov : ∀ i j : ℕ, i < n → j < n →
      |cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P] -
        (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n)| ≤ Cn / (n : ℝ))
    {u : Finset ℕ} (hu : u ∈ (Finset.range n).powerset) :
    |(∑ i ∈ u, ∑ j ∈ u with i < j, cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P]) -
        (β / (n : ℝ)) * ∑ i ∈ u, ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n)| ≤
      (n : ℝ) * Cn + |β| * B := by
  have hn_pos : (0 : ℝ) < n := (by exact_mod_cast hn)
  have hCn_nn : 0 ≤ Cn := nonneg_of_mul_nonneg_left
    (by simpa [div_eq_mul_inv] using (abs_nonneg _).trans (hcov 0 0 hn hn)) (inv_pos.mpr hn_pos)
  have hu_sub : u ⊆ Finset.range n := Finset.mem_powerset.mp hu
  have hu_card : (u.card : ℝ) ≤ n :=
    (by exact_mod_cast (Finset.card_le_card hu_sub).trans_eq (Finset.card_range n))
  have herr1 : |(∑ i ∈ u, ∑ j ∈ u with i < j, cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P]) -
        ∑ i ∈ u, ∑ j ∈ u with i < j, (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n)| ≤
      (n : ℝ) * Cn := by
    simp_rw [← Finset.sum_sub_distrib]
    calc |∑ i ∈ u, ∑ j ∈ u with i < j, (cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P] -
            (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n))|
        ≤ ∑ i ∈ u, ∑ j ∈ u with i < j, |cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P] -
            (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i ∈ u, ∑ _j ∈ u, Cn / (n : ℝ) := Finset.sum_le_sum fun i hi ↦
          (Finset.sum_le_sum fun j hj ↦ hcov i j (Finset.mem_range.mp (hu_sub hi))
            (Finset.mem_range.mp (hu_sub (Finset.mem_filter.mp hj).1))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity)
      _ ≤ (n : ℝ) ^ 2 * (Cn / (n : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← sq]; gcongr
      _ = (n : ℝ) * Cn := by field_simp [hn_pos.ne']
  have herr2 : |(β / (n : ℝ)) * ∑ i ∈ u, K ((i : ℝ) / n) ((i : ℝ) / n)| ≤ |β| * B := by
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp) 0 (by simp))
    have hsum_le : |∑ i ∈ u, K ((i : ℝ) / n) ((i : ℝ) / n)| ≤ (n : ℝ) * B :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i hi ↦
        hB _ ⟨by positivity, (div_le_one hn_pos).mpr
            (by exact_mod_cast (Finset.mem_range.mp (hu_sub hi)).le)⟩
          _ ⟨by positivity, (div_le_one hn_pos).mpr
            (by exact_mod_cast (Finset.mem_range.mp (hu_sub hi)).le)⟩).trans
        (by simpa [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hu_card hB_nn)
    rw [abs_mul, abs_div, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by field_simp [hn_pos.ne'])
  rw [show (β / (n : ℝ)) * ∑ i ∈ u, ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n) =
      (∑ i ∈ u, ∑ j ∈ u with i < j, (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n)) +
        (β / (n : ℝ)) * ∑ i ∈ u, K ((i : ℝ) / n) ((i : ℝ) / n) by
      rw [sum_lt_kernel_eq hK_symm β n u]; ring, sub_add_eq_sub_sub]
  exact (abs_sub _ _).trans (add_le_add herr1 herr2)

end Preliminaries

section BlockPartition

private def blockSet (M n : ℕ) (b : Fin M) : Finset ℕ :=
  Finset.Ico (b.1 * (n / M)) ((b.1 + 1) * (n / M))
private def remSet (M n : ℕ) : Finset ℕ := Finset.Ico (M * (n / M)) n
private lemma card_blockSet (M n : ℕ) (b : Fin M) : (blockSet M n b).card = n / M := by
  simp only [blockSet, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
private lemma card_remSet (M n : ℕ) : (remSet M n).card = n % M := by
  simp only [remSet, Nat.card_Ico]; have := Nat.div_add_mod n M; omega
private lemma blockSet_subset_range (M n : ℕ) (b : Fin M) : blockSet M n b ⊆ Finset.range n :=
  fun _ hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2
    ((Nat.mul_le_mul_right _ b.2).trans (Nat.mul_div_le n M)))
private lemma remSet_subset_range (M n : ℕ) : remSet M n ⊆ Finset.range n :=
  fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2

private lemma disjoint_blockSet {M n : ℕ} {b₁ b₂ : Fin M} (h : b₁ ≠ b₂) :
    Disjoint (blockSet M n b₁) (blockSet M n b₂) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂; simp only [blockSet, Finset.mem_Ico] at h₁ h₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
  · have : (b₁.1 + 1) * (n / M) ≤ b₂.1 * (n / M) := Nat.mul_le_mul_right _ hlt; omega
  · have : (b₂.1 + 1) * (n / M) ≤ b₁.1 * (n / M) := Nat.mul_le_mul_right _ hgt; omega
private lemma disjoint_blockSet_remSet (M n : ℕ) (b : Fin M) :
    Disjoint (blockSet M n b) (remSet M n) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂; simp only [blockSet, remSet, Finset.mem_Ico] at h₁ h₂
  have : (b.1 + 1) * (n / M) ≤ M * (n / M) := Nat.mul_le_mul_right _ b.2; omega
private lemma disjoint_biUnion_inter_remSet (M n : ℕ) (u : Finset ℕ) :
    Disjoint (Finset.univ.biUnion fun b ↦ u ∩ blockSet M n b) (u ∩ remSet M n) :=
  Finset.disjoint_left.mpr fun _ hxb hxr ↦ let ⟨b, _, hxb'⟩ := Finset.mem_biUnion.mp hxb
    Finset.disjoint_left.mp (disjoint_blockSet_remSet M n b)
      (Finset.mem_inter.mp hxb').2 (Finset.mem_inter.mp hxr).2
private lemma pairwiseDisjoint_inter_blockSet (M n : ℕ) (u : Finset ℕ) :
    (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
      fun b ↦ u ∩ blockSet M n b := fun _ _ _ _ hne ↦
  Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (disjoint_blockSet hne)
private lemma biUnion_blockSet_union_remSet (M n : ℕ) :
    (Finset.univ.biUnion (blockSet M n)) ∪ remSet M n = Finset.range n := by
  ext i; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_range]
  refine ⟨by rintro (⟨b, hb⟩ | hr); exacts [Finset.mem_range.mp (blockSet_subset_range M n b hb),
    Finset.mem_range.mp (remSet_subset_range M n hr)], fun hin ↦ ?_⟩
  by_cases hi : i < M * (n / M)
  · have hq : 0 < n / M := by
      by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hi; omega
    refine Or.inl ⟨⟨i / (n / M), (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using hi)⟩,
      Finset.mem_Ico.mpr ⟨by simpa [mul_comm] using Nat.div_mul_le_self i (n / M), ?_⟩⟩
    change i < (i / (n / M) + 1) * (n / M); rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hq
  · exact Or.inr (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hi, hin⟩)

private def blockCounts (M n : ℕ) (u : Finset ℕ) : Fin M → ℕ := fun b ↦ (u ∩ blockSet M n b).card
private def remCount (M n : ℕ) (u : Finset ℕ) : ℕ := (u ∩ remSet M n).card
private def countFiber (M n : ℕ) (k : Fin M → ℕ) (kr : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powerset.filter fun u ↦ blockCounts M n u = k ∧ remCount M n u = kr
private noncomputable def countTuples (M n : ℕ) : Finset ((Fin M → ℕ) × ℕ) :=
  (Fintype.piFinset fun _ : Fin M ↦ Finset.range (n / M + 1)) ×ˢ Finset.range (n % M + 1)

private lemma subset_eq_biUnion_inter (M : ℕ) {n : ℕ} {u : Finset ℕ} (hu : u ⊆ Finset.range n) :
    u = (Finset.univ.biUnion fun b ↦ u ∩ blockSet M n b) ∪ (u ∩ remSet M n) := by
  ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_inter]
  refine ⟨fun hxu ↦ ?_, by rintro (⟨_, h, _⟩ | ⟨h, _⟩) <;> exact h⟩
  have hxr := hu hxu; rw [← biUnion_blockSet_union_remSet M n] at hxr
  rcases Finset.mem_union.mp hxr with hxb | hxr'
  · obtain ⟨b, _, hxb'⟩ := Finset.mem_biUnion.mp hxb; exact Or.inl ⟨b, hxu, hxb'⟩
  · exact Or.inr ⟨hxu, hxr'⟩
private lemma card_countFiber (M n : ℕ) (k : Fin M → ℕ) (kr : ℕ) :
    (countFiber M n k kr).card = (∏ b : Fin M, (n / M).choose (k b)) * (n % M).choose kr := by
  classical
  let S := (Fintype.piFinset fun b : Fin M ↦ (blockSet M n b).powersetCard (k b)) ×ˢ
    (remSet M n).powersetCard kr
  have hbij : (countFiber M n k kr).card = S.card := by
    refine Finset.card_bij (fun u _ ↦ (fun b ↦ u ∩ blockSet M n b, u ∩ remSet M n)) ?_ ?_ ?_
    · intro u hu; have hm := Finset.mem_filter.mp hu
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b ↦
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, congrFun hm.2.1 b⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hm.2.2⟩⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : ∀ b, u₁ ∩ blockSet M n b = u₂ ∩ blockSet M n b :=
        fun b ↦ congrFun (Prod.ext_iff.mp heq).1 b
      have h2 : u₁ ∩ remSet M n = u₂ ∩ remSet M n := (Prod.ext_iff.mp heq).2
      rw [subset_eq_biUnion_inter M (Finset.mem_powerset.mp (Finset.mem_filter.mp hu₁).1),
        subset_eq_biUnion_inter M (Finset.mem_powerset.mp (Finset.mem_filter.mp hu₂).1)]
      simp_rw [h1, h2]
    · rintro ⟨f, ur⟩ hp
      have hp1 := Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1
      have hp2 := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2
      have hfb := fun b ↦ (Finset.mem_powersetCard.mp (hp1 b)).1
      let u := (Finset.univ.biUnion f) ∪ ur
      have hinter_b : ∀ b : Fin M, u ∩ blockSet M n b = f b := fun b ↦ by
        ext x; simp only [u, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        refine ⟨?_, fun hx ↦ ⟨Or.inl ⟨b, hx⟩, hfb b hx⟩⟩
        rintro ⟨⟨c, hxc⟩ | hxr, hxb⟩
        · exact if hcb : c = b then hcb ▸ hxc
            else absurd hxb (Finset.disjoint_left.mp (disjoint_blockSet hcb) (hfb c hxc))
        · exact absurd (hp2.1 hxr) (Finset.disjoint_left.mp (disjoint_blockSet_remSet M n b) hxb)
      have hinter_r : u ∩ remSet M n = ur := by
        ext x; simp only [u, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        refine ⟨fun ⟨h, hxr'⟩ ↦ h.elim (fun ⟨c, hxc⟩ ↦ absurd hxr'
          (Finset.disjoint_left.mp (disjoint_blockSet_remSet M n c) (hfb c hxc))) id,
          fun hx ↦ ⟨Or.inr hx, hp2.1 hx⟩⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
        (Finset.biUnion_subset.mpr fun b _ ↦ (hfb b).trans (blockSet_subset_range M n b))
        (hp2.1.trans (remSet_subset_range M n))),
        funext fun b ↦ by rw [blockCounts, hinter_b b, (Finset.mem_powersetCard.mp (hp1 b)).2],
        by rw [remCount, hinter_r, hp2.2]⟩, Prod.ext (funext hinter_b) hinter_r⟩
  rw [hbij]; simp [S, Finset.card_product, Fintype.card_piFinset, Finset.card_powersetCard,
    card_blockSet, card_remSet]
private lemma card_eq_of_mem_countFiber {M n : ℕ} {k : Fin M → ℕ} {kr : ℕ} {u : Finset ℕ}
    (hu : u ∈ countFiber M n k kr) : u.card = (∑ b : Fin M, k b) + kr := by
  have hm := Finset.mem_filter.mp hu
  have hb : ∀ b, (u ∩ blockSet M n b).card = k b := fun b ↦ congrFun hm.2.1 b
  have hr : (u ∩ remSet M n).card = kr := hm.2.2
  conv_lhs => rw [subset_eq_biUnion_inter M (Finset.mem_powerset.mp hm.1)]
  rw [Finset.card_union_of_disjoint (disjoint_biUnion_inter_remSet M n u),
    Finset.card_biUnion (pairwiseDisjoint_inter_blockSet M n u)]
  simp_rw [hb, hr]
private lemma card_countTuples_le (M n : ℕ) :
    ((countTuples M n).card : ℝ) ≤ ((n : ℝ) + 1) ^ (M + 1) := by
  rw [show (countTuples M n).card = (n / M + 1) ^ M * (n % M + 1) by
    simp [countTuples, Finset.card_product, Fintype.card_piFinset]]
  exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.div_le_self n M) 1) M)
    (Nat.add_le_add_right (Nat.mod_le n M) 1)).trans_eq (pow_succ (n + 1) M).symm
private lemma sum_powerset_eq_sum_countFiber (M n : ℕ) (f : Finset ℕ → ℝ) :
    ∑ u ∈ (Finset.range n).powerset, f u =
      ∑ p ∈ countTuples M n, ∑ u ∈ countFiber M n p.1 p.2, f u := by
  classical
  have hmap : ∀ u ∈ (Finset.range n).powerset,
      (blockCounts M n u, remCount M n u) ∈ countTuples M n := fun u _ ↦
    Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b ↦ Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr (card_blockSet M n b ▸ Finset.card_le_card Finset.inter_subset_right)),
      Finset.mem_range.mpr
        (Nat.lt_succ_iff.mpr (card_remSet M n ▸ Finset.card_le_card Finset.inter_subset_right))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap f]
  exact Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr (by ext u; simp [countFiber, Prod.ext_iff]) fun _ _ ↦ rfl
private lemma blockSet_div_dist_le {M n : ℕ} (hM : 1 ≤ M) (hMn : M ^ 2 ≤ n)
    {b : Fin M} {i : ℕ} (hi : i ∈ blockSet M n b)
    {y : ℝ} (hy : y ∈ Set.Icc ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M)) :
    |(i : ℝ) / n - y| ≤ 2 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM)
  have hn_pos : (0 : ℝ) < n := (by exact_mod_cast (by nlinarith : 1 ≤ M ^ 2).trans hMn)
  simp only [blockSet, Finset.mem_Ico] at hi
  have hupper : (i : ℝ) / n < ((b.1 : ℝ) + 1) / M := by
    rw [div_lt_div_iff₀ hn_pos hM_pos]
    have h1 := mul_lt_mul_of_pos_left (by exact_mod_cast hi.2 :
      (i : ℝ) < ((b.1 : ℝ) + 1) * ((n / M : ℕ) : ℝ)) hM_pos
    have h2 : (M : ℝ) * ((n / M : ℕ) : ℝ) ≤ n := (by exact_mod_cast Nat.mul_div_le n M); nlinarith
  have hlower : (b.1 : ℝ) / M - 1 / (M : ℝ) ≤ (i : ℝ) / n := by
    have hcast : (M : ℝ) * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) = n :=
      (by exact_mod_cast Nat.div_add_mod n M)
    have hbr_le : (b.1 : ℝ) * ((n % M : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hb_le : (b.1 : ℝ) ≤ M := (by exact_mod_cast b.2.le)
      have hr_le : ((n % M : ℕ) : ℝ) ≤ M := (by exact_mod_cast (Nat.mod_lt n hM).le)
      have hM2_le : (M : ℝ) * M ≤ n := (by exact_mod_cast (by simpa [sq] using hMn : M * M ≤ n))
      nlinarith
    have hMi_ge : (b.1 : ℝ) * n - n ≤ (M : ℝ) * i := by
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hi.1 :
        (b.1 : ℝ) * (n / M : ℕ) ≤ i) hM_pos.le
      rw [← mul_assoc, mul_comm (M : ℝ) (b.1 : ℝ), mul_assoc,
        show (M : ℝ) * ((n / M : ℕ) : ℝ) = n - ((n % M : ℕ) : ℝ) by linarith] at this; nlinarith
    have hdiv := div_le_div_of_nonneg_right hMi_ge (mul_pos hM_pos hn_pos).le
    rwa [show ((b.1 : ℝ) * n - n) / ((M : ℝ) * n) = (b.1 : ℝ) / M - 1 / (M : ℝ) by
        field_simp [hM_pos.ne', hn_pos.ne'],
      show ((M : ℝ) * i) / ((M : ℝ) * n) = (i : ℝ) / n by
        field_simp [hM_pos.ne', hn_pos.ne']] at hdiv
  have hadd : ((b.1 : ℝ) + 1) / M = (b.1 : ℝ) / M + 1 / (M : ℝ) := add_div _ _ _
  have hy2 : y ≤ (b.1 : ℝ) / M + 1 / (M : ℝ) := hadd ▸ hy.2; rw [hadd] at hupper
  rw [show (2 : ℝ) / (M : ℝ) = 2 * (1 / (M : ℝ)) by ring, abs_le]
  constructor <;> linarith [hy.1, hy2, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]

end BlockPartition

section IntervalBlocksAndKernel

private def iIoc (M : ℕ) (b : Fin M) : Set ℝ := Set.Ioc ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M)
private lemma iIoc_endpoints_le {M : ℕ} (b : Fin M) : (b.1 : ℝ) / M ≤ ((b.1 : ℝ) + 1) / M :=
  div_le_div_of_nonneg_right (by linarith) (by positivity)
private lemma iIoc_len_eq {M : ℕ} (b : Fin M) :
    ((b.1 : ℝ) + 1) / M - (b.1 : ℝ) / M = 1 / (M : ℝ) := by rw [← sub_div, add_sub_cancel_left]
private lemma iIcc_sub_Icc {M : ℕ} (hM : 1 ≤ M) (d : Fin M) :
    Set.Icc ((d.1 : ℝ) / M) (((d.1 : ℝ) + 1) / M) ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc (by positivity)
    ((div_le_one (by exact_mod_cast hM : (0 : ℝ) < M)).mpr (by exact_mod_cast d.2))
private lemma iIoc_subset_Ioc {M : ℕ} (hM : 1 ≤ M) (b : Fin M) : iIoc M b ⊆ Set.Ioc (0 : ℝ) 1 :=
  fun _ ht ↦ ⟨lt_of_le_of_lt (by positivity) ht.1,
    ht.2.trans ((div_le_one (by exact_mod_cast hM : (0 : ℝ) < M)).mpr (by exact_mod_cast b.2))⟩

private lemma iIoc_disjoint {M : ℕ} {b₁ b₂ : Fin M} (h : b₁ ≠ b₂) :
    Disjoint (iIoc M b₁) (iIoc M b₂) := by
  rw [Set.disjoint_left]; intro t ht₁ ht₂; simp only [iIoc, Set.mem_Ioc] at ht₁ ht₂
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) b₁.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
  · have := div_le_div_of_nonneg_right (by exact_mod_cast hlt : ((b₁.1 : ℝ) + 1) ≤ b₂.1) hM_pos.le
    linarith
  · have := div_le_div_of_nonneg_right (by exact_mod_cast hgt : ((b₂.1 : ℝ) + 1) ≤ b₁.1) hM_pos.le
    linarith
private lemma biUnion_iIoc_eq_Ioc {M : ℕ} (hM : 1 ≤ M) :
    (⋃ b ∈ (Finset.univ : Finset (Fin M)), iIoc M b) = Set.Ioc (0 : ℝ) 1 := by
  ext t; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  refine ⟨fun ⟨b, hb⟩ ↦ iIoc_subset_Ioc hM b hb, fun ht ↦ ?_⟩
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  set c := Nat.ceil ((M : ℝ) * t)
  have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr (mul_pos hM_pos ht.1)
  have hc_le : c ≤ M := Nat.ceil_le.mpr (by nlinarith [ht.2])
  refine ⟨⟨c - 1, by omega⟩, ?_⟩; simp only [iIoc, Set.mem_Ioc]
  have hc_eq : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by exact_mod_cast Nat.sub_add_cancel hc_pos
  exact ⟨by rw [div_lt_iff₀ hM_pos, mul_comm t]; exact Nat.lt_ceil.mp (by omega),
    by rw [le_div_iff₀ hM_pos, hc_eq, mul_comm t]; exact Nat.le_ceil _⟩

private def blockAvgKernel (K : ℝ → ℝ → ℝ) (M : ℕ) (b c : Fin M) : ℝ :=
  (M : ℝ) ^ 2 * ∫ y in ((b.1 : ℝ) / M)..(((b.1 : ℝ) + 1) / M),
    ∫ z in ((c.1 : ℝ) / M)..(((c.1 : ℝ) + 1) / M), K y z
private def discrFunctional (K : ℝ → ℝ → ℝ) (ρ β : ℝ) (M : ℕ) (x : Fin M → ℝ) : ℝ :=
  Real.log ρ * (∑ b : Fin M, (1 / (M : ℝ)) * x b) + β * (∑ b : Fin M, ∑ c : Fin M,
    ((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) * blockAvgKernel K M b c) -
    ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b)

private lemma abs_blockAvg_sub_le {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {M : ℕ} (hM : 1 ≤ M) (c₀ E : ℝ) (b c : Fin M)
    (hE : ∀ y ∈ Set.Icc ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M),
      ∀ z ∈ Set.Icc ((c.1 : ℝ) / M) (((c.1 : ℝ) + 1) / M), |c₀ - K y z| ≤ E) :
    |c₀ - blockAvgKernel K M b c| ≤ E := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hrep : c₀ = (M : ℝ) ^ 2 * ∫ _y in ((b.1 : ℝ) / M)..(((b.1 : ℝ) + 1) / M),
      ∫ _z in ((c.1 : ℝ) / M)..(((c.1 : ℝ) + 1) / M), c₀ := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, iIoc_len_eq]; field_simp [hM_pos.ne']
  have hdiff : c₀ - blockAvgKernel K M b c = (M : ℝ) ^ 2 *
      ∫ y in ((b.1 : ℝ) / M)..(((b.1 : ℝ) + 1) / M),
        ∫ z in ((c.1 : ℝ) / M)..(((c.1 : ℝ) + 1) / M), (c₀ - K y z) := by
    have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hK ((c.1 : ℝ) / M) (((c.1 : ℝ) + 1) / M)
    conv_lhs => rw [hrep, blockAvgKernel, ← mul_sub]
    congr 1; rw [← intervalIntegral.integral_sub intervalIntegrable_const
      (hcont.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ ↦ (intervalIntegral.integral_sub
      intervalIntegrable_const ((hK.comp (continuous_const.prodMk
        continuous_id)).intervalIntegrable _ _)).symm
  have hinner : ∀ y ∈ Set.Icc ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M),
      |∫ z in ((c.1 : ℝ) / M)..(((c.1 : ℝ) + 1) / M), (c₀ - K y z)| ≤ E / (M : ℝ) := fun y hy ↦
    (intervalIntegral.abs_integral_le_integral_abs (iIoc_endpoints_le c)).trans <|
      (intervalIntegral.integral_mono_on (iIoc_endpoints_le c) ((continuous_const.sub
        (hK.comp (continuous_const.prodMk continuous_id))).abs.intervalIntegrable _ _)
        intervalIntegrable_const (fun z hz ↦ hE y hy z hz)).trans_eq <| by
          rw [intervalIntegral.integral_const, smul_eq_mul, iIoc_len_eq]; ring
  have hcont_d := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (show Continuous (Function.uncurry fun y z ↦ c₀ - K y z) from
      continuous_const.sub hK) ((c.1 : ℝ) / M) (((c.1 : ℝ) + 1) / M)
  have houter : |∫ y in ((b.1 : ℝ) / M)..(((b.1 : ℝ) + 1) / M),
      ∫ z in ((c.1 : ℝ) / M)..(((c.1 : ℝ) + 1) / M), (c₀ - K y z)| ≤ E / (M : ℝ) ^ 2 :=
    (intervalIntegral.abs_integral_le_integral_abs (iIoc_endpoints_le b)).trans <|
      (intervalIntegral.integral_mono_on (iIoc_endpoints_le b)
        (hcont_d.intervalIntegrable _ _).abs intervalIntegrable_const hinner).trans_eq <| by
          rw [intervalIntegral.integral_const, smul_eq_mul, iIoc_len_eq]; field_simp [hM_pos.ne']
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left houter (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
private lemma blockAvgKernel_abs_le {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : KernelBound K B) (b c : Fin M) :
    |blockAvgKernel K M b c| ≤ B := by
  rw [← abs_neg, ← zero_sub]; exact abs_blockAvg_sub_le hK hM 0 B b c fun y hy z hz ↦ by
    rw [zero_sub, abs_neg]; exact hB y (iIcc_sub_Icc hM b hy) z (iIcc_sub_Icc hM c hz)
private lemma abs_kernel_sub_blockAvgKernel_le {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hosc : KernelOsc K M ε)
    {b c : Fin M} {y₀ z₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1) (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1)
    (hdy : ∀ y ∈ Set.Icc ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M), |y₀ - y| ≤ 2 / (M : ℝ))
    (hdz : ∀ z ∈ Set.Icc ((c.1 : ℝ) / M) (((c.1 : ℝ) + 1) / M), |z₀ - z| ≤ 2 / (M : ℝ)) :
    |K y₀ z₀ - blockAvgKernel K M b c| ≤ ε :=
  abs_blockAvg_sub_le hK hM (K y₀ z₀) ε b c fun y hy z hz ↦
    hosc y₀ y z₀ z hy₀ (iIcc_sub_Icc hM b hy) hz₀ (iIcc_sub_Icc hM c hz) (hdy y hy) (hdz z hz)
private lemma abs_sum_kernel_le {K : ℝ → ℝ → ℝ} {B : ℝ} (hB : KernelBound K B)
    {n : ℕ} (hn : 1 ≤ n) {s t : Finset ℕ} (hs : s ⊆ Finset.range n) (ht : t ⊆ Finset.range n) :
    |∑ i ∈ s, ∑ j ∈ t, K ((i : ℝ) / n) ((j : ℝ) / n)| ≤ (s.card : ℝ) * (t.card : ℝ) * B := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  calc |∑ i ∈ s, ∑ j ∈ t, K ((i : ℝ) / n) ((j : ℝ) / n)|
      ≤ ∑ i ∈ s, ∑ j ∈ t, |K ((i : ℝ) / n) ((j : ℝ) / n)| := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i ∈ s, ∑ _j ∈ t, B := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
        hB _ ⟨by positivity, (div_le_one hn_pos).mpr
            (by exact_mod_cast (Finset.mem_range.mp (hs hi)).le)⟩
          _ ⟨by positivity, (div_le_one hn_pos).mpr
            (by exact_mod_cast (Finset.mem_range.mp (ht hj)).le)⟩
    _ = (s.card : ℝ) * (t.card : ℝ) * B := by simp [mul_assoc]

private lemma sum_blockDoubleSum_approx {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    {B : ℝ} (hB : KernelBound K B) {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hosc : KernelOsc K M ε)
    {n : ℕ} (hMn : M ^ 2 ≤ n) {k : Fin M → ℕ} {kr : ℕ} {u : Finset ℕ}
    (hu : u ∈ countFiber M n k kr) :
    |(∑ i ∈ u, ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n)) -
        ∑ b : Fin M, ∑ c : Fin M, (k b : ℝ) * (k c : ℝ) * blockAvgKernel K M b c| ≤
      (n : ℝ) ^ 2 * ε + 2 * (kr : ℝ) * (n : ℝ) * B := by
  classical
  have hn1 : 1 ≤ n := (by nlinarith : 1 ≤ M ^ 2).trans hMn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm := Finset.mem_filter.mp hu
  have hu_sub : u ⊆ Finset.range n := Finset.mem_powerset.mp hm.1
  have hk_eq : ∀ b, (u ∩ blockSet M n b).card = k b := fun b ↦ congrFun hm.2.1 b
  let uB : Finset ℕ := Finset.univ.biUnion fun b ↦ u ∩ blockSet M n b
  let uR : Finset ℕ := u ∩ remSet M n
  have hu_eq : u = uB ∪ uR := subset_eq_biUnion_inter M hu_sub
  have huB_sub : uB ⊆ Finset.range n := fun x hx ↦ hu_sub (hu_eq ▸ Finset.mem_union_left _ hx)
  have huR_sub : uR ⊆ Finset.range n := fun x hx ↦ hu_sub (hu_eq ▸ Finset.mem_union_right _ hx)
  have hsplit_u : ∀ f : ℕ → ℝ, ∑ i ∈ u, f i =
      (∑ b : Fin M, ∑ i ∈ u ∩ blockSet M n b, f i) + ∑ i ∈ uR, f i := fun f ↦ by
    conv_lhs => rw [hu_eq]
    rw [Finset.sum_union (disjoint_biUnion_inter_remSet M n u),
      Finset.sum_biUnion (pairwiseDisjoint_inter_blockSet M n u)]
  let S_blk := ∑ b : Fin M, ∑ c : Fin M,
    ∑ i ∈ u ∩ blockSet M n b, ∑ j ∈ u ∩ blockSet M n c, K ((i : ℝ) / n) ((j : ℝ) / n)
  let S_R1 := ∑ i ∈ uR, ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n)
  let S_R2 := ∑ i ∈ uB, ∑ j ∈ uR, K ((i : ℝ) / n) ((j : ℝ) / n)
  have hdouble_eq : ∑ i ∈ u, ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n) = S_blk + (S_R1 + S_R2) := by
    rw [hsplit_u (fun i ↦ ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n))]
    have hsplit_in : ∀ b : Fin M, (∑ i ∈ u ∩ blockSet M n b,
        ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n)) = (∑ c : Fin M, ∑ i ∈ u ∩ blockSet M n b,
          ∑ j ∈ u ∩ blockSet M n c, K ((i : ℝ) / n) ((j : ℝ) / n)) +
        ∑ i ∈ u ∩ blockSet M n b, ∑ j ∈ uR, K ((i : ℝ) / n) ((j : ℝ) / n) := fun b ↦ by
      simp_rw [hsplit_u (fun j ↦ K ((_ : ℝ) / n) ((j : ℝ) / n)), Finset.sum_add_distrib]
      congr 1; exact Finset.sum_comm
    have hSR2 : ∑ b : Fin M, ∑ i ∈ u ∩ blockSet M n b, ∑ j ∈ uR, K ((i : ℝ) / n) ((j : ℝ) / n) =
        S_R2 := (Finset.sum_biUnion (pairwiseDisjoint_inter_blockSet M n u)).symm
    simp_rw [hsplit_in, Finset.sum_add_distrib, hSR2]; dsimp only [S_blk, S_R1]; ring
  let S_avg := ∑ b : Fin M, ∑ c : Fin M, (k b : ℝ) * (k c : ℝ) * blockAvgKernel K M b c
  have hblock_err : |S_blk - S_avg| ≤ (n : ℝ) ^ 2 * ε := by
    have hconst : S_avg = ∑ b : Fin M, ∑ c : Fin M,
        ∑ _i ∈ u ∩ blockSet M n b, ∑ _j ∈ u ∩ blockSet M n c, blockAvgKernel K M b c :=
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        simp only [Finset.sum_const, nsmul_eq_mul, hk_eq b, hk_eq c]; ring
    rw [show S_blk - S_avg = ∑ b : Fin M, ∑ c : Fin M, ∑ i ∈ u ∩ blockSet M n b,
        ∑ j ∈ u ∩ blockSet M n c, (K ((i : ℝ) / n) ((j : ℝ) / n) - blockAvgKernel K M b c) by
      dsimp only [S_blk]; rw [hconst]; simp_rw [← Finset.sum_sub_distrib]]
    calc |∑ b : Fin M, ∑ c : Fin M, ∑ i ∈ u ∩ blockSet M n b,
            ∑ j ∈ u ∩ blockSet M n c, (K ((i : ℝ) / n) ((j : ℝ) / n) - blockAvgKernel K M b c)|
        ≤ ∑ b : Fin M, ∑ c : Fin M, ∑ i ∈ u ∩ blockSet M n b,
            ∑ j ∈ u ∩ blockSet M n c, |K ((i : ℝ) / n) ((j : ℝ) / n) - blockAvgKernel K M b c| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ ∑ b : Fin M, ∑ c : Fin M,
            ∑ _i ∈ u ∩ blockSet M n b, ∑ _j ∈ u ∩ blockSet M n c, ε :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
              abs_kernel_sub_blockAvgKernel_le hK hM hosc
                ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast
                  (Finset.mem_range.mp (blockSet_subset_range M n b
                    (Finset.mem_inter.mp hi).2)).le)⟩
                ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast
                  (Finset.mem_range.mp (blockSet_subset_range M n c
                    (Finset.mem_inter.mp hj).2)).le)⟩
                (fun y hy ↦ blockSet_div_dist_le hM hMn (Finset.mem_inter.mp hi).2 hy)
                (fun z hz ↦ blockSet_div_dist_le hM hMn (Finset.mem_inter.mp hj).2 hz)
      _ = (∑ b : Fin M, (k b : ℝ)) ^ 2 * ε := by
          simp only [Finset.sum_const, nsmul_eq_mul, hk_eq]
          simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ (n : ℝ) ^ 2 * ε := by
          have h1 : (∑ b : Fin M, k b) ≤ u.card := by have := card_eq_of_mem_countFiber hu; omega
          have h2 : (∑ b : Fin M, (k b : ℝ)) ≤ n := by
            exact_mod_cast h1.trans ((Finset.card_le_card hu_sub).trans_eq (Finset.card_range n))
          have hε : 0 ≤ ε := (abs_nonneg _).trans (hosc 0 0 0 0 (by simp) (by simp) (by simp)
            (by simp) (by rw [sub_self, abs_zero]; positivity)
            (by rw [sub_self, abs_zero]; positivity))
          gcongr
  have hsub_card : ∀ {s : Finset ℕ}, s ⊆ Finset.range n → (s.card : ℝ) ≤ n := fun hs ↦ by
    exact_mod_cast (Finset.card_le_card hs).trans_eq (Finset.card_range n)
  have hu_card := hsub_card hu_sub; have huB_card := hsub_card huB_sub
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp) 0 (by simp))
  have hrem1 : |S_R1| ≤ (kr : ℝ) * (n : ℝ) * B := by
    have h := abs_sum_kernel_le hB hn1 huR_sub hu_sub; rw [show uR.card = kr from hm.2.2] at h
    exact h.trans (by gcongr)
  have hrem2 : |S_R2| ≤ (kr : ℝ) * (n : ℝ) * B := by
    have h := abs_sum_kernel_le hB hn1 huB_sub huR_sub; rw [show uR.card = kr from hm.2.2] at h
    exact h.trans (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ kr by positivity) hB_nn])
  change |(∑ i ∈ u, ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n)) - S_avg| ≤ _
  rw [hdouble_eq, add_sub_right_comm]
  exact ((abs_add_le _ _).trans (add_le_add hblock_err ((abs_add_le _ _).trans
    (add_le_add hrem1 hrem2)))).trans_eq (by ring)

private lemma discrete_exp_approx {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (hK_symm : ∀ y z, K y z = K z y) {B : ℝ} (hB : KernelBound K B)
    {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hosc : KernelOsc K M ε)
    {ρ β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {τ : ℝ≥0}
    {n : ℕ} (hMn : M ^ 2 ≤ n) {Cn : ℝ}
    (hcov : ∀ i j : ℕ, i < n → j < n →
      |cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P] -
        (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n)| ≤ Cn / (n : ℝ))
    {k : Fin M → ℕ} (hk_le : ∀ b, k b ≤ n / M) {kr : ℕ} (hkr_le : kr ≤ M) {u : Finset ℕ}
    (hu : u ∈ countFiber M n k kr) :
    |(Real.log ρ * (∑ b : Fin M, (k b : ℝ)) +
        ∑ i ∈ u, ∑ j ∈ u with i < j, cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P]) -
      (n : ℝ) * (discrFunctional K ρ β M (fun b ↦ (k b : ℝ) / (n / M : ℕ)) +
        ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy ((k b : ℝ) / (n / M : ℕ)))| ≤
      (n : ℝ) * |β| * ε + (n : ℝ) * Cn +
        ((4 * (M : ℝ) + 1) * |β| * B + (M : ℝ) * |Real.log ρ|) := by
  have hn1 : 1 ≤ n := (by nlinarith : 1 ≤ M ^ 2).trans hMn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hq_pos : (0 : ℝ) < (n / M : ℕ) := by
    exact_mod_cast hM.trans ((Nat.le_div_iff_mul_le hM).mpr (by simpa [sq] using hMn))
  let Mq : ℝ := (M : ℝ) * ((n / M : ℕ) : ℝ)
  have hMq_pos : 0 < Mq := mul_pos hM_pos hq_pos
  have hMq_le : Mq ≤ n := by dsimp only [Mq]; exact_mod_cast Nat.mul_div_le n M
  have hsum_k_le : (∑ b : Fin M, (k b : ℝ)) ≤ Mq :=
    calc ∑ b : Fin M, (k b : ℝ) ≤ ∑ _b : Fin M, ((n / M : ℕ) : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ by exact_mod_cast hk_le b
      _ = Mq := by simp [Mq]
  have hdiv_mod : (n : ℝ) - Mq = ((n % M : ℕ) : ℝ) := by
    have hcast : Mq + ((n % M : ℕ) : ℝ) = n := by
      dsimp only [Mq]; exact_mod_cast Nat.div_add_mod n M
    linarith
  have hr_le : ((n % M : ℕ) : ℝ) ≤ M := by exact_mod_cast (Nat.mod_lt n hM).le
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp) 0 (by simp))
  let S_cov := ∑ i ∈ u, ∑ j ∈ u with i < j, cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P]
  let S_K := ∑ i ∈ u, ∑ j ∈ u, K ((i : ℝ) / n) ((j : ℝ) / n)
  let S_blk := ∑ b : Fin M, ∑ c : Fin M, (k b : ℝ) * (k c : ℝ) * blockAvgKernel K M b c
  let S_norm := ∑ b : Fin M, ∑ c : Fin M,
    ((1 / (M : ℝ)) * ((k b : ℝ) / (n / M : ℕ))) *
      ((1 / (M : ℝ)) * ((k c : ℝ) / (n / M : ℕ))) * blockAvgKernel K M b c
  have herr_dbl := sum_blockDoubleSum_approx hK hB hM hosc hMn hu
  have herr_log : |Real.log ρ * (∑ b : Fin M, (k b : ℝ)) -
      (n : ℝ) * (Real.log ρ * ∑ b : Fin M, (1 / (M : ℝ)) * ((k b : ℝ) / (n / M : ℕ)))| ≤
      (M : ℝ) * |Real.log ρ| := by
    have hsum_eq : (∑ b : Fin M, (1 / (M : ℝ)) * ((k b : ℝ) / (n / M : ℕ))) =
        (∑ b : Fin M, (k b : ℝ)) / Mq := by
      rw [Finset.sum_div]; dsimp only [Mq]
      exact Finset.sum_congr rfl fun b _ ↦ by field_simp [hM_pos.ne', hq_pos.ne']
    have h1 : |(n : ℝ) - Mq| = ((n % M : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hMq_le), hdiv_mod]
    have h2 : |∑ b : Fin M, (k b : ℝ)| = ∑ b : Fin M, (k b : ℝ) :=
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hsum_err : |(∑ b : Fin M, (k b : ℝ)) - (n : ℝ) * ((∑ b : Fin M, (k b : ℝ)) / Mq)| ≤
        M := by
      rw [show (∑ b : Fin M, (k b : ℝ)) - (n : ℝ) * ((∑ b : Fin M, (k b : ℝ)) / Mq) =
          ((Mq - n) / Mq) * (∑ b : Fin M, (k b : ℝ)) by field_simp [hMq_pos.ne'],
        abs_mul, abs_div, abs_of_pos hMq_pos, abs_sub_comm, h1, h2]
      exact (by gcongr : _ ≤ ((M : ℝ) / Mq) * Mq).trans_eq (by field_simp [hMq_pos.ne'])
    rw [mul_left_comm (n : ℝ) (Real.log ρ), ← mul_sub, hsum_eq, abs_mul]
    exact (mul_le_mul_of_nonneg_left hsum_err (abs_nonneg _)).trans_eq (mul_comm _ _)
  have herr_quad_1 : |(β / (n : ℝ)) * S_K - (β / (n : ℝ)) * S_blk| ≤
      (n : ℝ) * |β| * ε + 2 * (M : ℝ) * |β| * B := by
    rw [← mul_sub, abs_mul, abs_div, abs_of_pos hn_pos]
    have hkr_cast : (kr : ℝ) ≤ M := by exact_mod_cast hkr_le
    calc (|β| / (n : ℝ)) * |S_K - S_blk|
        ≤ (|β| / (n : ℝ)) * ((n : ℝ) ^ 2 * ε + 2 * (M : ℝ) * (n : ℝ) * B) :=
          mul_le_mul_of_nonneg_left (herr_dbl.trans (by gcongr)) (by positivity)
      _ = (n : ℝ) * |β| * ε + 2 * (M : ℝ) * |β| * B := by field_simp [hn_pos.ne']
  have herr_quad_2 : |(β / (n : ℝ)) * S_blk - (n : ℝ) * (β * S_norm)| ≤
      2 * (M : ℝ) * |β| * B := by
    have hrhs_eq : (n : ℝ) * (β * S_norm) = ((n : ℝ) * β / Mq ^ 2) * S_blk := by
      dsimp only [S_norm, S_blk, Mq]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        field_simp [hM_pos.ne', hq_pos.ne']
    have hdiff_sq : |Mq ^ 2 - (n : ℝ) ^ 2| ≤ 2 * (M : ℝ) * (n : ℝ) := by
      rw [show Mq ^ 2 - (n : ℝ) ^ 2 = (Mq - n) * (Mq + n) by ring, abs_mul,
        abs_sub_comm Mq n, abs_of_nonneg (sub_nonneg.mpr hMq_le), abs_of_nonneg (by positivity),
        hdiv_mod]; nlinarith
    have hsum_abs : |S_blk| ≤ Mq ^ 2 * B := by
      dsimp only [S_blk]
      calc |∑ b : Fin M, ∑ c : Fin M, (k b : ℝ) * (k c : ℝ) * blockAvgKernel K M b c|
          ≤ ∑ b : Fin M, ∑ c : Fin M, (k b : ℝ) * (k c : ℝ) * B :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by
                rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
                  abs_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left (blockAvgKernel_abs_le hK hM hB b c)
                  (by positivity)))
        _ = (∑ b : Fin M, (k b : ℝ)) ^ 2 * B := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ ≤ Mq ^ 2 * B := by gcongr
    rw [hrhs_eq, ← sub_mul, abs_mul, show β / (n : ℝ) - (n : ℝ) * β / Mq ^ 2 =
        β * (Mq ^ 2 - (n : ℝ) ^ 2) / ((n : ℝ) * Mq ^ 2) by field_simp [hn_pos.ne', hMq_pos.ne'],
      abs_div, abs_mul, abs_of_pos (mul_pos hn_pos (pow_pos hMq_pos 2))]
    exact (by gcongr : (|β| * _ / _) * |S_blk| ≤
        (|β| * (2 * (M : ℝ) * (n : ℝ)) / ((n : ℝ) * Mq ^ 2)) * (Mq ^ 2 * B)).trans_eq
      (by field_simp [hn_pos.ne', hMq_pos.ne'])
  rw [show (n : ℝ) * (discrFunctional K ρ β M (fun b ↦ (k b : ℝ) / (n / M : ℕ)) +
      ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy ((k b : ℝ) / (n / M : ℕ))) =
    (n : ℝ) * (Real.log ρ * ∑ b : Fin M, (1 / (M : ℝ)) * ((k b : ℝ) / (n / M : ℕ))) +
      (n : ℝ) * (β * S_norm) by rw [discrFunctional]; dsimp only [S_norm]; ring]
  have herr_int : |S_cov - (n : ℝ) * (β * S_norm)| ≤
      (n : ℝ) * |β| * ε + (n : ℝ) * Cn + (4 * (M : ℝ) + 1) * |β| * B := by
    rw [show S_cov - (n : ℝ) * (β * S_norm) = (S_cov - (β / (n : ℝ)) * S_K) +
        (((β / (n : ℝ)) * S_K - (β / (n : ℝ)) * S_blk) +
          ((β / (n : ℝ)) * S_blk - (n : ℝ) * (β * S_norm))) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (powerset_cov_sub_kernel_le hK_symm hB hn1 hcov
      (Finset.mem_filter.mp hu).1) ((abs_add_le _ _).trans
      (add_le_add herr_quad_1 herr_quad_2)))).trans_eq (by ring)
  change |(Real.log ρ * (∑ b : Fin M, (k b : ℝ)) + S_cov) - _| ≤ _
  rw [show (Real.log ρ * (∑ b : Fin M, (k b : ℝ)) + S_cov) -
      ((n : ℝ) * (Real.log ρ * ∑ b : Fin M, (1 / (M : ℝ)) * ((k b : ℝ) / (n / M : ℕ))) +
        (n : ℝ) * (β * S_norm)) = (Real.log ρ * ∑ b : Fin M, (k b : ℝ) - (n : ℝ) * (Real.log ρ *
          ∑ b : Fin M, (1 / (M : ℝ)) * ((k b : ℝ) / (n / M : ℕ)))) +
      (S_cov - (n : ℝ) * (β * S_norm)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add herr_log herr_int)).trans_eq (by ring)

end IntervalBlocksAndKernel

section ProfilesAndJensen

private def blockDensity (M : ℕ) (x : Fin M → ℝ) (t : ℝ) : ℝ :=
  ∑ b : Fin M, Set.indicator (Set.Ico ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M)) (fun _ ↦ x b) t
private def blockProfile (M : ℕ) (x : Fin M → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, blockDensity M x u

private lemma blockDensity_eq_on_Ico {M : ℕ} (x : Fin M → ℝ) (b : Fin M) {t : ℝ}
    (ht : t ∈ Set.Ico ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M)) : blockDensity M x t = x b := by
  have hM_pos : (0 : ℝ) < M := (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) b.2)
  rw [blockDensity, Finset.sum_eq_single b]
  · simp [Set.indicator_of_mem ht]
  · intro c _ hcb; refine Set.indicator_of_notMem (fun htc ↦ ?_) _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hcb) with hlt | hgt
    · have := div_le_div_of_nonneg_right (by exact_mod_cast hlt : ((c.1 : ℝ) + 1) ≤ b.1) hM_pos.le
      linarith [ht.1, htc.2]
    · have := div_le_div_of_nonneg_right (by exact_mod_cast hgt : ((b.1 : ℝ) + 1) ≤ c.1) hM_pos.le
      linarith [ht.2, htc.1]
  · exact fun hb_mem ↦ absurd (Finset.mem_univ b) hb_mem

private lemma blockDensity_eq_ae_on_iIoc {M : ℕ} (x : Fin M → ℝ) (b : Fin M) :
    ∀ᵐ t ∂(volume.restrict (iIoc M b)), blockDensity M x t = x b := by
  have hae : Set.Ioo ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M) =ᵐ[volume] iIoc M b := Ioo_ae_eq_Ioc
  rw [← Measure.restrict_congr_set hae, ae_restrict_iff' measurableSet_Ioo]
  exact ae_of_all _ fun _ ht ↦ blockDensity_eq_on_Ico x b ⟨ht.1.le, ht.2⟩

private lemma intervalIntegrable_blockDensity {M : ℕ} (x : Fin M → ℝ) :
    IntervalIntegrable (blockDensity M x) volume 0 1 := by
  rw [show blockDensity M x = ∑ b : Fin M, Set.indicator
      (Set.Ico ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M)) (fun _ ↦ x b) by ext t; simp [blockDensity]]
  exact IntervalIntegrable.sum Finset.univ fun b _ ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_const (μ := volume) (C := x b) (hs := by simp)).indicator measurableSet_Ico)

private lemma blockProfile_isAdmissible {M : ℕ} (hM : 1 ≤ M) {x : Fin M → ℝ}
    (hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1) : IsAdmissibleProfile (blockProfile M x) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        deriv (blockProfile M x) t = blockDensity M x t) := by
  refine isAdmissibleProfile_intervalIntegral (intervalIntegrable_blockDensity x) ?_
  rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc : Set.Ico (0 : ℝ) 1 =ᵐ[volume] Set.Icc 0 1),
    ae_restrict_iff' measurableSet_Ico]; refine ae_of_all _ fun t ht ↦ ?_
  have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM); set b₀ := Nat.floor ((M : ℝ) * t)
  have hb₀_lt : b₀ < M := (Nat.floor_lt (mul_nonneg hM_pos.le ht.1)).mpr (by nlinarith [ht.2])
  rw [blockDensity_eq_on_Ico x ⟨b₀, hb₀_lt⟩
    ⟨(div_le_iff₀' hM_pos).mpr (Nat.floor_le (mul_nonneg hM_pos.le ht.1)),
      by rw [lt_div_iff₀ hM_pos, mul_comm t]; exact Nat.lt_floor_add_one _⟩]
  exact hx ⟨b₀, hb₀_lt⟩

private lemma integrableOn_deriv_iIoc {g : ℝ → ℝ} (hg : IsAdmissibleProfile g)
    {M : ℕ} (hM : 1 ≤ M) (b : Fin M) : IntegrableOn (deriv g) (iIoc M b) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (iIoc_endpoints_le b)).mp
    (hg.intervalIntegrable_deriv.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (iIoc_endpoints_le b)]
      exact iIcc_sub_Icc hM b))
private lemma ae_deriv_mem_iIoc {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) {M : ℕ} (hM : 1 ≤ M)
    (b : Fin M) : ∀ᵐ t ∂(volume.restrict (iIoc M b)), deriv g t ∈ Set.Icc (0 : ℝ) 1 :=
  ae_mono (Measure.restrict_mono (iIoc_subset_Ioc hM b) le_rfl)
    (by rw [restrict_Ioc_eq_restrict_Icc]; exact hg.ae_deriv_mem)
private lemma setIntegral_Ioc_split {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume) :
    ∫ t in Set.Ioc (0 : ℝ) 1, f t = ∑ b : Fin M, ∫ t in iIoc M b, f t := by
  conv_lhs => rw [← biUnion_iIoc_eq_Ioc hM]
  exact integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc)
    (fun _ _ _ _ h ↦ iIoc_disjoint h) (fun b _ ↦ hf.mono_set (iIoc_subset_Ioc hM b))

private lemma doubleIntegral_eq_sum_prod_iIoc {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {M : ℕ} (hM : 1 ≤ M) {g : ℝ → ℝ}
    (hg : IsAdmissibleProfile g) :
    (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z) =
      ∑ b : Fin M, ∑ c : Fin M, ∫ p in iIoc M b ×ˢ iIoc M c,
        deriv g p.1 * deriv g p.2 * K p.1 p.2 ∂(volume.prod volume) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hint_on := integrableOn_double_kernel hK hg hg
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ deriv g p.1 * deriv g p.2 * K p.1 p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at hint_on
  rw [← integral_prod _ hint_prod, Measure.prod_restrict]
  have hpart : (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), iIoc M p.1 ×ˢ iIoc M p.2) =
      Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 := by
    ext ⟨y, z⟩; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_prod]
    refine ⟨fun ⟨p, hy, hz⟩ ↦ ⟨iIoc_subset_Ioc hM p.1 hy, iIoc_subset_Ioc hM p.2 hz⟩,
      fun ⟨hy, hz⟩ ↦ ?_⟩
    rw [← biUnion_iIoc_eq_Ioc hM] at hy hz
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hy hz
    obtain ⟨b, hyb⟩ := hy; obtain ⟨c, hzc⟩ := hz; exact ⟨(b, c), hyb, hzc⟩
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin M × Fin M)))
      (fun p₁ p₂ : Fin M × Fin M ↦ Disjoint (iIoc M p₁.1 ×ˢ iIoc M p₁.2)
        (iIoc M p₂.1 ×ˢ iIoc M p₂.2)) := fun p₁ _ p₂ _ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro ⟨y, z⟩ ⟨hy₁, hz₁⟩ ⟨hy₂, hz₂⟩
    by_cases h1 : p₁.1 = p₂.1
    · exact Set.disjoint_left.mp (iIoc_disjoint fun h2 ↦ hne (Prod.ext h1 h2)) hz₁ hz₂
    · exact Set.disjoint_left.mp (iIoc_disjoint h1) hy₁ hy₂
  conv_lhs => rw [← hpart]
  rw [integral_biUnion_finset Finset.univ (s := fun p : Fin M × Fin M ↦ iIoc M p.1 ×ˢ iIoc M p.2)
    (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hdisj (fun p _ ↦ hint_on.mono_set
      (Set.prod_mono (iIoc_subset_Ioc hM p.1) (iIoc_subset_Ioc hM p.2))), Fintype.sum_prod_type]

private lemma setIntegral_iIoc_const {M : ℕ} (b : Fin M) (c : ℝ) :
    ∫ _t in iIoc M b, c = (1 / (M : ℝ)) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, iIoc, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (iIoc_endpoints_le b)), iIoc_len_eq]

private lemma landauFunctional_blockProfile {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {M : ℕ} (hM : 1 ≤ M) (ρ β : ℝ)
    {x : Fin M → ℝ} (hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1) :
    landauFunctional K ρ β (blockProfile M x) = discrFunctional K ρ β M x := by
  have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM)
  obtain ⟨hg, hderiv⟩ := blockProfile_isAdmissible hM hx
  have hderiv_ioc : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      deriv (blockProfile M x) t = blockDensity M x t := by rwa [restrict_Ioc_eq_restrict_Icc]
  have hderiv_sub : ∀ d : Fin M, ∀ᵐ y ∂(volume.restrict (iIoc M d)),
      deriv (blockProfile M x) y = x d := fun d ↦ by
    filter_upwards [ae_mono (Measure.restrict_mono (iIoc_subset_Ioc hM d) le_rfl) hderiv_ioc,
      blockDensity_eq_ae_on_iIoc x d] with y hy1 hy2; exact hy1.trans hy2
  have hg1 : blockProfile M x 1 = ∑ b : Fin M, (1 / (M : ℝ)) * x b := by
    rw [blockProfile, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_Ioc_split hM ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_blockDensity x))]
    exact Finset.sum_congr rfl fun b _ ↦
      (integral_congr_ae (blockDensity_eq_ae_on_iIoc x b)).trans (setIntegral_iIoc_const b (x b))
  have hI : ∫ t in (0 : ℝ)..1, ouEntropy (deriv (blockProfile M x) t) =
      ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_Ioc_split hM (integrableOn_ouEntropy_deriv hg)]
    exact Finset.sum_congr rfl fun b _ ↦
      (integral_congr_ae ((hderiv_sub b).mono fun _ h ↦ by rw [h])).trans
        (setIntegral_iIoc_const b (ouEntropy (x b)))
  have hK_eq : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        deriv (blockProfile M x) y * deriv (blockProfile M x) z * K y z) =
      ∑ b : Fin M, ∑ c : Fin M,
        ((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) * blockAvgKernel K M b c := by
    rw [doubleIntegral_eq_sum_prod_iIoc hK hM hg]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hae_bc : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (iIoc M b)).prod (volume.restrict (iIoc M c))),
        deriv (blockProfile M x) p.1 * deriv (blockProfile M x) p.2 * K p.1 p.2 =
          x b * x c * K p.1 p.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hderiv_sub b),
        Measure.quasiMeasurePreserving_snd.ae (hderiv_sub c)] with p hp1 hp2; rw [hp1, hp2]
    have hint_K : Integrable (fun p : ℝ × ℝ ↦ x b * x c * K p.1 p.2)
        ((volume.restrict (iIoc M b)).prod (volume.restrict (iIoc M c))) := by
      have hsub := ((continuous_const.mul hK).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) : IntegrableOn (fun p : ℝ × ℝ ↦ x b * x c * K p.1 p.2)
        (Set.Icc ((b.1 : ℝ) / M) (((b.1 : ℝ) + 1) / M) ×ˢ
          Set.Icc ((c.1 : ℝ) / M) (((c.1 : ℝ) + 1) / M)) (volume.prod volume)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rwa [IntegrableOn, ← Measure.prod_restrict] at hsub
    rw [← Measure.prod_restrict, integral_congr_ae hae_bc, integral_prod _ hint_K]
    dsimp only [iIoc]; simp_rw [integral_const_mul, ← intervalIntegral.integral_of_le
      (iIoc_endpoints_le b), ← intervalIntegral.integral_of_le (iIoc_endpoints_le c)]
    rw [blockAvgKernel]; field_simp [hM_pos.ne']
  rw [landauFunctional_def, discrFunctional, hg1, hI, hK_eq]

private lemma abs_iIoc_prod_kernel_sub_le {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hosc : KernelOsc K M ε)
    {g : ℝ → ℝ} (hg : IsAdmissibleProfile g)
    (hint_dbl : IntegrableOn (fun p : ℝ × ℝ ↦ deriv g p.1 * deriv g p.2 * K p.1 p.2)
      (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) (volume.prod volume)) (b c : Fin M) {xb xc : ℝ}
    (hxb : ∫ t in ((b.1 : ℝ) / M)..(((b.1 : ℝ) + 1) / M), deriv g t = (1 / (M : ℝ)) * xb)
    (hxc : ∫ t in ((c.1 : ℝ) / M)..(((c.1 : ℝ) + 1) / M), deriv g t = (1 / (M : ℝ)) * xc) :
    |∫ p in iIoc M b ×ˢ iIoc M c, deriv g p.1 * deriv g p.2 * K p.1 p.2 ∂(volume.prod volume) -
      ((1 / (M : ℝ)) * xb) * ((1 / (M : ℝ)) * xc) * blockAvgKernel K M b c| ≤
      ((1 / (M : ℝ)) * xb) * ((1 / (M : ℝ)) * xc) * ε := by
  have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM)
  have hint_b := integrableOn_deriv_iIoc hg hM b; have hint_c := integrableOn_deriv_iIoc hg hM c
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ deriv g p.1 * deriv g p.2 * K p.1 p.2)
      (iIoc M b ×ˢ iIoc M c) (volume.prod volume) :=
    hint_dbl.mono_set (Set.prod_mono (iIoc_subset_Ioc hM b) (iIoc_subset_Ioc hM c))
  have hint_const : ∀ a : ℝ, IntegrableOn (fun p : ℝ × ℝ ↦ deriv g p.1 * deriv g p.2 * a)
      (iIoc M b ×ˢ iIoc M c) (volume.prod volume) := fun a ↦ by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact (hint_b.mul_prod hint_c).mul_const a
  have h2 := hint_const (blockAvgKernel K M b c); have h3 := hint_const ε
  have hprod_eq : ∀ a : ℝ, ((1 / (M : ℝ)) * xb) * ((1 / (M : ℝ)) * xc) * a =
      ∫ p in iIoc M b ×ˢ iIoc M c, deriv g p.1 * deriv g p.2 * a ∂(volume.prod volume) :=
    fun a ↦ by
      dsimp only [iIoc]; rw [← hxb, ← hxc, intervalIntegral.integral_of_le (iIoc_endpoints_le b),
        intervalIntegral.integral_of_le (iIoc_endpoints_le c), ← Measure.prod_restrict,
        integral_mul_const, integral_prod_mul (f := deriv g) (g := deriv g)]
  have hnorm_le : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (iIoc M b)).prod (volume.restrict (iIoc M c))),
      |deriv g p.1 * deriv g p.2 * K p.1 p.2 -
        deriv g p.1 * deriv g p.2 * blockAvgKernel K M b c| ≤ deriv g p.1 * deriv g p.2 * ε := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        ((ae_restrict_mem measurableSet_Ioc).and (ae_deriv_mem_iIoc hg hM b)),
      Measure.quasiMeasurePreserving_snd.ae
        ((ae_restrict_mem measurableSet_Ioc).and (ae_deriv_mem_iIoc hg hM c))] with p hp1 hp2
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hp1.2.1 hp2.2.1)]
    have h12 : (1 : ℝ) / (M : ℝ) ≤ 2 / (M : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hM_pos.le
    exact mul_le_mul_of_nonneg_left (abs_kernel_sub_blockAvgKernel_le hK hM hosc
      (Set.Ioc_subset_Icc_self (iIoc_subset_Ioc hM b hp1.1))
      (Set.Ioc_subset_Icc_self (iIoc_subset_Ioc hM c hp2.1))
      (fun y hy ↦ (abs_le.mpr ⟨by linarith [hp1.1.1, hy.2, iIoc_len_eq b],
        by linarith [hp1.1.2, hy.1, iIoc_len_eq b]⟩).trans h12)
      (fun z hz ↦ (abs_le.mpr ⟨by linarith [hp2.1.1, hz.2, iIoc_len_eq c],
        by linarith [hp2.1.2, hz.1, iIoc_len_eq c]⟩).trans h12)) (mul_nonneg hp1.2.1 hp2.2.1)
  rw [hprod_eq (blockAvgKernel K M b c), ← integral_sub h1 h2]
  calc |∫ p in iIoc M b ×ˢ iIoc M c, (deriv g p.1 * deriv g p.2 * K p.1 p.2 -
            deriv g p.1 * deriv g p.2 * blockAvgKernel K M b c) ∂(volume.prod volume)|
      ≤ ∫ p in iIoc M b ×ˢ iIoc M c, |deriv g p.1 * deriv g p.2 * K p.1 p.2 -
            deriv g p.1 * deriv g p.2 * blockAvgKernel K M b c| ∂(volume.prod volume) := by
        simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ p in iIoc M b ×ˢ iIoc M c, deriv g p.1 * deriv g p.2 * ε ∂(volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict] at h1 h2 h3; rw [← Measure.prod_restrict]
        exact integral_mono_ae (h1.sub h2).abs h3 hnorm_le
    _ = ((1 / (M : ℝ)) * xb) * ((1 / (M : ℝ)) * xc) * ε := (hprod_eq ε).symm

private lemma landauFunctional_le_discrFunctional {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {M : ℕ} (hM : 1 ≤ M) (ρ β : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hosc : KernelOsc K M ε) {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) :
    let x : Fin M → ℝ := fun b ↦ (M : ℝ) * (g (((b.1 : ℝ) + 1) / M) - g ((b.1 : ℝ) / M))
    (∀ b, x b ∈ Set.Icc (0 : ℝ) 1) ∧
      landauFunctional K ρ β g ≤ discrFunctional K ρ β M x + |β| * ε := by
  intro x; have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM)
  have hint_01 := hg.intervalIntegrable_deriv
  have hx_int : ∀ b : Fin M,
      ∫ t in ((b.1 : ℝ) / M)..(((b.1 : ℝ) + 1) / M), deriv g t = (1 / (M : ℝ)) * x b := fun b ↦ by
    have hb0 : (b.1 : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast b.2.le)⟩
    have hb1 : ((b.1 : ℝ) + 1) / M ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast b.2)⟩
    have h0b1 : IntervalIntegrable (deriv g) volume 0 (((b.1 : ℝ) + 1) / M) :=
      hint_01.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hb1.1]
                           exact Set.Icc_subset_Icc_right hb1.2)
    have h0b0 : IntervalIntegrable (deriv g) volume 0 ((b.1 : ℝ) / M) :=
      hint_01.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hb0.1]
                           exact Set.Icc_subset_Icc_right hb0.2)
    have heq := intervalIntegral.integral_interval_sub_left h0b1 h0b0
    rw [hg.integral_deriv_eq hb1, hg.integral_deriv_eq hb0] at heq; rw [← heq]
    dsimp only [x]; field_simp [hM_pos.ne']
  have hx_mem : ∀ b : Fin M, x b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦ by
    have hlow : 0 ≤ ∫ t in ((b.1 : ℝ) / M)..(((b.1 : ℝ) + 1) / M), deriv g t := by
      rw [intervalIntegral.integral_of_le (iIoc_endpoints_le b)]
      exact integral_nonneg_of_ae ((ae_deriv_mem_iIoc hg hM b).mono fun _ ht ↦ ht.1)
    have hhigh : ∫ t in ((b.1 : ℝ) / M)..(((b.1 : ℝ) + 1) / M), deriv g t ≤ 1 / (M : ℝ) := by
      rw [intervalIntegral.integral_of_le (iIoc_endpoints_le b)]
      exact (integral_mono_ae (integrableOn_deriv_iIoc hg hM b)
        (integrableOn_const (hs := by rw [iIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        ((ae_deriv_mem_iIoc hg hM b).mono fun _ ht ↦ ht.2)).trans_eq
        ((setIntegral_iIoc_const b 1).trans (mul_one _))
    rw [hx_int b] at hlow hhigh
    have h1 : (M : ℝ) * ((1 / (M : ℝ)) * x b) ≤ (M : ℝ) * (1 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hhigh hM_pos.le
    field_simp [hM_pos.ne'] at h1; exact ⟨nonneg_of_mul_nonneg_right hlow (by positivity), h1⟩
  refine ⟨hx_mem, ?_⟩
  have hg1 : g 1 = ∑ b : Fin M, (1 / (M : ℝ)) * x b := by
    have htele : ∑ b : Fin M, (g (((b.1 : ℝ) + 1) / M) - g ((b.1 : ℝ) / M)) = g 1 - g 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ g (((k : ℝ) + 1) / M) - g ((k : ℝ) / M)) M]
      simpa [Nat.cast_zero, zero_div, div_self hM_pos.ne'] using
        Finset.sum_range_sub (fun k : ℕ ↦ g ((k : ℝ) / M)) M
    calc g 1 = g 1 - g 0 := by rw [hg.zero_val, sub_zero]
      _ = ∑ b : Fin M, (g (((b.1 : ℝ) + 1) / M) - g ((b.1 : ℝ) / M)) := htele.symm
      _ = ∑ b : Fin M, (1 / (M : ℝ)) * x b := Finset.sum_congr rfl fun b _ ↦ by
          dsimp only [x]; field_simp [hM_pos.ne']
  have hI_jensen : ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b) ≤
      ∫ t in (0 : ℝ)..1, ouEntropy (deriv g t) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_Ioc_split hM (integrableOn_ouEntropy_deriv hg)]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hvol_ne0 : volume (iIoc M b) ≠ 0 := by
      rw [iIoc, Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero, not_le, iIoc_len_eq]
      exact one_div_pos.mpr hM_pos
    have hvol_real : (volume.real (iIoc M b))⁻¹ = M := by
      rw [Measure.real, iIoc, Real.volume_Ioc, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (iIoc_endpoints_le b)), iIoc_len_eq]; field_simp [hM_pos.ne']
    have hj := ouEntropy_convexOn.map_set_average_le ouEntropy_continuous.continuousOn
      isClosed_Icc hvol_ne0 (by rw [iIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (ae_deriv_mem_iIoc hg hM b) (integrableOn_deriv_iIoc hg hM b)
      ((integrableOn_ouEntropy_deriv hg).mono_set (iIoc_subset_Ioc hM b))
    rw [show ⨍ t in iIoc M b, deriv g t ∂volume = x b by
        rw [setAverage_eq, hvol_real, smul_eq_mul]; dsimp only [iIoc]
        rw [← intervalIntegral.integral_of_le (iIoc_endpoints_le b), hx_int b]
        field_simp [hM_pos.ne'],
      show ⨍ t in iIoc M b, ouEntropy (deriv g t) ∂volume =
        (M : ℝ) * ∫ t in iIoc M b, ouEntropy (deriv g t) by
        rw [setAverage_eq, hvol_real, smul_eq_mul]] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    field_simp [hM_pos.ne'] at hmul ⊢; exact hmul
  have hint_dbl := integrableOn_double_kernel hK hg hg
  let K_int := ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z
  let K_sum := ∑ b : Fin M, ∑ c : Fin M,
    ((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) * blockAvgKernel K M b c
  have hK_err : |K_int - K_sum| ≤ ε := by
    rw [show K_int = ∑ b : Fin M, ∑ c : Fin M, ∫ p in iIoc M b ×ˢ iIoc M c,
        deriv g p.1 * deriv g p.2 * K p.1 p.2 ∂(volume.prod volume) from
      doubleIntegral_eq_sum_prod_iIoc hK hM hg, ← Finset.sum_sub_distrib]
    calc |∑ b : Fin M, ((∑ c : Fin M, ∫ p in iIoc M b ×ˢ iIoc M c, deriv g p.1 * deriv g p.2 *
              K p.1 p.2 ∂(volume.prod volume)) - ∑ c : Fin M, ((1 / (M : ℝ)) * x b) *
              ((1 / (M : ℝ)) * x c) * blockAvgKernel K M b c)|
        ≤ ∑ b : Fin M, ∑ c : Fin M, |∫ p in iIoc M b ×ˢ iIoc M c, deriv g p.1 * deriv g p.2 *
            K p.1 p.2 ∂(volume.prod volume) - ((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) *
            blockAvgKernel K M b c| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ by
            rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ b : Fin M, ∑ c : Fin M, ((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) * ε :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
            abs_iIoc_prod_kernel_sub_le hK hM hosc hg hint_dbl b c (hx_int b) (hx_int c)
      _ = (g 1) ^ 2 * ε := by
          rw [hg1, sq, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 1 * ε := by
          have hg1_mem := hg.mapsTo 1 (by simp)
          have hg1_sq : (g 1) ^ 2 ≤ 1 := by nlinarith [hg1_mem.1, hg1_mem.2]
          gcongr
      _ = ε := one_mul _
  have hK_le : β * K_int ≤ β * K_sum + |β| * ε := by
    have h1 : β * (K_int - K_sum) ≤ |β| * ε := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hK_err (abs_nonneg _))
    rw [mul_sub] at h1; linarith
  rw [landauFunctional_def, discrFunctional, hg1]; dsimp only [K_int, K_sum] at hK_le; linarith

private lemma discrFunctional_sub_le {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {M : ℕ} (hM : 1 ≤ M) (ρ β : ℝ)
    {B : ℝ} (hB : KernelBound K B)
    {x y : Fin M → ℝ} (hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ b, y b ∈ Set.Icc (0 : ℝ) 1)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hxy : ∀ b, |x b - y b| ≤ δ)
    (hent : ∀ b, |ouEntropy (x b) - ouEntropy (y b)| ≤ η) :
    discrFunctional K ρ β M x - discrFunctional K ρ β M y ≤
      (|Real.log ρ| + 2 * |β| * B) * δ + η := by
  have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM)
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp) 0 (by simp))
  have hsum_abs : ∀ (f : Fin M → ℝ) (m : ℝ), (∀ b, |f b| ≤ m) →
      |∑ b : Fin M, (1 / (M : ℝ)) * f b| ≤ m := fun f m hf ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b : Fin M, |(1 / (M : ℝ)) * f b|
        ≤ ∑ _b : Fin M, (1 / (M : ℝ)) * m := Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hf b) (by positivity)
      _ = m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM_pos.ne']
  have h1 : |Real.log ρ * (∑ b : Fin M, (1 / (M : ℝ)) * x b) -
      Real.log ρ * (∑ b : Fin M, (1 / (M : ℝ)) * y b)| ≤ |Real.log ρ| * δ := by
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hsum_abs (fun b ↦ x b - y b) δ hxy) (abs_nonneg _)
  let qx := ∑ b : Fin M, ∑ c : Fin M,
    ((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) * blockAvgKernel K M b c
  let qy := ∑ b : Fin M, ∑ c : Fin M,
    ((1 / (M : ℝ)) * y b) * ((1 / (M : ℝ)) * y c) * blockAvgKernel K M b c
  have h2 : |β * qx - β * qy| ≤ 2 * |β| * B * δ := by
    rw [← mul_sub, abs_mul]
    have hsum : |qx - qy| ≤ 2 * B * δ := by
      dsimp only [qx, qy]; rw [← Finset.sum_sub_distrib]
      calc |∑ b : Fin M, ((∑ c : Fin M, ((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) *
              blockAvgKernel K M b c) - ∑ c : Fin M, ((1 / (M : ℝ)) * y b) *
              ((1 / (M : ℝ)) * y c) * blockAvgKernel K M b c)|
          ≤ ∑ b : Fin M, ∑ c : Fin M,
              |((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) * blockAvgKernel K M b c -
                ((1 / (M : ℝ)) * y b) * ((1 / (M : ℝ)) * y c) * blockAvgKernel K M b c| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
              rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _b : Fin M, ∑ _c : Fin M, (1 / (M : ℝ)) * (1 / (M : ℝ)) * (2 * δ * B) :=
            Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦ by
              have h12 : |(x b - y b) * x c + y b * (x c - y c)| ≤ 2 * δ := by
                have hxc : |x c| ≤ 1 := by rw [abs_of_nonneg (hx c).1]; exact (hx c).2
                have hyb : |y b| ≤ 1 := by rw [abs_of_nonneg (hy b).1]; exact (hy b).2
                calc |(x b - y b) * x c + y b * (x c - y c)|
                    ≤ |x b - y b| * |x c| + |y b| * |x c - y c| := by
                      simpa [abs_mul] using abs_add_le ((x b - y b) * x c) (y b * (x c - y c))
                  _ ≤ δ * 1 + 1 * δ := add_le_add (mul_le_mul (hxy b) hxc (abs_nonneg _) hδ)
                      (mul_le_mul hyb (hxy c) (abs_nonneg _) zero_le_one)
                  _ = 2 * δ := by ring
              rw [show ((1 / (M : ℝ)) * x b) * ((1 / (M : ℝ)) * x c) * blockAvgKernel K M b c -
                  ((1 / (M : ℝ)) * y b) * ((1 / (M : ℝ)) * y c) * blockAvgKernel K M b c =
                  (1 / (M : ℝ)) * (1 / (M : ℝ)) * ((x b - y b) * x c + y b * (x c - y c)) *
                  blockAvgKernel K M b c by ring, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M)]
              have hKbd := blockAvgKernel_abs_le hK hM hB b c
              exact (by gcongr : _ ≤ (1 / (M : ℝ)) * (1 / (M : ℝ)) * (2 * δ) * B).trans_eq
                (by ring)
        _ = 2 * B * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hM_pos.ne']
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
  have h3 : |∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b) -
      ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (y b)| ≤ η := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
    exact hsum_abs (fun b ↦ ouEntropy (x b) - ouEntropy (y b)) η hent
  rw [discrFunctional, discrFunctional]; dsimp only [qx, qy] at h2
  linarith [le_abs_self (Real.log ρ * (∑ b : Fin M, (1 / (M : ℝ)) * x b) -
      Real.log ρ * (∑ b : Fin M, (1 / (M : ℝ)) * y b)), le_abs_self (β * qx - β * qy),
    neg_le_abs (∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b) -
      ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (y b))]

end ProfilesAndJensen

section AsymptoticsAndMain

private abbrev GridCovBound (K : ℝ → ℝ → ℝ) (β : ℝ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, ℝ≥0 → Ω n → ℝ) (τ : ℕ → ℝ≥0) (C : ℕ → ℝ) : Prop :=
  ∀ n ≥ 1, ∀ i j : ℕ, i < n → j < n →
    |cov[Z n ((i : ℝ≥0) * τ n), Z n ((j : ℝ≥0) * τ n); P n] -
      (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n)| ≤ C n / (n : ℝ)
private noncomputable abbrev ouLogMoment (ρ : ℝ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, ℝ≥0 → Ω n → ℝ) (τ : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * Real.log (∫ ω, ouGrowthProcess ρ (Z n) (P n) (τ n) n ω ∂(P n))
private abbrev KernelLimitHyp (K : ℝ → ℝ → ℝ) (ρ β : ℝ) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (Z : ∀ n, ℝ≥0 → Ω n → ℝ)
    (τ : ℕ → ℝ≥0) (C : ℕ → ℝ) : Prop :=
  Continuous (Function.uncurry K) ∧ (∀ y z, K y z = K z y) ∧ 0 < ρ ∧
    (∀ n ≥ 1, IsGaussianProcess (Z n) (P n)) ∧ (∀ n ≥ 1, ∀ s, (P n)[Z n s] = 0) ∧
    Tendsto C atTop (nhds 0) ∧ GridCovBound K β P Z τ C

private lemma tendsto_log_add_one_div :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
  have hlog_x : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun _ ↦ by simp
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    hlog_x.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat
    rw [add_zero] at h; exact h.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
      field_simp [(by positivity : (n : ℝ) ≠ 0)])
  simpa using (h1.mul h2).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)])
private lemma tendsto_poly_log_div (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ (a * Real.log ((n : ℝ) + 1) + b) / (n : ℝ)) atTop (nhds 0) := by
  have hsum := ((tendsto_const_nhds (x := a)).mul tendsto_log_add_one_div).add
    ((tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop)
  rw [mul_zero, zero_add] at hsum
  exact hsum.congr' ((eventually_ge_atTop 1).mono fun _ _ ↦ by ring)
private lemma tendsto_inv_div_nat {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun n : ℕ ↦ 1 / ((n / M : ℕ) : ℝ)) atTop (nhds 0) := by
  refine tendsto_const_nhds.div_atTop ?_; rw [tendsto_atTop]; intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (max A 0); rw [eventually_atTop]
  refine ⟨M * N, fun n hn ↦ ((le_max_left A 0).trans hN.le).trans ?_⟩
  exact_mod_cast (Nat.le_div_iff_mul_le hM).mpr (by simpa [mul_comm] using hn)

private lemma neg_mul_sum_ouEntropy {M : ℕ} (a : ℝ) (x : Fin M → ℝ) :
    -a * ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b) =
      a * ∑ b : Fin M, (1 / (M : ℝ)) * (-ouEntropy (x b)) := by
  rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg (a * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
private lemma sum_mul_binEntropy_eq {M : ℕ} (hM : 1 ≤ M) (q : ℕ) (x : Fin M → ℝ) :
    ∑ b : Fin M, (q : ℝ) * Real.binEntropy (x b) =
      -((M : ℝ) * q) * ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b) := by
  have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM); rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ouEntropy_apply]; field_simp [hM_pos.ne']
private lemma sum_mul_binEntropy_le {M : ℕ} (hM : 1 ≤ M) (n : ℕ) {x : Fin M → ℝ}
    (hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1) :
    ∑ b : Fin M, ((n / M : ℕ) : ℝ) * Real.binEntropy (x b) ≤
      -((n : ℝ) * ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b)) := by
  rw [sum_mul_binEntropy_eq hM (n / M) x, neg_mul_sum_ouEntropy, ← neg_mul, neg_mul_sum_ouEntropy]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le n M)
    (Finset.sum_nonneg fun b _ ↦ mul_nonneg (by positivity)
      (by rw [ouEntropy_apply, neg_neg]; exact Real.binEntropy_nonneg (hx b).1 (hx b).2))
private lemma sum_mul_binEntropy_ge {M : ℕ} (hM : 1 ≤ M) (n : ℕ) {x : Fin M → ℝ}
    (hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1) :
    -((M : ℝ) * Real.log 2) - (n : ℝ) * ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b) ≤
      ∑ b : Fin M, ((n / M : ℕ) : ℝ) * Real.binEntropy (x b) := by
  have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM)
  have h2 : -((n : ℝ) * ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b)) =
      (n : ℝ) * ∑ b : Fin M, (1 / (M : ℝ)) * (-ouEntropy (x b)) := by
    rw [← neg_mul, neg_mul_sum_ouEntropy]
  rw [sum_mul_binEntropy_eq hM (n / M) x, neg_mul_sum_ouEntropy, sub_eq_add_neg, h2]
  have hsum_ent : ∑ b : Fin M, (1 / (M : ℝ)) * (-ouEntropy (x b)) ≤ Real.log 2 := by
    calc ∑ b : Fin M, (1 / (M : ℝ)) * (-ouEntropy (x b))
        ≤ ∑ _b : Fin M, (1 / (M : ℝ)) * Real.log 2 := Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (by linarith [ouEntropy_ge_neg_log_two (x b)]) (by positivity)
      _ = Real.log 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM_pos.ne']
  have hsum_nn : 0 ≤ ∑ b : Fin M, (1 / (M : ℝ)) * (-ouEntropy (x b)) := Finset.sum_nonneg
    fun b _ ↦ mul_nonneg (by positivity)
      (by rw [ouEntropy_apply, neg_neg]; exact Real.binEntropy_nonneg (hx b).1 (hx b).2)
  have hdiv_mod : (n : ℝ) - (M : ℝ) * ((n / M : ℕ) : ℝ) = ((n % M : ℕ) : ℝ) := by
    have hcast : (M : ℝ) * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) = n :=
      (by exact_mod_cast Nat.div_add_mod n M); linarith
  have hr_mul : ((n : ℝ) - (M : ℝ) * ((n / M : ℕ) : ℝ)) *
      ∑ b : Fin M, (1 / (M : ℝ)) * (-ouEntropy (x b)) ≤ (M : ℝ) * Real.log 2 :=
    hdiv_mod ▸ mul_le_mul (by exact_mod_cast (Nat.mod_lt n hM).le) hsum_ent hsum_nn hM_pos.le
  linarith

private lemma card_countFiber_le_exp {M n : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ n / M) {k : Fin M → ℕ}
    (hk : ∀ b, k b ≤ n / M) {kr : ℕ} (hkr : kr ≤ n % M) :
    ((countFiber M n k kr).card : ℝ) ≤ (2 : ℝ) ^ M * Real.exp
      (-((n : ℝ) * ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy ((k b : ℝ) / (n / M : ℕ)))) := by
  have hq_pos : (0 : ℝ) < (n / M : ℕ) := (by exact_mod_cast hq)
  let x : Fin M → ℝ := fun b ↦ (k b : ℝ) / (n / M : ℕ)
  have hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦
    ⟨by positivity, (div_le_one hq_pos).mpr (by exact_mod_cast hk b)⟩
  rw [card_countFiber M n k kr, Nat.cast_mul, Nat.cast_prod]
  have hprod : (∏ b : Fin M, ((n / M).choose (k b) : ℝ)) ≤
      ∏ b : Fin M, Real.exp (((n / M : ℕ) : ℝ) * Real.binEntropy (x b)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun b _ ↦
      Real.choose_le_exp_mul_binEntropy hq (hk b)
  have hrem : ((n % M).choose kr : ℝ) ≤ (2 : ℝ) ^ M := by
    have h1 : (n % M).choose kr ≤ 2 ^ (n % M) := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr))).trans_eq (Nat.sum_range_choose _)
    exact_mod_cast h1.trans (Nat.pow_le_pow_right (by omega) (Nat.mod_lt n hM).le)
  exact (mul_le_mul hprod hrem (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans
    (by rw [← Real.exp_sum, mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sum_mul_binEntropy_le hM n hx))
          (by positivity))

private lemma card_countFiber_zero_ge_exp {M n : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ n / M) {k : Fin M → ℕ}
    (hk : ∀ b, k b ≤ n / M) : (((n : ℝ) + 1) ^ M)⁻¹ * Real.exp (-((M : ℝ) * Real.log 2) -
      (n : ℝ) * ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy ((k b : ℝ) / (n / M : ℕ))) ≤
      ((countFiber M n k 0).card : ℝ) := by
  have hq_pos : (0 : ℝ) < (n / M : ℕ) := (by exact_mod_cast hq)
  let x : Fin M → ℝ := fun b ↦ (k b : ℝ) / (n / M : ℕ)
  have hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦
    ⟨by positivity, (div_le_one hq_pos).mpr (by exact_mod_cast hk b)⟩
  rw [card_countFiber M n k 0, Nat.choose_zero_right, mul_one, Nat.cast_prod]
  have hprod : (∏ b : Fin M, Real.exp (((n / M : ℕ) : ℝ) * Real.binEntropy (x b)) /
        (((n / M : ℕ) : ℝ) + 1)) ≤ ∏ b : Fin M, ((n / M).choose (k b) : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun b _ ↦
      Real.exp_mul_binEntropy_div_le_choose hq (hk b)
  have hden : (∏ _b : Fin M, (((n / M : ℕ) : ℝ) + 1)) ≤ ((n : ℝ) + 1) ^ M := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n M) 1) M
  calc (((n : ℝ) + 1) ^ M)⁻¹ * Real.exp (-((M : ℝ) * Real.log 2) -
          (n : ℝ) * ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b))
      ≤ (∏ _b : Fin M, (((n / M : ℕ) : ℝ) + 1))⁻¹ *
          Real.exp (∑ b : Fin M, ((n / M : ℕ) : ℝ) * Real.binEntropy (x b)) :=
        mul_le_mul (inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) hden)
          (Real.exp_le_exp.mpr (sum_mul_binEntropy_ge hM n hx))
          (Real.exp_pos _).le (by positivity)
    _ = ∏ b : Fin M, Real.exp (((n / M : ℕ) : ℝ) * Real.binEntropy (x b)) /
          (((n / M : ℕ) : ℝ) + 1) := by
        rw [Real.exp_sum]
        simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    _ ≤ ∏ b : Fin M, ((n / M).choose (k b) : ℝ) := hprod

private lemma rpow_sum_eq_exp_log {ρ : ℝ} (hρ : 0 < ρ) {M : ℕ} (k : Fin M → ℕ) :
    ρ ^ (∑ b : Fin M, k b) = Real.exp (Real.log ρ * ∑ b : Fin M, (k b : ℝ)) := by
  rw [Real.exp_mul, Real.exp_log hρ,
    ← show ((∑ b : Fin M, k b : ℕ) : ℝ) = ∑ b : Fin M, (k b : ℝ) by push_cast; rfl,
    Real.rpow_natCast]

private lemma lyapunovSup_upper_eventually {K : ℝ → ℝ → ℝ} {ρ β : ℝ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {Z : ∀ n, ℝ≥0 → Ω n → ℝ}
    {τ : ℕ → ℝ≥0} {C : ℕ → ℝ} (hyp : KernelLimitHyp K ρ β P Z τ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ouLogMoment ρ P Z τ n ≤ lyapunovSup K ρ β + (|β| + 1) * ε := by
  obtain ⟨hK, hK_symm, hρ, hZ, hmean, hC, hcov⟩ := hyp
  obtain ⟨B, _, hB⟩ := exists_kernel_bound hK
  obtain ⟨M, hM, hosc⟩ := exists_block_partition_mesh hK hε
  let D : ℝ := (4 * (M : ℝ) + 1) * |β| * B + (M : ℝ) * |Real.log ρ|
  let R : ℝ := (2 : ℝ) ^ M * (max ρ 1) ^ M * Real.exp D
  have herr_lim : Tendsto (fun n : ℕ ↦ ((M + 1 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log R) /
      (n : ℝ) + C n) atTop (nhds 0) := by
    simpa using (tendsto_poly_log_div (M + 1 : ℝ) (Real.log R)).add hC
  filter_upwards [eventually_ge_atTop (M ^ 2), herr_lim.eventually (eventually_le_nhds hε)] with
    n hMn herr_le
  have hn1 : 1 ≤ n := (by nlinarith : 1 ≤ M ^ 2).trans hMn
  have hn_pos : (0 : ℝ) < n := (by exact_mod_cast hn1)
  have hq_ge : M ≤ n / M := (Nat.le_div_iff_mul_le hM).mpr (by simpa [sq] using hMn)
  have hq_pos : (0 : ℝ) < (n / M : ℕ) := (by exact_mod_cast hM.trans hq_ge)
  have htuple_le : ∀ p ∈ countTuples M n,
      (∑ u ∈ countFiber M n p.1 p.2, ρ ^ u.card * Real.exp (∑ i ∈ u, ∑ j ∈ u with i < j,
        cov[Z n ((i : ℝ≥0) * τ n), Z n ((j : ℝ≥0) * τ n); P n])) ≤
      R * Real.exp ((n : ℝ) * (lyapunovSup K ρ β + |β| * ε + C n)) := by
    rintro ⟨k, kr⟩ hp
    have hk_le : ∀ b, k b ≤ n / M := fun b ↦ Nat.lt_succ_iff.mp
      (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1) b))
    have hkr_le_mod : kr ≤ n % M :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    let x : Fin M → ℝ := fun b ↦ (k b : ℝ) / (n / M : ℕ)
    have hx_mem : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦
      ⟨by positivity, (div_le_one hq_pos).mpr (by exact_mod_cast hk_le b)⟩
    have hL_le : discrFunctional K ρ β M x ≤ lyapunovSup K ρ β := by
      rw [← landauFunctional_blockProfile hK hM ρ β hx_mem, lyapunovSup_def]
      exact le_csSup (bddAbove_landauFunctional_image hK ρ β)
        ⟨blockProfile M x, (blockProfile_isAdmissible hM hx_mem).1, rfl⟩
    let S_ent := ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (x b)
    have hterm_le : ∀ u ∈ countFiber M n k kr, ρ ^ u.card * Real.exp (∑ i ∈ u,
          ∑ j ∈ u with i < j, cov[Z n ((i : ℝ≥0) * τ n), Z n ((j : ℝ≥0) * τ n); P n]) ≤
        (max ρ 1) ^ M * Real.exp (D + (n : ℝ) * |β| * ε + (n : ℝ) * C n +
          (n : ℝ) * (discrFunctional K ρ β M x + S_ent)) := fun u hu ↦ by
      have hρ_pow : ρ ^ u.card ≤
          (max ρ 1) ^ M * Real.exp (Real.log ρ * ∑ b : Fin M, (k b : ℝ)) := by
        rw [card_eq_of_mem_countFiber hu, pow_add, rpow_sum_eq_exp_log hρ, mul_comm _ (ρ ^ kr)]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hρ.le (le_max_left _ _) kr).trans
          (pow_le_pow_right₀ (le_max_right _ _) (hkr_le_mod.trans (Nat.mod_lt n hM).le)))
          (by positivity)
      have hsub_u := (le_abs_self _).trans (discrete_exp_approx hK hK_symm hB hM hosc hMn
        (ρ := ρ) (hcov n hn1) hk_le (hkr_le_mod.trans (Nat.mod_lt n hM).le) hu)
      calc ρ ^ u.card * Real.exp _
          ≤ ((max ρ 1) ^ M * Real.exp (Real.log ρ * ∑ b : Fin M, (k b : ℝ))) * Real.exp _ :=
            mul_le_mul_of_nonneg_right hρ_pow (Real.exp_pos _).le
        _ = (max ρ 1) ^ M * Real.exp (Real.log ρ * ∑ b : Fin M, (k b : ℝ) + ∑ i ∈ u,
              ∑ j ∈ u with i < j, cov[Z n ((i : ℝ≥0) * τ n), Z n ((j : ℝ≥0) * τ n); P n]) := by
            rw [mul_assoc, Real.exp_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by dsimp only [D, x]; linarith)) (by positivity)
    calc ∑ u ∈ countFiber M n k kr, _
        ≤ ((countFiber M n k kr).card : ℝ) * ((max ρ 1) ^ M * Real.exp (D + (n : ℝ) * |β| * ε +
            (n : ℝ) * C n + (n : ℝ) * (discrFunctional K ρ β M x + S_ent))) :=
          (Finset.sum_le_sum hterm_le).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((2 : ℝ) ^ M * Real.exp (-((n : ℝ) * S_ent))) * ((max ρ 1) ^ M * Real.exp (D +
            (n : ℝ) * |β| * ε + (n : ℝ) * C n + (n : ℝ) * (discrFunctional K ρ β M x + S_ent))) :=
          mul_le_mul_of_nonneg_right
            (card_countFiber_le_exp hM (hM.trans hq_ge) hk_le hkr_le_mod) (by positivity)
      _ = R * Real.exp ((n : ℝ) * (discrFunctional K ρ β M x + |β| * ε + C n)) := by
          dsimp only [R]; rw [mul_mul_mul_comm, ← Real.exp_add, show -((n : ℝ) * S_ent) +
              (D + (n : ℝ) * |β| * ε + (n : ℝ) * C n + (n : ℝ) * (discrFunctional K ρ β M x +
                S_ent)) = D + (n : ℝ) * (discrFunctional K ρ β M x + |β| * ε + C n) by ring,
            Real.exp_add]; ring
      _ ≤ R * Real.exp ((n : ℝ) * (lyapunovSup K ρ β + |β| * ε + C n)) := by gcongr
  have hMn_pos : 0 < ∫ ω, ouGrowthProcess ρ (Z n) (P n) (τ n) n ω ∂(P n) := lt_of_lt_of_le
    zero_lt_one (integral_ouGrowthProcess_ge_one (hZ n hn1) (hmean n hn1) hρ (τ n) n)
  have hMn_le : ∫ ω, ouGrowthProcess ρ (Z n) (P n) (τ n) n ω ∂(P n) ≤
      ((n : ℝ) + 1) ^ (M + 1) * R * Real.exp ((n : ℝ) * (lyapunovSup K ρ β + |β| * ε + C n)) := by
    rw [integral_ouGrowthProcess_eq_powerset (hZ n hn1) (hmean n hn1) ρ (τ n) n,
      sum_powerset_eq_sum_countFiber M n]
    exact ((Finset.sum_le_sum htuple_le).trans (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right (card_countTuples_le M n) (by positivity)).trans_eq (by ring))
  have hlog_le := Real.log_le_log hMn_pos hMn_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog_le
  have hdiv := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [show (1 / (n : ℝ)) * (↑(M + 1) * Real.log ((n : ℝ) + 1) + Real.log R +
      (n : ℝ) * (lyapunovSup K ρ β + |β| * ε + C n)) = ((M + 1 : ℝ) * Real.log ((n : ℝ) + 1) +
        Real.log R) / (n : ℝ) + C n + (lyapunovSup K ρ β + |β| * ε) by
    rw [Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne']; ring] at hdiv
  dsimp only [ouLogMoment]; linarith

private lemma lyapunovSup_lower_eventually {K : ℝ → ℝ → ℝ} {ρ β : ℝ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {Z : ∀ n, ℝ≥0 → Ω n → ℝ}
    {τ : ℕ → ℝ≥0} {C : ℕ → ℝ} (hyp : KernelLimitHyp K ρ β P Z τ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, lyapunovSup K ρ β - (2 * |β| + 4) * ε ≤ ouLogMoment ρ P Z τ n := by
  obtain ⟨hK, hK_symm, hρ, hZ, hmean, hC, hcov⟩ := hyp
  have hne : (landauFunctional K ρ β '' {g | IsAdmissibleProfile g}).Nonempty :=
    ⟨landauFunctional K ρ β (fun t ↦ 0 * t),
      ⟨fun t ↦ 0 * t, isAdmissibleProfile_const_mul (by simp), rfl⟩⟩
  obtain ⟨v, ⟨g, hg, rfl⟩, hv_lt⟩ := exists_lt_of_lt_csSup hne
    (show lyapunovSup K ρ β - ε < sSup (landauFunctional K ρ β '' {g | IsAdmissibleProfile g})
      by rw [← lyapunovSup_def]; exact sub_lt_self _ hε)
  obtain ⟨B, _, hB⟩ := exists_kernel_bound hK
  obtain ⟨M, hM, hosc⟩ := exists_block_partition_mesh hK hε
  obtain ⟨hx_mem, hg_le⟩ := landauFunctional_le_discrFunctional hK hM ρ β hε.le hosc hg
  let x : Fin M → ℝ := fun b ↦ (M : ℝ) * (g (((b.1 : ℝ) + 1) / M) - g ((b.1 : ℝ) / M))
  obtain ⟨δ_I, hδ_I_pos, hδ_I⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ouEntropy_continuous.continuousOn) ε hε
  let D : ℝ := (4 * (M : ℝ) + 1) * |β| * B + (M : ℝ) * |Real.log ρ|
  let D' : ℝ := D + (M : ℝ) * Real.log 2; have hinv_lim := tendsto_inv_div_nat hM
  have herr_lim : Tendsto (fun n : ℕ ↦
      ((|Real.log ρ| + 2 * |β| * B) * (1 / ((n / M : ℕ) : ℝ)) + |β| * ε + C n) +
        ((M : ℝ) * Real.log ((n : ℝ) + 1) + D') / (n : ℝ)) atTop (nhds (|β| * ε)) := by
    simpa using ((((tendsto_const_nhds (x := |Real.log ρ| + 2 * |β| * B)).mul hinv_lim).add
      (tendsto_const_nhds (x := |β| * ε))).add hC).add (tendsto_poly_log_div (M : ℝ) D')
  have herr_ev : ∀ᶠ n : ℕ in atTop,
      ((|Real.log ρ| + 2 * |β| * B) * (1 / ((n / M : ℕ) : ℝ)) + |β| * ε + C n) +
        ((M : ℝ) * Real.log ((n : ℝ) + 1) + D') / (n : ℝ) ≤ (|β| + 1) * ε :=
    (herr_lim.eventually (eventually_lt_nhds (by linarith))).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop (M ^ 2),
    hinv_lim.eventually (eventually_lt_nhds hδ_I_pos), herr_ev] with n hMn hq_δ herr_le
  have hn1 : 1 ≤ n := (by nlinarith : 1 ≤ M ^ 2).trans hMn
  have hn_pos : (0 : ℝ) < n := (by exact_mod_cast hn1)
  have hq_ge : M ≤ n / M := (Nat.le_div_iff_mul_le hM).mpr (by simpa [sq] using hMn)
  have hq_pos : (0 : ℝ) < (n / M : ℕ) := (by exact_mod_cast hM.trans hq_ge)
  let k : Fin M → ℕ := fun b ↦ min (n / M) (Nat.floor (((n / M : ℕ) : ℝ) * x b))
  have hk_eq : ∀ b, k b = Nat.floor (((n / M : ℕ) : ℝ) * x b) := fun b ↦
    min_eq_right (Nat.floor_le_of_le (mul_le_of_le_one_right hq_pos.le (hx_mem b).2))
  let xk : Fin M → ℝ := fun b ↦ (k b : ℝ) / (n / M : ℕ)
  have hxk_mem : ∀ b, xk b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦
    ⟨by positivity, (div_le_one hq_pos).mpr (by exact_mod_cast min_le_left (n / M) _)⟩
  have hdist_x : ∀ b, |x b - xk b| ≤ 1 / ((n / M : ℕ) : ℝ) := fun b ↦ by
    have hlo : ((n / M : ℕ) : ℝ) * x b - 1 < (k b : ℝ) := hk_eq b ▸ Nat.sub_one_lt_floor _
    have hhi : (k b : ℝ) ≤ ((n / M : ℕ) : ℝ) * x b :=
      hk_eq b ▸ Nat.floor_le (mul_nonneg hq_pos.le (hx_mem b).1)
    have hdiff_mul : |((n / M : ℕ) : ℝ) * (x b - xk b)| ≤ 1 := by
      rw [show ((n / M : ℕ) : ℝ) * (x b - xk b) = ((n / M : ℕ) : ℝ) * x b - (k b : ℝ) by
        dsimp only [xk]; field_simp [hq_pos.ne'], abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hq_pos] at hdiff_mul
    exact (by field_simp [hq_pos.ne'] : |x b - xk b| = (((n / M : ℕ) : ℝ) * |x b - xk b|) /
      ((n / M : ℕ) : ℝ)).symm ▸ div_le_div_of_nonneg_right hdiff_mul hq_pos.le
  have hent_diff : ∀ b, |ouEntropy (x b) - ouEntropy (xk b)| ≤ ε := fun b ↦ by
    have hle := (hδ_I (x b) (hx_mem b) (xk b) (hxk_mem b)
      (by rw [Real.dist_eq]; exact (hdist_x b).trans_lt hq_δ)).le; rwa [Real.dist_eq] at hle
  have hdiscr_diff := discrFunctional_sub_le hK hM ρ β hB hx_mem hxk_mem (by positivity)
    hdist_x hent_diff
  let S_ent := ∑ b : Fin M, (1 / (M : ℝ)) * ouEntropy (xk b)
  have hterm_ge : ∀ u ∈ countFiber M n k 0,
      Real.exp (-D + (n : ℝ) * (discrFunctional K ρ β M xk + S_ent) -
        (n : ℝ) * |β| * ε - (n : ℝ) * C n) ≤ ρ ^ u.card * Real.exp (∑ i ∈ u, ∑ j ∈ u with i < j,
          cov[Z n ((i : ℝ≥0) * τ n), Z n ((j : ℝ≥0) * τ n); P n]) := fun u hu ↦ by
    have hρ_pow : ρ ^ u.card = Real.exp (Real.log ρ * ∑ b : Fin M, (k b : ℝ)) := by
      rw [card_eq_of_mem_countFiber hu, add_zero, rpow_sum_eq_exp_log hρ]
    have hlow_u := (abs_le.mp (discrete_exp_approx hK hK_symm hB hM hosc hMn
      (ρ := ρ) (hcov n hn1) (fun _ ↦ min_le_left _ _) (Nat.zero_le M) hu)).1
    rw [hρ_pow, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [D, xk]; linarith)
  have hMn_ge : (((n : ℝ) + 1) ^ M)⁻¹ *
        Real.exp (-D' + (n : ℝ) * (discrFunctional K ρ β M xk - |β| * ε - C n)) ≤
      ∫ ω, ouGrowthProcess ρ (Z n) (P n) (τ n) n ω ∂(P n) := by
    calc (((n : ℝ) + 1) ^ M)⁻¹ *
          Real.exp (-D' + (n : ℝ) * (discrFunctional K ρ β M xk - |β| * ε - C n))
        = ((((n : ℝ) + 1) ^ M)⁻¹ * Real.exp (-((M : ℝ) * Real.log 2) - (n : ℝ) * S_ent)) *
          Real.exp (-D + (n : ℝ) * (discrFunctional K ρ β M xk + S_ent) -
            (n : ℝ) * |β| * ε - (n : ℝ) * C n) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [D']; ring
      _ ≤ ((countFiber M n k 0).card : ℝ) * Real.exp _ := mul_le_mul_of_nonneg_right
          (card_countFiber_zero_ge_exp hM (hM.trans hq_ge) (fun _ ↦ min_le_left _ _))
          (Real.exp_pos _).le
      _ ≤ ∑ u ∈ countFiber M n k 0, _ := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_ge
      _ ≤ ∫ ω, ouGrowthProcess ρ (Z n) (P n) (τ n) n ω ∂(P n) := by
          rw [integral_ouGrowthProcess_eq_powerset (hZ n hn1) (hmean n hn1) ρ (τ n) n]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
  have hlog_ge := Real.log_le_log (by positivity) hMn_ge
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_pow,
    Real.log_exp] at hlog_ge
  have hdiv_ge := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [show (1 / (n : ℝ)) * (-(M * Real.log ((n : ℝ) + 1)) + (-D' + (n : ℝ) *
      (discrFunctional K ρ β M xk - |β| * ε - C n))) = discrFunctional K ρ β M xk -
      (|β| * ε + C n + ((M : ℝ) * Real.log ((n : ℝ) + 1) + D') / (n : ℝ)) by
    field_simp [hn_pos.ne']; ring] at hdiv_ge
  dsimp only [ouLogMoment]; linarith [hv_lt, hg_le, hdiscr_diff]

/-- General asymptotic Lyapunov exponent limit for any mean-zero Gaussian process family whose
grid covariances converge uniformly to a continuous symmetric kernel `K`. -/
theorem tendsto_lyapunov_of_kernel {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hK_symm : ∀ y z, K y z = K z y)
    {ρ β : ℝ} (hρ : 0 < ρ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {Z : ∀ n, ℝ≥0 → Ω n → ℝ} {τ : ℕ → ℝ≥0}
    (hZ : ∀ n ≥ 1, IsGaussianProcess (Z n) (P n)) (hmean : ∀ n ≥ 1, ∀ s, (P n)[Z n s] = 0)
    (hcov_unif : ∃ C : ℕ → ℝ, Tendsto C atTop (nhds 0) ∧
      ∀ n ≥ 1, ∀ i j : ℕ, i < n → j < n →
        |cov[Z n ((i : ℝ≥0) * τ n), Z n ((j : ℝ≥0) * τ n); P n] -
          (2 * β / (n : ℝ)) * K ((i : ℝ) / n) ((j : ℝ) / n)| ≤ C n / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (∫ ω,
      ouGrowthProcess ρ (Z n) (P n) (τ n) n ω ∂(P n))) atTop (nhds (lyapunovSup K ρ β)) := by
  obtain ⟨C, hC, hcov⟩ := hcov_unif; rw [Metric.tendsto_atTop]; intro η hη
  let ε : ℝ := η / (2 * |β| + 5); have hε : 0 < ε := div_pos hη (by positivity)
  have hyp : KernelLimitHyp K ρ β P Z τ C := ⟨hK, hK_symm, hρ, hZ, hmean, hC, hcov⟩
  have hup := lyapunovSup_upper_eventually hyp hε; have hlo := lyapunovSup_lower_eventually hyp hε
  rw [eventually_atTop] at hup hlo; obtain ⟨N₁, hN₁⟩ := hup; obtain ⟨N₂, hN₂⟩ := hlo
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hu := hN₁ n ((le_max_left _ _).trans hn); have hl := hN₂ n ((le_max_right _ _).trans hn)
  have hbound : (2 * |β| + 4) * ε < η := by
    dsimp only [ε]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg β]
  rw [Real.dist_eq, abs_lt]; constructor <;>
    linarith [mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg β] : |β| + 1 ≤ 2 * |β| + 4) hε.le]

private lemma ou_cov_prefactor_and_abs {a β γ σ : ℝ} {τ : ℝ≥0} {n : ℕ}
    (hn : 1 ≤ n) (hγ : 0 < γ) (hτ : 0 < (τ : ℝ)) (ha : 0 < a)
    (ha_eq : γ * (τ : ℝ) * n = a) (hβ_eq : (1 / 2 : ℝ) * σ ^ 2 * (τ : ℝ) * (n : ℝ) ^ 2 = β)
    (i j : ℕ) : σ ^ 2 / (2 * γ) = (2 * β / (n : ℝ)) * (1 / (2 * a)) ∧
      -γ * |(((j : ℝ≥0) * τ : ℝ≥0) : ℝ) - (((i : ℝ≥0) * τ : ℝ≥0) : ℝ)| =
        -a * |(i : ℝ) / n - (j : ℝ) / n| := by
  have hn_pos : (0 : ℝ) < n := (by exact_mod_cast hn); refine ⟨?_, ?_⟩
  · rw [← hβ_eq]; exact mul_right_cancel₀ (mul_ne_zero hn_pos.ne' ha.ne')
      (by field_simp [hn_pos.ne', hγ.ne', ha.ne']; rw [← ha_eq]; ring)
  · push_cast
    rw [show |(j : ℝ) * (τ : ℝ) - (i : ℝ) * (τ : ℝ)| = (τ : ℝ) * |(i : ℝ) - (j : ℝ)| by
        rw [← sub_mul, abs_mul, abs_of_pos hτ, abs_sub_comm, mul_comm],
      show |(i : ℝ) / n - (j : ℝ) / n| = |(i : ℝ) - (j : ℝ)| / n by
        rw [← sub_div, abs_div, abs_of_pos hn_pos], ← ha_eq]; field_simp [hn_pos.ne']

/-- Asymptotic Lyapunov exponent of the exponential growth process driven by the canonical
stationary 1D Ornstein–Uhlenbeck process under the scaling `a = γ * τ * n` and
`β = (1 / 2) * σ ^ 2 * τ * n ^ 2`. -/
theorem tendsto_lyapunov_stationaryOU {ρ β a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    {γ σ : ℕ → ℝ} {τ : ℕ → ℝ≥0} (hγ : ∀ n ≥ 1, 0 < γ n) (hτ : ∀ n ≥ 1, 0 < (τ n : ℝ))
    (ha_eq : ∀ n ≥ 1, γ n * (τ n : ℝ) * n = a)
    (hβ_eq : ∀ n ≥ 1, (1 / 2 : ℝ) * (σ n) ^ 2 * (τ n : ℝ) * (n : ℝ) ^ 2 = β) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (∫ ω, ouGrowthProcess ρ
      (stationaryOU1D (γ n) (σ n)) (stationaryOU1DMeasure (γ n) (σ n)) (τ n) n ω
      ∂(stationaryOU1DMeasure (γ n) (σ n)))) atTop (nhds (lyapunovSup (ouKernel1 a) ρ β)) := by
  refine tendsto_lyapunov_of_kernel (continuous_ouKernel1 a) (ouKernel1_symm a) hρ
    (fun n _ ↦ isGaussianProcess_stationaryOU1D (γ n) (σ n))
    (fun n hn s ↦ integral_stationaryOU1D (hγ n hn) (σ n) s)
    ⟨fun _ ↦ 0, tendsto_const_nhds, fun n hn i j _ _ ↦ ?_⟩
  obtain ⟨hpref, hexp⟩ := ou_cov_prefactor_and_abs hn (hγ n hn) (hτ n hn) ha (ha_eq n hn)
    (hβ_eq n hn) i j
  rw [covariance_stationaryOU1D (hγ n hn) (σ n) ((i : ℝ≥0) * τ n) ((j : ℝ≥0) * τ n),
    ouKernel1_apply, hpref, hexp]; simp [mul_assoc]

/-- Asymptotic Lyapunov exponent of the exponential growth process driven by the
zero-initialized 1D Ornstein–Uhlenbeck process under the scaling `a = γ * τ * n` and
`β = (1 / 2) * σ ^ 2 * τ * n ^ 2`, with interaction kernel `ouKernel2 a`. -/
theorem tendsto_lyapunov_zeroInitOU {ρ β a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    {γ σ : ℕ → ℝ} {τ : ℕ → ℝ≥0} (hγ : ∀ n ≥ 1, 0 < γ n) (hτ : ∀ n ≥ 1, 0 < (τ n : ℝ))
    (ha_eq : ∀ n ≥ 1, γ n * (τ n : ℝ) * n = a)
    (hβ_eq : ∀ n ≥ 1, (1 / 2 : ℝ) * (σ n) ^ 2 * (τ n : ℝ) * (n : ℝ) ^ 2 = β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (∫ ω, ouGrowthProcess ρ
      (zeroInitOU1D (γ n) (σ n) B) P (τ n) n ω ∂P))
      atTop (nhds (lyapunovSup (ouKernel2 a) ρ β)) := by
  refine tendsto_lyapunov_of_kernel (continuous_ouKernel2 a) (ouKernel2_symm a) hρ
    (fun n _ ↦ isGaussianProcess_zeroInitOU1D hB (γ n) (σ n))
    (fun n _ s ↦ integral_zeroInitOU1D hB (γ n) (σ n) s)
    ⟨fun _ ↦ 0, tendsto_const_nhds, fun n hn i j _ _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := (by exact_mod_cast hn)
  obtain ⟨hpref, hexp1⟩ := ou_cov_prefactor_and_abs hn (hγ n hn) (hτ n hn) ha (ha_eq n hn)
    (hβ_eq n hn) i j
  rw [covariance_zeroInitOU1D hB (hγ n hn).ne' (σ n) ((i : ℝ≥0) * τ n) ((j : ℝ≥0) * τ n),
    ouKernel2_apply, hpref, hexp1,
    show -γ n * ((((j : ℝ≥0) * τ n : ℝ≥0) : ℝ) + (((i : ℝ≥0) * τ n : ℝ≥0) : ℝ)) =
      -a * ((i : ℝ) / n + (j : ℝ) / n) by
      push_cast; rw [← ha_eq n hn]; field_simp [hn_pos.ne']; ring]; simp [mul_assoc]

/-- Kernel-scaling identity for `landauFunctional`: scaling `K` by `c` is equivalent to scaling
the inverse temperature parameter `β` by `c`. -/
theorem landauFunctional_smul_kernel (K : ℝ → ℝ → ℝ) (c ρ β : ℝ) (g : ℝ → ℝ) :
    landauFunctional (fun y z ↦ c * K y z) ρ β g = landauFunctional K ρ (c * β) g := by
  rw [landauFunctional_def, landauFunctional_def]
  simp_rw [show ∀ y : ℝ, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * (c * K y z) =
      c * ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z from fun y ↦ by
    rw [show (fun z ↦ deriv g y * deriv g z * (c * K y z)) =
        fun z ↦ c * (deriv g y * deriv g z * K y z) from funext fun z ↦ by ring,
      intervalIntegral.integral_const_mul], intervalIntegral.integral_const_mul]; ring

/-- Kernel-scaling identity for `lyapunovSup`: scaling `K` by `c` scales `β` by `c`. -/
theorem lyapunovSup_smul_kernel (K : ℝ → ℝ → ℝ) (c ρ β : ℝ) :
    lyapunovSup (fun y z ↦ c * K y z) ρ β = lyapunovSup K ρ (c * β) := by
  rw [lyapunovSup_def, lyapunovSup_def]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, landauFunctional_smul_kernel]

/-- Concrete joint non-vacuity witness showing that every `a > 0` and `β ≥ 0` admits an
explicit parameter sequence `(γ, σ, τ)` satisfying all scaling hypotheses of
`tendsto_lyapunov_stationaryOU` and `tendsto_lyapunov_zeroInitOU`. -/
theorem exists_stationaryOU_scaling {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) :
    ∃ (γ σ : ℕ → ℝ) (τ : ℕ → ℝ≥0), (∀ n ≥ 1, 0 < γ n) ∧ (∀ n ≥ 1, 0 < (τ n : ℝ)) ∧
      (∀ n ≥ 1, γ n * (τ n : ℝ) * n = a) ∧
      (∀ n ≥ 1, (1 / 2 : ℝ) * (σ n) ^ 2 * (τ n : ℝ) * (n : ℝ) ^ 2 = β) := by
  refine ⟨fun _ ↦ a, fun n ↦ Real.sqrt (2 * β / n), fun n ↦ ⟨1 / (n : ℝ), by positivity⟩,
    fun _ _ ↦ ha, fun n hn ↦ one_div_pos.mpr (by exact_mod_cast hn),
    fun n hn ↦ by have : (0 : ℝ) < n := (by exact_mod_cast hn); change a * (1 / (n : ℝ)) * n = a
                  field_simp [this.ne'],
    fun n hn ↦ by have : (0 : ℝ) < n := (by exact_mod_cast hn); rw [Real.sq_sqrt (by positivity)]
                  change (1 / 2 : ℝ) * (2 * β / n) * (1 / (n : ℝ)) * (n : ℝ) ^ 2 = β
                  field_simp [this.ne']⟩

end AsymptoticsAndMain

end Papers.arxiv_2106_11874
