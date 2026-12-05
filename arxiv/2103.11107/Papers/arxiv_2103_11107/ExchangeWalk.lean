module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Deshpande, Rameshwar Pratap, "On
   Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling",
   arXiv:2103.11107 (v1), https://arxiv.org/abs/2103.11107. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11107.VolumeSampling
public import Papers.arxiv_2103_11107.MixingBounds
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Lazy Exchange Markov Chain for Approximate $\ell_2$ Volume Sampling

This module formalizes the lazy Metropolis-Hastings exchange random walk over $k$-element subsets
for approximate $\ell_2$ volume sampling in Pass 1 of the two-pass subspace approximation
algorithm from *On Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling*
by Amit Deshpande and Rameshwar Pratap (`arXiv:2103.11107v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.IsSingleSwap` and `card_filter_isSingleSwap_le`: single-swap
  adjacency on $k$-subsets of $[n]$ and the $k(n - k)$ degree bound.
* `Papers.arxiv_2103_11107.volExchangeOffDiag`, `volExchangeTransition`,
  `isStochasticMatrix_volExchangeTransition`, and `volExchangeProb`: lazy exchange transition
  matrix, $N$-step walk distribution via `Matrix.vecMul` and `Matrix.pow`, laziness, and
  positive-volume support invariance (`volExchangeProb_eq_zero_of_simplexVol_eq_zero`).
* `Papers.arxiv_2103_11107.volExchangeTransition_detailed_balance`,
  `volExchangeTransition_isReversibleMeasure`, and `volExchangeTransition_isStationaryMeasure`:
  detailed balance and stationarity of exact volume sampling via `FiniteMixing`.
* `Papers.arxiv_2103_11107.exists_singleSwap_simplexVol_pos` and
  `exists_volExchangeProb_tvDistVec_le`: Steinitz basis exchange, irreducibility and aperiodicity
  on positive-volume $k$-subsets, and finite-step total variation convergence via
  `Matrix.IsPrimitive.exists_forall_tvDistVec_vecMul_pow_le`.
* `Papers.arxiv_2103_11107.maxKSubsetErrP`, `minKSubsetErrP`,
  `kSubset_expect_subsetErrP_two_le_of_tv`, `kSubset_expect_subsetErrP_two_subset_le_of_cond_tv`,
  `exists_volExchangeProb_expect_le`, and `thm_l2_algo_pass1`: Pass-1 $(k + 2)$-error bounds.

## Source correspondence

* Section 3.2 (`l_p_subspace.tex`, Theorem 6 `thm:l2-algo` proof, lines 322–328): Anari-Oveis
  Gharan-Rezaei lazy exchange walk on $k$-subsets, stationarity, TV convergence, TV-perturbed
  expected error bounds, and Pass-1 $(k + 2)$-approximation.
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators Matrix
open ProbabilityTheory

/-! ### Single-Swap Adjacency on $k$-Element Subsets -/

/-- Single-element exchange relation between $k$-element subsets $S, T \subseteq [n]$:
$|S| = k$, $|T| = k$, and $|S \cap T| + 1 = k$. -/
def IsSingleSwap {n : ℕ} (k : ℕ) (S T : Finset (Fin n)) : Prop :=
  S.card = k ∧ T.card = k ∧ (S ∩ T).card + 1 = k
/-- Definitional unfolding of `IsSingleSwap`. -/
theorem isSingleSwap_def {n : ℕ} (k : ℕ) (S T : Finset (Fin n)) :
    IsSingleSwap k S T = (S.card = k ∧ T.card = k ∧ (S ∩ T).card + 1 = k) := by rfl
/-- Logical characterization of `IsSingleSwap`. -/
@[simp, grind =] theorem isSingleSwap_iff {n : ℕ} (k : ℕ) (S T : Finset (Fin n)) :
    IsSingleSwap k S T ↔ S.card = k ∧ T.card = k ∧ (S ∩ T).card + 1 = k := by rfl
/-- Decidability of the single-swap relation `IsSingleSwap`. -/
instance instDecidableIsSingleSwap {n : ℕ} (k : ℕ) (S T : Finset (Fin n)) :
    Decidable (IsSingleSwap k S T) :=
  inferInstanceAs (Decidable (S.card = k ∧ T.card = k ∧ (S ∩ T).card + 1 = k))
/-- Symmetry of the single-swap relation `IsSingleSwap`. -/
theorem IsSingleSwap.symm {n k : ℕ} {S T : Finset (Fin n)} (h : IsSingleSwap k S T) :
    IsSingleSwap k T S := by
  rcases h with ⟨hS, hT, hST⟩; exact ⟨hT, hS, by rwa [Finset.inter_comm]⟩
/-- Commutativity equivalence for `IsSingleSwap`. -/
theorem isSingleSwap_comm {n : ℕ} (k : ℕ) (S T : Finset (Fin n)) :
    IsSingleSwap k S T ↔ IsSingleSwap k T S := ⟨IsSingleSwap.symm, IsSingleSwap.symm⟩
/-- Single-swap neighbors are distinct subsets. -/
theorem IsSingleSwap.ne {n k : ℕ} {S T : Finset (Fin n)} (h : IsSingleSwap k S T) : S ≠ T := by
  rintro rfl; rcases h with ⟨hS, -, hSS⟩; rw [Finset.inter_self] at hSS; omega
/-- Left membership in `powersetCard k` from `IsSingleSwap`. -/
theorem IsSingleSwap.mem_powersetCard_left {n k : ℕ} {S T : Finset (Fin n)}
    (h : IsSingleSwap k S T) : S ∈ Finset.univ.powersetCard k :=
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, h.1⟩
/-- Right membership in `powersetCard k` from `IsSingleSwap`. -/
theorem IsSingleSwap.mem_powersetCard_right {n k : ℕ} {S T : Finset (Fin n)}
    (h : IsSingleSwap k S T) : T ∈ Finset.univ.powersetCard k := h.symm.mem_powersetCard_left

/-- Equivalence of `IsSingleSwap k S T` with $T = (S \setminus \{i\}) \cup \{j\}$ for $i \in S$,
$j \in [n] \setminus S$. -/
theorem isSingleSwap_iff_exists_insert_erase {n : ℕ} (k : ℕ) (S T : Finset (Fin n)) :
    IsSingleSwap k S T ↔ S ∈ Finset.univ.powersetCard k ∧
      ∃ i ∈ S, ∃ j ∈ Finset.univ \ S, T = insert j (S.erase i) := by
  constructor
  · rintro ⟨hS, hT, hST⟩
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩, ?_⟩
    have hsdiffS : (S \ T).card = 1 := by
      have hcard := Finset.card_inter_add_card_sdiff S T; omega
    have hsdiffT : (T \ S).card = 1 := by
      have hcard := Finset.card_inter_add_card_sdiff T S; rw [Finset.inter_comm] at hcard; omega
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hsdiffS
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hsdiffT
    rcases Finset.mem_sdiff.mp (hi_eq ▸ Finset.mem_singleton_self i) with ⟨hiS, hiT⟩
    rcases Finset.mem_sdiff.mp (hj_eq ▸ Finset.mem_singleton_self j) with ⟨_, hjS⟩
    refine ⟨i, hiS, j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩, ?_⟩
    have hinter : S ∩ T = S.erase i := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      refine ⟨fun ⟨hxS, hxT⟩ ↦ ⟨fun hxi ↦ hiT (hxi ▸ hxT), hxS⟩, fun ⟨hx_ne, hxS⟩ ↦ ⟨hxS, ?_⟩⟩
      by_contra hxT
      have hx_sdiff : x ∈ S \ T := Finset.mem_sdiff.mpr ⟨hxS, hxT⟩
      rw [hi_eq, Finset.mem_singleton] at hx_sdiff; exact hx_ne hx_sdiff
    rw [← Finset.sdiff_union_inter T S, hj_eq, Finset.inter_comm, hinter, Finset.singleton_union]
  · rintro ⟨hS_mem, i, hiS, j, hj_sdiff, rfl⟩
    have hS : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
    have hjS : j ∉ S := (Finset.mem_sdiff.mp hj_sdiff).2
    have hj_erase : j ∉ S.erase i := fun h ↦ hjS (Finset.erase_subset i S h)
    have hk_pos : 1 ≤ k := by have := Finset.card_pos.mpr ⟨i, hiS⟩; omega
    have hinter : S ∩ insert j (S.erase i) = S.erase i := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hxS, hxj⟩ ↦ ?_, fun ⟨hx_ne, hxS⟩ ↦ ⟨hxS, Or.inr ⟨hx_ne, hxS⟩⟩⟩
      rcases hxj with rfl | hx_er; exacts [False.elim (hjS hxS), hx_er]
    refine ⟨hS, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj_erase, Finset.card_erase_of_mem hiS]; omega
    · rw [hinter, Finset.card_erase_of_mem hiS]; omega

/-- Any single-swap relation `IsSingleSwap k S T` forces $1 \le k$. -/
theorem IsSingleSwap.one_le {n k : ℕ} {S T : Finset (Fin n)} (h : IsSingleSwap k S T) :
    1 ≤ k := by rcases h with ⟨-, -, hST⟩; omega
/-- Any single-swap relation `IsSingleSwap k S T` on `Fin n` forces $k < n$. -/
theorem IsSingleSwap.lt_card {n k : ℕ} {S T : Finset (Fin n)} (h : IsSingleSwap k S T) :
    k < n := by
  obtain ⟨hS_mem, _, _, j, hj, -⟩ := (isSingleSwap_iff_exists_insert_erase k S T).mp h
  have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
  have hssub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ S, fun heq ↦ hjS (heq ▸ Finset.mem_univ j)⟩
  simpa [(Finset.mem_powersetCard.mp hS_mem).2] using Finset.card_lt_card hssub
/-- Every subset $S \subseteq [n]$ has at most $k(n - k)$ single-swap neighbors. -/
theorem card_filter_isSingleSwap_le {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    (Finset.univ.filter (IsSingleSwap k S)).card ≤ k * (n - k) := by
  by_cases hS : S.card = k
  · have hsub : Finset.univ.filter (IsSingleSwap k S) ⊆
        (S ×ˢ (Finset.univ \ S)).image (fun p ↦ insert p.2 (S.erase p.1)) := fun T hT ↦ by
      obtain ⟨-, i, hiS, j, hjS, rfl⟩ :=
        (isSingleSwap_iff_exists_insert_erase k S T).mp (Finset.mem_filter.mp hT).2
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hiS, hjS⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq ?_)
    rw [Finset.card_product, hS]
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin, hS] at hsdiff; congr 1; omega
  · have hempty : Finset.univ.filter (IsSingleSwap k S) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun T _ h ↦ hS h.1
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-! ### Lazy Exchange Transition Matrix and $N$-Step Walk Distribution -/

/-- Off-diagonal lazy Metropolis-Hastings proposal-acceptance weight $\frac{1}{2 k (n - k)}
\min(1, \mathrm{vol}(\Delta_T)^2 / \mathrm{vol}(\Delta_S)^2)$ across single-swap neighbors. -/
noncomputable def volExchangeOffDiag {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S T : Finset (Fin n)) : ℝ :=
  if IsSingleSwap k S T then
    (1 / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) *
      (if simplexVol X S = 0 then 1
        else min 1 (simplexVol X T ^ (2 : ℝ) / simplexVol X S ^ (2 : ℝ)))
  else 0
/-- Definitional unfolding of `volExchangeOffDiag`. -/
theorem volExchangeOffDiag_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S T : Finset (Fin n)) :
    volExchangeOffDiag X k S T =
      if IsSingleSwap k S T then
        (1 / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) *
          (if simplexVol X S = 0 then 1
            else min 1 (simplexVol X T ^ (2 : ℝ) / simplexVol X S ^ (2 : ℝ)))
      else 0 := by rfl

private theorem volExchangeOffDiag_nonneg {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S T : Finset (Fin n)) : 0 ≤ volExchangeOffDiag X k S T := by
  rw [volExchangeOffDiag_def]; split_ifs
  exacts [by positivity, mul_nonneg (by positivity) (le_min zero_le_one
    (div_nonneg (Real.rpow_nonneg (simplexVol_nonneg X T) 2)
      (Real.rpow_nonneg (simplexVol_nonneg X S) 2))), le_rfl]
private theorem volExchangeOffDiag_le_inv {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S T : Finset (Fin n)) :
    volExchangeOffDiag X k S T ≤ 1 / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) := by
  rw [volExchangeOffDiag_def]
  have hc : 0 ≤ 1 / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) := by positivity
  split_ifs; exacts [by rw [mul_one], mul_le_of_le_one_right hc (min_le_left 1 _), hc]
private theorem sum_volExchangeOffDiag_erase_le_half {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) (S : Finset (Fin n)) :
    ∑ U ∈ Finset.univ.erase S, volExchangeOffDiag X k S U ≤ 1 / 2 := by
  have hsub : ∑ U ∈ Finset.univ.erase S, volExchangeOffDiag X k S U ≤
      ∑ U ∈ Finset.univ.filter (IsSingleSwap k S), volExchangeOffDiag X k S U := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase S) (IsSingleSwap k S)]
    have hzero : ∑ U ∈ (Finset.univ.erase S).filter (fun U ↦ ¬ IsSingleSwap k S U),
        volExchangeOffDiag X k S U = 0 := Finset.sum_eq_zero fun U hU ↦ by
      rw [volExchangeOffDiag_def]; simp only [(Finset.mem_filter.mp hU).2, ↓reduceIte]
    rw [hzero, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.erase_subset S Finset.univ))
      fun U _ _ ↦ volExchangeOffDiag_nonneg X k S U
  refine hsub.trans ?_
  by_cases hne : (Finset.univ.filter (IsSingleSwap k S)).Nonempty
  · rcases hne with ⟨T₀, hT₀⟩
    have hswap₀ : IsSingleSwap k S T₀ := (Finset.mem_filter.mp hT₀).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hswap₀.one_le
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hswap₀.lt_card)
    have hprod_ne : (k : ℝ) * ((n - k : ℕ) : ℝ) ≠ 0 := (mul_pos hk_pos hnk_pos).ne'
    have hcard : ((Finset.univ.filter (IsSingleSwap k S)).card : ℝ) ≤
        (k : ℝ) * ((n - k : ℕ) : ℝ) := by exact_mod_cast card_filter_isSingleSwap_le k S
    have h1 := Finset.sum_le_sum fun U (_ : U ∈ Finset.univ.filter (IsSingleSwap k S)) ↦
      volExchangeOffDiag_le_inv X k S U
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num

/-- Lazy Metropolis-Hastings exchange transition matrix over subsets of $[n]$. -/
noncomputable def volExchangeTransition {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.of fun S T ↦
    if T = S then 1 - ∑ U ∈ Finset.univ.erase S, volExchangeOffDiag X k S U
    else volExchangeOffDiag X k S T
/-- Definitional unfolding of `volExchangeTransition`. -/
theorem volExchangeTransition_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S T : Finset (Fin n)) :
    volExchangeTransition X k S T =
      if T = S then 1 - ∑ U ∈ Finset.univ.erase S, volExchangeOffDiag X k S U
      else volExchangeOffDiag X k S T := by rfl
/-- Laziness lower bound: every self-loop of `volExchangeTransition` has weight $\ge 1 / 2$. -/
theorem half_le_volExchangeTransition_self {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S : Finset (Fin n)) : (1 / 2 : ℝ) ≤ volExchangeTransition X k S S := by
  rw [volExchangeTransition_def]; simp only [↓reduceIte]
  linarith [sum_volExchangeOffDiag_erase_le_half X k S]
/-- Every entry of `volExchangeTransition` is non-negative. -/
theorem volExchangeTransition_nonneg {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S T : Finset (Fin n)) : 0 ≤ volExchangeTransition X k S T := by
  by_cases hTS : T = S
  · subst hTS; linarith [half_le_volExchangeTransition_self X k T]
  · rw [volExchangeTransition_def]; simp only [hTS, ↓reduceIte]
    exact volExchangeOffDiag_nonneg X k S T
/-- Every row of `volExchangeTransition` sums to $1$ over all subsets of $[n]$. -/
@[simp, grind =] theorem sum_volExchangeTransition {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) (S : Finset (Fin n)) :
    ∑ T : Finset (Fin n), volExchangeTransition X k S T = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ S)]
  have hdiag : volExchangeTransition X k S S =
      1 - ∑ U ∈ Finset.univ.erase S, volExchangeOffDiag X k S U := by
    simp [volExchangeTransition_def]
  have hoff : ∑ T ∈ Finset.univ.erase S, volExchangeTransition X k S T =
      ∑ U ∈ Finset.univ.erase S, volExchangeOffDiag X k S U :=
    Finset.sum_congr rfl fun T hT ↦ by simp [volExchangeTransition_def, Finset.ne_of_mem_erase hT]
  rw [hdiag, hoff, sub_add_cancel]
/-- `volExchangeTransition X k` is a row-stochastic matrix (`ProbabilityTheory.IsStochasticMatrix`).
-/
theorem isStochasticMatrix_volExchangeTransition {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsStochasticMatrix (volExchangeTransition X k) :=
  ⟨volExchangeTransition_nonneg X k, sum_volExchangeTransition X k⟩
/-- From a $k$-subset $S$, `volExchangeTransition` vanishes outside `powersetCard k`. -/
theorem volExchangeTransition_eq_zero_of_notMem {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {S T : Finset (Fin n)} (hS : S ∈ Finset.univ.powersetCard k)
    (hT : T ∉ Finset.univ.powersetCard k) : volExchangeTransition X k S T = 0 := by
  have hTS : T ≠ S := fun heq ↦ hT (heq ▸ hS)
  have hnot_swap : ¬ IsSingleSwap k S T := fun hswap ↦ hT hswap.mem_powersetCard_right
  rw [volExchangeTransition_def, volExchangeOffDiag_def]; simp only [hTS, hnot_swap, ↓reduceIte]
/-- Zero transition weight from positive simplex volume to zero simplex volume. -/
theorem volExchangeTransition_eq_zero_of_simplexVol_eq_zero {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) {S T : Finset (Fin n)}
    (hS : 0 < simplexVol X S) (hT : simplexVol X T = 0) : volExchangeTransition X k S T = 0 := by
  have hTS : T ≠ S := fun heq ↦ hS.ne' (heq ▸ hT)
  rw [volExchangeTransition_def, volExchangeOffDiag_def]; simp only [hTS, hS.ne', ↓reduceIte]
  split_ifs; exacts [by rw [hT, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), zero_div,
    min_eq_right zero_le_one, mul_zero], rfl]
/-- Strict positivity of `volExchangeTransition` across single-swap edges of positive volume. -/
theorem volExchangeTransition_pos_of_isSingleSwap {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {S T : Finset (Fin n)} (hswap : IsSingleSwap k S T)
    (hS : 0 < simplexVol X S) (hT : 0 < simplexVol X T) : 0 < volExchangeTransition X k S T := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hswap.one_le
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hswap.lt_card)
  rw [volExchangeTransition_def, volExchangeOffDiag_def]
  simp only [hswap.ne.symm, hswap, hS.ne', ↓reduceIte]
  exact mul_pos (by positivity)
    (lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos hT 2) (Real.rpow_pos_of_pos hS 2)))

/-- Distribution after $N$ steps of the lazy exchange walk initialized at $S_0 \subseteq [n]$. -/
noncomputable def volExchangeProb {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ : Finset (Fin n)) : ℕ → Finset (Fin n) → ℝ
  | 0 => fun S ↦ if S = S₀ then 1 else 0
  | N + 1 => (volExchangeProb X k S₀ N) ᵥ* (volExchangeTransition X k)
/-- Definitional unfolding of `volExchangeProb`. -/
theorem volExchangeProb_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ : Finset (Fin n)) (N : ℕ) :
    volExchangeProb X k S₀ N = match N with
      | 0 => fun S ↦ if S = S₀ then 1 else 0
      | N' + 1 => (volExchangeProb X k S₀ N') ᵥ* (volExchangeTransition X k) := by
  rcases N with _ | _ <;> rfl
/-- At $N = 0$, `volExchangeProb` is the point mass at $S_0$. -/
@[simp, grind =] theorem volExchangeProb_zero {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ S : Finset (Fin n)) :
    volExchangeProb X k S₀ 0 S = if S = S₀ then 1 else 0 := by rfl
/-- One-step recurrence for `volExchangeProb` from step $N$ to step $N + 1$. -/
@[simp, grind =] theorem volExchangeProb_succ {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ : Finset (Fin n)) (N : ℕ) :
    volExchangeProb X k S₀ (N + 1) =
      (volExchangeProb X k S₀ N) ᵥ* (volExchangeTransition X k) := by rfl
/-- Matrix-power formula for `volExchangeProb`: after $N$ steps,
`volExchangeProb X k S₀ N = (volExchangeProb X k S₀ 0) ᵥ* (volExchangeTransition X k) ^ N`. -/
theorem volExchangeProb_eq_vecMul_pow {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ : Finset (Fin n)) (N : ℕ) :
    volExchangeProb X k S₀ N =
      (volExchangeProb X k S₀ 0) ᵥ* (volExchangeTransition X k) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [volExchangeProb_succ, ih, pow_succ, Matrix.vecMul_vecMul]
/-- Chapman-Kolmogorov semigroup identity for `volExchangeProb`. -/
theorem volExchangeProb_add {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ : Finset (Fin n)) (a b : ℕ) :
    volExchangeProb X k S₀ (a + b) =
      (volExchangeProb X k S₀ a) ᵥ* (volExchangeTransition X k) ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, volExchangeProb_succ, ih, pow_succ, Matrix.vecMul_vecMul]
/-- `volExchangeProb` is a `ProbabilityTheory.IsProbDist` for every step count $N$. -/
theorem isProbDist_volExchangeProb {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ : Finset (Fin n)) (N : ℕ) : IsProbDist (volExchangeProb X k S₀ N) := by
  rw [volExchangeProb_eq_vecMul_pow]
  exact ((isStochasticMatrix_volExchangeTransition X k).pow N).vecMul_isProbDist
    (isProbDist_ite_eq S₀)
/-- The $N$-step exchange walk distribution `volExchangeProb` is non-negative. -/
theorem volExchangeProb_nonneg {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ : Finset (Fin n)) (N : ℕ) (S : Finset (Fin n)) :
    0 ≤ volExchangeProb X k S₀ N S :=
  (isProbDist_volExchangeProb X k S₀ N).nonneg S
/-- The $N$-step exchange walk distribution `volExchangeProb` sums to $1$. -/
@[simp, grind =] theorem sum_volExchangeProb {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S₀ : Finset (Fin n)) (N : ℕ) :
    ∑ S : Finset (Fin n), volExchangeProb X k S₀ N S = 1 :=
  (isProbDist_volExchangeProb X k S₀ N).sum_eq_one
/-- For $S_0 \in \binom{[n]}{k}$, `volExchangeProb` vanishes outside `powersetCard k`. -/
theorem volExchangeProb_eq_zero_of_notMem {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {S₀ : Finset (Fin n)} (hS₀ : S₀ ∈ Finset.univ.powersetCard k)
    (N : ℕ) {T : Finset (Fin n)} (hT : T ∉ Finset.univ.powersetCard k) :
    volExchangeProb X k S₀ N T = 0 := by
  induction N generalizing T with
  | zero => simp [volExchangeProb_zero, show T ≠ S₀ from fun heq ↦ hT (heq ▸ hS₀)]
  | succ _ ih =>
    rw [volExchangeProb_succ, Matrix.vecMul_apply_eq_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS : S ∈ Finset.univ.powersetCard k
    · rw [volExchangeTransition_eq_zero_of_notMem X hS hT, mul_zero]
    · rw [ih hS, zero_mul]
/-- For $S_0 \in \binom{[n]}{k}$, `volExchangeProb X k S₀ N` is a $k$-subset distribution. -/
theorem isKSubsetProbDist_volExchangeProb {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {S₀ : Finset (Fin n)} (hS₀ : S₀ ∈ Finset.univ.powersetCard k) (N : ℕ) :
    IsKSubsetProbDist n k (volExchangeProb X k S₀ N) := by
  rw [isKSubsetProbDist_def]
  exact ⟨isProbDist_volExchangeProb X k S₀ N,
    fun _ hT ↦ volExchangeProb_eq_zero_of_notMem X hS₀ N hT⟩
/-- Support invariance of `volExchangeProb` on positive-volume subsets. -/
theorem volExchangeProb_eq_zero_of_simplexVol_eq_zero {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) {S₀ : Finset (Fin n)}
    (hvol : 0 < simplexVol X S₀) (N : ℕ) {T : Finset (Fin n)} (hT : simplexVol X T = 0) :
    volExchangeProb X k S₀ N T = 0 := by
  induction N generalizing T with
  | zero => simp [volExchangeProb_zero, show T ≠ S₀ from fun heq ↦ hvol.ne' (heq ▸ hT)]
  | succ _ ih =>
    rw [volExchangeProb_succ, Matrix.vecMul_apply_eq_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS0 : simplexVol X S = 0
    · rw [ih hS0, zero_mul]
    · have hS_pos : 0 < simplexVol X S := lt_of_le_of_ne (simplexVol_nonneg X S) (Ne.symm hS0)
      rw [volExchangeTransition_eq_zero_of_simplexVol_eq_zero X k hS_pos hT, mul_zero]

/-! ### Detailed Balance and Stationarity of Exact $\ell_2$ Volume Sampling -/

private theorem sq_simplexVol_mul_accept_eq_min {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S T : Finset (Fin n)) :
    simplexVol X S ^ (2 : ℝ) *
        (if simplexVol X S = 0 then 1
          else min 1 (simplexVol X T ^ (2 : ℝ) / simplexVol X S ^ (2 : ℝ))) =
      min (simplexVol X S ^ (2 : ℝ)) (simplexVol X T ^ (2 : ℝ)) := by
  have hwS : 0 ≤ simplexVol X S ^ (2 : ℝ) := Real.rpow_nonneg (simplexVol_nonneg X S) 2
  have hwT : 0 ≤ simplexVol X T ^ (2 : ℝ) := Real.rpow_nonneg (simplexVol_nonneg X T) 2
  split_ifs with h0
  · rw [h0, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), mul_one, min_eq_left hwT]
  · have hpos : 0 < simplexVol X S := lt_of_le_of_ne (simplexVol_nonneg X S) (Ne.symm h0)
    rw [mul_min_of_nonneg _ _ hwS, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos 2).ne']

/-- Unnormalized detailed balance of `volExchangeTransition` for $\mathrm{vol}(\Delta_S)^2$. -/
theorem volExchangeTransition_detailed_balance {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (S T : Finset (Fin n)) :
    (if S ∈ Finset.univ.powersetCard k then simplexVol X S ^ (2 : ℝ) else 0) *
        volExchangeTransition X k S T =
      (if T ∈ Finset.univ.powersetCard k then simplexVol X T ^ (2 : ℝ) else 0) *
        volExchangeTransition X k T S := by
  by_cases hTS : T = S
  · subst hTS; rfl
  · rw [volExchangeTransition_def, volExchangeTransition_def]
    simp only [hTS, Ne.symm hTS, ↓reduceIte, volExchangeOffDiag_def]
    by_cases hswap : IsSingleSwap k S T
    · simp only [hswap, hswap.symm, hswap.mem_powersetCard_left, hswap.mem_powersetCard_right,
        ↓reduceIte]
      rw [mul_left_comm (simplexVol X S ^ (2 : ℝ)), mul_left_comm (simplexVol X T ^ (2 : ℝ)),
        sq_simplexVol_mul_accept_eq_min, sq_simplexVol_mul_accept_eq_min, min_comm]
    · simp only [hswap, show ¬ IsSingleSwap k T S from fun h ↦ hswap h.symm, ↓reduceIte, mul_zero]
/-- Detailed balance (`ProbabilityTheory.IsReversibleMeasure`) of `volExchangeTransition` against
`exactVolumeSamplingProb 2 X k`. -/
theorem volExchangeTransition_isReversibleMeasure {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsReversibleMeasure (volExchangeTransition X k) (exactVolumeSamplingProb 2 X k) := by
  rw [isReversibleMeasure_iff]
  intro S T
  have hexact : ∀ U : Finset (Fin n), exactVolumeSamplingProb 2 X k U =
      (if U ∈ Finset.univ.powersetCard k then simplexVol X U ^ (2 : ℝ) else 0) /
        volumeSamplingDenom 2 X k := fun U ↦ by
    rw [exactVolumeSamplingProb_def]; split_ifs <;> simp
  rw [hexact S, hexact T, div_mul_eq_mul_div, div_mul_eq_mul_div,
    volExchangeTransition_detailed_balance]
/-- Stationarity (`ProbabilityTheory.IsStationaryMeasure`) of `exactVolumeSamplingProb 2 X k`
under `volExchangeTransition`. -/
theorem volExchangeTransition_isStationaryMeasure {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsStationaryMeasure (volExchangeTransition X k) (exactVolumeSamplingProb 2 X k) :=
  (volExchangeTransition_isReversibleMeasure X k).isStationaryMeasure
    (isStochasticMatrix_volExchangeTransition X k)

/-! ### Steinitz Basis Exchange and Finite-Step Total Variation Convergence -/

/-- Single-step Steinitz exchange preserving positive simplex volume: for distinct $k$-subsets
$S \ne T$ of positive simplex volume, there is a single-swap neighbor $S'$ of $S$ with positive
simplex volume, $|S' \cap T| = |S \cap T| + 1$, and $K(S, S') > 0$. -/
theorem exists_singleSwap_simplexVol_pos {n d k : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {S T : Finset (Fin n)} (hS : S ∈ Finset.univ.powersetCard k)
    (hT : T ∈ Finset.univ.powersetCard k) (hvolS : 0 < simplexVol X S)
    (hvolT : 0 < simplexVol X T) (hne : S ≠ T) :
    ∃ S' ∈ Finset.univ.powersetCard k, IsSingleSwap k S S' ∧ 0 < simplexVol X S' ∧
      (S' ∩ T).card = (S ∩ T).card + 1 ∧ 0 < volExchangeTransition X k S S' := by
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
  obtain ⟨i, hi_sdiff⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  rcases Finset.mem_sdiff.mp hi_sdiff with ⟨hiS, hiT⟩
  have hk_pos : 1 ≤ k := by have := Finset.card_pos.mpr ⟨i, hiS⟩; omega
  let R := S.erase i
  have hRcard : R.card = k - 1 := by dsimp [R]; rw [Finset.card_erase_of_mem hiS, hScard]
  have hparS : 0 < parallelotopeVol X S := (simplexVol_pos_iff X S).mp hvolS
  have hparR : 0 < parallelotopeVol X R := by
    rw [← Finset.insert_erase hiS] at hparS
    exact ((parallelotopeVol_insert_pos_iff X R (Finset.notMem_erase i S)).mp hparS).1
  have hex_j : ∃ j ∈ T, X j ∉ subsetSpan X R := by
    by_contra hall; push Not at hall
    have hspan_le : subsetSpan X T ≤ subsetSpan X R := by
      rw [subsetSpan_def]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hjT, rfl⟩; exact hall j hjT
    have hrankT := (finrank_subsetSpan_eq_card_of_simplexVol_pos X hvolT).trans hTcard
    have hrankR := (finrank_subsetSpan_le_card X R).trans_eq hRcard
    have hle := Submodule.finrank_mono hspan_le; omega
  rcases hex_j with ⟨j, hjT, hj_not_span⟩
  have hjR : j ∉ R := fun hjR ↦ hj_not_span (mem_subsetSpan_of_mem X hjR)
  have hjS : j ∉ S := fun hjS_mem ↦
    hjR (Finset.mem_erase.mpr ⟨fun heq ↦ hiT (heq ▸ hjT), hjS_mem⟩)
  let S' := insert j R
  have hswap : IsSingleSwap k S S' := (isSingleSwap_iff_exists_insert_erase k S S').mpr
    ⟨hS, i, hiS, j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩, rfl⟩
  have hvolS' : 0 < simplexVol X S' := (simplexVol_pos_iff X S').mpr
    ((parallelotopeVol_insert_pos_iff X R hjR).mpr
      ⟨hparR, (pointSubspaceDist_pos_iff_notMem (X j) (subsetSpan X R)).mpr hj_not_span⟩)
  have hinter : (S' ∩ T).card = (S ∩ T).card + 1 := by
    have hRT : R ∩ T = S ∩ T := by
      ext x; simp only [R, Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hxS⟩, hxT⟩ ↦ ⟨hxS, hxT⟩,
        fun ⟨hxS, hxT⟩ ↦ ⟨⟨fun hxi ↦ hiT (hxi ▸ hxT), hxS⟩, hxT⟩⟩
    dsimp [S']; rw [Finset.insert_inter_of_mem hjT, hRT,
      Finset.card_insert_of_notMem fun h ↦ hjS (Finset.mem_inter.mp h).1]
  exact ⟨S', hswap.mem_powersetCard_right, hswap, hvolS', hinter,
    volExchangeTransition_pos_of_isSingleSwap X hswap hvolS hvolS'⟩

/-- A positive-volume $k$-subset forces `volumeSamplingDenom p X k > 0`. -/
theorem volumeSamplingDenom_pos_of_simplexVol_pos {n d k : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {S₀ : Finset (Fin n)}
    (hS₀ : S₀ ∈ Finset.univ.powersetCard k) (hvol : 0 < simplexVol X S₀) :
    0 < volumeSamplingDenom p X k := by
  rw [volumeSamplingDenom_def]
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hvol p)
    (Finset.single_le_sum (fun T _ ↦ Real.rpow_nonneg (simplexVol_nonneg X T) p) hS₀)

private theorem eq_of_powersetCard_inter_ge {n k : ℕ} {S T : Finset (Fin n)}
    (hS : S ∈ Finset.univ.powersetCard k) (hT : T ∈ Finset.univ.powersetCard k)
    (hle : k ≤ (S ∩ T).card) : S = T := by
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
  have hinter_eq : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact Finset.eq_of_subset_of_card_le (hinter_eq ▸ Finset.inter_subset_right) (by omega)

private theorem sum_subtype_eq_sum_univ_of_eq_zero {α : Type*} [Fintype α]
    (Pos : Finset α) (f : α → ℝ) (hf : ∀ x, x ∉ Pos → f x = 0) :
    ∑ x : Pos, f x.1 = ∑ x : α, f x := by
  classical
  rw [Finset.sum_coe_sort Pos f,
    ← Finset.sum_subset (Finset.subset_univ Pos) fun x _ hx ↦ hf x hx]

private theorem pos_submatrix_pow_apply_eq {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (Pos : Finset (Finset (Fin n)))
    (hclosed : ∀ S ∈ Pos, ∀ T : Finset (Fin n), T ∉ Pos → volExchangeTransition X k S T = 0) :
    let P_pos : Matrix Pos Pos ℝ := Matrix.of fun S T ↦ volExchangeTransition X k S.1 T.1
    ∀ (r : ℕ) (S T : Pos), (P_pos ^ r) S T = ((volExchangeTransition X k) ^ r) S.1 T.1 := by
  intro P_pos r
  induction r with
  | zero =>
    intro S T; simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
  | succ r ih =>
    intro S T
    simp only [pow_succ, Matrix.mul_apply, ih, P_pos, Matrix.of_apply]
    have hpow_supp : ∀ S₀ ∈ Pos, ∀ U : Finset (Fin n), U ∉ Pos →
        ((volExchangeTransition X k) ^ r) S₀ U = 0 := by
      clear S T ih
      induction r with
      | zero =>
        intro S₀ hS₀ U hU; simp [show S₀ ≠ U from fun h ↦ hU (h ▸ hS₀)]
      | succ r ih' =>
        intro S₀ hS₀ U hU
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun V _ ↦ ?_
        by_cases hV : V ∈ Pos
        · rw [hclosed V hV U hU, mul_zero]
        · rw [ih' S₀ hS₀ V hV, zero_mul]
    exact sum_subtype_eq_sum_univ_of_eq_zero Pos
      (fun U ↦ ((volExchangeTransition X k) ^ r) S.1 U * volExchangeTransition X k U T.1)
      fun U hU ↦ by rw [hpow_supp S.1 S.2 U hU, zero_mul]

private theorem pos_submatrix_pow_pos_of_sub_inter_le {n d k : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Pos : Finset (Finset (Fin n)))
    (hPos_mem : ∀ S ∈ Pos, S ∈ Finset.univ.powersetCard k ∧ 0 < simplexVol X S)
    (hclosed : ∀ S ∈ Pos, ∀ T : Finset (Fin n), T ∉ Pos → volExchangeTransition X k S T = 0) :
    let P_pos : Matrix Pos Pos ℝ := Matrix.of fun S T ↦ volExchangeTransition X k S.1 T.1
    ∀ (m : ℕ) (S T : Pos), k - (S.1 ∩ T.1).card ≤ m → 0 < (P_pos ^ m) S T := by
  intro P_pos m
  have hpow_eq := pos_submatrix_pow_apply_eq X k Pos hclosed
  induction m with
  | zero =>
    intro S T hle
    have hST : S = T := Subtype.ext (eq_of_powersetCard_inter_ge (hPos_mem S.1 S.2).1
      (hPos_mem T.1 T.2).1 (by omega))
    subst hST; simp
  | succ m ih =>
    intro S T hle
    have hterm_nonneg : ∀ U V : Pos, 0 ≤ (P_pos ^ m) S U * P_pos U V := fun U V ↦ by
      refine mul_nonneg ?_ (volExchangeTransition_nonneg X k U.1 V.1)
      rw [hpow_eq]
      exact ((isStochasticMatrix_volExchangeTransition X k).pow m).1 S.1 U.1
    by_cases hST : S = T
    · subst hST
      have hm0 : k - (S.1 ∩ S.1).card ≤ m := by
        rw [Finset.inter_self, (Finset.mem_powersetCard.mp (hPos_mem S.1 S.2).1).2]; omega
      have hloop : (0 : ℝ) < P_pos S S := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (half_le_volExchangeTransition_self X k S.1)
      rw [pow_succ, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos (ih S S hm0) hloop)
        (Finset.single_le_sum (f := fun U : Pos ↦ (P_pos ^ m) S U * P_pos U S)
          (fun U _ ↦ hterm_nonneg U S) (Finset.mem_univ S))
    · have hne : S.1 ≠ T.1 := fun h ↦ hST (Subtype.ext h)
      have hinter_lt : (S.1 ∩ T.1).card < k := lt_of_not_ge fun hge ↦ hne
        (eq_of_powersetCard_inter_ge (hPos_mem S.1 S.2).1 (hPos_mem T.1 T.2).1 hge)
      obtain ⟨T', hT'c, hswap, hvolT', hinter', _⟩ := exists_singleSwap_simplexVol_pos X
        (hPos_mem T.1 T.2).1 (hPos_mem S.1 S.2).1 (hPos_mem T.1 T.2).2 (hPos_mem S.1 S.2).2
        hne.symm
      rw [Finset.inter_comm T' S.1, Finset.inter_comm T.1 S.1] at hinter'
      have hT'_pos : T' ∈ Pos := by
        by_contra hT'_not
        have htr := hclosed T.1 T.2 T' hT'_not
        have hpos := volExchangeTransition_pos_of_isSingleSwap X hswap (hPos_mem T.1 T.2).2 hvolT'
        linarith
      let uT' : Pos := ⟨T', hT'_pos⟩
      have hm' : k - (S.1 ∩ uT'.1).card ≤ m := by dsimp [uT']; omega
      have hstep : 0 < P_pos uT' T :=
        volExchangeTransition_pos_of_isSingleSwap X hswap.symm hvolT' (hPos_mem T.1 T.2).2
      rw [pow_succ, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos (ih S uT' hm') hstep)
        (Finset.single_le_sum (f := fun U : Pos ↦ (P_pos ^ m) S U * P_pos U T)
          (fun U _ ↦ hterm_nonneg U T) (Finset.mem_univ uT'))

private theorem pos_submatrix_vecMul_pow_eq {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (Pos : Finset (Finset (Fin n)))
    (hclosed : ∀ S ∈ Pos, ∀ T : Finset (Fin n), T ∉ Pos → volExchangeTransition X k S T = 0)
    (ν : Finset (Fin n) → ℝ) (hν_supp : ∀ S, S ∉ Pos → ν S = 0) (N : ℕ) (T : Pos) :
    let P_pos : Matrix Pos Pos ℝ := Matrix.of fun S U ↦ volExchangeTransition X k S.1 U.1
    ((fun S : Pos ↦ ν S.1) ᵥ* P_pos ^ N) T = (ν ᵥ* (volExchangeTransition X k) ^ N) T.1 := by
  intro P_pos
  have hpow_eq := pos_submatrix_pow_apply_eq X k Pos hclosed
  rw [Matrix.vecMul_apply_eq_sum, Matrix.vecMul_apply_eq_sum]
  calc
    ∑ S : Pos, ν S.1 * (P_pos ^ N) S T
      = ∑ S : Pos, ν S.1 * ((volExchangeTransition X k) ^ N) S.1 T.1 :=
          Finset.sum_congr rfl fun S _ ↦ by rw [hpow_eq N S T]
    _ = ∑ S : Finset (Fin n), ν S * ((volExchangeTransition X k) ^ N) S T.1 :=
          sum_subtype_eq_sum_univ_of_eq_zero Pos
            (fun S ↦ ν S * ((volExchangeTransition X k) ^ N) S T.1)
            fun S hS ↦ by rw [hν_supp S hS, zero_mul]

/-- Total variation convergence (`ProbabilityTheory.tvDistVec`) of `volExchangeProb` to
`exactVolumeSamplingProb 2 X k` from any $k$-subset $S_0$ of positive simplex volume. -/
theorem exists_volExchangeProb_tvDistVec_le {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {S₀ : Finset (Fin n)} (hS₀ : S₀ ∈ Finset.univ.powersetCard k)
    (hvol : 0 < simplexVol X S₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      tvDistVec (volExchangeProb X k S₀ N) (exactVolumeSamplingProb 2 X k) ≤ δ := by
  classical
  have hdenom := volumeSamplingDenom_pos_of_simplexVol_pos 2 X hS₀ hvol
  let π := exactVolumeSamplingProb 2 X k
  have hπ_prob : IsKSubsetProbDist n k π :=
    (isAlphaApproxVolumeSampling_exactVolumeSamplingProb 2 X k hdenom).isKSubsetProbDist
  by_cases hk0 : k = 0
  · subst hk0; refine ⟨0, fun N _ ↦ ?_⟩
    have hμ_prob := isKSubsetProbDist_volExchangeProb X hS₀ N
    have heq : volExchangeProb X 0 S₀ N = π := by
      ext S; by_cases hS : S = ∅
      · subst hS
        have h1 := hμ_prob.sum_powersetCard; have h2 := hπ_prob.sum_powersetCard
        rw [Finset.powersetCard_zero, Finset.sum_singleton] at h1 h2; exact h1.trans h2.symm
      · have hnot : S ∉ (Finset.univ : Finset (Fin n)).powersetCard 0 := by simp [hS]
        rw [hμ_prob.eq_zero_of_notMem hnot, hπ_prob.eq_zero_of_notMem hnot]
    rw [heq, tvDistVec_self]; exact hδ.le
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    let Pos := (Finset.univ.powersetCard k).filter (fun S : Finset (Fin n) ↦ 0 < simplexVol X S)
    have hS₀_pos : S₀ ∈ Pos := Finset.mem_filter.mpr ⟨hS₀, hvol⟩
    have hPos_mem : ∀ S ∈ Pos, S ∈ Finset.univ.powersetCard k ∧ 0 < simplexVol X S :=
      fun S hS ↦ Finset.mem_filter.mp hS
    have hvol_zero : ∀ S ∈ Finset.univ.powersetCard k, S ∉ Pos → simplexVol X S = 0 :=
      fun S hSc hS ↦ le_antisymm
        (not_lt.mp fun hp ↦ hS (Finset.mem_filter.mpr ⟨hSc, hp⟩)) (simplexVol_nonneg X S)
    have hπ_supp : ∀ S, S ∉ Pos → π S = 0 := fun S hS ↦ by
      by_cases hSc : S ∈ Finset.univ.powersetCard k
      · simp [π, exactVolumeSamplingProb_def, hSc, hvol_zero S hSc hS,
          Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
      · exact hπ_prob.eq_zero_of_notMem hSc
    have hclosed : ∀ S ∈ Pos, ∀ T : Finset (Fin n),
        T ∉ Pos → volExchangeTransition X k S T = 0 := fun S hS T hT ↦ by
      have ⟨hSc, hSvol⟩ := hPos_mem S hS
      by_cases hTc : T ∈ Finset.univ.powersetCard k
      · exact volExchangeTransition_eq_zero_of_simplexVol_eq_zero X k hSvol (hvol_zero T hTc hT)
      · exact volExchangeTransition_eq_zero_of_notMem X hSc hTc
    let P_pos : Matrix Pos Pos ℝ := Matrix.of fun S T ↦ volExchangeTransition X k S.1 T.1
    let π_pos : Pos → ℝ := fun S ↦ π S.1
    let ν_pos : Pos → ℝ := fun S ↦ volExchangeProb X k S₀ 0 S.1
    have hP_pos_row : ∀ S : Pos, ∑ T : Pos, P_pos S T = 1 := fun S ↦ by
      calc
        ∑ T : Pos, P_pos S T
          = ∑ T : Finset (Fin n), volExchangeTransition X k S.1 T :=
              sum_subtype_eq_sum_univ_of_eq_zero Pos (volExchangeTransition X k S.1)
                (hclosed S.1 S.2)
        _ = 1 := sum_volExchangeTransition X k S.1
    have hP_pos_stoch : IsStochasticMatrix P_pos :=
      ⟨fun S T ↦ volExchangeTransition_nonneg X k S.1 T.1, hP_pos_row⟩
    have hπ_pos_rev : IsReversibleMeasure P_pos π_pos := by
      rw [isReversibleMeasure_iff]; intro S T
      exact (isReversibleMeasure_iff _ _).mp (volExchangeTransition_isReversibleMeasure X k) S.1 T.1
    have hπ_pos_stat : IsStationaryMeasure P_pos π_pos :=
      hπ_pos_rev.isStationaryMeasure hP_pos_stoch
    have hπ_pos_prob : IsProbDist π_pos := And.intro (fun S ↦ hπ_prob.nonneg S.1) (by
      calc
        ∑ S : Pos, π_pos S = ∑ S : Finset (Fin n), π S :=
          sum_subtype_eq_sum_univ_of_eq_zero Pos π hπ_supp
        _ = 1 := hπ_prob.sum_univ)
    have hν_supp : ∀ S, S ∉ Pos → volExchangeProb X k S₀ 0 S = 0 := fun S hS ↦ by
      simp [volExchangeProb_zero, show S ≠ S₀ from fun h ↦ hS (h ▸ hS₀_pos)]
    have hν_pos_prob : IsProbDist ν_pos := And.intro
      (fun S ↦ volExchangeProb_nonneg X k S₀ 0 S.1) (by
        calc
          ∑ S : Pos, ν_pos S = ∑ S : Finset (Fin n), volExchangeProb X k S₀ 0 S :=
            sum_subtype_eq_sum_univ_of_eq_zero Pos (volExchangeProb X k S₀ 0) hν_supp
          _ = 1 := sum_volExchangeProb X k S₀ 0)
    have hP_irr : P_pos.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_forall_hasAccess hP_pos_stoch.1]
      intro S T; rw [Matrix.hasAccess_def]
      refine ⟨k, hk_pos, ?_⟩
      exact pos_submatrix_pow_pos_of_sub_inter_le X Pos hPos_mem hclosed k S T (Nat.sub_le k _)
    have hP_aper : P_pos.IsAperiodic := by
      rw [Matrix.isAperiodic_iff]
      intro S; refine ⟨0, fun m _ ↦ ?_⟩
      induction m with
      | zero => simp
      | succ m ih =>
        have hloop : 0 < P_pos S S := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          (half_le_volExchangeTransition_self X k S.1)
        rw [pow_succ, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos (ih (Nat.zero_le m)) hloop) (Finset.single_le_sum
          (fun U _ ↦ mul_nonneg ((hP_pos_stoch.pow m).1 S U) (hP_pos_stoch.1 U S))
          (Finset.mem_univ S))
    have hP_prim : P_pos.IsPrimitive :=
      (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P_pos).mpr ⟨hP_irr, hP_aper⟩
    obtain ⟨N₀, hN₀⟩ := hP_prim.exists_forall_tvDistVec_vecMul_pow_le hP_pos_stoch hπ_pos_stat
      hπ_pos_prob hδ
    have hanti := hP_pos_stoch.tvDistVec_vecMul_pow_antitone hπ_pos_stat ν_pos
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hμ_supp : ∀ S, S ∉ Pos → volExchangeProb X k S₀ N S = 0 := fun S hS ↦ by
      by_cases hSc : S ∈ Finset.univ.powersetCard k
      · exact volExchangeProb_eq_zero_of_simplexVol_eq_zero X k hvol N (hvol_zero S hSc hS)
      · exact volExchangeProb_eq_zero_of_notMem X hS₀ N hSc
    have htv_eq :
        tvDistVec (volExchangeProb X k S₀ N) π = tvDistVec (ν_pos ᵥ* P_pos ^ N) π_pos := by
      rw [tvDistVec_apply, tvDistVec_apply]; congr 1
      calc
        ∑ S : Finset (Fin n), |volExchangeProb X k S₀ N S - π S|
          = ∑ S : Pos, |volExchangeProb X k S₀ N S.1 - π S.1| :=
              (sum_subtype_eq_sum_univ_of_eq_zero Pos
                (fun S ↦ |volExchangeProb X k S₀ N S - π S|)
                fun S hS ↦ by simp [hμ_supp S hS, hπ_supp S hS]).symm
        _ = ∑ S : Pos, |(ν_pos ᵥ* P_pos ^ N) S - π_pos S| := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              have hval := pos_submatrix_vecMul_pow_eq X k Pos hclosed
                (volExchangeProb X k S₀ 0) hν_supp N S
              rw [← volExchangeProb_eq_vecMul_pow] at hval
              change |volExchangeProb X k S₀ N S.1 - π_pos S| = _
              rw [← hval]
    rw [htv_eq]
    exact (hanti hN).trans (hN₀ ν_pos hν_pos_prob)

/-! ### Pass-1 $(k + 2)$-Expected-Error Guarantees -/

/-- Maximum $k$-subset $\ell_p$ error $\max_{|S| = k} \mathrm{err}_p(\mathcal{X}, S)$. -/
noncomputable def maxKSubsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  if h : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty then
    (Finset.univ.powersetCard k).sup' h (subsetErrP p X)
  else 0
/-- Definitional unfolding of `maxKSubsetErrP`. -/
theorem maxKSubsetErrP_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    maxKSubsetErrP p X k =
      if h : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty then
        (Finset.univ.powersetCard k).sup' h (subsetErrP p X)
      else 0 := by rfl
/-- The maximum $k$-subset $\ell_p$ error `maxKSubsetErrP` is non-negative. -/
@[simp] theorem maxKSubsetErrP_nonneg {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) : 0 ≤ maxKSubsetErrP p X k := by
  rw [maxKSubsetErrP_def]; split_ifs with h
  · rcases h with ⟨S, hS⟩
    exact (subsetErrP_nonneg p X S).trans (Finset.le_sup' (subsetErrP p X) hS)
  · exact le_rfl
/-- Every $k$-subset $S \in \binom{[n]}{k}$ has error at most `maxKSubsetErrP p X k`. -/
theorem subsetErrP_le_maxKSubsetErrP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {S : Finset (Fin n)} (hS : S ∈ Finset.univ.powersetCard k) :
    subsetErrP p X S ≤ maxKSubsetErrP p X k := by
  rw [maxKSubsetErrP_def]; split_ifs with h
  exacts [Finset.le_sup' (subsetErrP p X) hS, False.elim (h ⟨S, hS⟩)]

/-- Minimum $k$-subset $\ell_p$ error $\min_{|S| = k} \mathrm{err}_p(\mathcal{X}, S)$. -/
noncomputable def minKSubsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  if h : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty then
    (Finset.univ.powersetCard k).inf' h (subsetErrP p X)
  else 0
/-- Definitional unfolding of `minKSubsetErrP`. -/
theorem minKSubsetErrP_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    minKSubsetErrP p X k =
      if h : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty then
        (Finset.univ.powersetCard k).inf' h (subsetErrP p X)
      else 0 := by rfl
/-- The minimum $k$-subset $\ell_p$ error `minKSubsetErrP` is non-negative. -/
@[simp] theorem minKSubsetErrP_nonneg {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) : 0 ≤ minKSubsetErrP p X k := by
  rw [minKSubsetErrP_def]; split_ifs with h
  exacts [(Finset.le_inf'_iff h _).mpr fun S _ ↦ subsetErrP_nonneg p X S, le_rfl]
/-- `minKSubsetErrP p X k` is at most `subsetErrP p X S` for every $S \in \binom{[n]}{k}$. -/
theorem minKSubsetErrP_le_subsetErrP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {S : Finset (Fin n)} (hS : S ∈ Finset.univ.powersetCard k) :
    minKSubsetErrP p X k ≤ subsetErrP p X S := by
  rw [minKSubsetErrP_def]; split_ifs with h
  exacts [Finset.inf'_le (subsetErrP p X) hS, False.elim (h ⟨S, hS⟩)]
/-- `minKSubsetErrP` is at most `maxKSubsetErrP`. -/
theorem minKSubsetErrP_le_maxKSubsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    minKSubsetErrP p X k ≤ maxKSubsetErrP p X k := by
  rw [minKSubsetErrP_def, maxKSubsetErrP_def]; split_ifs with h
  · rcases h with ⟨S, hS⟩
    exact (Finset.inf'_le (subsetErrP p X) hS).trans (Finset.le_sup' (subsetErrP p X) hS)
  · exact le_rfl

/-- Total-variation-perturbed expected $\ell_2$ subset error bound against volume sampling. -/
theorem kSubset_expect_subsetErrP_two_le_of_tv {n d k : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {μ : Finset (Fin n) → ℝ} {δ : ℝ} (hμ : IsKSubsetProbDist n k μ)
    (hvol : 0 < volumeSamplingDenom 2 X k)
    (htv : tvDistVec μ (exactVolumeSamplingProb 2 X k) ≤ δ) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      (k + 1 : ℝ) * optSubspaceErrP 2 X k + δ * maxKSubsetErrP 2 X k := by
  let π := exactVolumeSamplingProb 2 X k
  have hπ : IsKSubsetProbDist n k π :=
    (isAlphaApproxVolumeSampling_exactVolumeSamplingProb 2 X k hvol).isKSubsetProbDist
  let f : Finset (Fin n) → ℝ :=
    fun S ↦ if S ∈ Finset.univ.powersetCard k then subsetErrP 2 X S else 0
  have hf0 : ∀ S, 0 ≤ f S := fun S ↦ by
    dsimp [f]; split_ifs; exacts [subsetErrP_nonneg 2 X S, le_rfl]
  have hfM : ∀ S, f S ≤ maxKSubsetErrP 2 X k := fun S ↦ by
    dsimp [f]; split_ifs with hS
    exacts [subsetErrP_le_maxKSubsetErrP 2 X hS, maxKSubsetErrP_nonneg 2 X k]
  have hμf : ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S =
      ∑ S ∈ Finset.univ.powersetCard k, μ S * f S :=
    Finset.sum_congr rfl fun S hS ↦ by simp only [f, hS, ↓reduceIte]
  have hπf : ∑ S ∈ Finset.univ.powersetCard k, π S * subsetErrP 2 X S =
      ∑ S ∈ Finset.univ.powersetCard k, π S * f S :=
    Finset.sum_congr rfl fun S hS ↦ by simp only [f, hS, ↓reduceIte]
  have hdiff := sum_mul_sub_le_tvDistVec_mul hμ.sum_univ hπ.sum_univ hf0 hfM
    (Finset.univ.powersetCard k)
  rw [← hμf, ← hπf] at hdiff
  have hexact := prop_l2_vol_opt_exact (k := k) X
  have hδ_mul := mul_le_mul_of_nonneg_right htv (maxKSubsetErrP_nonneg 2 X k)
  linarith

/-- Condition-ratio Pass-1 expected $\ell_2$ subset bound against any $k$-subset $S^*$. -/
theorem kSubset_expect_subsetErrP_two_subset_le_of_cond_tv {n d k : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {μ : Finset (Fin n) → ℝ} {δ : ℝ}
    (hμ : IsKSubsetProbDist n k μ) (hvol : 0 < volumeSamplingDenom 2 X k)
    (hδ : δ * maxKSubsetErrP 2 X k ≤ minKSubsetErrP 2 X k)
    (htv : tvDistVec μ (exactVolumeSamplingProb 2 X k) ≤ δ)
    {S_star : Finset (Fin n)} (hS_star : S_star ∈ Finset.univ.powersetCard k) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      (k + 2 : ℝ) * subsetErrP 2 X S_star := by
  have h1 := kSubset_expect_subsetErrP_two_le_of_tv X hμ hvol htv
  have hopt := optSubspaceErrP_le_subsetErrP 2 X (Finset.mem_powersetCard.mp hS_star).2.le
  have hmin := hδ.trans (minKSubsetErrP_le_subsetErrP 2 X hS_star)
  have hk_mul := mul_le_mul_of_nonneg_left hopt (by positivity : (0 : ℝ) ≤ k + 1)
  linarith
/-- Optimal-subspace Pass-1 expected $\ell_2$ error bound under total variation control. -/
theorem kSubset_expect_subsetErrP_two_opt_le_of_tv {n d k : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {μ : Finset (Fin n) → ℝ} {δ : ℝ}
    (hμ : IsKSubsetProbDist n k μ) (hvol : 0 < volumeSamplingDenom 2 X k)
    (hδ : δ * maxKSubsetErrP 2 X k ≤ optSubspaceErrP 2 X k)
    (htv : tvDistVec μ (exactVolumeSamplingProb 2 X k) ≤ δ) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      (k + 2 : ℝ) * optSubspaceErrP 2 X k := by
  have h1 := kSubset_expect_subsetErrP_two_le_of_tv X hμ hvol htv; linarith

/-- Pass-1 $(k + 2)$ optimal-subspace convergence of `volExchangeProb` from positive volume. -/
theorem exists_volExchangeProb_expect_le {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {S₀ : Finset (Fin n)} (hS₀ : S₀ ∈ Finset.univ.powersetCard k) (hvol : 0 < simplexVol X S₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∑ S ∈ Finset.univ.powersetCard k, volExchangeProb X k S₀ N S * subsetErrP 2 X S ≤
        (k + 2 : ℝ) * optSubspaceErrP 2 X k := by
  have hdenom := volumeSamplingDenom_pos_of_simplexVol_pos 2 X hS₀ hvol
  by_cases hopt0 : optSubspaceErrP 2 X k = 0
  · refine ⟨0, fun N _ ↦ ?_⟩
    have hexact0 : ∑ S ∈ Finset.univ.powersetCard k,
        exactVolumeSamplingProb 2 X k S * subsetErrP 2 X S = 0 :=
      le_antisymm (by simpa [hopt0] using prop_l2_vol_opt_exact (k := k) X)
        (Finset.sum_nonneg fun S _ ↦
          mul_nonneg (exactVolumeSamplingProb_nonneg 2 X k S) (subsetErrP_nonneg 2 X S))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦
      mul_nonneg (exactVolumeSamplingProb_nonneg 2 X k S) (subsetErrP_nonneg 2 X S)).mp hexact0
    have hsum0 : ∑ S ∈ Finset.univ.powersetCard k,
        volExchangeProb X k S₀ N S * subsetErrP 2 X S = 0 := Finset.sum_eq_zero fun S hS ↦ by
      by_cases hS0 : simplexVol X S = 0
      · rw [volExchangeProb_eq_zero_of_simplexVol_eq_zero X k hvol N hS0, zero_mul]
      · have hS_pos : 0 < simplexVol X S := lt_of_le_of_ne (simplexVol_nonneg X S) (Ne.symm hS0)
        have hprob_pos : 0 < exactVolumeSamplingProb 2 X k S := by
          rw [exactVolumeSamplingProb_def]; simp only [hS, ↓reduceIte]
          exact div_pos (Real.rpow_pos_of_pos hS_pos 2) hdenom
        rw [(mul_eq_zero.mp (hterm0 S hS)).resolve_left hprob_pos.ne', mul_zero]
    rw [hsum0, hopt0, mul_zero]
  · have hopt_pos : 0 < optSubspaceErrP 2 X k :=
      lt_of_le_of_ne (optSubspaceErrP_nonneg 2 X k) (Ne.symm hopt0)
    have hmax_pos : 0 < maxKSubsetErrP 2 X k := hopt_pos.trans_le
      ((optSubspaceErrP_le_subsetErrP 2 X (Finset.mem_powersetCard.mp hS₀).2.le).trans
        (subsetErrP_le_maxKSubsetErrP 2 X hS₀))
    obtain ⟨N₀, hN₀⟩ := exists_volExchangeProb_tvDistVec_le X hS₀ hvol (div_pos hopt_pos hmax_pos)
    refine ⟨N₀, fun N hN ↦ kSubset_expect_subsetErrP_two_opt_le_of_tv X
      (isKSubsetProbDist_volExchangeProb X hS₀ N) hdenom ?_ (hN₀ N hN)⟩
    exact (div_mul_cancel₀ (optSubspaceErrP 2 X k) hmax_pos.ne').le

/-- Combined Pass-1 exchange-walk guarantee packaging $k$-subset probability validity with
$(k + 2)$-approximation against both `optSubspaceErrP 2 X k` and every $k$-subset $S^*$. -/
theorem thm_l2_algo_pass1 {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {S₀ : Finset (Fin n)} (hS₀ : S₀ ∈ Finset.univ.powersetCard k) (hvol : 0 < simplexVol X S₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      IsKSubsetProbDist n k (volExchangeProb X k S₀ N) ∧
        (∑ S ∈ Finset.univ.powersetCard k, volExchangeProb X k S₀ N S * subsetErrP 2 X S ≤
          (k + 2 : ℝ) * optSubspaceErrP 2 X k) ∧
        ∀ S_star ∈ Finset.univ.powersetCard k,
          ∑ S ∈ Finset.univ.powersetCard k, volExchangeProb X k S₀ N S * subsetErrP 2 X S ≤
            (k + 2 : ℝ) * subsetErrP 2 X S_star := by
  obtain ⟨N₀, hN₀⟩ := exists_volExchangeProb_expect_le X k hS₀ hvol
  refine ⟨N₀, fun N hN ↦ ⟨isKSubsetProbDist_volExchangeProb X hS₀ N, hN₀ N hN,
    fun S_star hS_star ↦ (hN₀ N hN).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left
    (optSubspaceErrP_le_subsetErrP 2 X (Finset.mem_powersetCard.mp hS_star).2.le) (by positivity)

end Papers.arxiv_2103_11107
