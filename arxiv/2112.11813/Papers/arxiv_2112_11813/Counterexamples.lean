module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos,
   "Weak Poissonian Correlations", arXiv:2112.11813, https://arxiv.org/abs/2112.11813, DOI:
   https://doi.org/10.1007/s10231-024-01463-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11813.Definitions
public import Papers.arxiv_2112_11813.EquidistributionAndSmallScales
public import Papers.arxiv_2112_11813.ProbabilisticPPC

/-!
# Small-Scale Failure at $\beta = 1$ and Integral-Equivalence Boundary Witness

This module formalizes Section 5 of Hauke and Zafeiropoulos, *Weak Poissonian Correlations*
(`arXiv:2112.11813`), proving that small-scale sufficiency fails at $\beta = 1$: for every
$S > 0$, there exists a sequence $x : \mathbb{N} \to [0, 1]$ with
$\lim_{N \to \infty} R_2(1; s, N) = 2s$ for all $0 < s < S$ that is not equidistributed modulo $1$
and hence does not have PPC. It also records a compiling counterexample showing that the bound
$s_0 \le 1/2$ at $\beta = 0$ is sharp for the integral equivalence of pair correlations.

## Main declarations

- `Papers.arxiv_2112_11813.pairCorr_one_eq_rawPairCorrOne`: agreement of `pairCorr x 1` with
  `rawPairCorrOne x`.
- `Papers.arxiv_2112_11813.dilutedSeq`, `dilutedSeq_def`, `dilutedSeq_mul`,
  `dilutedSeq_mul_add`, `dilutedSeq_mem_Icc`: periodic dilution interleaving a sequence $y$ with a
  second sequence $z$ at step $M$.
- `Papers.arxiv_2112_11813.pairCorr_scale_eq`: contraction identity expressing
  $R_2^{c x}(1; s, N)$ as $R_2^x(1; s / c, N) - E^x(s / c, N)$.
- `Papers.arxiv_2112_11813.pairCorr_dilutedSeq_mul`: pair correlation decomposition along
  multiples $M N$.
- `Papers.arxiv_2112_11813.boundaryError_dilutedSeq_mul_le`: upper bound on the boundary error
  of a van der Corput-diluted sequence along multiples $M N$.
- `Papers.arxiv_2112_11813.not_isEquidistributedModOne_of_mem_Icc`,
  `Papers.arxiv_2112_11813.not_hasPPC_of_mem_Icc`: non-equidistribution and failure of PPC for
  sequences supported in $[0, c]$ with $c < 1$.
- `Papers.arxiv_2112_11813.exists_seq_pairCorr_lt_and_not_isEquidistributedModOne`: small-scale
  counterexample at $\beta = 1$.
- `Papers.arxiv_2112_11813.integral_equivalence_zero_erratum_witness`: witness at $\beta = 0$,
  $s_0 = 1$ that $I_0(s, N) \to s^2$ on $(0, 1)$ does not imply $R_2(0; s, N) \to 2s$ on $(0, 1)$.

## Source correspondence

Formalized from `main.tex` (`arXiv:2112.11813`), under standard
Lean axioms:

- Section 1.1 (Theorem 3 `\label{stronger_not_for_one}`) and Section 5: `dilutedSeq`,
  `pairCorr_scale_eq`,
  `pairCorr_dilutedSeq_mul`, `boundaryError_dilutedSeq_mul_le`,
  `exists_seq_pairCorr_lt_and_not_isEquidistributedModOne`.
- Section 2 (Lemma 9 `\label{integral_equivalence}` at $\beta = 0$):
  `integral_equivalence_zero_erratum_witness`.

## Formalization Notes

See `README.md#formalization-notes` for the boundary restriction $s_0 \le 1/2$ at $\beta = 0$
in Lemma 9, witnessed by
`integral_equivalence_zero_erratum_witness`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2112_11813

/-! ### 1. Subsequence Sandwich and `rawPairCorrOne` Bridge -/

private lemma exists_subseq_interval_of_le {B : ℕ → ℕ} (hB_mono : Monotone B)
    (hB_top : Filter.Tendsto B Filter.atTop Filter.atTop) (K₀ : ℕ) {N : ℕ} (hN : B K₀ ≤ N) :
    ∃ K : ℕ, K₀ ≤ K ∧ B K ≤ N ∧ N < B (K + 1) := by
  classical
  have hex : ∃ k : ℕ, N < B k := by
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp hB_top) (N + 1)
    exact ⟨k, Nat.lt_of_succ_le (hk k le_rfl)⟩
  let K₁ : ℕ := Nat.find hex
  have hK₁_gt : N < B K₁ := Nat.find_spec hex
  have hK₀_lt : K₀ < K₁ := by
    by_contra hle
    exact absurd (hB_mono (Nat.le_of_not_lt hle)) (by omega)
  refine ⟨K₁ - 1, by omega, ?_, ?_⟩
  · have hnot : ¬ N < B (K₁ - 1) := Nat.find_min hex (by omega)
    omega
  · simpa [Nat.sub_add_cancel (by omega : 1 ≤ K₁)] using hK₁_gt

private lemma pairCorr_subseq_sandwich (x : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {B₁ B₂ N : ℕ} (hB₁ : 1 ≤ B₁) (hB₁N : B₁ ≤ N) (hNB₂ : N ≤ B₂) {s : ℝ} (hs : 0 < s) :
    ((B₁ : ℝ) / (B₂ : ℝ)) ^ (2 - α) *
        pairCorr x α (s * ((B₁ : ℝ) / (B₂ : ℝ)) ^ α) B₁ ≤ pairCorr x α s N ∧
      pairCorr x α s N ≤ ((B₂ : ℝ) / (B₁ : ℝ)) ^ (2 - α) *
        pairCorr x α (s * ((B₂ : ℝ) / (B₁ : ℝ)) ^ α) B₂ := by
  have hN1 : 1 ≤ N := hB₁.trans hB₁N
  have hB₁_pos : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast hB₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hB₂_pos : (0 : ℝ) < (B₂ : ℝ) := by exact_mod_cast hN1.trans hNB₂
  rw [pairCorr_def, pairCorr_def, pairCorr_def]
  simp only [show B₁ ≠ 0 by omega, show N ≠ 0 by omega, show B₂ ≠ 0 by omega, ↓reduceIte]
  have hle_card : ∀ {A C : ℕ} {t₁ t₂ : ℝ}, A ≤ C → t₁ ≤ t₂ →
      (((Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter fun p ↦ p.1 ≠ p.2 ∧
        Real.distInt (x p.1 - x p.2) ≤ t₁).card : ℝ) ≤
      (((Finset.Icc 1 C ×ˢ Finset.Icc 1 C).filter fun p ↦ p.1 ≠ p.2 ∧
        Real.distInt (x p.1 - x p.2) ≤ t₂).card : ℝ) := fun hAC ht ↦
    Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hAC⟩, ⟨hp.1.2.1, hp.1.2.2.trans hAC⟩⟩, hp.2.1,
        hp.2.2.trans ht⟩)
  constructor
  · set c₁ : ℝ := (((Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₁).filter fun p ↦ p.1 ≠ p.2 ∧
        Real.distInt (x p.1 - x p.2) ≤ s * ((B₁ : ℝ) / (B₂ : ℝ)) ^ α / (B₁ : ℝ) ^ α).card : ℝ)
    rw [Real.div_rpow hB₁_pos.le hB₂_pos.le,
      show (B₁ : ℝ) ^ (2 - α) / (B₂ : ℝ) ^ (2 - α) * (c₁ / (B₁ : ℝ) ^ (2 - α)) =
          c₁ / (B₂ : ℝ) ^ (2 - α) by field_simp [(Real.rpow_pos_of_pos hB₁_pos (2 - α)).ne']]
    refine div_le_div₀ (Nat.cast_nonneg _) (hle_card hB₁N ?_)
      (Real.rpow_pos_of_pos hN_pos (2 - α))
      (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hNB₂) (by linarith))
    rw [Real.div_rpow hB₁_pos.le hB₂_pos.le,
      show s * ((B₁ : ℝ) ^ α / (B₂ : ℝ) ^ α) / (B₁ : ℝ) ^ α = s / (B₂ : ℝ) ^ α by
        field_simp [(Real.rpow_pos_of_pos hB₁_pos α).ne']]
    exact div_le_div_of_nonneg_left hs.le (Real.rpow_pos_of_pos hN_pos α)
      (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hNB₂) hα0)
  · set c₂ : ℝ := (((Finset.Icc 1 B₂ ×ˢ Finset.Icc 1 B₂).filter fun p ↦ p.1 ≠ p.2 ∧
        Real.distInt (x p.1 - x p.2) ≤ s * ((B₂ : ℝ) / (B₁ : ℝ)) ^ α / (B₂ : ℝ) ^ α).card : ℝ)
    rw [Real.div_rpow hB₂_pos.le hB₁_pos.le,
      show (B₂ : ℝ) ^ (2 - α) / (B₁ : ℝ) ^ (2 - α) * (c₂ / (B₂ : ℝ) ^ (2 - α)) =
          c₂ / (B₁ : ℝ) ^ (2 - α) by field_simp [(Real.rpow_pos_of_pos hB₂_pos (2 - α)).ne']]
    refine div_le_div₀ (Nat.cast_nonneg _) (hle_card hNB₂ ?_)
      (Real.rpow_pos_of_pos hB₁_pos (2 - α))
      (Real.rpow_le_rpow hB₁_pos.le (by exact_mod_cast hB₁N) (by linarith))
    rw [Real.div_rpow hB₂_pos.le hB₁_pos.le,
      show s * ((B₂ : ℝ) ^ α / (B₁ : ℝ) ^ α) / (B₂ : ℝ) ^ α = s / (B₁ : ℝ) ^ α by
        field_simp [(Real.rpow_pos_of_pos hB₂_pos α).ne']]
    exact div_le_div_of_nonneg_left hs.le (Real.rpow_pos_of_pos hB₁_pos α)
      (Real.rpow_le_rpow hB₁_pos.le (by exact_mod_cast hB₁N) hα0)

private lemma tendsto_pairCorr_of_subseq_Ioo {x : ℕ → ℝ} {B : ℕ → ℕ} {α c s₀ : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (hc : 0 ≤ c) (hB_mono : Monotone B) (hB_pos : ∀ K ≥ 1, 1 ≤ B K)
    (hB_top : Filter.Tendsto B Filter.atTop Filter.atTop)
    (hB_ratio : Filter.Tendsto (fun K ↦ (B (K + 1) : ℝ) / (B K : ℝ)) Filter.atTop (nhds 1))
    (hsub : ∀ u : ℝ, 0 < u → u < s₀ →
      Filter.Tendsto (fun K ↦ pairCorr x α u (B K)) Filter.atTop (nhds (c * u)))
    {s : ℝ} (hs0 : 0 < s) (hs : s < s₀) :
    Filter.Tendsto (fun N ↦ pairCorr x α s N) Filter.atTop (nhds (c * s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden_pos : (0 : ℝ) < 4 * (c + 1) := by linarith
  set δ : ℝ := min (min (s / 2) ((s₀ - s) / 2)) (ε / (4 * (c + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hden_pos)
  set u₁ : ℝ := s - δ
  set u₂ : ℝ := s + δ
  have hu₁_pos : 0 < u₁ := by
    have : δ ≤ s / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hu₁_lt : u₁ < s := by linarith
  have hu₂_gt : s < u₂ := by linarith
  have hu₂_lt : u₂ < s₀ := by
    have : δ ≤ (s₀ - s) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hcδ : c * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (c + 1)) := min_le_right _ _
    have h2 : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc c * δ ≤ c * (ε / (4 * (c + 1))) := mul_le_mul_of_nonneg_left h1 hc
      _ = (ε / 4) * (c / (c + 1)) := by field_simp [show c + 1 ≠ 0 by linarith]
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε / 4 := mul_one _
  let θ : ℕ → ℝ := fun K ↦ (B K : ℝ) / (B (K + 1) : ℝ)
  let ρ : ℕ → ℝ := fun K ↦ (B (K + 1) : ℝ) / (B K : ℝ)
  have hθ_lim : Filter.Tendsto θ Filter.atTop (nhds 1) := by
    have hinv := hB_ratio.inv₀ one_ne_zero
    simp only [inv_one] at hinv
    exact hinv.congr fun K ↦ by simp [θ, inv_div]
  have hθp : Filter.Tendsto (fun K ↦ (θ K) ^ (2 - α)) Filter.atTop (nhds 1) := by
    simpa [Real.one_rpow] using hθ_lim.rpow_const (Or.inl one_ne_zero)
  have hθq : Filter.Tendsto (fun K ↦ s * (θ K) ^ α) Filter.atTop (nhds s) := by
    simpa [Real.one_rpow, mul_one] using
      tendsto_const_nhds.mul (hθ_lim.rpow_const (Or.inl one_ne_zero))
  have hρp : Filter.Tendsto (fun K ↦ (ρ K) ^ (2 - α)) Filter.atTop (nhds 1) := by
    simpa [Real.one_rpow] using hB_ratio.rpow_const (Or.inl one_ne_zero)
  have hρq : Filter.Tendsto (fun K ↦ s * (ρ K) ^ α) Filter.atTop (nhds s) := by
    simpa [Real.one_rpow, mul_one] using
      tendsto_const_nhds.mul (hB_ratio.rpow_const (Or.inl one_ne_zero))
  have hlo_lim : Filter.Tendsto (fun K ↦ (θ K) ^ (2 - α) * pairCorr x α u₁ (B K))
      Filter.atTop (nhds (c * u₁)) := by
    simpa using hθp.mul (hsub u₁ hu₁_pos (hu₁_lt.trans hs))
  have hhi_lim : Filter.Tendsto (fun K ↦ (ρ K) ^ (2 - α) * pairCorr x α u₂ (B (K + 1)))
      Filter.atTop (nhds (c * u₂)) := by
    simpa using hρp.mul ((hsub u₂ (hs0.trans hu₂_gt) hu₂_lt).comp (Filter.tendsto_add_atTop_nat 1))
  have hcu₁ : c * s - ε < c * u₁ := by
    have : c * u₁ = c * s - c * δ := by simp only [u₁]; ring
    linarith
  have hcu₂ : c * u₂ < c * s + ε := by
    have : c * u₂ = c * s + c * δ := by simp only [u₂]; ring
    linarith
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and
    ((hθq.eventually (Ici_mem_nhds hu₁_lt)).and ((hρq.eventually (Iic_mem_nhds hu₂_gt)).and
    ((hlo_lim.eventually (Ioi_mem_nhds hcu₁)).and (hhi_lim.eventually (Iio_mem_nhds hcu₂))))))
  refine ⟨B K₀, fun N hN ↦ ?_⟩
  obtain ⟨K, hKK₀, hBK_le, hN_lt⟩ := exists_subseq_interval_of_le hB_mono hB_top K₀ hN
  obtain ⟨hK1, hu₁_le, hu₂_ge, hlo_lt, hhi_lt⟩ := hK₀ K hKK₀
  have hBK_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hB_pos K hK1
  have hBK1_pos : (0 : ℝ) < (B (K + 1) : ℝ) := by exact_mod_cast hB_pos (K + 1) (by omega)
  obtain ⟨hsand_lo, hsand_hi⟩ :=
    pairCorr_subseq_sandwich x hα0 hα2 (hB_pos K hK1) hBK_le hN_lt.le hs0
  have hlo : (θ K) ^ (2 - α) * pairCorr x α u₁ (B K) ≤ pairCorr x α s N :=
    (mul_le_mul_of_nonneg_left (pairCorr_mono_s x α hu₁_le (B K))
      (Real.rpow_nonneg (div_nonneg hBK_pos.le hBK1_pos.le) _)).trans hsand_lo
  have hhi : pairCorr x α s N ≤ (ρ K) ^ (2 - α) * pairCorr x α u₂ (B (K + 1)) :=
    hsand_hi.trans (mul_le_mul_of_nonneg_left (pairCorr_mono_s x α hu₂_ge (B (K + 1)))
      (Real.rpow_nonneg (div_nonneg hBK1_pos.le hBK_pos.le) _))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- At $\beta = 1$, `pairCorr` agrees with `rawPairCorrOne`. -/
theorem pairCorr_one_eq_rawPairCorrOne (x : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    pairCorr x 1 s N = rawPairCorrOne x s N := by
  rw [pairCorr_def, rawPairCorrOne_def]
  split_ifs
  · rfl
  · simp [show (2 : ℝ) - 1 = 1 by norm_num]

/-! ### 2. Periodic Dilution Sequence and Pair-Count Decomposition -/

/-- Periodic dilution interleaving `y` and `z` with step `M`: at multiples `k * M` it takes
`z k`, and at `k * M + r` (`1 ≤ r < M`) it takes `y (k * (M - 1) + r)`. -/
def dilutedSeq (y z : ℕ → ℝ) (M : ℕ) (n : ℕ) : ℝ :=
  if n % M = 0 then z (n / M) else y ((n / M) * (M - 1) + n % M)

/-- Definitional equality for `Papers.arxiv_2112_11813.dilutedSeq`. -/
theorem dilutedSeq_def (y z : ℕ → ℝ) (M : ℕ) :
    dilutedSeq y z M =
      fun n ↦ if n % M = 0 then z (n / M) else y ((n / M) * (M - 1) + n % M) := by
  rfl

/-- Evaluation of `dilutedSeq` at positive multiples `k * M`. -/
theorem dilutedSeq_mul (y z : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    dilutedSeq y z M (k * M) = z k := by
  rw [dilutedSeq_def]
  simp [Nat.mul_mod_left, Nat.mul_div_cancel k (by omega : 0 < M)]

/-- Evaluation of `dilutedSeq` at non-multiples `k * M + r` with `1 ≤ r < M`. -/
theorem dilutedSeq_mul_add (y z : ℕ → ℝ) {M : ℕ} (k : ℕ) {r : ℕ} (hr0 : 1 ≤ r) (hrM : r < M) :
    dilutedSeq y z M (k * M + r) = y (k * (M - 1) + r) := by
  have hM0 : 0 < M := lt_of_lt_of_le (by omega : 0 < r) hrM.le
  have hmod : (k * M + r) % M = r := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrM]
  have hdiv : (k * M + r) / M = k := by
    rw [Nat.mul_comm k M, Nat.mul_add_div hM0, Nat.div_eq_of_lt hrM, add_zero]
  rw [dilutedSeq_def]
  simp only [hmod, show r ≠ 0 by omega, ↓reduceIte, hdiv]

/-- If `y` and `z` take values in $[0, 1]$, then so does `dilutedSeq y z M`. -/
theorem dilutedSeq_mem_Icc {y z : ℕ → ℝ} (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ n, z n ∈ Set.Icc (0 : ℝ) 1) (M n : ℕ) :
    dilutedSeq y z M n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dilutedSeq_def]
  dsimp only
  split_ifs
  · exact hz _
  · exact hy _

private lemma card_dilutedSeq_pairs (y z : ℕ → ℝ) {M N : ℕ} (hM : 2 ≤ M)
    (P : ℝ → ℝ → Prop) [DecidableRel P] (hPsym : ∀ a b, P a b ↔ P b a) :
    ((Finset.Icc 1 (M * N) ×ˢ Finset.Icc 1 (M * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ P (dilutedSeq y z M p.1) (dilutedSeq y z M p.2)).card =
      ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ P (y p.1) (y p.2)).card +
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        p.1 ≠ p.2 ∧ P (z p.1) (z p.2)).card +
      2 * ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 N).filter fun p ↦
        P (y p.1) (z p.2)).card := by
  have hM1 : 1 ≤ M := by omega
  have hM1' : 0 < M - 1 := by omega
  let S := (Finset.Icc 1 (M * N) ×ˢ Finset.Icc 1 (M * N)).filter fun p ↦
    p.1 ≠ p.2 ∧ P (dilutedSeq y z M p.1) (dilutedSeq y z M p.2)
  let S_yy := S.filter fun p ↦ p.1 % M ≠ 0 ∧ p.2 % M ≠ 0
  let S_zz := S.filter fun p ↦ p.1 % M = 0 ∧ p.2 % M = 0
  let S_yz := S.filter fun p ↦ p.1 % M ≠ 0 ∧ p.2 % M = 0
  let S_zy := S.filter fun p ↦ p.1 % M = 0 ∧ p.2 % M ≠ 0
  have hS_part : S.card = S_yy.card + S_zz.card + S_yz.card + S_zy.card := by
    have hdisj1 : Disjoint S_yy S_zz :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.1 h2.1
    have hdisj2 : Disjoint (S_yy ∪ S_zz) S_yz :=
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [S_yy, S_zz, S_yz, Finset.mem_union, Finset.mem_filter] at hp1 hp2
        rcases hp1 with ⟨_, _, h2⟩ | ⟨_, h1, _⟩
        · exact h2 hp2.2.2
        · exact hp2.2.1 h1
    have hdisj3 : Disjoint (S_yy ∪ S_zz ∪ S_yz) S_zy :=
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [S_yy, S_zz, S_yz, S_zy, Finset.mem_union, Finset.mem_filter] at hp1 hp2
        rcases hp1 with (⟨_, h1, _⟩ | ⟨_, _, h2⟩) | ⟨_, h1, _⟩
        · exact h1 hp2.2.1
        · exact hp2.2.2 h2
        · exact h1 hp2.2.1
    have hunion : S_yy ∪ S_zz ∪ S_yz ∪ S_zy = S := by
      ext p
      simp only [S_yy, S_zz, S_yz, S_zy, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : p.1 % M = 0 <;> by_cases h2 : p.2 % M = 0 <;> tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1]
  let φ : ℕ → ℕ := fun j ↦ ((j - 1) / (M - 1)) * M + ((j - 1) % (M - 1) + 1)
  have hφ_mem : ∀ {j : ℕ}, 1 ≤ j → j ≤ (M - 1) * N →
      1 ≤ φ j ∧ φ j ≤ M * N ∧ φ j % M ≠ 0 ∧ dilutedSeq y z M (φ j) = y j := by
    intro j hj1 hjN
    let q := (j - 1) / (M - 1)
    let r := (j - 1) % (M - 1) + 1
    have hr1 : 1 ≤ r := by omega
    have hrM : r < M := by have := Nat.mod_lt (j - 1) hM1'; omega
    have hj_eq : q * (M - 1) + r = j := by
      have hdm : (M - 1) * q + (j - 1) % (M - 1) = j - 1 := Nat.div_add_mod (j - 1) (M - 1)
      have hcomm : q * (M - 1) = (M - 1) * q := Nat.mul_comm _ _
      omega
    have hqN : q < N := by
      by_contra hge
      have hge' : N ≤ q := Nat.le_of_not_lt hge
      have : (M - 1) * N ≤ (M - 1) * q := Nat.mul_le_mul_left (M - 1) hge'
      have hcomm : q * (M - 1) = (M - 1) * q := Nat.mul_comm _ _
      omega
    have hφ_le : q * M + r ≤ M * N := by
      have hq1 : q + 1 ≤ N := hqN
      have hmul : (q + 1) * M ≤ N * M := Nat.mul_le_mul_right M hq1
      rw [Nat.add_mul, one_mul, Nat.mul_comm N M] at hmul
      omega
    refine ⟨by dsimp [φ]; omega, by dsimp [φ]; exact hφ_le, ?_, ?_⟩
    · dsimp [φ]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrM]
      omega
    · dsimp [φ]
      rw [dilutedSeq_mul_add y z q hr1 hrM, hj_eq]
  have hφ_inv : ∀ {n : ℕ}, 1 ≤ n → n ≤ M * N → n % M ≠ 0 →
      let j := (n / M) * (M - 1) + n % M
      1 ≤ j ∧ j ≤ (M - 1) * N ∧ φ j = n := by
    intro n hn1 hnN hmod
    let q := n / M
    let r := n % M
    have hr1 : 1 ≤ r := by omega
    have hrM : r < M := Nat.mod_lt n (by omega)
    have hn_eq : q * M + r = n := by
      have hdm : M * q + r = n := Nat.div_add_mod n M
      have hcomm : q * M = M * q := Nat.mul_comm _ _
      omega
    have hqN : q < N := by
      by_contra hge
      have hge' : N ≤ q := Nat.le_of_not_lt hge
      have : N * M ≤ q * M := Nat.mul_le_mul_right M hge'
      rw [Nat.mul_comm N M] at this
      omega
    have hj_le : q * (M - 1) + r ≤ (M - 1) * N := by
      have hq1 : q + 1 ≤ N := hqN
      have hmul : (q + 1) * (M - 1) ≤ N * (M - 1) := Nat.mul_le_mul_right (M - 1) hq1
      rw [Nat.add_mul, one_mul, Nat.mul_comm N (M - 1)] at hmul
      omega
    have hsub : q * (M - 1) + r - 1 = q * (M - 1) + (r - 1) := by omega
    have hr1_lt : r - 1 < M - 1 := by omega
    have hdiv' : (q * (M - 1) + r - 1) / (M - 1) = q := by
      rw [hsub, Nat.mul_comm q (M - 1), Nat.mul_add_div hM1', Nat.div_eq_of_lt hr1_lt, add_zero]
    have hmod' : (q * (M - 1) + r - 1) % (M - 1) = r - 1 := by
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
    refine ⟨by omega, hj_le, ?_⟩
    dsimp [φ]
    rw [hdiv', hmod']
    omega
  have hφ_inj : ∀ {j₁ j₂ : ℕ}, 1 ≤ j₁ → 1 ≤ j₂ → φ j₁ = φ j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ hEq
    have hr1 : (j₁ - 1) % (M - 1) + 1 < M := by have := Nat.mod_lt (j₁ - 1) hM1'; omega
    have hr2 : (j₂ - 1) % (M - 1) + 1 < M := by have := Nat.mod_lt (j₂ - 1) hM1'; omega
    have hq := congrArg (· / M) hEq
    have hr := congrArg (· % M) hEq
    dsimp [φ] at hq hr
    rw [Nat.mul_comm ((j₁ - 1) / (M - 1)) M, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hr1, add_zero, Nat.mul_comm ((j₂ - 1) / (M - 1)) M,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr2, add_zero] at hq
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr2] at hr
    have hdm1 := Nat.div_add_mod (j₁ - 1) (M - 1)
    have hdm2 := Nat.div_add_mod (j₂ - 1) (M - 1)
    rw [hq] at hdm1
    omega
  have h_yy : S_yy.card =
      ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ P (y p.1) (y p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      obtain ⟨h1a, h1b, h1m, h1d⟩ := hφ_mem hp.1.1.1 hp.1.1.2
      obtain ⟨h2a, h2b, h2m, h2d⟩ := hφ_mem hp.1.2.1 hp.1.2.2
      simp only [S_yy, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, fun heq ↦ hp.2.1 (hφ_inj hp.1.1.1 hp.1.2.1 heq), ?_⟩,
        h1m, h2m⟩
      rw [h1d, h2d]
      exact hp.2.2
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext (hφ_inj hp₁.1.1.1 hp₂.1.1.1 h1) (hφ_inj hp₁.1.2.1 hp₂.1.2.1 h2)
    · intro p hp
      simp only [S_yy, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      obtain ⟨h1a, h1b, h1eq⟩ := hφ_inv hp.1.1.1.1 hp.1.1.1.2 hp.2.1
      obtain ⟨h2a, h2b, h2eq⟩ := hφ_inv hp.1.1.2.1 hp.1.1.2.2 hp.2.2
      set j₁ := (p.1 / M) * (M - 1) + p.1 % M
      set j₂ := (p.2 / M) * (M - 1) + p.2 % M
      obtain ⟨_, _, _, h1d⟩ := hφ_mem h1a h1b
      obtain ⟨_, _, _, h2d⟩ := hφ_mem h2a h2b
      refine ⟨(j₁, j₂), ?_, Prod.ext h1eq h2eq⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, fun heq ↦ hp.1.2.1 (by rw [← h1eq, ← h2eq, heq]), ?_⟩
      rw [← h1d, ← h2d, h1eq, h2eq]
      exact hp.1.2.2
  have h_zz : S_zz.card =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ P (z p.1) (z p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (p.1 * M, p.2 * M)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [S_zz, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have h1le : p.1 * M ≤ M * N := by rw [Nat.mul_comm M N]; exact Nat.mul_le_mul_right M hp.1.1.2
      have h2le : p.2 * M ≤ M * N := by rw [Nat.mul_comm M N]; exact Nat.mul_le_mul_right M hp.1.2.2
      refine ⟨⟨⟨⟨by nlinarith, h1le⟩, ⟨by nlinarith, h2le⟩⟩,
        fun heq ↦ hp.2.1 (Nat.eq_of_mul_eq_mul_right (by omega) heq), ?_⟩,
        Nat.mul_mod_left _ _, Nat.mul_mod_left _ _⟩
      rw [dilutedSeq_mul y z hM1, dilutedSeq_mul y z hM1]
      exact hp.2.2
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega) (congrArg Prod.fst hEq))
        (Nat.eq_of_mul_eq_mul_right (by omega) (congrArg Prod.snd hEq))
    · intro p hp
      simp only [S_zz, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have h1eq : p.1 / M * M = p.1 := by
        have hdm := Nat.div_add_mod p.1 M; rw [hp.2.1, add_zero, Nat.mul_comm] at hdm; exact hdm
      have h2eq : p.2 / M * M = p.2 := by
        have hdm := Nat.div_add_mod p.2 M; rw [hp.2.2, add_zero, Nat.mul_comm] at hdm; exact hdm
      have h1lo : 1 ≤ p.1 / M := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at h1eq; omega
      have h2lo : 1 ≤ p.2 / M := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at h2eq; omega
      have h1hi : p.1 / M ≤ N := by
        have : p.1 / M * M ≤ N * M := by rw [h1eq, Nat.mul_comm]; exact hp.1.1.1.2
        exact Nat.le_of_mul_le_mul_right this (by omega)
      have h2hi : p.2 / M ≤ N := by
        have : p.2 / M * M ≤ N * M := by rw [h2eq, Nat.mul_comm]; exact hp.1.1.2.2
        exact Nat.le_of_mul_le_mul_right this (by omega)
      refine ⟨(p.1 / M, p.2 / M), ?_, Prod.ext h1eq h2eq⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, fun heq ↦ hp.1.2.1 (by rw [← h1eq, ← h2eq, heq]), ?_⟩
      have hd1 := dilutedSeq_mul y z hM1 (p.1 / M)
      have hd2 := dilutedSeq_mul y z hM1 (p.2 / M)
      rw [h1eq] at hd1; rw [h2eq] at hd2
      rw [← hd1, ← hd2]
      exact hp.1.2.2
  have h_yz : S_yz.card =
      ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 N).filter fun p ↦ P (y p.1) (z p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (φ p.1, p.2 * M)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      obtain ⟨h1a, h1b, h1m, h1d⟩ := hφ_mem hp.1.1.1 hp.1.1.2
      have h2le : p.2 * M ≤ M * N := by rw [Nat.mul_comm M N]; exact Nat.mul_le_mul_right M hp.1.2.2
      simp only [S_yz, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨h1a, h1b⟩, ⟨by nlinarith, h2le⟩⟩,
        fun heq ↦ h1m (by rw [heq, Nat.mul_mod_left]), ?_⟩, h1m, Nat.mul_mod_left _ _⟩
      rw [h1d, dilutedSeq_mul y z hM1]
      exact hp.2
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      exact Prod.ext (hφ_inj hp₁.1.1.1 hp₂.1.1.1 (congrArg Prod.fst hEq))
        (Nat.eq_of_mul_eq_mul_right (by omega) (congrArg Prod.snd hEq))
    · intro p hp
      simp only [S_yz, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      obtain ⟨h1a, h1b, h1eq⟩ := hφ_inv hp.1.1.1.1 hp.1.1.1.2 hp.2.1
      set j₁ := (p.1 / M) * (M - 1) + p.1 % M
      obtain ⟨_, _, _, h1d⟩ := hφ_mem h1a h1b
      have h2eq : p.2 / M * M = p.2 := by
        have hdm := Nat.div_add_mod p.2 M; rw [hp.2.2, add_zero, Nat.mul_comm] at hdm; exact hdm
      have h2lo : 1 ≤ p.2 / M := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at h2eq; omega
      have h2hi : p.2 / M ≤ N := by
        have : p.2 / M * M ≤ N * M := by rw [h2eq, Nat.mul_comm]; exact hp.1.1.2.2
        exact Nat.le_of_mul_le_mul_right this (by omega)
      refine ⟨(j₁, p.2 / M), ?_, Prod.ext h1eq h2eq⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨h1a, h1b⟩, ⟨h2lo, h2hi⟩⟩, ?_⟩
      have hd2 := dilutedSeq_mul y z hM1 (p.2 / M)
      rw [h2eq] at hd2
      rw [← h1d, h1eq, ← hd2]
      exact hp.1.2.2
  have h_zy : S_zy.card = S_yz.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S_zy, S_yz, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.1.symm, (hPsym _ _).mp hp.1.2.2⟩, hp.2.2, hp.2.1⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp
      simp only [S_zy, S_yz, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨(p.2, p.1),
        ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.1.symm, (hPsym _ _).mp hp.1.2.2⟩, hp.2.2, hp.2.1⟩, rfl⟩
  rw [hS_part, h_yy, h_zz, h_zy, h_yz]
  omega

/-- Pair correlation decomposition of a diluted sequence along multiples $M N$ for $M \ge 2$ and
$N \ge 1$. When $z = \mathrm{vdcSeq}$, the cross-correlation term equals `vdcCrossCorr y M s N`. -/
theorem pairCorr_dilutedSeq_mul (y : ℕ → ℝ) {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (s : ℝ) :
    pairCorr (dilutedSeq y vdcSeq M) 1 s (M * N) =
      (((M : ℝ) - 1) / (M : ℝ)) *
          pairCorr y 1 (s * ((M : ℝ) - 1) / (M : ℝ)) ((M - 1) * N) +
        (1 / (M : ℝ)) * pairCorr vdcSeq 1 (s / (M : ℝ)) N +
        (2 / (M : ℝ)) * vdcCrossCorr y M s N := by
  classical
  have hMN : 1 ≤ M * N := Nat.mul_pos (by omega) hN
  have hM1N : 1 ≤ (M - 1) * N := Nat.mul_pos (by omega) hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1_pos : (0 : ℝ) < ((M : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM1_cast : (((M - 1 : ℕ) : ℝ)) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
  let P : ℝ → ℝ → Prop := fun a b ↦ Real.distInt (a - b) ≤ s / ((M * N : ℕ) : ℝ)
  have hPsym : ∀ a b, P a b ↔ P b a := fun a b ↦ by
    dsimp [P]; rw [Real.distInt_sub_comm]
  have hcard := card_dilutedSeq_pairs y vdcSeq (N := N) hM P hPsym
  rw [pairCorr_one_eq_rawPairCorrOne, pairCorr_one_eq_rawPairCorrOne,
    pairCorr_one_eq_rawPairCorrOne, rawPairCorrOne_of_pos _ _ hMN, rawPairCorrOne_of_pos _ _ hM1N,
    rawPairCorrOne_of_pos _ _ hN, vdcCrossCorr_of_pos _ _ _ hN]
  have hP_y : ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ P (y p.1) (y p.2)) =
      ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
        p.1 ≠ p.2 ∧
          Real.distInt (y p.1 - y p.2) ≤
            s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ)) := by
    refine Finset.filter_congr fun p _ ↦ and_congr_right fun _ ↦ ?_
    dsimp [P]
    rw [show s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) = s / ((M * N : ℕ) : ℝ) by
      push_cast; rw [hM1_cast]; field_simp [hM_pos.ne', hM1_pos.ne', hN_pos.ne']]
  have hP_z : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        p.1 ≠ p.2 ∧ P (vdcSeq p.1) (vdcSeq p.2)) =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (vdcSeq p.1 - vdcSeq p.2) ≤ s / (M : ℝ) / (N : ℝ)) := by
    refine Finset.filter_congr fun p _ ↦ and_congr_right fun _ ↦ ?_
    dsimp [P]
    rw [show s / (M : ℝ) / (N : ℝ) = s / ((M * N : ℕ) : ℝ) by
      push_cast; field_simp [hM_pos.ne', hN_pos.ne']]
  have hP_yz : ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 N).filter fun p ↦
        P (y p.1) (vdcSeq p.2)) =
      ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 N).filter fun p ↦
        Real.distInt (y p.1 - vdcSeq p.2) ≤ s / ((M : ℝ) * (N : ℝ))) := by
    refine Finset.filter_congr fun p _ ↦ ?_
    dsimp [P]; push_cast; rfl
  have hcard_r : ((((Finset.Icc 1 (M * N) ×ˢ Finset.Icc 1 (M * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2) ≤
          s / ((M * N : ℕ) : ℝ)).card : ℝ)) =
      ((((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤
          s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ)).card : ℝ)) +
      ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (vdcSeq p.1 - vdcSeq p.2) ≤ s / (M : ℝ) / (N : ℝ)).card : ℝ)) +
      2 * ((((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 N).filter fun p ↦
        Real.distInt (y p.1 - vdcSeq p.2) ≤ s / ((M : ℝ) * (N : ℝ))).card : ℝ)) := by
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) hcard
    push_cast at this
    rwa [hP_y, hP_z, hP_yz] at this
  rw [hcard_r]
  set cy : ℝ := ((((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
    p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤
      s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ)).card : ℝ))
  set cz : ℝ := ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
    p.1 ≠ p.2 ∧ Real.distInt (vdcSeq p.1 - vdcSeq p.2) ≤ s / (M : ℝ) / (N : ℝ)).card : ℝ))
  set cyz : ℝ := ((((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 N).filter fun p ↦
    Real.distInt (y p.1 - vdcSeq p.2) ≤ s / ((M : ℝ) * (N : ℝ))).card : ℝ))
  push_cast
  rw [hM1_cast]
  field_simp [hM_pos.ne', hM1_pos.ne', hN_pos.ne']

/-! ### 3. Contraction Identity and Boundary Error Estimate -/

/-- Contraction identity for pair correlations at $\beta = 1$: for $x : \mathbb{N} \to [0, 1]$ and
$0 < c < 1$, whenever $(s / c) / N < \min(1 / c - 1, 1 / 2)$, contracting $x$ by $c$ satisfies
$R_2^{c x}(1; s, N) = R_2^x(1; s / c, N) - E^x(s / c, N)$. -/
theorem pairCorr_scale_eq {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) {c s : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) {N : ℕ} (hN : 1 ≤ N)
    (ht1 : (s / c) / (N : ℝ) < 1 / c - 1) (ht2 : (s / c) / (N : ℝ) < 1 / 2) :
    pairCorr (fun n ↦ c * x n) 1 s N = pairCorr x 1 (s / c) N - boundaryError x (s / c) N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set t : ℝ := (s / c) / (N : ℝ)
  have hct : c * t = s / (N : ℝ) := by
    simp only [t]; field_simp [hc0.ne', hN_pos.ne']
  have hiff : ∀ {u : ℝ}, u ∈ Set.Icc (-1 : ℝ) 1 →
      (Real.distInt (c * u) ≤ s / (N : ℝ) ↔ Real.distInt u ≤ t ∧ |u| < 1 - t) := by
    intro u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    have hstep1 : Real.distInt (c * u) ≤ s / (N : ℝ) ↔ |u| ≤ t := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (c * u)
        rw [hk] at h
        have hk0 : k = 0 := by
          by_contra hkne
          have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
            exact_mod_cast this
          have hcu : |c * u| ≤ c := by
            rw [abs_mul, abs_of_pos hc0]
            exact mul_le_of_le_one_right hc0.le hu_abs
          have htri : |(k : ℝ)| - |c * u| ≤ |c * u - (k : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (k : ℝ) (c * u)
            rwa [abs_sub_comm] at this
          have hsc : 1 - c ≤ s / (N : ℝ) := by linarith
          have hdiv : (1 - c) / c ≤ (s / (N : ℝ)) / c := div_le_div_of_nonneg_right hsc hc0.le
          have h1 : (1 - c) / c = 1 / c - 1 := by field_simp [hc0.ne']
          have h2 : (s / (N : ℝ)) / c = t := by simp only [t]; ring
          linarith
        subst hk0
        simp only [Int.cast_zero, sub_zero, abs_mul, abs_of_pos hc0] at h
        rw [← hct] at h
        exact le_of_mul_le_mul_left h hc0
      · have hcu : |c * u| ≤ s / (N : ℝ) := by
          rw [abs_mul, abs_of_pos hc0, ← hct]
          exact mul_le_mul_of_nonneg_left h hc0.le
        exact (Real.distInt_le_abs _).trans hcu
    rw [hstep1]
    refine ⟨fun h ↦ ⟨(Real.distInt_le_abs u).trans h, by linarith⟩, fun ⟨hd, hlt⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq u
    rw [hk] at hd
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hkneg | hkpos
      · rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hklt
        · simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add] at hd
          have : u ≤ -1 + t := by linarith [(abs_le.mp hd).2]
          have : 1 - t ≤ |u| := by linarith [neg_le_abs u]
          linarith
        · have hk_le : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
          linarith [(abs_le.mp hd).2, hu.1]
      · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hkgt
        · simp only [Int.cast_one] at hd
          have : 1 - t ≤ u := by linarith [(abs_le.mp hd).1]
          have : 1 - t ≤ |u| := this.trans (le_abs_self u)
          linarith
        · have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          linarith [(abs_le.mp hd).1, hu.2]
    subst hk0
    simpa using hd
  rw [pairCorr_one_eq_rawPairCorrOne, pairCorr_one_eq_rawPairCorrOne,
    rawPairCorrOne_of_pos _ _ hN, rawPairCorrOne_of_pos _ _ hN, boundaryError_of_pos _ _ hN,
    ← sub_div]
  congr 1
  let P := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let S := P.filter fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ t
  let A := P.filter fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (c * x p.1 - c * x p.2) ≤ s / (N : ℝ)
  let E := P.filter fun p ↦
    p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ t ∧ 1 - t ≤ |x p.1 - x p.2|
  have hA_eq : A = P.filter fun p ↦
      p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ t ∧ |x p.1 - x p.2| < 1 - t := by
    refine Finset.filter_congr fun p _ ↦ and_congr_right fun _ ↦ ?_
    have hdiff : x p.1 - x p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 := hx p.1; have h2 := hx p.2
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rw [← mul_sub]
    exact hiff hdiff
  have hdisj : Disjoint A E := by
    rw [hA_eq]
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.2
  have hunion : A ∪ E = S := by
    rw [hA_eq]
    ext p
    simp only [S, E, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, hne, hd, _⟩ | ⟨hp, hne, hd, _⟩) <;> exact ⟨hp, hne, hd⟩
    · rintro ⟨hp, hne, hd⟩
      rcases lt_or_ge |x p.1 - x p.2| (1 - t) with hlt | hge
      · exact Or.inl ⟨hp, hne, hd, hlt⟩
      · exact Or.inr ⟨hp, hne, hd, hge⟩
  have hcard : A.card + E.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard_r : (A.card : ℝ) + (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard
  dsimp [A, S, E, P, t] at hcard_r ⊢
  linarith

/-- Boundary error estimate for a van der Corput-diluted sequence along multiples $M N$: when
$y : \mathbb{N} \to [0, 1]$, $M \ge 2$, $N \ge 1$, and $s / M < 1 / 2$, all boundary pairs
involving `vdcSeq` vanish, yielding
$E^{\mathfrak{X}}(s, M N) \le \frac{M - 1}{M} E^{y}(s (M - 1) / M, (M - 1) N)$. -/
theorem boundaryError_dilutedSeq_mul_le {y : ℕ → ℝ} (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1)
    {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) {s : ℝ} (hs : s / (M : ℝ) < 1 / 2) :
    boundaryError (dilutedSeq y vdcSeq M) s (M * N) ≤
      (((M : ℝ) - 1) / (M : ℝ)) *
        boundaryError y (s * ((M : ℝ) - 1) / (M : ℝ)) ((M - 1) * N) := by
  classical
  have hMN : 1 ≤ M * N := Nat.mul_pos (by omega) hN
  have hM1N : 1 ≤ (M - 1) * N := Nat.mul_pos (by omega) hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1_pos : (0 : ℝ) < ((M : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM1_cast : (((M - 1 : ℕ) : ℝ)) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
  let t : ℝ := s / ((M * N : ℕ) : ℝ)
  let P : ℝ → ℝ → Prop := fun a b ↦ Real.distInt (a - b) ≤ t ∧ 1 - t ≤ |a - b|
  have hPsym : ∀ a b, P a b ↔ P b a := fun a b ↦ by
    dsimp [P]; rw [Real.distInt_sub_comm, abs_sub_comm]
  have hcard := card_dilutedSeq_pairs y vdcSeq (N := N) hM P hPsym
  have hlt_half : t < 1 / (2 * (N : ℝ)) := by
    have h1 : s / ((M : ℝ) * (N : ℝ)) < (1 / 2) / (N : ℝ) := by
      rw [show s / ((M : ℝ) * (N : ℝ)) = (s / (M : ℝ)) / (N : ℝ) by ring]
      exact div_lt_div_of_pos_right hs hN_pos
    have h2 : (1 / 2 : ℝ) / (N : ℝ) = 1 / (2 * (N : ℝ)) := by ring
    dsimp [t]; push_cast; linarith
  have hno_vdc : ∀ {u : ℝ} {k : ℕ}, u ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ k → k ≤ N → ¬ P u (vdcSeq k) := by
    intro u k hu hk1 hkN hP
    have hv := vdcSeq_mem_Icc_inv_two_mul hk1 hkN
    have habs : |u - vdcSeq k| ≤ 1 - 1 / (2 * (N : ℝ)) :=
      abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    linarith [hP.2]
  have hzz_empty : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
      p.1 ≠ p.2 ∧ P (vdcSeq p.1) (vdcSeq p.2)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p hp h ↦ by
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      exact hno_vdc (vdcSeq_mem_Icc p.1) hp.2.1 hp.2.2 h.2
  have hyz_empty : ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 N).filter fun p ↦
      P (y p.1) (vdcSeq p.2)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p hp h ↦ by
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      exact hno_vdc (hy p.1) hp.2.1 hp.2.2 h
  rw [hzz_empty, hyz_empty, Finset.card_empty, mul_zero, add_zero, add_zero] at hcard
  have ht_eq : s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) = t := by
    dsimp [t]; push_cast; rw [hM1_cast]; field_simp [hM_pos.ne', hM1_pos.ne', hN_pos.ne']
  rw [boundaryError_of_pos _ _ hMN, boundaryError_of_pos _ _ hM1N]
  have hfilt_y : ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ P (y p.1) (y p.2)) =
      ((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤
          s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) ∧
        1 - s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) ≤ |y p.1 - y p.2|) := by
    refine Finset.filter_congr fun p _ ↦ ?_
    dsimp [P]; rw [ht_eq]
  rw [hfilt_y] at hcard
  have hEq : ((((Finset.Icc 1 (M * N) ×ˢ Finset.Icc 1 (M * N)).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2) ≤ t ∧
        1 - t ≤ |dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2|).card : ℝ)) /
        ((M * N : ℕ) : ℝ) =
      (((M : ℝ) - 1) / (M : ℝ)) *
        (((((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
          p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤
            s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) ∧
          1 - s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) ≤
            |y p.1 - y p.2|).card : ℝ)) / (((M - 1) * N : ℕ) : ℝ)) := by
    have hcard_r : ((((Finset.Icc 1 (M * N) ×ˢ Finset.Icc 1 (M * N)).filter fun p ↦
          p.1 ≠ p.2 ∧ Real.distInt (dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2) ≤ t ∧
          1 - t ≤ |dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2|).card : ℝ)) =
        ((((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
          p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤
            s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) ∧
          1 - s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) ≤
            |y p.1 - y p.2|).card : ℝ)) := by
      exact_mod_cast hcard
    rw [hcard_r]
    set cy : ℝ := ((((Finset.Icc 1 ((M - 1) * N) ×ˢ Finset.Icc 1 ((M - 1) * N)).filter fun p ↦
      p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤
        s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) ∧
      1 - s * ((M : ℝ) - 1) / (M : ℝ) / (((M - 1) * N : ℕ) : ℝ) ≤
        |y p.1 - y p.2|).card : ℝ))
    push_cast
    rw [hM1_cast]
    field_simp [hM_pos.ne', hM1_pos.ne', hN_pos.ne']
  exact le_of_eq hEq

private lemma tendsto_boundaryError_dilutedSeq_zero {y : ℕ → ℝ}
    (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1) {M : ℕ} (hM : 2 ≤ M)
    (hy_err : ∀ u > 0, Filter.Tendsto (fun N ↦ boundaryError y u N) Filter.atTop (nhds 0))
    {s : ℝ} (hs0 : 0 < s) (hsM : s < (M : ℝ) / 2) :
    Filter.Tendsto (fun N ↦ boundaryError (dilutedSeq y vdcSeq M) s N) Filter.atTop (nhds 0) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let u : ℝ := (s + (M : ℝ) / 2) / 2
  have hsu : s < u := by dsimp [u]; linarith
  have huM : u < (M : ℝ) / 2 := by dsimp [u]; linarith
  have hu_pos : 0 < u := hs0.trans hsu
  let B : ℕ → ℕ := fun K ↦ M * K
  have hB_mono : Monotone B := fun _ _ h ↦ Nat.mul_le_mul_left M h
  have hB_pos : ∀ K ≥ 1, 1 ≤ B K := fun K hK ↦ Nat.mul_pos (by omega) hK
  have hB_top : Filter.Tendsto B Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦
      hK.trans (Nat.le_mul_of_pos_left K (by omega))⟩
  have hB_ratio : Filter.Tendsto (fun K ↦ (B (K + 1) : ℝ) / (B K : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) + 1 / (K : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    refine h1.congr' ((Filter.eventually_ge_atTop 1).mono fun K hK ↦ ?_)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    dsimp [B]; push_cast; field_simp [hM_pos.ne', hK_pos.ne']
  have hsub_zero : Filter.Tendsto (fun K ↦ boundaryError (dilutedSeq y vdcSeq M) u (B K))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero
      (g := fun K ↦ (((M : ℝ) - 1) / (M : ℝ)) *
        boundaryError y (u * ((M : ℝ) - 1) / (M : ℝ)) ((M - 1) * K))
      (fun K ↦ boundaryError_nonneg _ _ _) (fun K ↦ ?_) ?_
    · rcases eq_or_ne K 0 with rfl | hK
      · simp [B]
      · exact boundaryError_dilutedSeq_mul_le hy hM (by omega)
          ((div_lt_iff₀ hM_pos).mpr (by linarith))
    · have hu' : 0 < u * ((M : ℝ) - 1) / (M : ℝ) := by
        have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith
        positivity
      have hmul_top : Filter.Tendsto (fun K ↦ (M - 1) * K) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦
          hK.trans (Nat.le_mul_of_pos_left K (by omega))⟩
      have hlim := ((hy_err _ hu').comp hmul_top).const_mul (((M : ℝ) - 1) / (M : ℝ))
      simpa using hlim
  have hscale_lim : Filter.Tendsto (fun K ↦ s * ((B (K + 1) : ℝ) / (B K : ℝ)))
      Filter.atTop (nhds s) := by
    simpa [mul_one] using hB_ratio.const_mul s
  have hhi_lim : Filter.Tendsto
      (fun K ↦ ((B (K + 1) : ℝ) / (B K : ℝ)) * boundaryError (dilutedSeq y vdcSeq M) u (B (K + 1)))
      Filter.atTop (nhds 0) := by
    simpa using hB_ratio.mul (hsub_zero.comp (Filter.tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and
    ((hscale_lim.eventually (Iic_mem_nhds hsu)).and (hhi_lim.eventually (Iio_mem_nhds hε))))
  refine ⟨B K₀, fun N hN ↦ ?_⟩
  obtain ⟨K, hKK₀, hBK_le, hN_lt⟩ := exists_subseq_interval_of_le hB_mono hB_top K₀ hN
  obtain ⟨hK1, hsu_le, hhi_lt⟩ := hK₀ K hKK₀
  have hBK1 : 1 ≤ B K := hB_pos K hK1
  have hN1 : 1 ≤ N := hBK1.trans hBK_le
  have hBK1' : 1 ≤ B (K + 1) := hB_pos (K + 1) (by omega)
  have hBK_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hBK1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hBK1_pos : (0 : ℝ) < (B (K + 1) : ℝ) := by exact_mod_cast hBK1'
  have hupper : boundaryError (dilutedSeq y vdcSeq M) s N ≤
      ((B (K + 1) : ℝ) / (B K : ℝ)) * boundaryError (dilutedSeq y vdcSeq M) u (B (K + 1)) := by
    rw [boundaryError_of_pos _ _ hN1, boundaryError_of_pos _ _ hBK1']
    have hthr : s / (N : ℝ) ≤ u / (B (K + 1) : ℝ) := by
      have h1 : s / (N : ℝ) ≤ s / (B K : ℝ) :=
        div_le_div_of_nonneg_left hs0.le hBK_pos (by exact_mod_cast hBK_le)
      have h2 : s / (B K : ℝ) = s * ((B (K + 1) : ℝ) / (B K : ℝ)) / (B (K + 1) : ℝ) := by
        field_simp [hBK_pos.ne', hBK1_pos.ne']
      exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right hsu_le hBK1_pos.le))
    set C₂ : ℝ := ((((Finset.Icc 1 (B (K + 1)) ×ˢ Finset.Icc 1 (B (K + 1))).filter fun p ↦
      p.1 ≠ p.2 ∧
        Real.distInt (dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2) ≤
          u / (B (K + 1) : ℝ) ∧
        1 - u / (B (K + 1) : ℝ) ≤
          |dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2|).card : ℝ))
    have hcard_le : ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
          p.1 ≠ p.2 ∧
            Real.distInt (dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2) ≤ s / (N : ℝ) ∧
            1 - s / (N : ℝ) ≤ |dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2|).card : ℝ)) ≤
        C₂ := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_)
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hN_lt.le⟩, ⟨hp.1.2.1, hp.1.2.2.trans hN_lt.le⟩⟩,
        hp.2.1, hp.2.2.1.trans hthr, (sub_le_sub_left hthr 1).trans hp.2.2.2⟩
    have hdiv_le :
        ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
          p.1 ≠ p.2 ∧
            Real.distInt (dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2) ≤ s / (N : ℝ) ∧
            1 - s / (N : ℝ) ≤ |dilutedSeq y vdcSeq M p.1 - dilutedSeq y vdcSeq M p.2|).card : ℝ)) /
          (N : ℝ) ≤ C₂ / (B K : ℝ) :=
      div_le_div₀ (Nat.cast_nonneg _) hcard_le hBK_pos (by exact_mod_cast hBK_le)
    refine hdiv_le.trans_eq ?_
    field_simp [hBK_pos.ne', hBK1_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (boundaryError_nonneg _ _ _)]
  exact hupper.trans_lt hhi_lt

/-! ### 4. Support Obstruction and Main Small-Scale Counterexample -/

/-- A sequence contained in $[0, c]$ for some $0 \le c < 1$ is not equidistributed modulo $1$. -/
theorem not_isEquidistributedModOne_of_mem_Icc {x : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) c) : ¬ Real.IsEquidistributedModOne x := by
  intro heq
  let a : ℝ := (c + 1) / 2
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hlim := (Real.isEquidistributedModOne_iff x).mp heq a 1 ha0 ha1 le_rfl
  have hzero : (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ 1).card : ℝ) / (N : ℝ)) = fun _ ↦ 0 := by
    ext N
    have hempty : ((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ 1) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun n _ h ↦ ?_
      have hxn := hx n
      have hfr : Int.fract (x n) = x n := Int.fract_eq_self.mpr ⟨hxn.1, hxn.2.trans_lt hc1⟩
      rw [hfr] at h
      dsimp [a] at h
      linarith [hxn.2, h.1]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hzero] at hlim
  have hval : (0 : ℝ) = 1 - a := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- A sequence contained in $[0, c]$ for some $0 \le c < 1$ does not have PPC. -/
theorem not_hasPPC_of_mem_Icc {x : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) c) : ¬ HasPPC x :=
  fun hppc ↦ not_isEquidistributedModOne_of_mem_Icc hc0 hc1 hx
    (isEquidistributedModOne_of_hasPPC x hppc)

/-- Small-scale sufficiency fails at $\beta = 1$: for every $S > 0$, there exists a sequence
$x : \mathbb{N} \to [0, 1]$ such that $\lim_{N \to \infty} R_2(1; s, N) = 2s$ for all
$0 < s < S$, yet $x$ is neither equidistributed modulo $1$ nor possesses PPC. -/
theorem exists_seq_pairCorr_lt_and_not_isEquidistributedModOne {S : ℝ} (hS : 0 < S) :
    ∃ x : ℕ → ℝ,
      (∀ n, x n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s : ℝ, 0 < s → s < S →
        Filter.Tendsto (fun N ↦ pairCorr x 1 s N) Filter.atTop (nhds (2 * s))) ∧
      ¬ Real.IsEquidistributedModOne x ∧
      ¬ HasPPC x := by
  let M : ℕ := max 2 (⌈4 * S⌉₊ + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h4S_lt : 4 * S < (M : ℝ) := by
    have h1 : 4 * S ≤ (⌈4 * S⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 * S⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast le_max_right 2 (⌈4 * S⌉₊ + 1)
    linarith
  set c : ℝ := 1 - 1 / ((M : ℝ) ^ 2)
  have hc_ge : 3 / 4 ≤ c := by
    have hMsq : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      nlinarith
    have hinv : 1 / (M : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hMsq
    linarith
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by
    have : (0 : ℝ) < 1 / (M : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨y, hy_mem, _, hy_ppc, hy_cross, hy_err⟩ := exists_seq_ppc_vdc_error_distinct hM1
  let x : ℕ → ℝ := dilutedSeq y vdcSeq M
  let x' : ℕ → ℝ := fun n ↦ c * x n
  have hx_mem : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 :=
    fun n ↦ dilutedSeq_mem_Icc hy_mem vdcSeq_mem_Icc M n
  have hx'_Icc : ∀ n, x' n ∈ Set.Icc (0 : ℝ) c := fun n ↦
    ⟨mul_nonneg hc0.le (hx_mem n).1, mul_le_of_le_one_right hc0.le (hx_mem n).2⟩
  refine ⟨x', fun n ↦ ⟨(hx'_Icc n).1, (hx'_Icc n).2.trans hc1.le⟩, ?_,
    not_isEquidistributedModOne_of_mem_Icc hc0.le hc1 hx'_Icc,
    not_hasPPC_of_mem_Icc hc0.le hc1 hx'_Icc⟩
  have hsub_x : ∀ u : ℝ, 0 < u → u < (M : ℝ) / 2 →
      Filter.Tendsto (fun K ↦ pairCorr x 1 u (M * K)) Filter.atTop (nhds ((2 * c) * u)) := by
    intro u hu0 huM
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    have hu' : 0 < u * ((M : ℝ) - 1) / (M : ℝ) := by positivity
    have hmul_top : Filter.Tendsto (fun K ↦ (M - 1) * K) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦
        hK.trans (Nat.le_mul_of_pos_left K (by omega))⟩
    have h1 : Filter.Tendsto
        (fun K ↦ (((M : ℝ) - 1) / (M : ℝ)) *
          pairCorr y 1 (u * ((M : ℝ) - 1) / (M : ℝ)) ((M - 1) * K))
        Filter.atTop (nhds ((((M : ℝ) - 1) / (M : ℝ)) * (2 * (u * ((M : ℝ) - 1) / (M : ℝ))))) := by
      have hp := (hy_ppc _ hu').comp hmul_top
      have hp' : Filter.Tendsto (fun K ↦ pairCorr y 1 (u * ((M : ℝ) - 1) / (M : ℝ)) ((M - 1) * K))
          Filter.atTop (nhds (2 * (u * ((M : ℝ) - 1) / (M : ℝ)))) :=
        hp.congr fun K ↦ (pairCorr_one_eq_rawPairCorrOne _ _ _).symm
      exact hp'.const_mul (((M : ℝ) - 1) / (M : ℝ))
    have h2 : Filter.Tendsto (fun K ↦ (1 / (M : ℝ)) * pairCorr vdcSeq 1 (u / (M : ℝ)) K)
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun K hK ↦ ?_)
      dsimp only
      have huM' : u / (M : ℝ) < 1 / 2 := (div_lt_iff₀ hM_pos).mpr (by linarith)
      rw [pairCorr_one_eq_rawPairCorrOne, rawPairCorrOne_of_pos _ _ hK]
      have hempty := vdc_pairCorr_eq_zero_of_lt_half
        (show u / (M : ℝ) < 1 / 2 from huM') hK
      simp only [hempty, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
    have h3 : Filter.Tendsto (fun K ↦ (2 / (M : ℝ)) * vdcCrossCorr y M u K)
        Filter.atTop (nhds ((2 / (M : ℝ)) * (2 * u * ((M : ℝ) - 1) / (M : ℝ)))) :=
      (hy_cross u hu0).const_mul (2 / (M : ℝ))
    have hsum := (h1.add h2).add h3
    have hval : (((M : ℝ) - 1) / (M : ℝ)) * (2 * (u * ((M : ℝ) - 1) / (M : ℝ))) + 0 +
        (2 / (M : ℝ)) * (2 * u * ((M : ℝ) - 1) / (M : ℝ)) = (2 * c) * u := by
      simp only [c]; field_simp [hM_pos.ne']; ring
    rw [hval] at hsum
    exact hsum.congr' ((Filter.eventually_ge_atTop 1).mono fun K hK ↦
      (pairCorr_dilutedSeq_mul y hM2 hK u).symm)
  have hfull_x : ∀ u : ℝ, 0 < u → u < (M : ℝ) / 2 →
      Filter.Tendsto (fun N ↦ pairCorr x 1 u N) Filter.atTop (nhds ((2 * c) * u)) := by
    intro u hu0 huM
    let B : ℕ → ℕ := fun K ↦ M * K
    have hB_ratio : Filter.Tendsto (fun K ↦ (B (K + 1) : ℝ) / (B K : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) + 1 / (K : ℝ)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
      refine h1.congr' ((Filter.eventually_ge_atTop 1).mono fun K hK ↦ ?_)
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      dsimp [B]; push_cast; field_simp [hM_pos.ne', hK_pos.ne']
    exact tendsto_pairCorr_of_subseq_Ioo zero_le_one (by norm_num) (by positivity)
      (fun _ _ h ↦ Nat.mul_le_mul_left M h) (fun K hK ↦ Nat.mul_pos (by omega) hK)
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦
        hK.trans (Nat.le_mul_of_pos_left K (by omega))⟩)
      hB_ratio hsub_x hu0 huM
  intro s hs0 hsS
  have hsc0 : 0 < s / c := div_pos hs0 hc0
  have hscM : s / c < (M : ℝ) / 2 := by
    have h1 : s / c < S / (3 / 4) := by
      calc s / c < S / c := div_lt_div_of_pos_right hsS hc0
        _ ≤ S / (3 / 4) := div_le_div_of_nonneg_left hS.le (by norm_num) hc_ge
    linarith
  have hlim_x := hfull_x (s / c) hsc0 hscM
  have hlim_err := tendsto_boundaryError_dilutedSeq_zero hy_mem hM2 hy_err hsc0 hscM
  have hlim_diff : Filter.Tendsto (fun N ↦ pairCorr x 1 (s / c) N - boundaryError x (s / c) N)
      Filter.atTop (nhds (2 * s)) := by
    have h := hlim_x.sub hlim_err
    rwa [sub_zero, show (2 * c) * (s / c) = 2 * s by field_simp [hc0.ne']] at h
  have ht_lim : Filter.Tendsto (fun N : ℕ ↦ (s / c) / (N : ℝ)) Filter.atTop (nhds 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul (s / c)
    simpa [div_eq_mul_inv] using h
  have hgap : 0 < 1 / c - 1 := sub_pos.mpr ((one_lt_div hc0).mpr hc1)
  refine hlim_diff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    ht_lim.eventually (Iio_mem_nhds hgap),
    ht_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN ht1 ht2
  exact (pairCorr_scale_eq hx_mem hc0 hc1 hN ht1 ht2).symm

/-! ### 5. Boundary Erratum Witness for Integral Equivalence at $\beta = 0$ -/

private lemma localCountSqIntegral_zero_le_four_mul_half (x : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    localCountSqIntegral x 0 s N ≤ 4 * localCountSqIntegral x 0 (s / 2) N := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [localCountSqIntegral_def, localCountFun_def]
  have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpt (t : ℝ) : (localCountFun x 0 t s N) ^ 2 ≤
      2 * (localCountFun x 0 (t + -(s / 4)) (s / 2) N) ^ 2 +
        2 * (localCountFun x 0 (t + s / 4) (s / 2) N) ^ 2 := by
    have hsub : ((Finset.Icc 1 N).filter fun n ↦
          Real.distInt (x n - t) ≤ s / (2 * (N : ℝ) ^ (0 : ℝ))) ⊆
        ((Finset.Icc 1 N).filter fun n ↦
          Real.distInt (x n - (t + -(s / 4))) ≤ s / 2 / (2 * (N : ℝ) ^ (0 : ℝ))) ∪
        ((Finset.Icc 1 N).filter fun n ↦
          Real.distInt (x n - (t + s / 4)) ≤ s / 2 / (2 * (N : ℝ) ^ (0 : ℝ))) := by
      intro n hn
      simp only [Real.rpow_zero, mul_one, Finset.mem_filter, Finset.mem_union] at hn ⊢
      obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (x n - t)
      rw [hk] at hn
      rcases le_or_gt (x n - t - (k : ℝ)) 0 with hle | hgt
      · left
        refine ⟨hn.1, (Real.distInt_le_abs_sub_int _ k).trans ?_⟩
        rw [show x n - (t + -(s / 4)) - (k : ℝ) = (x n - t - (k : ℝ)) + s / 4 by ring]
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hn.2).1], by linarith⟩
      · right
        refine ⟨hn.1, (Real.distInt_le_abs_sub_int _ k).trans ?_⟩
        rw [show x n - (t + s / 4) - (k : ℝ) = (x n - t - (k : ℝ)) - s / 4 by ring]
        exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hn.2).2]⟩
    have hcard : (((Finset.Icc 1 N).filter fun n ↦
          Real.distInt (x n - t) ≤ s / (2 * (N : ℝ) ^ (0 : ℝ))).card : ℝ) ≤
        (((Finset.Icc 1 N).filter fun n ↦
          Real.distInt (x n - (t + -(s / 4))) ≤ s / 2 / (2 * (N : ℝ) ^ (0 : ℝ))).card : ℝ) +
        (((Finset.Icc 1 N).filter fun n ↦
          Real.distInt (x n - (t + s / 4)) ≤ s / 2 / (2 * (N : ℝ) ^ (0 : ℝ))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hF_le : localCountFun x 0 t s N ≤
        localCountFun x 0 (t + -(s / 4)) (s / 2) N +
          localCountFun x 0 (t + s / 4) (s / 2) N := by
      rw [localCountFun_def, localCountFun_def, localCountFun_def]
      simp only [hN0, ↓reduceIte, ← add_div]
      exact div_le_div_of_nonneg_right hcard (Real.rpow_pos_of_pos hN_pos _).le
    have hsq := pow_le_pow_left₀ (localCountFun_nonneg x 0 t s N) hF_le 2
    nlinarith [sq_nonneg (localCountFun x 0 (t + -(s / 4)) (s / 2) N -
      localCountFun x 0 (t + s / 4) (s / 2) N)]
  have hint1 : IntervalIntegrable
      (fun t ↦ (localCountFun x 0 (t + -(s / 4)) (s / 2) N) ^ 2) MeasureTheory.volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      (intervalIntegrable_localCountFun_sq x 0 (s / 2) N (0 + -(s / 4))
        (1 + -(s / 4))).comp_add_right (-(s / 4))
  have hint2 : IntervalIntegrable
      (fun t ↦ (localCountFun x 0 (t + s / 4) (s / 2) N) ^ 2) MeasureTheory.volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      (intervalIntegrable_localCountFun_sq x 0 (s / 2) N (0 + s / 4)
        (1 + s / 4)).comp_add_right (s / 4)
  rw [localCountSqIntegral_def]
  calc (∫ t in (0 : ℝ)..1, (localCountFun x 0 t s N) ^ 2)
      ≤ ∫ t in (0 : ℝ)..1, (2 * (localCountFun x 0 (t + -(s / 4)) (s / 2) N) ^ 2 +
          2 * (localCountFun x 0 (t + s / 4) (s / 2) N) ^ 2) :=
        intervalIntegral.integral_mono zero_le_one (intervalIntegrable_localCountFun_sq x 0 s N 0 1)
          ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
    _ = 2 * (∫ t in (0 : ℝ)..1, (localCountFun x 0 (t + -(s / 4)) (s / 2) N) ^ 2) +
          2 * (∫ t in (0 : ℝ)..1, (localCountFun x 0 (t + s / 4) (s / 2) N) ^ 2) := by
        rw [intervalIntegral.integral_add (hint1.const_mul 2) (hint2.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = 4 * localCountSqIntegral x 0 (s / 2) N := by
        rw [integral_localCountFun_shift_sq_eq, integral_localCountFun_shift_sq_eq]
        ring

/-- Witness at $\beta = 0$ and $s_0 = 1$ demonstrating that the integral equivalence fails without
the restriction $s_0 \le 1/2$: there exists a sequence $x : \mathbb{N} \to [0, 1]$ for which
$I_0(s, N) \to s^2$ for all $0 < s < 1$, yet $R_2(0; 3/4, N)$ does not tend to $2 \cdot (3/4)$. -/
theorem integral_equivalence_zero_erratum_witness :
    ∃ x : ℕ → ℝ,
      (∀ n, x n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s : ℝ, 0 < s → s < 1 →
        Filter.Tendsto (fun N ↦ localCountSqIntegral x 0 s N) Filter.atTop (nhds (s ^ 2))) ∧
      ¬ Filter.Tendsto (fun N ↦ pairCorr x 0 (3 / 4) N) Filter.atTop (nhds (2 * (3 / 4))) := by
  obtain ⟨x, hx_mem, _, hx_ppc, _, _⟩ := exists_seq_ppc_vdc_error_distinct (M := 1) le_rfl
  have hppc : HasPPC x := (hasPPC_iff x).mpr fun s hs ↦
    (hx_ppc s hs).congr fun N ↦ (pairCorr_one_eq_rawPairCorrOne x s N).symm
  have hzero : HasBetaPPC x 0 := hasBetaPPC_of_lt x le_rfl zero_lt_one le_rfl hppc
  refine ⟨x, hx_mem, ?_, ?_⟩
  · intro s hs0 hs1
    have hhalf := (hasBetaPPC_zero_iff_tendsto_localCountSqIntegral_lt_half x).mp hzero
      (s / 2) (by linarith) (by linarith)
    have hup : Filter.Tendsto (fun N ↦ 4 * localCountSqIntegral x 0 (s / 2) N)
        Filter.atTop (nhds (s ^ 2)) := by
      have h := hhalf.const_mul 4
      rwa [show 4 * (s / 2) ^ 2 = s ^ 2 by ring] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_
      (Filter.Eventually.of_forall fun N ↦ localCountSqIntegral_zero_le_four_mul_half x s N)
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact sq_le_localCountSqIntegral x 0 hs0.le hN (by rw [Real.rpow_zero]; exact hs1.le)
  · intro hlim
    have hle : 2 * (3 / 4 : ℝ) ≤ 1 :=
      le_of_tendsto hlim (Filter.Eventually.of_forall fun N ↦ pairCorr_zero_le_one x (3 / 4) N)
    norm_num at hle

end Papers.arxiv_2112_11813
