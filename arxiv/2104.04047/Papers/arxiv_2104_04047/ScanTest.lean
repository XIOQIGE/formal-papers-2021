module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hypergraphic Scan Statistic, Signal-Maximizing Subsets, and Asymptotic Power of the Scan Test

This module formalizes the subset signal ratio, equivalence of the indistinguishability conditions,
signal-maximizing subhypergraph $D^*_S$, hypergraphic scan statistic $T_n$, non-asymptotic
multiplicative Chernoff Type I and Type II error bounds, and asymptotic power of the scan test from
Section 2 of Mingao Yuan and Zuofeng Shang, *Heterogeneous Dense Subhypergraph Detection*
(`arXiv:2104.04047v1`):

1. **Subset signal ratio and indistinguishability condition equivalence**:
   - `subsetSignalRatio p D`: normalized subset signal ratio
     $$\frac{|D|^{(m)}}{|D|} \cdot \frac{\mu_{D, m}}{\log(N / |D|)}
       = \frac{\mathbb{E}_0[A_D]}{|D| \log(N / |D|)}.$$
   - `maxSubsetSignalRatio p S`: maximum subset signal ratio over all $D \subseteq S$.
   - `cond2_iff_cond2Prime`: equivalence between the joint maximum condition
     $\max_{|S| = n} \max_{D \subseteq S} \frac{|D|^{(m)} \mu_{D, m} h(\rho_S - 1)}{|D|
     \log(N / |D|)} \le 1 - \epsilon$ and the point-wise upper bound
     $h(\rho_S - 1) \le (1 - \epsilon) / \max_{D \subseteq S}
     \frac{|D|^{(m)} \mu_{D, m}}{|D| \log(N / |D|)}$.
   - `cond2Prime_rhs_antitone_in_m`: decrease of the upper bound with respect to hyperedge order
     $m$ when the edge rate $\mu_{D, m} = \mu$ is held fixed and $2 m \le |D| < N$.
2. **Signal-maximizing subhypergraph $D^*_S$**:
   - `optimalSignalSubset p S`: subset $D^*_S \subseteq S$ attaining `maxSubsetSignalRatio p S`,
     with cardinality and positive expected edge count guarantees (`card_optimalSignalSubset_ge_m`).
3. **Hypergraphic scan statistic $T_D, T_n$ and scan test**:
   - `subsetScanStat p D ω`: subset scan statistic
     $$T_D(\omega) = \frac{|D|^{(m)}}{|D|} \cdot
       \frac{\mu_{D, m} \, h([A_D(\omega) / \mathbb{E}_0[A_D] - 1]_+)}{\log(N / |D|)}.$$
   - `scanStat p n ω`: scan statistic $T_n(\omega) = \max_{|D| \le n} T_D(\omega)$.
   - `scanTest p n τ ω`: threshold test $\mathbb{I}(T_n(\omega) \ge \tau)$.
4. **Non-asymptotic Type I & Type II error bounds and asymptotic power of the scan test**:
   - `nullMeasure_real_subsetScanStat_ge_le_exp` and `nullMeasure_real_scanTest_eq_one_le_sum`:
     Chernoff upper-tail bound $\mathbb{P}_0(T_D \ge \tau) \le \exp(-\tau |D| \log(N / |D|))$
     and union bound over $|D| \in [m, n]$.
   - `choose_le_mul_exp_div_pow` and `nullMeasure_real_scanTest_one_add_half_le_geom_sum`:
     binomial bound $\binom{N}{k} \le (N e / k)^k$ and geometric-series bound on the Type I error
     at threshold $\tau = 1 + \epsilon / 2$.
   - `plantedMeasure_real_subEdgeCount_le_one_sub_mul_le_exp_klRate` and
     `plantedMeasure_real_scanTest_one_add_half_eq_zero_le_exp`:
     Chernoff lower-tail bound under $\mathbb{P}_S$ on $D^*_S$ and exponential Type II error bound.
   - `thm2_scanTest_asymptotically_powerful`: asymptotic power ($\phi_N(T_n) \to 0$) of the scan
     test under $n = o(N)$, $\min_{|S| = n} \rho_S \mathbb{E}_0[A_{D^*_S}] \to \infty$, and the
     above-boundary signal condition.

## Main declarations

- `Papers.arxiv_2104_04047.subsetSignalRatio`,
  `Papers.arxiv_2104_04047.maxSubsetSignalRatio`,
  `Papers.arxiv_2104_04047.cond2_iff_cond2Prime`,
  `Papers.arxiv_2104_04047.cond2Prime_rhs_antitone_in_m`: subset signal ratios and equivalence
  and monotonicity of the indistinguishability threshold.
- `Papers.arxiv_2104_04047.optimalSignalSubset`,
  `Papers.arxiv_2104_04047.subsetSignalRatio_optimalSignalSubset`,
  `Papers.arxiv_2104_04047.card_optimalSignalSubset_ge_m`: signal-maximizing subset $D^*_S$.
- `Papers.arxiv_2104_04047.subsetScanStat`,
  `Papers.arxiv_2104_04047.scanStat`,
  `Papers.arxiv_2104_04047.scanTest`: hypergraphic scan statistics $T_D, T_n$ and test indicator.
- `Papers.arxiv_2104_04047.nullMeasure_real_subsetScanStat_ge_le_exp`,
  `Papers.arxiv_2104_04047.nullMeasure_real_scanTest_eq_one_le_sum`,
  `Papers.arxiv_2104_04047.plantedMeasure_real_scanTest_one_add_half_eq_zero_le_exp`,
  `Papers.arxiv_2104_04047.thm2_scanTest_asymptotically_powerful`: non-asymptotic Type I/II error
  bounds and asymptotic power theorem for the scan test.

## Source correspondence

- `main.tex`:
  - Section 2 (`main.tex:252–265`, Eqs. (8), (9)): `subsetSignalRatio`, `maxSubsetSignalRatio`,
    `cond2_iff_cond2Prime`, `cond2Prime_rhs_antitone_in_m`.
  - Section 2 (`main.tex:333–339`, Eq. (12)):
    `optimalSignalSubset`, `subsetScanStat`, `scanStat`, `scanTest`.
  - Section 2 (Theorem 2.2, `main.tex:340–354`, Eq. (13)):
    `nullMeasure_real_subsetScanStat_ge_le_exp`, `nullMeasure_real_scanTest_eq_one_le_sum`,
    `plantedMeasure_real_scanTest_one_add_half_eq_zero_le_exp`,
    `thm2_scanTest_asymptotically_powerful`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

/-! ### 1. Subset signal ratio and equivalence of indistinguishability conditions -/

section SubsetSignalRatio

/-- The normalized subset signal ratio
$$\frac{|D|^{(m)}}{|D|} \cdot \frac{\mu_{D, m}}{\log(N / |D|)}$$
associated to a vertex subset `D : Finset (Fin N)`. -/
@[nolint defsWithUnderscore]
noncomputable def subsetSignalRatio {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) : ℝ :=
  ((D.card.choose m : ℝ) / (D.card : ℝ)) * (edgeRate p D / Real.log ((N : ℝ) / (D.card : ℝ)))

/-- Definitional unfolding of `subsetSignalRatio`. -/
theorem subsetSignalRatio_def {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) :
    subsetSignalRatio p D =
      ((D.card.choose m : ℝ) / (D.card : ℝ)) *
        (edgeRate p D / Real.log ((N : ℝ) / (D.card : ℝ))) := by
  rfl

/-- On the empty vertex subset `∅`, `subsetSignalRatio p ∅ = 0`. -/
@[simp, grind =]
theorem subsetSignalRatio_empty {m N : ℕ} (p : Hyperedge m N → unitInterval) :
    subsetSignalRatio p (∅ : Finset (Fin N)) = 0 := by
  simp [subsetSignalRatio_def]

/-- When `m ≤ D.card`, `subsetSignalRatio p D` simplifies to
$\mathbb{E}_0[A_D] / (|D| \log(N / |D|))$. -/
theorem subsetSignalRatio_eq_nullExpectedEdges_div {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hD : m ≤ D.card) :
    subsetSignalRatio p D =
      nullExpectedEdges p D / ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
  rw [subsetSignalRatio_def, div_mul_div_comm, choose_mul_edgeRate_eq_nullExpectedEdges p hD]

/-- When `D.card < m`, `subsetSignalRatio p D = 0`. -/
theorem subsetSignalRatio_eq_zero_of_card_lt {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hD : D.card < m) :
    subsetSignalRatio p D = 0 := by
  simp [subsetSignalRatio_def, Nat.choose_eq_zero_of_lt hD]

/-- When `D.card = N`, `subsetSignalRatio p D = 0` (since $\log(N / |D|) = 0$). -/
theorem subsetSignalRatio_eq_zero_of_card_eq {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hD : D.card = N) :
    subsetSignalRatio p D = 0 := by
  rw [subsetSignalRatio_def, hD]
  by_cases hN : N = 0
  · simp [hN]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp [div_self hN_ne]

/-- For every subset `D : Finset (Fin N)` with `D.card ≤ N`, `0 ≤ subsetSignalRatio p D`. -/
theorem subsetSignalRatio_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hDN : D.card ≤ N) :
    0 ≤ subsetSignalRatio p D := by
  by_cases hD0 : D.card = 0
  · simp [subsetSignalRatio_def, hD0]
  · have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    have hdiv_ge_one : 1 ≤ (N : ℝ) / (D.card : ℝ) :=
      (one_le_div hD_pos).mpr (by exact_mod_cast hDN)
    have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) / (D.card : ℝ)) :=
      Real.log_nonneg hdiv_ge_one
    rw [subsetSignalRatio_def]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD_pos.le)
      (div_nonneg (edgeRate_nonneg p D) hlog_nonneg)

/-- Maximum subset signal ratio
$$\max_{D \subseteq S} \frac{|D|^{(m)} \mu_{D, m}}{|D| \log(N / |D|)}$$
over all subsets `D` of a candidate vertex set `S : Finset (Fin N)`. -/
@[nolint defsWithUnderscore]
noncomputable def maxSubsetSignalRatio {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) : ℝ :=
  sSup (subsetSignalRatio p '' (S.powerset : Set (Finset (Fin N))))

/-- Definitional unfolding of `maxSubsetSignalRatio`. -/
theorem maxSubsetSignalRatio_def {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) :
    maxSubsetSignalRatio p S =
      sSup (subsetSignalRatio p '' (S.powerset : Set (Finset (Fin N)))) := by
  rfl

/-- For every subset `D ⊆ S`, `subsetSignalRatio p D ≤ maxSubsetSignalRatio p S`. -/
theorem le_maxSubsetSignalRatio {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D S : Finset (Fin N)} (hDS : D ⊆ S) :
    subsetSignalRatio p D ≤ maxSubsetSignalRatio p S := by
  let A : Set ℝ := subsetSignalRatio p '' (S.powerset : Set (Finset (Fin N)))
  have hfin : A.Finite := Set.toFinite A
  have hmem : D ∈ (S.powerset : Set (Finset (Fin N))) := by
    simpa using Finset.mem_powerset.mpr hDS
  exact le_csSup hfin.bddAbove ⟨D, hmem, rfl⟩

/-- If `subsetSignalRatio p D ≤ B` holds for every `D ⊆ S`, then
`maxSubsetSignalRatio p S ≤ B`. -/
theorem maxSubsetSignalRatio_le_of_forall {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) {B : ℝ}
    (hB : ∀ D ⊆ S, subsetSignalRatio p D ≤ B) :
    maxSubsetSignalRatio p S ≤ B := by
  have hempty : (∅ : Finset (Fin N)) ∈ (S.powerset : Set (Finset (Fin N))) := by
    simp
  rw [maxSubsetSignalRatio_def]
  refine csSup_le ⟨subsetSignalRatio p ∅, ⟨∅, hempty, rfl⟩⟩ ?_
  rintro _ ⟨D, hD, rfl⟩
  exact hB D (Finset.mem_powerset.mp hD)

/-- `maxSubsetSignalRatio p S` is always nonnegative (since `∅ ⊆ S` has signal ratio `0`). -/
theorem maxSubsetSignalRatio_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) :
    0 ≤ maxSubsetSignalRatio p S := by
  simpa using le_maxSubsetSignalRatio p (Finset.empty_subset S)

/-- The supremum in `maxSubsetSignalRatio p S` is attained by some subset `D ⊆ S`. -/
theorem exists_subset_and_subsetSignalRatio_eq_maxSubsetSignalRatio {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) :
    ∃ D ⊆ S, subsetSignalRatio p D = maxSubsetSignalRatio p S := by
  let A : Set ℝ := subsetSignalRatio p '' (S.powerset : Set (Finset (Fin N)))
  have hempty : (∅ : Finset (Fin N)) ∈ (S.powerset : Set (Finset (Fin N))) := by
    simp
  have hne : A.Nonempty := ⟨subsetSignalRatio p ∅, ⟨∅, hempty, rfl⟩⟩
  have hmem : sSup A ∈ A := (Set.toFinite A).isCompact.sSup_mem hne
  rcases hmem with ⟨D, hD, hEq⟩
  exact ⟨D, Finset.mem_powerset.mp hD, hEq⟩

/-- **Equivalence of the paper's indistinguishability conditions**: when every `n`-vertex subset
`S` has positive maximum subset signal ratio and $\rho_S \ge 1$, the joint bound
$$\forall S, \, |S| = n \implies \forall D \subseteq S, \,
  \frac{|D|^{(m)} \mu_{D, m} h(\rho_S - 1)}{|D| \log(N / |D|)} \le 1 - \epsilon$$
is equivalent to
$$\forall S, \, |S| = n \implies
  h(\rho_S - 1) \le \frac{1 - \epsilon}{\max_{D \subseteq S}
    \frac{|D|^{(m)} \mu_{D, m}}{|D| \log(N / |D|)}}.$$ -/
theorem cond2_iff_cond2Prime {m N n : ℕ} (p : Hyperedge m N → unitInterval)
    (ρ : Finset (Fin N) → ℝ) (ε : ℝ)
    (hpos : ∀ S : Finset (Fin N), S.card = n → 0 < maxSubsetSignalRatio p S)
    (hρ : ∀ S : Finset (Fin N), S.card = n → 1 ≤ ρ S) :
    (∀ S : Finset (Fin N), S.card = n →
      ∀ D ⊆ S, subsetSignalRatio p D * klRate (ρ S - 1) ≤ 1 - ε) ↔
    (∀ S : Finset (Fin N), S.card = n →
      klRate (ρ S - 1) ≤ (1 - ε) / maxSubsetSignalRatio p S) := by
  refine ⟨fun h S hS ↦ ?_, fun h S hS D hDS ↦ ?_⟩
  · rcases exists_subset_and_subsetSignalRatio_eq_maxSubsetSignalRatio p S with ⟨D, hDS, hD⟩
    have hbound := h S hS D hDS
    rw [hD, mul_comm] at hbound
    exact (le_div_iff₀ (hpos S hS)).mpr hbound
  · have hkl : 0 ≤ klRate (ρ S - 1) := klRate_nonneg (sub_nonneg.mpr (hρ S hS))
    have hD_le : subsetSignalRatio p D ≤ maxSubsetSignalRatio p S :=
      le_maxSubsetSignalRatio p hDS
    have hS_bound : klRate (ρ S - 1) * maxSubsetSignalRatio p S ≤ 1 - ε :=
      (le_div_iff₀ (hpos S hS)).mp (h S hS)
    calc
      subsetSignalRatio p D * klRate (ρ S - 1)
        ≤ maxSubsetSignalRatio p S * klRate (ρ S - 1) :=
          mul_le_mul_of_nonneg_right hD_le hkl
      _ = klRate (ρ S - 1) * maxSubsetSignalRatio p S := mul_comm _ _
      _ ≤ 1 - ε := hS_bound

private lemma choose_mono_of_two_mul_le {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hd : 2 * m₂ ≤ d) :
    d.choose m₁ ≤ d.choose m₂ := by
  induction hm with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have hkd : 2 * (k + 1) ≤ d := hd
    have hk_le : d.choose m₁ ≤ d.choose k := ih (by omega)
    have hrel : d.choose (k + 1) * (k + 1) = d.choose k * (d - k) :=
      Nat.choose_succ_right_eq d k
    have hmul : d.choose k * (k + 1) ≤ d.choose (k + 1) * (k + 1) := by
      rw [hrel]
      exact Nat.mul_le_mul_left (d.choose k) (by omega)
    have hstep : d.choose k ≤ d.choose (k + 1) :=
      Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
    exact hk_le.trans hstep

/-- **Monotonicity of the indistinguishability upper bound in the hyperedge order $m$**: when
$m_1 \le m_2$ with $2 m_2 \le d < N$, holding the edge rate $\mu > 0$ constant and
$1 - \epsilon > 0$, we have $\binom{d}{m_1} \le \binom{d}{m_2}$ and the corresponding upper bound
$(1 - \epsilon) / (\binom{d}{m} \mu / (d \log(N / d)))$ decreases as $m$ increases from $m_1$ to
$m_2$. -/
theorem cond2Prime_rhs_antitone_in_m {m₁ m₂ d N : ℕ} {μ ε : ℝ}
    (hm : m₁ ≤ m₂) (hd : 2 * m₂ ≤ d) (hdN : d < N) (hμ : 0 < μ) (hε : 0 < 1 - ε) :
    (d.choose m₁ : ℝ) ≤ (d.choose m₂ : ℝ) ∧
      (1 - ε) / (((d.choose m₂ : ℝ) * μ) / ((d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)))) ≤
        (1 - ε) / (((d.choose m₁ : ℝ) * μ) / ((d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)))) := by
  have hchoose_nat : d.choose m₁ ≤ d.choose m₂ := choose_mono_of_two_mul_le hm hd
  have hchoose : (d.choose m₁ : ℝ) ≤ (d.choose m₂ : ℝ) := by exact_mod_cast hchoose_nat
  refine ⟨hchoose, ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hm₂0 : m₂ = 0 := by omega
    have hm₁0 : m₁ = 0 := by omega
    simp [hm₁0, hm₂0]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hdiv_gt_one : 1 < (N : ℝ) / (d : ℝ) :=
      (one_lt_div hd_pos).mpr (by exact_mod_cast hdN)
    have hlog_pos : 0 < Real.log ((N : ℝ) / (d : ℝ)) := Real.log_pos hdiv_gt_one
    have hden_pos : 0 < (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) := mul_pos hd_pos hlog_pos
    have hm₁_le_d : m₁ ≤ d := by omega
    have hchoose₁_pos : (0 : ℝ) < (d.choose m₁ : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hm₁_le_d)
    have hratio₁_pos :
        0 < ((d.choose m₁ : ℝ) * μ) / ((d : ℝ) * Real.log ((N : ℝ) / (d : ℝ))) :=
      div_pos (mul_pos hchoose₁_pos hμ) hden_pos
    have hratio_le :
        ((d.choose m₁ : ℝ) * μ) / ((d : ℝ) * Real.log ((N : ℝ) / (d : ℝ))) ≤
          ((d.choose m₂ : ℝ) * μ) / ((d : ℝ) * Real.log ((N : ℝ) / (d : ℝ))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose hμ.le) hden_pos.le
    exact div_le_div_of_nonneg_left hε.le hratio₁_pos hratio_le

end SubsetSignalRatio

/-! ### 2. Signal-maximizing subhypergraph $D^*_S$ -/

section OptimalSignalSubset

/-- The signal-maximizing vertex subset
$$D^*_S \in \arg\max_{D \subseteq S} \frac{|D|^{(m)}}{|D|} \cdot \frac{\mu_{D, m}}{\log(N / |D|)}$$
of a candidate vertex set `S : Finset (Fin N)`. -/
@[nolint defsWithUnderscore]
noncomputable def optimalSignalSubset {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) : Finset (Fin N) :=
  Classical.choose (exists_subset_and_subsetSignalRatio_eq_maxSubsetSignalRatio p S)

/-- `optimalSignalSubset p S` is a subset of `S`. -/
theorem optimalSignalSubset_subset {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) :
    optimalSignalSubset p S ⊆ S :=
  (Classical.choose_spec (exists_subset_and_subsetSignalRatio_eq_maxSubsetSignalRatio p S)).1

/-- The cardinality of `optimalSignalSubset p S` is at most `S.card`. -/
theorem optimalSignalSubset_card_le {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) :
    (optimalSignalSubset p S).card ≤ S.card :=
  Finset.card_le_card (optimalSignalSubset_subset p S)

/-- `optimalSignalSubset p S` attains `maxSubsetSignalRatio p S`. -/
@[simp, grind =]
theorem subsetSignalRatio_optimalSignalSubset {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) :
    subsetSignalRatio p (optimalSignalSubset p S) = maxSubsetSignalRatio p S :=
  (Classical.choose_spec (exists_subset_and_subsetSignalRatio_eq_maxSubsetSignalRatio p S)).2

/-- For every subset `D ⊆ S`,
`subsetSignalRatio p D ≤ subsetSignalRatio p (optimalSignalSubset p S)`. -/
theorem subsetSignalRatio_le_optimalSignalSubset {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D S : Finset (Fin N)} (hDS : D ⊆ S) :
    subsetSignalRatio p D ≤ subsetSignalRatio p (optimalSignalSubset p S) := by
  rw [subsetSignalRatio_optimalSignalSubset]
  exact le_maxSubsetSignalRatio p hDS

/-- When `0 < maxSubsetSignalRatio p S`, the maximizing subset $D^*_S$ satisfies
$m \le |D^*_S| < N$ and $\mathbb{E}_0[A_{D^*_S}] > 0$. -/
theorem card_optimalSignalSubset_ge_m {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {S : Finset (Fin N)} (hpos : 0 < maxSubsetSignalRatio p S) :
    m ≤ (optimalSignalSubset p S).card ∧
      (optimalSignalSubset p S).card < N ∧
      0 < nullExpectedEdges p (optimalSignalSubset p S) := by
  let D := optimalSignalSubset p S
  have hD_pos : 0 < subsetSignalRatio p D := by
    simpa [D] using hpos
  have hm_le : m ≤ D.card := by
    by_contra hlt
    push Not at hlt
    have hzero := subsetSignalRatio_eq_zero_of_card_lt p hlt
    linarith
  have hD_le_N : D.card ≤ N := by
    simpa using Finset.card_le_univ D
  have hD_lt_N : D.card < N := by
    rcases hD_le_N.lt_or_eq with hlt | heq
    · exact hlt
    · have hzero := subsetSignalRatio_eq_zero_of_card_eq p heq
      linarith
  have hexp_pos : 0 < nullExpectedEdges p D := by
    rcases (nullExpectedEdges_nonneg p D).eq_or_lt with hzero | hgt
    · rw [subsetSignalRatio_eq_nullExpectedEdges_div p hm_le, ← hzero, zero_div] at hD_pos
      exact (lt_irrefl 0 hD_pos).elim
    · exact hgt
  exact ⟨hm_le, hD_lt_N, hexp_pos⟩

end OptimalSignalSubset

/-! ### 3. Hypergraphic scan statistic $T_D, T_n$ and scan test -/

section ScanStatistic

/-- The subhypergraph scan statistic
$$T_D(\omega) = \frac{|D|^{(m)}}{|D|} \cdot
  \frac{\mu_{D, m} \, h\!\left([A_D(\omega) / \mathbb{E}_0[A_D] - 1]_+\right)}{\log(N / |D|)}$$
associated to a vertex subset `D : Finset (Fin N)`. -/
@[nolint defsWithUnderscore]
noncomputable def subsetScanStat {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) (ω : HypergraphSample m N) : ℝ :=
  subsetSignalRatio p D * klRate (max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0)

/-- Definitional unfolding of `subsetScanStat`. -/
theorem subsetScanStat_def {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    subsetScanStat p D ω =
      subsetSignalRatio p D *
        klRate (max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0) := by
  rfl

/-- On the empty vertex subset `∅`, `subsetScanStat p ∅ ω = 0`. -/
@[simp, grind =]
theorem subsetScanStat_empty {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (ω : HypergraphSample m N) :
    subsetScanStat p (∅ : Finset (Fin N)) ω = 0 := by
  simp [subsetScanStat_def]

/-- When `m ≤ D.card`, `subsetScanStat p D ω` equals
$\mathbb{E}_0[A_D] \, h([A_D(\omega) / \mathbb{E}_0[A_D] - 1]_+) / (|D| \log(N / |D|))$. -/
theorem subsetScanStat_eq_nullExpectedEdges_mul_klRate_div {m N : ℕ}
    (p : Hyperedge m N → unitInterval) {D : Finset (Fin N)} (hD : m ≤ D.card)
    (ω : HypergraphSample m N) :
    subsetScanStat p D ω =
      (nullExpectedEdges p D *
        klRate (max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0)) /
        ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
  rw [subsetScanStat_def, subsetSignalRatio_eq_nullExpectedEdges_div p hD, div_mul_eq_mul_div]

/-- For every subset `D : Finset (Fin N)` with `D.card ≤ N`, `0 ≤ subsetScanStat p D ω`. -/
theorem subsetScanStat_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hDN : D.card ≤ N) (ω : HypergraphSample m N) :
    0 ≤ subsetScanStat p D ω :=
  mul_nonneg (subsetSignalRatio_nonneg p hDN) (klRate_nonneg (le_max_right _ _))

/-- When `D.card < m`, `subsetScanStat p D ω = 0`. -/
theorem subsetScanStat_eq_zero_of_card_lt {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hD : D.card < m) (ω : HypergraphSample m N) :
    subsetScanStat p D ω = 0 := by
  simp [subsetScanStat_def, subsetSignalRatio_eq_zero_of_card_lt p hD]

/-- The hypergraphic scan statistic
$$T_n(\omega) = \max_{D \subseteq [N], \, |D| \le n} T_D(\omega).$$ -/
@[nolint defsWithUnderscore]
noncomputable def scanStat {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (ω : HypergraphSample m N) : ℝ :=
  sSup ((fun D ↦ subsetScanStat p D ω) '' {D : Finset (Fin N) | D.card ≤ n})

/-- Definitional unfolding of `scanStat`. -/
theorem scanStat_def {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (ω : HypergraphSample m N) :
    scanStat p n ω =
      sSup ((fun D ↦ subsetScanStat p D ω) '' {D : Finset (Fin N) | D.card ≤ n}) := by
  rfl

/-- For every subset `D : Finset (Fin N)` with `D.card ≤ n`,
`subsetScanStat p D ω ≤ scanStat p n ω`. -/
theorem le_scanStat {m N : ℕ} (p : Hyperedge m N → unitInterval) {n : ℕ}
    {D : Finset (Fin N)} (hD : D.card ≤ n) (ω : HypergraphSample m N) :
    subsetScanStat p D ω ≤ scanStat p n ω := by
  let A : Set ℝ := (fun D ↦ subsetScanStat p D ω) '' {D : Finset (Fin N) | D.card ≤ n}
  have hfin : A.Finite := Set.toFinite A
  exact le_csSup hfin.bddAbove ⟨D, hD, rfl⟩

/-- If `subsetScanStat p D ω ≤ B` holds for every `D : Finset (Fin N)` with `D.card ≤ n`, then
`scanStat p n ω ≤ B`. -/
theorem scanStat_le_of_forall {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (ω : HypergraphSample m N) {B : ℝ}
    (hB : ∀ D : Finset (Fin N), D.card ≤ n → subsetScanStat p D ω ≤ B) :
    scanStat p n ω ≤ B := by
  have hempty : (∅ : Finset (Fin N)) ∈ {D : Finset (Fin N) | D.card ≤ n} := by
    simp
  rw [scanStat_def]
  refine csSup_le ⟨subsetScanStat p ∅ ω, ⟨∅, hempty, rfl⟩⟩ ?_
  rintro _ ⟨D, hD, rfl⟩
  exact hB D hD

/-- `scanStat p n ω` is always nonnegative. -/
theorem scanStat_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (ω : HypergraphSample m N) :
    0 ≤ scanStat p n ω := by
  simpa using le_scanStat p (D := (∅ : Finset (Fin N))) (Nat.zero_le n) ω

/-- The supremum in `scanStat p n ω` is attained by some subset `D : Finset (Fin N)` with
`D.card ≤ n`. -/
theorem exists_card_le_and_subsetScanStat_eq_scanStat {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (n : ℕ) (ω : HypergraphSample m N) :
    ∃ D : Finset (Fin N), D.card ≤ n ∧ subsetScanStat p D ω = scanStat p n ω := by
  let A : Set ℝ := (fun D ↦ subsetScanStat p D ω) '' {D : Finset (Fin N) | D.card ≤ n}
  have hempty : (∅ : Finset (Fin N)) ∈ {D : Finset (Fin N) | D.card ≤ n} := by
    simp
  have hne : A.Nonempty := ⟨subsetScanStat p ∅ ω, ⟨∅, hempty, rfl⟩⟩
  have hmem : sSup A ∈ A := (Set.toFinite A).isCompact.sSup_mem hne
  rcases hmem with ⟨D, hD, hEq⟩
  exact ⟨D, hD, hEq⟩

/-- The scan test $\mathbb{I}(T_n(\omega) \ge \tau)$ with critical threshold `τ : ℝ`, returning `1`
when `τ ≤ scanStat p n ω` (rejecting $H_0$) and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def scanTest {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (τ : ℝ) (ω : HypergraphSample m N) : ℕ :=
  if τ ≤ scanStat p n ω then 1 else 0

/-- Definitional unfolding of `scanTest`. -/
theorem scanTest_def {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (τ : ℝ) (ω : HypergraphSample m N) :
    scanTest p n τ ω = if τ ≤ scanStat p n ω then 1 else 0 := by
  rfl

/-- `scanTest p n τ ω = 1` if and only if `τ ≤ scanStat p n ω`. -/
@[simp, grind =]
theorem scanTest_eq_one_iff {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (τ : ℝ) (ω : HypergraphSample m N) :
    scanTest p n τ ω = 1 ↔ τ ≤ scanStat p n ω := by
  simp [scanTest_def]

/-- `scanTest p n τ ω = 0` if and only if `scanStat p n ω < τ`. -/
@[simp, grind =]
theorem scanTest_eq_zero_iff {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (τ : ℝ) (ω : HypergraphSample m N) :
    scanTest p n τ ω = 0 ↔ scanStat p n ω < τ := by
  simp [scanTest_def]

end ScanStatistic

/-! ### 4. Non-asymptotic Type I & Type II error bounds and Theorem 2.2 -/

section ErrorBoundsAndAsymptoticPower

/-- **Upper-tail Chernoff bound for a single subset scan statistic $T_D$ under $\mathbb{P}_0$**:
for every vertex subset `D : Finset (Fin N)` with `m ≤ D.card < N` and every threshold `τ > 0`,
$$\mathbb{P}_0(T_D \ge \tau) \le \exp\!\bigl(-\tau |D| \log(N / |D|)\bigr).$$ -/
theorem nullMeasure_real_subsetScanStat_ge_le_exp {m N : ℕ}
    (p : Hyperedge m N → unitInterval) {D : Finset (Fin N)}
    (hDm : m ≤ D.card) (hDN : D.card < N) {τ : ℝ} (hτ : 0 < τ) :
    (nullMeasure p).real {ω | τ ≤ subsetScanStat p D ω} ≤
      Real.exp (-τ * (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
  by_cases hD0 : D.card = 0
  · have hempty : {ω : HypergraphSample m N | τ ≤ subsetScanStat p D ω} = ∅ := by
      ext ω
      simp [subsetScanStat_def, subsetSignalRatio_def, hD0, hτ.not_ge]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · rcases (nullExpectedEdges_nonneg p D).eq_or_lt with hexp0 | hexp_pos
    · have hempty : {ω : HypergraphSample m N | τ ≤ subsetScanStat p D ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [subsetScanStat_def, ← hexp0, div_zero, zero_sub]
        have hmax : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
        rw [hmax, klRate_zero, mul_zero]
        exact hτ
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
    · have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      have hdiv_gt_one : 1 < (N : ℝ) / (D.card : ℝ) :=
        (one_lt_div hD_pos).mpr (by exact_mod_cast hDN)
      have hlog_pos : 0 < Real.log ((N : ℝ) / (D.card : ℝ)) := Real.log_pos hdiv_gt_one
      have hden_pos : 0 < (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) :=
        mul_pos hD_pos hlog_pos
      have hsig_eq :
          subsetSignalRatio p D =
            nullExpectedEdges p D / ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) :=
        subsetSignalRatio_eq_nullExpectedEdges_div p hDm
      have hsig_pos : 0 < subsetSignalRatio p D := by
        rw [hsig_eq]
        exact div_pos hexp_pos hden_pos
      have hy_pos : 0 < τ / subsetSignalRatio p D := div_pos hτ hsig_pos
      rcases existsUnique_nonneg_klRate_eq hy_pos.le with ⟨δ, ⟨hδ0, hδ_eq⟩, _⟩
      have hδ_pos : 0 < δ := by
        rcases hδ0.eq_or_lt with rfl | hgt
        · rw [klRate_zero] at hδ_eq
          linarith
        · exact hgt
      have hsub :
          {ω : HypergraphSample m N | τ ≤ subsetScanStat p D ω} ⊆
            {ω : HypergraphSample m N | (1 + δ) * nullExpectedEdges p D ≤ subEdgeCount D ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, subsetScanStat_def] at hω ⊢
        have hkl_ge :
            klRate δ ≤ klRate (max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0) := by
          rw [hδ_eq]
          exact (div_le_iff₀' hsig_pos).mpr hω
        have hle_max : δ ≤ max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0 := by
          by_contra hlt
          push Not at hlt
          have hstrict :=
            strictMonoOn_klRate_Ici (le_max_right _ _) hδ0 hlt
          linarith
        have hle_sub : δ ≤ subEdgeCount D ω / nullExpectedEdges p D - 1 := by
          rcases le_max_iff.mp hle_max with h1 | h2
          · exact h1
          · linarith
        have h1 : 1 + δ ≤ subEdgeCount D ω / nullExpectedEdges p D := by linarith
        exact (le_div_iff₀ hexp_pos).mp h1
      have hmeas_le :=
        (measureReal_mono hsub).trans
          (nullMeasure_real_subEdgeCount_ge_one_add_mul_le_exp_klRate p D hδ0)
      have hexp_arg :
          -nullExpectedEdges p D * klRate δ =
            -τ * (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) := by
        rw [hδ_eq, hsig_eq]
        have hexp_ne : nullExpectedEdges p D ≠ 0 := hexp_pos.ne'
        have hden_ne : (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) ≠ 0 := hden_pos.ne'
        field_simp [hexp_ne, hden_ne]
      simpa only [hexp_arg] using hmeas_le

/-- **Non-asymptotic Type I error union bound for the scan test**: for `1 ≤ m`, `n < N`, and
`0 < τ`,
$$\mathbb{P}_0(\text{scanTest } p\ n\ \tau = 1) \le
  \sum_{k = m}^n \binom{N}{k} \exp\!\bigl(-\tau k \log(N / k)\bigr).$$ -/
theorem nullMeasure_real_scanTest_eq_one_le_sum {m N n : ℕ}
    (p : Hyperedge m N → unitInterval) (_hm : 1 ≤ m) (hnN : n < N) {τ : ℝ} (hτ : 0 < τ) :
    (nullMeasure p).real {ω | scanTest p n τ ω = 1} ≤
      ∑ k ∈ Finset.Icc m n,
        (N.choose k : ℝ) * Real.exp (-τ * (k : ℝ) * Real.log ((N : ℝ) / (k : ℝ))) := by
  have hsub :
      {ω : HypergraphSample m N | scanTest p n τ ω = 1} ⊆
        ⋃ k ∈ Finset.Icc m n,
          ⋃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            {ω : HypergraphSample m N | τ ≤ subsetScanStat p D ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, scanTest_eq_one_iff] at hω
    rcases exists_card_le_and_subsetScanStat_eq_scanStat p n ω with ⟨D, hDn, hD_eq⟩
    rw [← hD_eq] at hω
    have hDm : m ≤ D.card := by
      by_contra hlt
      push Not at hlt
      rw [subsetScanStat_eq_zero_of_card_lt p hlt] at hω
      linarith
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨D.card, Finset.mem_Icc.mpr ⟨hDm, hDn⟩, D, ?_, hω⟩
    simp [Finset.mem_powersetCard]
  calc
    (nullMeasure p).real {ω | scanTest p n τ ω = 1}
      ≤ (nullMeasure p).real
          (⋃ k ∈ Finset.Icc m n,
            ⋃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
              {ω : HypergraphSample m N | τ ≤ subsetScanStat p D ω}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Icc m n,
          (nullMeasure p).real
            (⋃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
              {ω : HypergraphSample m N | τ ≤ subsetScanStat p D ω}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc m n,
          ∑ D ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (nullMeasure p).real {ω : HypergraphSample m N | τ ≤ subsetScanStat p D ω} :=
        Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc m n,
          ∑ _D ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            Real.exp (-τ * (k : ℝ) * Real.log ((N : ℝ) / (k : ℝ))) := by
        refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun D hD ↦ ?_
        have hk_mem := Finset.mem_Icc.mp hk
        have hD_card : D.card = k := (Finset.mem_powersetCard.mp hD).2
        have hDm : m ≤ D.card := hD_card.symm ▸ hk_mem.1
        have hDN : D.card < N := hD_card.symm ▸ (hk_mem.2.trans_lt hnN)
        simpa [hD_card] using nullMeasure_real_subsetScanStat_ge_le_exp p hDm hDN hτ
    _ = ∑ k ∈ Finset.Icc m n,
          (N.choose k : ℝ) * Real.exp (-τ * (k : ℝ) * Real.log ((N : ℝ) / (k : ℝ))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]

/-- **Binomial upper bound $\binom{N}{k} \le (N e / k)^k$**: for every `N : ℕ` and `1 ≤ k`,
$$(N.choose\ k : \mathbb{R}) \le \left(\frac{N e}{k}\right)^k.$$ -/
theorem choose_le_mul_exp_div_pow (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ ((N : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_nat : N.choose k * k.factorial ≤ N ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N k
  have hchoose_real : (N.choose k : ℝ) * (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast hchoose_nat
  have hchoose_div : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr hchoose_real
  have hterm_le_sum :
      (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hk_pos.le i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hsum_le_exp :
      (∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg hk_pos.le (k + 1)
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hpow_le_fact : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) :=
    (div_le_iff₀ hfact_pos).mp ((hterm_le_sum.trans hsum_le_exp).trans_eq hexp_pow)
  have hpow_k_pos : 0 < (k : ℝ) ^ k := pow_pos hk_pos k
  have hinv_fact : 1 / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfact_pos hpow_k_pos, one_mul]
    exact hpow_le_fact
  calc
    (N.choose k : ℝ) ≤ (N : ℝ) ^ k * (1 / (k.factorial : ℝ)) := by
      rw [← div_eq_mul_one_div]
      exact hchoose_div
    _ ≤ (N : ℝ) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hinv_fact (pow_nonneg (Nat.cast_nonneg N) k)
    _ = ((N : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
      rw [div_pow, mul_pow, mul_div_assoc']

/-- **Geometric-series Type I error bound at threshold $\tau = 1 + \epsilon / 2$**: for `1 ≤ m`,
`n < N`, and `0 < ε`,
$$\mathbb{P}_0\!\left(\text{scanTest } p\ n\ (1 + \epsilon / 2) = 1\right) \le
  \sum_{k = m}^n \left(e \left(\frac{n}{N}\right)^{\epsilon / 2}\right)^k.$$ -/
theorem nullMeasure_real_scanTest_one_add_half_le_geom_sum {m N n : ℕ}
    (p : Hyperedge m N → unitInterval) (hm : 1 ≤ m) (hnN : n < N) {ε : ℝ} (hε : 0 < ε) :
    (nullMeasure p).real {ω | scanTest p n (1 + ε / 2) ω = 1} ≤
      ∑ k ∈ Finset.Icc m n, (Real.exp 1 * ((n : ℝ) / (N : ℝ)) ^ (ε / 2)) ^ k := by
  have hτ : 0 < 1 + ε / 2 := by linarith
  refine (nullMeasure_real_scanTest_eq_one_le_sum p hm hnN hτ).trans ?_
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hmk, hkn⟩
  have hk1 : 1 ≤ k := hm.trans hmk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNk_pos : 0 < (N : ℝ) / (k : ℝ) := div_pos hN_pos hk_pos
  have hchoose := choose_le_mul_exp_div_pow N hk1
  have hexp_pow :
      Real.exp (-(1 + ε / 2) * (k : ℝ) * Real.log ((N : ℝ) / (k : ℝ))) =
        (Real.exp (-(1 + ε / 2) * Real.log ((N : ℝ) / (k : ℝ)))) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hbase_eq :
      ((N : ℝ) * Real.exp 1 / (k : ℝ)) *
          Real.exp (-(1 + ε / 2) * Real.log ((N : ℝ) / (k : ℝ))) =
        Real.exp 1 * ((k : ℝ) / (N : ℝ)) ^ (ε / 2) := by
    have hsplit :
        -(1 + ε / 2) * Real.log ((N : ℝ) / (k : ℝ)) =
          -Real.log ((N : ℝ) / (k : ℝ)) + (-(ε / 2)) * Real.log ((N : ℝ) / (k : ℝ)) := by
      ring
    rw [hsplit, Real.exp_add, Real.exp_neg, Real.exp_log hNk_pos]
    have hlog_inv : Real.log ((k : ℝ) / (N : ℝ)) = -Real.log ((N : ℝ) / (k : ℝ)) := by
      rw [← inv_div, Real.log_inv]
    have hrpow :
        Real.exp (-(ε / 2) * Real.log ((N : ℝ) / (k : ℝ))) =
          ((k : ℝ) / (N : ℝ)) ^ (ε / 2) := by
      rw [Real.rpow_def_of_pos (div_pos hk_pos hN_pos), hlog_inv]
      congr 1
      ring
    rw [hrpow]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp [hk_ne, hN_ne]
  have hkn_div : (k : ℝ) / (N : ℝ) ≤ (n : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkn) hN_pos.le
  have hrpow_le : ((k : ℝ) / (N : ℝ)) ^ (ε / 2) ≤ ((n : ℝ) / (N : ℝ)) ^ (ε / 2) :=
    Real.rpow_le_rpow (div_nonneg hk_pos.le hN_pos.le) hkn_div (by positivity)
  calc
    (N.choose k : ℝ) * Real.exp (-(1 + ε / 2) * (k : ℝ) * Real.log ((N : ℝ) / (k : ℝ)))
      ≤ ((N : ℝ) * Real.exp 1 / (k : ℝ)) ^ k *
          (Real.exp (-(1 + ε / 2) * Real.log ((N : ℝ) / (k : ℝ)))) ^ k := by
        rw [hexp_pow]
        exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg (Real.exp_pos _).le k)
    _ = (((N : ℝ) * Real.exp 1 / (k : ℝ)) *
          Real.exp (-(1 + ε / 2) * Real.log ((N : ℝ) / (k : ℝ)))) ^ k := by
        rw [← mul_pow]
    _ = (Real.exp 1 * ((k : ℝ) / (N : ℝ)) ^ (ε / 2)) ^ k := by
        rw [hbase_eq]
    _ ≤ (Real.exp 1 * ((n : ℝ) / (N : ℝ)) ^ (ε / 2)) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos 1).le) k

/-- For `D ⊆ S`, `0 ≤ ρ`, and `∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1`,
`nullExpectedEdges (plantedProb p S ρ) D = ρ * nullExpectedEdges p D`. -/
theorem nullExpectedEdges_plantedProb_of_subset {m N : ℕ}
    (p : Hyperedge m N → unitInterval) {D S : Finset (Fin N)} {ρ : ℝ}
    (hDS : D ⊆ S) (hρ0 : 0 ≤ ρ)
    (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1) :
    nullExpectedEdges (plantedProb p S ρ) D = ρ * nullExpectedEdges p D := by
  rw [nullExpectedEdges_def, nullExpectedEdges_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heS : (e : Finset (Fin N)) ⊆ S := (mem_subHyperedges_iff.mp he).trans hDS
  exact coe_plantedProb_of_subset p S ρ heS hρ0 (hρ1 e (mem_subHyperedges_iff.mpr heS))

private lemma ae_mem_Icc_cast_eval_plantedMeasure {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) (ρ : ℝ) (e : Hyperedge m N) :
    ∀ᵐ ω ∂(plantedMeasure p S ρ), (ω e : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlaw := hasLaw_eval_plantedMeasure p S ρ e
  have hm : Measurable (fun n : ℕ ↦ (n : ℝ) ∈ Set.Icc (0 : ℝ) 1) := Measurable.of_discrete
  rw [hlaw.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem (plantedProb p S ρ e)
    MeasurableSet.of_discrete (by simp) (by simp)

/-- **Lower-tail multiplicative Chernoff bound for $A_D$ under $\mathbb{P}_S$**: for `D ⊆ S`,
`0 ≤ ρ`, `∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1`, and `δ ∈ [0, 1)`,
$$\mathbb{P}_S\bigl(A_D \le (1 - \delta) \rho \mathbb{E}_0[A_D]\bigr) \le
  \exp\bigl(-\rho \mathbb{E}_0[A_D] \, h(-\delta)\bigr).$$ -/
theorem plantedMeasure_real_subEdgeCount_le_one_sub_mul_le_exp_klRate {m N : ℕ}
    (p : Hyperedge m N → unitInterval) {D S : Finset (Fin N)} {ρ : ℝ}
    (hDS : D ⊆ S) (hρ0 : 0 ≤ ρ)
    (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (plantedMeasure p S ρ).real
        {ω | subEdgeCount D ω ≤ (1 - δ) * (ρ * nullExpectedEdges p D)} ≤
      Real.exp (-(ρ * nullExpectedEdges p D) * klRate (-δ)) := by
  have hint : ∀ e : Hyperedge m N,
      Integrable (fun ω : HypergraphSample m N ↦ (ω e : ℝ)) (plantedMeasure p S ρ) :=
    fun e ↦ Integrable.of_mem_Icc 0 1 Measurable.of_discrete.aemeasurable
      (ae_mem_Icc_cast_eval_plantedMeasure p S ρ e)
  have hsum_int : ∀ s : Finset (Hyperedge m N),
      ((∑ e ∈ s, ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ)) =
        ∫ ω, (∑ e ∈ s, (ω e : ℝ)) ∂(plantedMeasure p S ρ)) ∧
      Integrable (fun ω : HypergraphSample m N ↦ ∑ e ∈ s, (ω e : ℝ)) (plantedMeasure p S ρ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ⟨?_, (hint a).add ih.2⟩
      rw [integral_add (hint a) ih.2, ih.1]
  have hsum :
      (∑ e ∈ subHyperedges m D, ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ)) =
        ρ * nullExpectedEdges p D := by
    rw [(hsum_int (subHyperedges m D)).1]
    simp_rw [← subEdgeCount_def]
    exact integral_subEdgeCount_plantedMeasure_of_subset p hDS hρ0 hρ1
  have hbound :=
    (iIndepFun_cast_eval_plantedMeasure p S ρ).measureReal_sum_le_one_sub_mul_le_exp_bennettRate
      (s := subHyperedges m D) (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
      (fun e _ ↦ ae_mem_Icc_cast_eval_plantedMeasure p S ρ e) hδ0 hδ1
  simpa only [hsum, subEdgeCount_def, klRate_def] using hbound

private lemma mul_log_le_log_mul_of_nonneg {β u : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hu : 0 ≤ u) :
    β * Real.log (1 + u) ≤ Real.log (1 + β * u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + β * t) - β * Real.log (1 + t)
  have hg_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt g (β / (1 + β * t) - β * (1 / (1 + t))) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have h1βt : 0 < 1 + β * t := by nlinarith
    have hlin1 : HasDerivAt (fun s : ℝ ↦ 1 + β * s) β t := by
      simpa using ((hasDerivAt_id t).const_mul β).const_add 1
    have hlin2 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hlog1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + β * s)) (β / (1 + β * t)) t :=
      hlin1.log h1βt.ne'
    have hlog2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
      hlin2.log h1t.ne'
    exact hlog1.sub (hlog2.const_mul β)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    fun t (ht : 0 ≤ t) ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hg_deriv t (Set.mem_Ioi.mp ht).le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      rw [(hg_deriv t ht_pos.le).deriv]
      have h1t : 0 < 1 + t := by linarith
      have h1βt : 0 < 1 + β * t := by nlinarith
      have hle : 1 + β * t ≤ 1 + t := by nlinarith
      have hdiv : 1 / (1 + t) ≤ 1 / (1 + β * t) :=
        one_div_le_one_div_of_le h1βt hle
      have hmul : β * (1 / (1 + t)) ≤ β * (1 / (1 + β * t)) :=
        mul_le_mul_of_nonneg_left hdiv hβ0
      linarith [hmul, div_eq_mul_one_div β (1 + β * t)]
  have hg0 : g 0 ≤ g u := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  have hg0_eq : g 0 = 0 := by simp [g]
  dsimp only [g] at hg0
  linarith

/-- **Homogeneous scaling inequality for `klRate`**: for every $\beta \in [0, 1]$ and $u \ge 0$,
$$\beta^2 \, h(u) \le h(\beta u).$$ -/
theorem sq_mul_klRate_le_klRate_mul {β u : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hu : 0 ≤ u) :
    β ^ 2 * klRate u ≤ klRate (β * u) := by
  let f : ℝ → ℝ := fun t ↦ klRate (β * t) - β ^ 2 * klRate t
  have hf_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt f (Real.log (1 + β * t) * β - β ^ 2 * Real.log (1 + t)) t := by
    intro t ht
    have h1t : -1 < t := by linarith
    have h1βt : -1 < β * t := by nlinarith
    have hcomp : HasDerivAt (fun s : ℝ ↦ klRate (β * s))
        (Real.log (1 + β * t) * β) t :=
      (hasDerivAt_klRate h1βt).comp t (by simpa using (hasDerivAt_id t).const_mul β)
    exact hcomp.sub ((hasDerivAt_klRate h1t).const_mul (β ^ 2))
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    fun t (ht : 0 ≤ t) ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hf_deriv t (Set.mem_Ioi.mp ht).le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      rw [(hf_deriv t ht_pos.le).deriv]
      have hlog := mul_log_le_log_mul_of_nonneg hβ0 hβ1 ht_pos.le
      have hmul := mul_le_mul_of_nonneg_left hlog hβ0
      linarith
  have hf0 : f 0 ≤ f u := hf_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  have hf0_eq : f 0 = 0 := by simp [f]
  dsimp only [f] at hf0
  linarith

private lemma min_klRate_sub_one_le_four_mul_sq_div {ρ : ℝ} (hρ : 1 < ρ) :
    min (klRate (ρ - 1)) ρ ≤ 4 * ((ρ - 1) ^ 2 / ρ) := by
  by_cases hρ2 : ρ ≤ 2
  · have hkl : klRate (ρ - 1) ≤ (ρ - 1) ^ 2 := klRate_le_sq (by linarith)
    have h1 : min (klRate (ρ - 1)) ρ ≤ (ρ - 1) ^ 2 :=
      (min_le_left _ _).trans hkl
    have h2 : (ρ - 1) ^ 2 ≤ 4 * ((ρ - 1) ^ 2 / ρ) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (ρ - 1)]
    exact h1.trans h2
  · push Not at hρ2
    have h1 : min (klRate (ρ - 1)) ρ ≤ ρ := min_le_right _ _
    have h2 : ρ ≤ 4 * ((ρ - 1) ^ 2 / ρ) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      nlinarith
    exact h1.trans h2

/-- Positive Type II error exponent constant
$$c_\epsilon = \frac{\bigl(1 - \sqrt{(1 + \epsilon / 2) / (1 + \epsilon)}\bigr)^2}{8}$$
for the scan test at threshold $1 + \epsilon / 2$. -/
@[nolint defsWithUnderscore]
noncomputable def scanTypeIIExponentConst (ε : ℝ) : ℝ :=
  (1 - Real.sqrt ((1 + ε / 2) / (1 + ε))) ^ 2 / 8

/-- For every $\epsilon > 0$, `scanTypeIIExponentConst ε > 0`. -/
theorem scanTypeIIExponentConst_pos {ε : ℝ} (hε : 0 < ε) :
    0 < scanTypeIIExponentConst ε := by
  have hdiv_lt_one : (1 + ε / 2) / (1 + ε) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  have hsqrt_lt_one : Real.sqrt ((1 + ε / 2) / (1 + ε)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by positivity) hdiv_lt_one
  rw [scanTypeIIExponentConst]
  have hsub_pos : 0 < 1 - Real.sqrt ((1 + ε / 2) / (1 + ε)) := by linarith
  positivity

/-- **Non-asymptotic Type II error bound for the scan test on a planted subset $S$**: if
$|S| = n$, $1 \le m \le n < N$, $\rho > 1$, $\rho p_e \le 1$ on $e \subseteq S$, $\epsilon > 0$,
and $\max_{D \subseteq S} \frac{|D|^{(m)} \mu_{D, m} h(\rho - 1)}{|D| \log(N / |D|)} \ge 1 +
\epsilon$, then
$$\mathbb{P}_S\!\left(\text{scanTest } p\ n\ (1 + \epsilon / 2) = 0\right) \le
  \exp\!\Bigl(-c_\epsilon \min\bigl((1 + \epsilon) m \log(N / n), \,
    \rho \mathbb{E}_0[A_{D^*_S}]\bigr)\Bigr).$$ -/
theorem plantedMeasure_real_scanTest_one_add_half_eq_zero_le_exp {m N n : ℕ}
    (p : Hyperedge m N → unitInterval) {S : Finset (Fin N)} {ρ ε : ℝ}
    (hm : 1 ≤ m) (hS : S.card = n) (hnN : n < N)
    (hρ : 1 < ρ) (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1)
    (hε0 : 0 < ε)
    (hCond3 : 1 + ε ≤ maxSubsetSignalRatio p S * klRate (ρ - 1)) :
    (plantedMeasure p S ρ).real {ω | scanTest p n (1 + ε / 2) ω = 0} ≤
      Real.exp (-scanTypeIIExponentConst ε *
        min ((1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)))
          (ρ * nullExpectedEdges p (optimalSignalSubset p S))) := by
  let D := optimalSignalSubset p S
  have hkl_pos : 0 < klRate (ρ - 1) := klRate_pos (by linarith)
  have hmax_pos : 0 < maxSubsetSignalRatio p S := by
    by_contra hle
    push Not at hle
    have hmul_nonpos : maxSubsetSignalRatio p S * klRate (ρ - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hkl_pos.le
    linarith
  rcases card_optimalSignalSubset_ge_m p hmax_pos with ⟨hmD, hDN, hexp_pos⟩
  have hDS : D ⊆ S := optimalSignalSubset_subset p S
  have hDn : D.card ≤ n := hS ▸ optimalSignalSubset_card_le p S
  let α : ℝ := (1 + ε / 2) / (1 + ε)
  have hα_pos : 0 < α := by positivity
  have hα_lt_one : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let β : ℝ := Real.sqrt α
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hα_pos
  have hβ_lt_one : β < 1 := by simpa using Real.sqrt_lt_sqrt hα_pos.le hα_lt_one
  have hβ_sq : β ^ 2 = α := Real.sq_sqrt hα_pos.le
  rcases existsUnique_nonneg_klRate_eq (mul_pos hα_pos hkl_pos).le with ⟨x, ⟨hx0, hx_eq⟩, _⟩
  have hx_pos : 0 < x := by
    rcases hx0.eq_or_lt with rfl | hgt
    · rw [klRate_zero] at hx_eq
      linarith [mul_pos hα_pos hkl_pos]
    · exact hgt
  have hx_le_β : x ≤ β * (ρ - 1) := by
    have hkl_le : klRate x ≤ klRate (β * (ρ - 1)) := by
      rw [hx_eq, ← hβ_sq]
      exact sq_mul_klRate_le_klRate_mul hβ_pos.le hβ_lt_one.le (by linarith)
    by_contra hlt
    push Not at hlt
    have hstrict :=
      strictMonoOn_klRate_Ici (mul_nonneg hβ_pos.le (by linarith)) hx0 hlt
    linarith
  let r : ℝ := 1 + x
  have hr_gt_one : 1 < r := by dsimp only [r]; linarith
  have hr_lt_ρ : r < ρ := by
    dsimp only [r]
    nlinarith
  let δ : ℝ := 1 - r / ρ
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    rw [sub_pos]
    exact (div_lt_one (by linarith)).mpr hr_lt_ρ
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]
    have hr_div_pos : 0 < r / ρ := div_pos (by linarith) (by linarith)
    linarith
  have hsub :
      {ω : HypergraphSample m N | scanTest p n (1 + ε / 2) ω = 0} ⊆
        {ω : HypergraphSample m N |
          subEdgeCount D ω ≤ (1 - δ) * (ρ * nullExpectedEdges p D)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, scanTest_eq_zero_iff] at hω ⊢
    by_contra hgt
    push Not at hgt
    have h1δ : (1 - δ) * (ρ * nullExpectedEdges p D) = r * nullExpectedEdges p D := by
      dsimp only [δ]
      have hρ_ne : ρ ≠ 0 := by linarith
      field_simp [hρ_ne]
      ring
    rw [h1δ] at hgt
    have hdiv_gt : r - 1 < subEdgeCount D ω / nullExpectedEdges p D - 1 := by
      have : r < subEdgeCount D ω / nullExpectedEdges p D :=
        (lt_div_iff₀ hexp_pos).mpr hgt
      linarith
    have hr_sub : r - 1 = x := by dsimp only [r]; ring
    rw [hr_sub] at hdiv_gt
    have hmax_ge : x ≤ max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0 :=
      le_max_of_le_left hdiv_gt.le
    have hkl_ge :
        α * klRate (ρ - 1) ≤
          klRate (max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0) := by
      rw [← hx_eq]
      exact monotoneOn_klRate_Ici hx0 (le_max_right _ _) hmax_ge
    have hTD_ge : 1 + ε / 2 ≤ subsetScanStat p D ω := by
      rw [subsetScanStat_def]
      have hsig_eq : subsetSignalRatio p D = maxSubsetSignalRatio p S :=
        subsetSignalRatio_optimalSignalSubset p S
      rw [hsig_eq]
      have hmul1 :
          maxSubsetSignalRatio p S * (α * klRate (ρ - 1)) ≤
            maxSubsetSignalRatio p S *
              klRate (max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0) :=
        mul_le_mul_of_nonneg_left hkl_ge hmax_pos.le
      have hmul2 : 1 + ε / 2 ≤ maxSubsetSignalRatio p S * (α * klRate (ρ - 1)) := by
        calc
          1 + ε / 2 = α * (1 + ε) := by
            dsimp only [α]
            rw [div_mul_cancel₀ _ (by linarith)]
          _ ≤ α * (maxSubsetSignalRatio p S * klRate (ρ - 1)) :=
            mul_le_mul_of_nonneg_left hCond3 hα_pos.le
          _ = maxSubsetSignalRatio p S * (α * klRate (ρ - 1)) := by ring
      exact hmul2.trans hmul1
    have hscan_ge : 1 + ε / 2 ≤ scanStat p n ω :=
      hTD_ge.trans (le_scanStat p hDn ω)
    linarith
  have hchernoff :=
    (measureReal_mono hsub).trans
      (plantedMeasure_real_subEdgeCount_le_one_sub_mul_le_exp_klRate p hDS (by linarith) hρ1
        hδ_pos.le hδ_lt_one)
  have hδ_ge : (1 - β) * (ρ - 1) / ρ ≤ δ := by
    dsimp only [δ, r]
    rw [div_le_iff₀ (by linarith)]
    have hcancel : (1 - (1 + x) / ρ) * ρ = ρ - 1 - x := by
      have hρ_ne : ρ ≠ 0 := by linarith
      field_simp [hρ_ne]
      ring
    rw [hcancel]
    linarith
  have hkl_neg :
      scanTypeIIExponentConst ε * min (klRate (ρ - 1)) ρ ≤ ρ * klRate (-δ) := by
    have hquad : δ ^ 2 / 2 ≤ klRate (-δ) := sq_div_two_le_klRate_neg hδ_pos.le hδ_lt_one
    have hδ_sq :
        ((1 - β) * (ρ - 1) / ρ) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        hδ_ge 2
    have hmin := min_klRate_sub_one_le_four_mul_sq_div hρ
    calc
      scanTypeIIExponentConst ε * min (klRate (ρ - 1)) ρ
        ≤ ((1 - β) ^ 2 / 8) * (4 * ((ρ - 1) ^ 2 / ρ)) :=
          mul_le_mul_of_nonneg_left hmin (scanTypeIIExponentConst_pos hε0).le
      _ = ρ * (((1 - β) * (ρ - 1) / ρ) ^ 2 / 2) := by
          have hρ_ne : ρ ≠ 0 := by linarith
          field_simp [hρ_ne]
          ring
      _ ≤ ρ * (δ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδ_sq (by norm_num)) (by linarith)
      _ ≤ ρ * klRate (-δ) := mul_le_mul_of_nonneg_left hquad (by linarith)
  have hD_log_ge :
      (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)) ≤
        (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm.trans hmD)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((hm.trans hmD).trans hDn)
    have hNn_gt_one : 1 < (N : ℝ) / (n : ℝ) :=
      (one_lt_div hn_pos).mpr (by exact_mod_cast hnN)
    have hlog_Nn_pos : 0 < Real.log ((N : ℝ) / (n : ℝ)) := Real.log_pos hNn_gt_one
    have hdiv_le : (N : ℝ) / (n : ℝ) ≤ (N : ℝ) / (D.card : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hD_pos (by exact_mod_cast hDn)
    have hlog_le : Real.log ((N : ℝ) / (n : ℝ)) ≤ Real.log ((N : ℝ) / (D.card : ℝ)) :=
      Real.log_le_log (by linarith) hdiv_le
    exact mul_le_mul (by exact_mod_cast hmD) hlog_le hlog_Nn_pos.le hD_pos.le
  have hexp_kl_ge :
      (1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)) ≤
        nullExpectedEdges p D * klRate (ρ - 1) := by
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm.trans hmD)
    have hND_gt_one : 1 < (N : ℝ) / (D.card : ℝ) :=
      (one_lt_div hD_pos).mpr (by exact_mod_cast hDN)
    have hden_pos : 0 < (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) :=
      mul_pos hD_pos (Real.log_pos hND_gt_one)
    have hsig_eq :
        maxSubsetSignalRatio p S =
          nullExpectedEdges p D / ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
      rw [← subsetSignalRatio_optimalSignalSubset p S]
      exact subsetSignalRatio_eq_nullExpectedEdges_div p hmD
    have h1 :
        (1 + ε) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) ≤
          nullExpectedEdges p D * klRate (ρ - 1) := by
      rw [hsig_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos] at hCond3
      exact hCond3
    calc
      (1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ))
        = (1 + ε) * ((m : ℝ) * Real.log ((N : ℝ) / (n : ℝ))) := by ring
      _ ≤ (1 + ε) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hD_log_ge (by linarith)
      _ ≤ nullExpectedEdges p D * klRate (ρ - 1) := h1
  have hmin_ge :
      min ((1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)))
        (ρ * nullExpectedEdges p D) ≤
        nullExpectedEdges p D * min (klRate (ρ - 1)) ρ := by
    rw [mul_min_of_nonneg _ _ hexp_pos.le, mul_comm (nullExpectedEdges p D) ρ]
    exact min_le_min_right (ρ * nullExpectedEdges p D) hexp_kl_ge
  have hexp_bound :
      scanTypeIIExponentConst ε *
          min ((1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)))
            (ρ * nullExpectedEdges p D) ≤
        (ρ * nullExpectedEdges p D) * klRate (-δ) := by
    calc
      scanTypeIIExponentConst ε *
          min ((1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)))
            (ρ * nullExpectedEdges p D)
        ≤ scanTypeIIExponentConst ε * (nullExpectedEdges p D * min (klRate (ρ - 1)) ρ) :=
          mul_le_mul_of_nonneg_left hmin_ge (scanTypeIIExponentConst_pos hε0).le
      _ = nullExpectedEdges p D * (scanTypeIIExponentConst ε * min (klRate (ρ - 1)) ρ) := by
          ring
      _ ≤ nullExpectedEdges p D * (ρ * klRate (-δ)) :=
          mul_le_mul_of_nonneg_left hkl_neg hexp_pos.le
      _ = (ρ * nullExpectedEdges p D) * klRate (-δ) := by ring
  refine hchernoff.trans (Real.exp_le_exp.mpr ?_)
  linarith

private lemma geom_sum_Icc_le {m n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ k ∈ Finset.Icc m n, q ^ k) ≤ q ^ m / (1 - q) := by
  by_cases hmn : m ≤ n
  · have hbij :
        (∑ k ∈ Finset.Icc m n, q ^ k) =
          ∑ i ∈ Finset.range (n - m + 1), q ^ (m + i) := by
      refine Finset.sum_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hmk, hkn⟩
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        rcases Finset.mem_Icc.mp hk₁ with ⟨hmk₁, _⟩
        rcases Finset.mem_Icc.mp hk₂ with ⟨hmk₂, _⟩
        omega
      · intro i hi
        have hi_lt := Finset.mem_range.mp hi
        exact ⟨m + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left m i⟩
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hmk, _⟩
        rw [Nat.add_sub_of_le hmk]
    rw [hbij]
    simp_rw [pow_add, ← Finset.mul_sum]
    have h1q_pos : 0 < 1 - q := by linarith
    have hgeom :
        (∑ i ∈ Finset.range (n - m + 1), q ^ i) ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg hq0 (n - m + 1))) h1q_pos.le
    calc
      q ^ m * (∑ i ∈ Finset.range (n - m + 1), q ^ i)
        ≤ q ^ m * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq0 m)
      _ = q ^ m / (1 - q) := mul_one_div (q ^ m) (1 - q)
  · rw [Finset.Icc_eq_empty hmn, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 m) (by linarith)

/-- **Asymptotic power of the hypergraphic scan test**: if $m \ge 2$, $m \le n_k < N_k$ with
$n_k / N_k \to 0$, $\min_{|S| = n_k} \rho_{k, S} \mathbb{E}_0[A_{D^*_S}] \to \infty$, and there
exists $\epsilon \in (0, 1)$ such that
$$\forall k, \, \forall S \subseteq [N_k], \, |S| = n_k \implies
  \max_{D \subseteq S} \frac{|D|^{(m)} \mu_{D, m} h(\rho_{k, S} - 1)}{|D| \log(N_k / |D|)}
    \ge 1 + \epsilon,$$
then the scan test at threshold $1 + \epsilon / 2$ is asymptotically powerful
($\phi_{N_k}(T_{n_k}) \to 0$). -/
theorem thm2_scanTest_asymptotically_powerful {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (ρ : ∀ k, Finset (Fin (N k)) → ℝ)
    (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hρ : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 < ρ k S ∧ ∀ e ∈ subHyperedges m S, ρ k S * (p k e : ℝ) ≤ 1)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hSignal : Filter.Tendsto
      (fun k ↦ sInf ((fun S ↦ ρ k S * nullExpectedEdges (p k) (optimalSignalSubset (p k) S)) ''
        {S : Finset (Fin (N k)) | S.card = n k}))
      Filter.atTop Filter.atTop)
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    (hCond3 : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 + ε ≤ maxSubsetSignalRatio (p k) S * klRate (ρ k S - 1)) :
    IsAsymptoticallyPowerful p n ρ (fun k ↦ scanTest (p k) (n k) (1 + ε / 2)) := by
  rw [isAsymptoticallyPowerful_iff]
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  -- Step 1: Type I error tends to 0
  let q : ℕ → ℝ := fun k ↦ Real.exp 1 * ((n k : ℝ) / (N k : ℝ)) ^ (ε / 2)
  have hq_nonneg : ∀ k, 0 ≤ q k := fun k ↦ by
    dsimp only [q]
    positivity
  have hq_tendsto : Tendsto q atTop (nhds 0) := by
    have hrpow :
        Tendsto (fun k ↦ ((n k : ℝ) / (N k : ℝ)) ^ (ε / 2)) atTop (nhds 0) := by
      simpa [Real.zero_rpow (by positivity : ε / 2 ≠ 0)] using
        (hnoN.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ ε / 2)))
    simpa [q, mul_zero] using hrpow.const_mul (Real.exp 1)
  have hTypeI_upper_tendsto :
      Tendsto (fun k ↦ (q k) ^ m / (1 - q k)) atTop (nhds 0) := by
    have hpow : Tendsto (fun k ↦ (q k) ^ m) atTop (nhds 0) := by
      simpa [zero_pow (by omega : m ≠ 0)] using hq_tendsto.pow m
    have hsub : Tendsto (fun k ↦ 1 - q k) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hq_tendsto
    have hdiv : Tendsto (fun k ↦ (q k) ^ m / (1 - q k)) atTop (nhds (0 / 1)) :=
      hpow.div hsub one_ne_zero
    simpa only [zero_div] using hdiv
  have hq_ev : ∀ᶠ k in atTop, q k < 1 :=
    hq_tendsto.eventually (gt_mem_nhds zero_lt_one)
  have hTypeI_ev_le :
      ∀ᶠ k in atTop,
        (nullMeasure (p k)).real {ω | scanTest (p k) (n k) (1 + ε / 2) ω = 1} ≤
          (q k) ^ m / (1 - q k) := by
    filter_upwards [hq_ev] with k hqk
    exact (nullMeasure_real_scanTest_one_add_half_le_geom_sum (p k) hm1 (hn k).2 hε0).trans
      (geom_sum_Icc_le (hq_nonneg k) hqk)
  have hTypeI :
      Tendsto (fun k ↦ (nullMeasure (p k)).real {ω | scanTest (p k) (n k) (1 + ε / 2) ω = 1})
        atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTypeI_upper_tendsto
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hTypeI_ev_le
  -- Step 2: Worst-case Type II error tends to 0
  let sigInf : ℕ → ℝ := fun k ↦
    sInf ((fun S ↦ ρ k S * nullExpectedEdges (p k) (optimalSignalSubset (p k) S)) ''
      {S : Finset (Fin (N k)) | S.card = n k})
  have hNoN_atTop : Tendsto (fun k ↦ (N k : ℝ) / (n k : ℝ)) atTop atTop := by
    have hpos : ∀ᶠ k in atTop, (n k : ℝ) / (N k : ℝ) ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun k ↦ by
        have hn_pos : 0 < n k := hm1.trans (hn k).1
        have hN_pos : 0 < N k := hn_pos.trans (hn k).2
        exact div_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hN_pos)
    have hinv : Tendsto (fun k ↦ ((n k : ℝ) / (N k : ℝ))⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hnoN, hpos⟩)
    simpa only [inv_div] using hinv
  have hlog_atTop :
      Tendsto (fun k ↦ (1 + ε) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp hNoN_atTop).const_mul_atTop (by positivity)
  have hmin_atTop :
      Tendsto (fun k ↦ min ((1 + ε) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k))
        atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [Filter.tendsto_atTop.mp hlog_atTop M, Filter.tendsto_atTop.mp hSignal M]
      with k hk1 hk2
    exact le_min hk1 hk2
  have hexp_tendsto :
      Tendsto (fun k ↦ Real.exp (-scanTypeIIExponentConst ε *
        min ((1 + ε) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k)))
        atTop (nhds 0) := by
    have hmul_atTop :
        Tendsto (fun k ↦ scanTypeIIExponentConst ε *
          min ((1 + ε) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k))
          atTop atTop :=
      hmin_atTop.const_mul_atTop (scanTypeIIExponentConst_pos hε0)
    have hneg_atBot :
        Tendsto (fun k ↦ -scanTypeIIExponentConst ε *
          min ((1 + ε) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k))
          atTop atBot := by
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hmul_atTop
    exact Real.tendsto_exp_atBot.comp hneg_atBot
  have hTypeII_le :
      ∀ k,
        maxTypeIIError (p k) (n k) (ρ k) (scanTest (p k) (n k) (1 + ε / 2)) ≤
          Real.exp (-scanTypeIIExponentConst ε *
            min ((1 + ε) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k)) := by
    intro k
    refine maxTypeIIError_le_of_forall (p k) (hn k).2.le (ρ k)
      (scanTest (p k) (n k) (1 + ε / 2)) fun S hS ↦ ?_
    have hS_bound :=
      plantedMeasure_real_scanTest_one_add_half_eq_zero_le_exp (p k) hm1 hS (hn k).2
        (hρ k S hS).1 (hρ k S hS).2 hε0 (hCond3 k S hS)
    have hinf_le :
        sigInf k ≤ ρ k S * nullExpectedEdges (p k) (optimalSignalSubset (p k) S) := by
      refine csInf_le ⟨0, ?_⟩ ⟨S, hS, rfl⟩
      rintro _ ⟨S', hS', rfl⟩
      exact mul_nonneg (by linarith [(hρ k S' hS').1])
        (nullExpectedEdges_nonneg (p k) _)
    have hmin_le :
        min ((1 + ε) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k) ≤
          min ((1 + ε) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)))
            (ρ k S * nullExpectedEdges (p k) (optimalSignalSubset (p k) S)) :=
      min_le_min_left _ hinf_le
    refine hS_bound.trans (Real.exp_le_exp.mpr ?_)
    have hc_pos := scanTypeIIExponentConst_pos hε0
    nlinarith
  have hTypeII :
      Tendsto (fun k ↦ maxTypeIIError (p k) (n k) (ρ k) (scanTest (p k) (n k) (1 + ε / 2)))
        atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_tendsto
      (fun k ↦ maxTypeIIError_nonneg (p k) (n k) (ρ k) _) hTypeII_le
  -- Step 3: Total risk tends to 0 + 0 = 0
  simpa [testRisk_def] using hTypeI.add hTypeII

end ErrorBoundsAndAsymptoticPower

end Papers.arxiv_2104_04047
