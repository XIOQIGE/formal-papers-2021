module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Farah, "Cutoff Phenomenon and
   Limiting Profile of a Random Walk on the Symmetric Group", arXiv:2112.04655 (v1),
   https://arxiv.org/abs/2112.04655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2112_04655.Defs

import PaperLib.Combinatorics.Partition.LogAsymptotic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Large-First-Row Partition Ratio and Negligible $L^1$ Fourier Tail

Formalization of Section 4 (Lemmas 9 and 10) of Ahmed Farah, *Cutoff Phenomenon and Limiting
Profile of a Random Walk on the Symmetric Group* (`arXiv:2112.04655v1`), establishing:

1. **Lemma 10 (`|S_M| / |\widehat{G}| \to 0`) and Formalization note #4**: exact cardinality
   $|S_M| = \sum_{j = 0}^M p(j)$ for $2M \le n$, monotonicity and Hardy–Ramanujan exponential
   bounds for the integer partition function $p(n)$, the corrected upper bound
   $|S_M| \le (M + 1)\,p(M)$ together with a compiling counterexample at $M = 1$ to the paper's
   stated bound $M\,p(M)$, and the vanishing ratio $|S_M| / p(n) \to 0$ as $n \to \infty$.
2. **Lemma 9 (negligible $L^1$ Fourier tail outside $S_M$)**: hook-length fixed-first-row
   dimension bounds, quadratic multiplier estimates, positive-multiplier bulk and near-trivial
   slice decay, conjugate-reflection control of negative multipliers, a uniform $L^1$ Fourier
   sum bound, and the full tail estimate for every $\varepsilon > 0$ and every $c \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2112_04655.largeFirstRow_mono`: monotonicity of $S_M$ in $M$.
- `Papers.arxiv_2112_04655.card_largeFirstRow_eq_sum_card_partition`: exact formula
  $|S_M| = \sum_{j = 0}^M p(j)$ for $2M \le n$.
- `Papers.arxiv_2112_04655.card_partition_mono`,
  `Papers.arxiv_2112_04655.card_largeFirstRow_le_succ_mul`,
  `Papers.arxiv_2112_04655.card_largeFirstRow_le_mul_counterexample`: monotonicity of $p$,
  corrected bound $|S_M| \le (M + 1)\,p(M)$, and Formalization note #4 counterexample.
- `Papers.arxiv_2112_04655.card_partition_le_exp_three_sqrt`,
  `Papers.arxiv_2112_04655.eventually_exp_two_sqrt_le_card_partition`,
  `Papers.arxiv_2112_04655.exists_exp_bounds_card_partition`,
  `Papers.arxiv_2112_04655.card_partition_tendsto_atTop`,
  `Papers.arxiv_2112_04655.tendsto_card_largeFirstRow_div_card_partition`: Hardy–Ramanujan
  exponential bounds and Lemma 10.
- `Papers.arxiv_2112_04655.exists_l1_fourier_sum_le`,
  `Papers.arxiv_2112_04655.exists_largeFirstRow_tail_sum_le`: uniform $L^1$ Fourier bound and
  Lemma 9 for all $\varepsilon > 0$ and $c \in \mathbb{R}$.

## Source correspondence

- `main.tex` (`arXiv:2112.04655v1`), Section 4:
  - Lemma 9 (`\sum_{\lambda \in \widehat{G}^* \setminus S_M} d_\lambda |s_\lambda^k| \le \epsilon`):
    `exists_largeFirstRow_tail_sum_le`.
  - Lemma 10 (`\lim_{n \to \infty} |S_M| / |\widehat{G}| = 0`):
    `card_largeFirstRow_eq_sum_card_partition`, `card_largeFirstRow_le_succ_mul`,
    `exists_exp_bounds_card_partition`, `tendsto_card_largeFirstRow_div_card_partition`.

## Formalization notes

- **Formalization note #4** (`arXiv:2112.04655v1`, Section 4, proof of Lemma 10): the paper claims
  $|S_M| = \sum_{k=0}^M p(k) \le M\,p(M)$ on the ground that $p$ is strictly increasing. Both
  claims fail: $p(0) = p(1) = 1$ (so $p$ is monotone, not strictly increasing), and the sum has
  $M + 1$ terms. At $M = 1$ and $n = 3 > 2M$, $|S_1| = 2 > 1 = 1 \cdot p(1)$; the corrected bound
  $|S_M| \le (M + 1)\,p(M)$ is proved in `card_largeFirstRow_le_succ_mul`, and the counterexample
  is verified in `card_largeFirstRow_le_mul_counterexample` (see
  `Papers/arxiv_2112_04655/README.md` (`## Formalization Notes`)).
-/

public section

open Filter
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2112_04655

/-! ### 1. Lemma 10 ($|S_M| / |\widehat{G}| \to 0$), Hardy–Ramanujan Bounds,
  and Formalization note #4 -/

/-- `largeFirstRow n M` is monotone in `M`: if $M_1 \le M_2$, then $S_{M_1} \subseteq S_{M_2}$. -/
theorem largeFirstRow_mono {n M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    largeFirstRow n M₁ ⊆ largeFirstRow n M₂ := fun _ hlam ↦ by
  rw [mem_largeFirstRow_iff_le_add] at hlam ⊢; omega

/-- Exact cardinality of $S_M$ for $2M \le n$: $|S_M| = \sum_{j = 0}^M p(j)$. -/
theorem card_largeFirstRow_eq_sum_card_partition {n M : ℕ} (hM : 2 * M ≤ n) :
    (largeFirstRow n M).card = ∑ j ∈ Finset.range (M + 1), Fintype.card j.Partition := by
  let f : (Σ j : Fin (M + 1), j.1.Partition) → {lam : n.Partition // lam ∈ largeFirstRow n M} :=
    fun p ↦ ⟨attachFirstRow n p.2 (by have := p.1.isLt; omega),
      (mem_largeFirstRow_iff_exists_attachFirstRow hM).mpr
        ⟨p.1.1, by have := p.1.isLt; omega, p.2, rfl⟩⟩
  have hbij : Function.Bijective f := ⟨fun ⟨j₁, μ₁⟩ ⟨j₂, μ₂⟩ heq ↦ by
      obtain ⟨hj, hμ⟩ := attachFirstRow_injective _ _ (congrArg Subtype.val heq)
      have hjfin : j₁ = j₂ := Fin.ext hj
      subst hjfin; simpa using hμ,
    fun ⟨lam, hlam⟩ ↦ by
      obtain ⟨j, hj, μ, rfl⟩ := (mem_largeFirstRow_iff_exists_attachFirstRow hM).mp hlam
      exact ⟨⟨⟨j, Nat.lt_succ_of_le hj⟩, μ⟩, rfl⟩⟩
  calc (largeFirstRow n M).card
      = Fintype.card {lam : n.Partition // lam ∈ largeFirstRow n M} := (Fintype.card_coe _).symm
    _ = Fintype.card (Σ j : Fin (M + 1), j.1.Partition) :=
        (Fintype.card_congr (Equiv.ofBijective f hbij)).symm
    _ = ∑ j : Fin (M + 1), Fintype.card j.1.Partition := Fintype.card_sigma
    _ = ∑ j ∈ Finset.range (M + 1), Fintype.card j.Partition :=
        Fin.sum_univ_eq_sum_range (fun j ↦ Fintype.card j.Partition) (M + 1)

/-- Monotonicity of the integer partition function $m \le n \implies p(m) \le p(n)$. -/
theorem card_partition_mono {m n : ℕ} (hmn : m ≤ n) :
    Fintype.card m.Partition ≤ Fintype.card n.Partition :=
  Nat.Partition.card_partition_mono hmn

/-- Corrected cardinality bound for $S_M$ (replacing the paper's $M\,p(M)$): for $2M \le n$,
$|S_M| \le (M + 1)\,p(M)$. -/
theorem card_largeFirstRow_le_succ_mul {n M : ℕ} (hM : 2 * M ≤ n) :
    (largeFirstRow n M).card ≤ (M + 1) * Fintype.card M.Partition := by
  rw [card_largeFirstRow_eq_sum_card_partition hM]
  calc ∑ j ∈ Finset.range (M + 1), Fintype.card j.Partition
      ≤ ∑ _ ∈ Finset.range (M + 1), Fintype.card M.Partition :=
        Finset.sum_le_sum fun j hj ↦
          card_partition_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (M + 1) * Fintype.card M.Partition := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma card_partition_zero : Fintype.card (Nat.Partition 0) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨Nat.Partition.indiscrete 0, fun p ↦
    Nat.Partition.ext ((Nat.Partition.partition_zero_parts p).trans
      (Nat.Partition.partition_zero_parts _).symm)⟩

private lemma card_partition_one : Fintype.card (Nat.Partition 1) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨Nat.Partition.indiscrete 1, fun p ↦
    Nat.Partition.ext ((Nat.Partition.partition_one_parts p).trans
      (Nat.Partition.partition_one_parts _).symm)⟩

/-- **Formalization note #4 compiling counterexample**: at $M = 1$ and $n = 3$ (satisfying the
paper's explicit local assumption $n > 2M$), $|S_1| = 2$ while $1 \cdot p(1) = 1$, disproving the
paper's claimed bound $|S_M| \le M\,p(M)$ in the proof of Lemma 10. -/
theorem card_largeFirstRow_le_mul_counterexample :
    2 * 1 < 3 ∧
      (largeFirstRow 3 1).card = 2 ∧
      1 * Fintype.card (Nat.Partition 1) = 1 ∧
      ¬ ((largeFirstRow 3 1).card ≤ 1 * Fintype.card (Nat.Partition 1)) := by
  have hS : (largeFirstRow 3 1).card = 2 := by
    rw [card_largeFirstRow_eq_sum_card_partition (by omega), Finset.sum_range_succ,
      Finset.sum_range_one, card_partition_zero, card_partition_one]
  have h1 : 1 * Fintype.card (Nat.Partition 1) = 1 := by rw [card_partition_one]
  exact ⟨by omega, hS, h1, by omega⟩

private lemma pi_mul_sqrt_two_thirds_lt_three : Real.pi * Real.sqrt (2 / 3) < 3 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : Real.sqrt (2 / 3) < 3 / 3.15 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith [Real.pi_pos, Real.sqrt_nonneg (2 / 3 : ℝ)]

private lemma two_lt_pi_mul_sqrt_two_thirds : (2 : ℝ) < Real.pi * Real.sqrt (2 / 3) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (2 / 3 : ℝ) < Real.sqrt (2 / 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (2 / 3 : ℝ)]

/-- Unconditional Hardy–Ramanujan exponential upper bound valid for every $n \in \mathbb{N}$:
$p(n) \le \exp(3\sqrt{n})$. -/
theorem card_partition_le_exp_three_sqrt (n : ℕ) :
    (Fintype.card n.Partition : ℝ) ≤ Real.exp (3 * Real.sqrt (n : ℝ)) := by
  refine (Nat.Partition.card_partition_le_exp n).trans (Real.exp_le_exp.mpr ?_)
  rw [show 2 * (n : ℝ) / 3 = (2 / 3 : ℝ) * (n : ℝ) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right pi_mul_sqrt_two_thirds_lt_three.le (Real.sqrt_nonneg _)

/-- Eventually $\exp(2\sqrt{n}) \le p(n)$ as $n \to \infty$. -/
theorem eventually_exp_two_sqrt_le_card_partition :
    ∀ᶠ n : ℕ in atTop, Real.exp (2 * Real.sqrt (n : ℝ)) ≤ (Fintype.card n.Partition : ℝ) := by
  have hev := Nat.Partition.tendsto_log_card_partition_div_sqrt.eventually
    (Ioi_mem_nhds two_lt_pi_mul_sqrt_two_thirds)
  filter_upwards [eventually_ge_atTop 1, hev] with n hn hgt
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlog : 2 * Real.sqrt (n : ℝ) ≤ Real.log (Fintype.card n.Partition : ℝ) := by
    have := (lt_div_iff₀ hsn).mp hgt; linarith
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos))

/-- Hardy–Ramanujan exponential upper and lower bounds for the integer partition function $p(n)$:
there exists $C > 0$ such that $p(n) \le C e^{3\sqrt{n}}$ for all $n$ and eventually
$e^{2\sqrt{n}} \le p(n)$. -/
theorem exists_exp_bounds_card_partition :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, (Fintype.card n.Partition : ℝ) ≤ C * Real.exp (3 * Real.sqrt (n : ℝ))) ∧
      (∀ᶠ n : ℕ in atTop, Real.exp (2 * Real.sqrt (n : ℝ)) ≤ (Fintype.card n.Partition : ℝ)) :=
  ⟨1, zero_lt_one, fun n ↦ by simpa using card_partition_le_exp_three_sqrt n,
    eventually_exp_two_sqrt_le_card_partition⟩

private lemma tendsto_sqrt_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ ?_⟩
  have hle : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  exact (le_max_left b 0).trans ((Real.le_sqrt (le_max_right b 0) (Nat.cast_nonneg n)).mpr hle)

/-- The partition function $p(n)$ diverges to $+\infty$ as $n \to \infty$. -/
theorem card_partition_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ)) atTop atTop :=
  tendsto_atTop_mono' atTop eventually_exp_two_sqrt_le_card_partition
    (Real.tendsto_exp_atTop.comp (tendsto_sqrt_nat_atTop.const_mul_atTop (by norm_num)))

/-- **Lemma 10** (`main.tex`, Section 4): for every fixed
$M \in \mathbb{N}$, the fraction $|S_M| / |\widehat{\mathfrak{S}_n}| = |S_M| / p(n)$ converges
to $0$ as $n \to \infty$. -/
theorem tendsto_card_largeFirstRow_div_card_partition (M : ℕ) :
    Tendsto (fun n : ℕ ↦ ((largeFirstRow n M).card : ℝ) / (Fintype.card n.Partition : ℝ))
      atTop (𝓝 0) := by
  let B : ℝ := ((M + 1) * Fintype.card M.Partition : ℕ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    ((tendsto_const_nhds (x := B)).div_atTop card_partition_tendsto_atTop)
  filter_upwards [eventually_ge_atTop (2 * M)] with n hn
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  dsimp only [B]
  exact_mod_cast card_largeFirstRow_le_succ_mul hn

/-! ### 2. Hook-Length Dimension Slice Bounds and Quadratic Multiplier Estimate -/

private lemma rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rw [μ.rowLen_eq_card (i := 0)]
  exact Finset.card_le_card fun c hc ↦ (YoungDiagram.mem_cells c).mpr (μ.mem_row_iff.mp hc).1

private lemma colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [μ.colLen_eq_card]
  exact Finset.card_le_card fun c hc ↦ (YoungDiagram.mem_cells c).mpr (μ.mem_col_iff.mp hc).1

private lemma rowLen_zero_lt_of_ne_indiscrete {n : ℕ} {lam : n.Partition}
    (hne : lam ≠ Nat.Partition.indiscrete n) :
    (YoungDiagram.ofPartition lam).rowLen 0 < n := by
  have hle : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n :=
    (rowLen_zero_le_card _).trans_eq (YoungDiagram.card_ofPartition lam)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso; apply hne; apply YoungDiagram.ofPartition_injective
    have hcard : (YoungDiagram.ofPartition lam).card = n := YoungDiagram.card_ofPartition lam
    have hcol1 : (YoungDiagram.ofPartition lam).colLen 0 ≤ 1 := by
      by_contra hgt
      have hsub : (YoungDiagram.ofPartition lam).row 0 ⊂ (YoungDiagram.ofPartition lam).cells := by
        rw [Finset.ssubset_iff_of_subset fun c hc ↦
          (YoungDiagram.mem_cells c).mpr ((YoungDiagram.mem_row_iff.mp hc).1)]
        exact ⟨(1, 0),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega)),
          fun h ↦ by have := (YoungDiagram.mem_row_iff.mp h).2; omega⟩
      have hlt := Finset.card_lt_card hsub
      rw [← YoungDiagram.rowLen_eq_card, heq] at hlt; exact lt_irrefl n (hlt.trans_eq hcard)
    exact (YoungDiagram.eq_rectangle_of_card_eq_of_rowLen_le_of_colLen_le
        (by rw [hcard, one_mul]) heq.le hcol1).trans
      (YoungDiagram.eq_rectangle_of_card_eq_of_rowLen_le_of_colLen_le
        (by rw [YoungDiagram.card_ofPartition, one_mul])
        ((rowLen_zero_le_card _).trans_eq (YoungDiagram.card_ofPartition _))
        (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)).symm

private lemma rowLen_zero_pos_of_pos {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    0 < (YoungDiagram.ofPartition lam).rowLen 0 := by
  by_contra h0
  have hrow0 : (YoungDiagram.ofPartition lam).rowLen 0 = 0 := by omega
  have hsum := YoungDiagram.card_eq_sum_range_rowLen _
    (colLen_zero_le_card (YoungDiagram.ofPartition lam))
  rw [YoungDiagram.card_ofPartition, Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero
    (((YoungDiagram.ofPartition lam).rowLen_anti 0 i (Nat.zero_le i)).trans_eq hrow0)] at hsum
  omega

private lemma two_mul_contentSum_le_quad (μ : YoungDiagram) :
    2 * μ.contentSum ≤
      (μ.rowLen 0 : ℤ) * ((μ.rowLen 0 : ℤ) - 1) +
        ((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) * (((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) - 3) := by
  have hcol := colLen_zero_le_card μ
  rcases Nat.eq_zero_or_pos μ.card with h0 | hpos
  · have hbot : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp h0)
    subst hbot; simp [h0]
  rw [YoungDiagram.two_mul_contentSum_eq_sum_range hcol]
  have hsplit : ∑ i ∈ Finset.range μ.card,
        (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1 - 2 * (i : ℤ)) =
      (μ.rowLen 0 : ℤ) * ((μ.rowLen 0 : ℤ) - 1) +
        ∑ i ∈ Finset.range (μ.card - 1),
          (μ.rowLen (i + 1) : ℤ) * ((μ.rowLen (i + 1) : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ)) := by
    conv_lhs => rw [show μ.card = (μ.card - 1) + 1 by omega, Finset.sum_range_succ']
    simp [add_comm]
  have hrem_sum : ∑ i ∈ Finset.range (μ.card - 1), (μ.rowLen (i + 1) : ℤ) =
      (μ.card : ℤ) - (μ.rowLen 0 : ℤ) := by
    have h1 : (μ.card : ℤ) = ∑ i ∈ Finset.range μ.card, (μ.rowLen i : ℤ) := by
      exact_mod_cast YoungDiagram.card_eq_sum_range_rowLen μ hcol
    conv_rhs at h1 => rw [show μ.card = (μ.card - 1) + 1 by omega, Finset.sum_range_succ']
    linarith
  rw [hsplit]
  have hsum_le : ∑ i ∈ Finset.range (μ.card - 1),
        (μ.rowLen (i + 1) : ℤ) * ((μ.rowLen (i + 1) : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ)) ≤
      ∑ i ∈ Finset.range (μ.card - 1),
        (μ.rowLen (i + 1) : ℤ) * (((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) - 3) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hri : (μ.rowLen (i + 1) : ℤ) ≤ (μ.card : ℤ) - (μ.rowLen 0 : ℤ) := by
        rw [← hrem_sum]
        exact Finset.single_le_sum (f := fun j ↦ (μ.rowLen (j + 1) : ℤ))
          (fun _ _ ↦ Nat.cast_nonneg _) hi
      have hnn : (0 : ℤ) ≤ (μ.rowLen (i + 1) : ℤ) := Nat.cast_nonneg _
      have hi1 : (1 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos i
      nlinarith
  rw [← Finset.sum_mul, hrem_sum] at hsum_le; linarith

private lemma randomTranspositionMultiplier_le_quad {n : ℕ} [NeZero n] (lam : n.Partition) :
    (TauCeti.randomTranspositionMultiplier lam : ℝ) ≤
      1 - 2 * ((n : ℝ) - ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ)) *
        (((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) + 1) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [TauCeti.randomTranspositionMultiplier_def]; push_cast
  have hc := two_mul_contentSum_le_quad (YoungDiagram.ofPartition lam)
  rw [YoungDiagram.card_ofPartition] at hc
  have hcr : (2 : ℝ) * ((YoungDiagram.ofPartition lam).contentSum : ℝ) ≤
      ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) *
          (((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) - 1) +
        ((n : ℝ) - ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ)) *
          (((n : ℝ) - ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ)) - 3) := by exact_mod_cast hc
  rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; nlinarith

private lemma standardCount_le_choose_mul_eraseFirstRow (μ : YoungDiagram) :
    TauCeti.standardCount μ ≤
      μ.card.choose (μ.rowLen 0) * TauCeti.standardCount μ.eraseFirstRow := by
  have hkm := YoungDiagram.card_eraseFirstRow_add_rowLen_zero μ
  have hrow0 : (μ.rowLen 0)! ≤ ∏ c ∈ μ.row 0, μ.hookLength c := by
    have hbij : ∏ c ∈ μ.row 0, μ.hookLength c =
        ∏ j ∈ Finset.range (μ.rowLen 0), μ.hookLength (0, j) :=
      (Finset.prod_bij (fun j _ ↦ (0, j))
        (fun j hj ↦ μ.mem_row_iff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj),
          rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        (fun ⟨i, j⟩ hc ↦ by
          have ⟨hm, hi⟩ := μ.mem_row_iff.mp hc; subst hi
          exact ⟨j, Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hm), rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij, ← Finset.prod_range_add_one_eq_factorial]
    have hrev : ∏ j ∈ Finset.range (μ.rowLen 0), (j + 1) =
        ∏ j ∈ Finset.range (μ.rowLen 0), (μ.rowLen 0 - j) :=
      Finset.prod_bij (fun j _ ↦ μ.rowLen 0 - 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun _ h₁ _ h₂ h ↦ by
          have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
        (fun j hj ↦ ⟨μ.rowLen 0 - 1 - j, Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
        (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
    rw [hrev]
    exact Finset.prod_le_prod fun j hj ↦ by
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def]; dsimp only
      have := Finset.mem_range.mp hj; omega
  have hlower : ∏ c ∈ μ.eraseFirstRow.cells, μ.eraseFirstRow.hookLength c =
      ∏ c ∈ μ.cells.filter (fun c ↦ 0 < c.1), μ.hookLength c := by
    refine Finset.prod_bij (fun c _ ↦ (c.1 + 1, c.2))
      (fun c hc ↦ Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_eraseFirstRow.mp ((YoungDiagram.mem_cells c).mp hc)),
        Nat.succ_pos c.1⟩)
      (fun _ _ _ _ h ↦ Prod.ext (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2)
      (fun ⟨i, j⟩ hc ↦ by
        have ⟨hm, hi⟩ := Finset.mem_filter.mp hc
        exact ⟨(i - 1, j), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_eraseFirstRow.mpr
          (by simpa [Nat.sub_add_cancel hi] using (YoungDiagram.mem_cells _).mp hm)),
          Prod.ext (Nat.sub_add_cancel hi) rfl⟩)
      (fun c hc ↦ ?_)
    have hpos : 0 < μ.colLen c.2 := lt_of_le_of_lt (Nat.zero_le (c.1 + 1))
      (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_eraseFirstRow.mp ((YoungDiagram.mem_cells c).mp hc)))
    rw [YoungDiagram.hookLength_def, YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
      YoungDiagram.armLength_def, YoungDiagram.legLength_def, YoungDiagram.legLength_def,
      YoungDiagram.rowLen_eraseFirstRow, YoungDiagram.colLen_eraseFirstRow]
    dsimp only; omega
  have hpart : μ.cells = μ.row 0 ∪ (μ.cells.filter fun c ↦ 0 < c.1) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_union, YoungDiagram.mem_row_iff,
      Finset.mem_filter]
    exact ⟨fun h ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, hi⟩],
      fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj : Disjoint (μ.row 0) (μ.cells.filter fun c ↦ 0 < c.1) :=
    Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
      have := (YoungDiagram.mem_row_iff.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hprod_mul : (μ.rowLen 0)! *
        ∏ c ∈ μ.eraseFirstRow.cells, μ.eraseFirstRow.hookLength c ≤
      ∏ c ∈ μ.cells, μ.hookLength c := by
    rw [hpart, Finset.prod_union hdisj, ← hlower]; exact Nat.mul_le_mul_right _ hrow0
  have hch_eq :
      μ.card ! = μ.card.choose (μ.rowLen 0) * (μ.rowLen 0)! * μ.eraseFirstRow.card ! := by
    have := Nat.choose_mul_factorial_mul_factorial (rowLen_zero_le_card μ)
    rw [show μ.card - μ.rowLen 0 = μ.eraseFirstRow.card by omega] at this
    exact this.symm
  have hmul : TauCeti.standardCount μ * ((μ.rowLen 0)! *
        ∏ c ∈ μ.eraseFirstRow.cells, μ.eraseFirstRow.hookLength c) ≤
      (μ.card.choose (μ.rowLen 0) * TauCeti.standardCount μ.eraseFirstRow) *
        ((μ.rowLen 0)! *
          ∏ c ∈ μ.eraseFirstRow.cells, μ.eraseFirstRow.hookLength c) := by
    calc _ ≤ TauCeti.standardCount μ * ∏ c ∈ μ.cells, μ.hookLength c :=
          Nat.mul_le_mul_left _ hprod_mul
      _ = μ.card ! := TauCeti.standardCount_mul_prod_hookLength μ
      _ = μ.card.choose (μ.rowLen 0) * (μ.rowLen 0)! *
            (TauCeti.standardCount μ.eraseFirstRow *
              ∏ c ∈ μ.eraseFirstRow.cells, μ.eraseFirstRow.hookLength c) := by
          rw [hch_eq, TauCeti.standardCount_mul_prod_hookLength]
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul
    (Nat.mul_pos (Nat.factorial_pos _) (YoungDiagram.prod_hookLength_pos _))

private lemma sum_finrank_filter_rowLen_eq_le (n m : ℕ) :
    ∑ lam ∈ Finset.univ.filter
        (fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ≤
      (n.choose m : ℝ) * Real.sqrt (Fintype.card (n - m).Partition : ℝ) *
        Real.sqrt ((n - m)! : ℝ) := by
  let S := Finset.univ.filter fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m
  let ψ : n.Partition → (n - m).Partition := fun lam ↦
    if h : (YoungDiagram.ofPartition lam).eraseFirstRow.card = n - m then
      Equiv.cast (congrArg Nat.Partition h)
        (TauCeti.shapePartition (YoungDiagram.ofPartition lam).eraseFirstRow)
    else Nat.Partition.indiscrete (n - m)
  have hof_ψ : ∀ lam ∈ S, YoungDiagram.ofPartition (ψ lam) =
      (YoungDiagram.ofPartition lam).eraseFirstRow := fun lam hlam ↦ by
    have hcard : (YoungDiagram.ofPartition lam).eraseFirstRow.card = n - m := by
      have h1 := YoungDiagram.card_eraseFirstRow_add_rowLen_zero (YoungDiagram.ofPartition lam)
      rw [YoungDiagram.card_ofPartition, (Finset.mem_filter.mp hlam).2] at h1; omega
    have hcast : ∀ {a b : ℕ} (hab : a = b) (p : a.Partition),
        YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition hab) p) =
          YoungDiagram.ofPartition p := by rintro a _ rfl p; rfl
    rw [show ψ lam = Equiv.cast (congrArg Nat.Partition hcard)
      (TauCeti.shapePartition (YoungDiagram.ofPartition lam).eraseFirstRow) from
        dite_eq_left hcard, hcast hcard, TauCeti.ofPartition_shapePartition]
  have hψ_inj : Set.InjOn ψ S := fun lam₁ h₁ lam₂ h₂ heq ↦ by
    have her : (YoungDiagram.ofPartition lam₁).eraseFirstRow =
        (YoungDiagram.ofPartition lam₂).eraseFirstRow := by
      rw [← hof_ψ lam₁ h₁, heq, hof_ψ lam₂ h₂]
    apply YoungDiagram.ofPartition_injective; ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells]
    rcases i with _ | i
    · simp only [YoungDiagram.mem_iff_lt_rowLen]
      rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
    · rw [← YoungDiagram.mem_eraseFirstRow (c := (i, j)),
        ← YoungDiagram.mem_eraseFirstRow (c := (i, j)), her]
  have hnat_sum : ∑ lam ∈ S, Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ≤
      n.choose m * ∑ κ : (n - m).Partition,
        TauCeti.standardCount (YoungDiagram.ofPartition κ) := by
    calc ∑ lam ∈ S, Module.finrank ℂ (TauCeti.spechtModuleℂ lam)
        ≤ ∑ lam ∈ S, n.choose m *
            TauCeti.standardCount (YoungDiagram.ofPartition lam).eraseFirstRow :=
          Finset.sum_le_sum fun lam hlam ↦ by
            rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule]
            have hle := standardCount_le_choose_mul_eraseFirstRow
              (YoungDiagram.ofPartition lam)
            rw [YoungDiagram.card_ofPartition, (Finset.mem_filter.mp hlam).2] at hle; exact hle
      _ = n.choose m * ∑ lam ∈ S,
            TauCeti.standardCount (YoungDiagram.ofPartition lam).eraseFirstRow :=
          (Finset.mul_sum ..).symm
      _ = n.choose m * ∑ κ ∈ S.image ψ, TauCeti.standardCount (YoungDiagram.ofPartition κ) := by
          congr 1; rw [Finset.sum_image hψ_inj]
          exact Finset.sum_congr rfl fun lam hlam ↦ by rw [hof_ψ lam hlam]
      _ ≤ n.choose m * ∑ κ : (n - m).Partition,
            TauCeti.standardCount (YoungDiagram.ofPartition κ) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hcs : (∑ κ : (n - m).Partition,
        (TauCeti.standardCount (YoungDiagram.ofPartition κ) : ℝ)) ≤
      Real.sqrt (Fintype.card (n - m).Partition : ℝ) * Real.sqrt ((n - m)! : ℝ) := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (n - m).Partition))
      (f := fun κ ↦ (TauCeti.standardCount (YoungDiagram.ofPartition κ) : ℝ))
    have hsum_sq : ∑ κ : (n - m).Partition,
        (TauCeti.standardCount (YoungDiagram.ofPartition κ) : ℝ) ^ 2 = ((n - m)! : ℝ) := by
      exact_mod_cast TauCeti.sum_sq_standardCount (n - m)
    rw [Finset.card_univ, hsum_sq] at hsq
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
  have hreal_sum : ∑ lam ∈ S, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ≤
      (n.choose m : ℝ) * ∑ κ : (n - m).Partition,
        (TauCeti.standardCount (YoungDiagram.ofPartition κ) : ℝ) := by exact_mod_cast hnat_sum
  calc _ ≤ (n.choose m : ℝ) * (Real.sqrt (Fintype.card (n - m).Partition : ℝ) *
          Real.sqrt ((n - m)! : ℝ)) :=
        hreal_sum.trans (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _))
    _ = _ := by ring

private lemma sqrt_nat_le_self (r : ℕ) : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg r), sq]; exact_mod_cast Nat.le_mul_self r

private lemma sum_finrank_filter_rowLen_sub_le {n r : ℕ} (hr : r ≤ n) :
    ∑ lam ∈ Finset.univ.filter
        (fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = n - r),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ≤
      (n : ℝ) ^ r * Real.exp ((3 / 2 : ℝ) * (r : ℝ)) / Real.sqrt (r ! : ℝ) := by
  have h1 := sum_finrank_filter_rowLen_eq_le n (n - r)
  rw [Nat.sub_sub_self hr, Nat.choose_symm hr] at h1
  have hrf_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hch : (n.choose r : ℝ) * Real.sqrt (r ! : ℝ) ≤ (n : ℝ) ^ r / Real.sqrt (r ! : ℝ) := by
    have hnat : n.choose r * r ! ≤ n ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n r
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hrf_pos), mul_assoc, Real.mul_self_sqrt hrf_pos.le]
    exact_mod_cast hnat
  have hp : Real.sqrt (Fintype.card r.Partition : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * (r : ℝ)) := by
    calc Real.sqrt (Fintype.card r.Partition : ℝ)
        ≤ Real.sqrt (Real.exp (3 * Real.sqrt (r : ℝ))) :=
          Real.sqrt_le_sqrt (card_partition_le_exp_three_sqrt r)
      _ = Real.exp ((3 / 2 : ℝ) * Real.sqrt (r : ℝ)) := by rw [← Real.exp_half]; congr 1; ring
      _ ≤ Real.exp ((3 / 2 : ℝ) * (r : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [sqrt_nat_le_self r])
  calc _ ≤ ((n.choose r : ℝ) * Real.sqrt (r ! : ℝ)) *
          Real.sqrt (Fintype.card r.Partition : ℝ) := by linarith
    _ ≤ ((n : ℝ) ^ r / Real.sqrt (r ! : ℝ)) * Real.exp ((3 / 2 : ℝ) * (r : ℝ)) :=
        mul_le_mul hch hp (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

private lemma sum_finrank_filter_rowLen_coarse_le {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    ∑ lam ∈ Finset.univ.filter
        (fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp ((3 / 2 : ℝ) * Real.sqrt (n : ℝ)) *
        Real.exp (((n : ℝ) - (m : ℝ)) / 2 * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hch : (n.choose m : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n m
  have hp : Real.sqrt (Fintype.card (n - m).Partition : ℝ) ≤
      Real.exp ((3 / 2 : ℝ) * Real.sqrt (n : ℝ)) :=
    (Real.sqrt_le_sqrt (card_partition_le_exp_three_sqrt (n - m))).trans_eq
      (by rw [← Real.exp_half]; congr 1; ring) |>.trans <|
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le n m))) (by norm_num))
  have hfact : Real.sqrt ((n - m)! : ℝ) ≤
      Real.exp (((n : ℝ) - (m : ℝ)) / 2 * Real.log (n : ℝ)) := by
    have hnat : (n - m)! ≤ n ^ (n - m) :=
      (Nat.factorial_le_pow (n - m)).trans (Nat.pow_le_pow_left (Nat.sub_le n m) (n - m))
    calc Real.sqrt ((n - m)! : ℝ)
        ≤ Real.sqrt ((n : ℝ) ^ (n - m)) := Real.sqrt_le_sqrt (by exact_mod_cast hnat)
      _ = Real.sqrt (Real.exp (((n - m : ℕ) : ℝ) * Real.log (n : ℝ))) := by
          congr 1; conv_lhs => rw [← Real.exp_log hn_pos]
          rw [← Real.exp_nat_mul]
      _ = Real.exp (((n : ℝ) - (m : ℝ)) / 2 * Real.log (n : ℝ)) := by
          rw [← Real.exp_half, Nat.cast_sub hm]; congr 1; ring
  exact (sum_finrank_filter_rowLen_eq_le n m).trans
    (mul_le_mul (mul_le_mul hch hp (Real.sqrt_nonneg _) (by positivity))
      hfact (Real.sqrt_nonneg _) (by positivity))

/-! ### 3. Positive-Multiplier Bulk, Near-Trivial Slices, and Negative Multipliers -/

private lemma two_sevenths_lt_log_four_thirds : (2 / 7 : ℝ) < Real.log (4 / 3) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hpow : Real.exp (2 / 7 : ℝ) ^ 7 < (4 / 3 : ℝ) ^ 7 := by
    rw [← Real.exp_nat_mul, show (7 : ℕ) * (2 / 7 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    have he : Real.exp 1 < (68 / 25 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : Real.exp 1 ^ 2 < (68 / 25 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
    exact hsq.trans (by norm_num)
  by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (by norm_num) hle 7]

private lemma bulk_exponent_le {β : ℝ} (hβ0 : 0 < β) (hβ34 : β ≤ 3 / 4) :
    1 - β + (19 / 20 : ℝ) * Real.log β ≤ -(1 / 50 : ℝ) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (4 / 3 : ℝ) * β by positivity)
  rw [Real.log_mul (by norm_num) hβ0.ne'] at hlog
  linarith [two_sevenths_lt_log_four_thirds]

private lemma sum_pos_bulk_le {n k : ℕ} [NeZero n] (hn8 : 8 ≤ n)
    (hk : (19 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ))
    (hlog_n : 9 / 2 + Real.log 2 ≤ (1 / 100 : ℝ) * Real.log (n : ℝ))
    (Pbulk : Finset n.Partition)
    (hPbulk : ∀ lam ∈ Pbulk,
      0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ) ∧
        4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n) :
    ∑ lam ∈ Pbulk, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
        (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ k ≤
      Real.exp (-(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let f : n.Partition → ℝ := fun lam ↦
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
      (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ k
  let Mbulk := (Finset.Icc 1 (n - 1)).filter fun m ↦ 4 * m ≤ 3 * n
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun lam : n.Partition ↦
      (YoungDiagram.ofPartition lam).rowLen 0) (t := Mbulk) (fun lam hlam ↦ by
    have h4 := (hPbulk lam hlam).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨rowLen_zero_pos_of_pos (by omega) lam, by omega⟩, h4⟩)]
  have hslice : ∀ m ∈ Mbulk,
      ∑ lam ∈ Pbulk.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m), f lam ≤
        Real.exp ((n : ℝ) * Real.log 2 + (3 / 2 : ℝ) * Real.sqrt (n : ℝ) -
          (1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have h4m : 4 * m ≤ 3 * n := (Finset.mem_filter.mp hm).2
    set β : ℝ := (m : ℝ) / (n : ℝ)
    have hβ0 : 0 < β := div_pos (by exact_mod_cast hm1) hn_pos
    have hβ34 : β ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; exact_mod_cast (by omega : m * 4 ≤ 3 * n)
    have hβ_pow : β ^ k ≤ Real.exp ((19 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * Real.log β) := by
      conv_lhs => rw [← Real.exp_log hβ0]
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_right hk (Real.log_nonpos hβ0.le (by linarith)))
    have hsub : Pbulk.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m) ⊆
        Finset.univ.filter (fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m) :=
      fun lam hlam ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hlam).2⟩
    have hd_sum := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
      (sum_finrank_filter_rowLen_coarse_le (by omega) (by omega : m ≤ n))
    have h2n : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_nat_mul]
    have hnm_eq : ((n : ℝ) - (m : ℝ)) / 2 * Real.log (n : ℝ) =
        (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * (1 - β) := by
      dsimp only [β]; field_simp [hn_pos.ne']
    have hexp_le : (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * (1 - β) +
        (19 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * Real.log β ≤
        -(1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
      have hfac : (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * (1 - β) +
          (19 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * Real.log β =
          ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (1 - β + (19 / 20 : ℝ) * Real.log β) := by
        ring
      rw [hfac]; nlinarith [bulk_exponent_le hβ0 hβ34, mul_pos hn_pos hlog_pos]
    calc _ ≤ (∑ lam ∈ Pbulk.filter (fun lam ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m),
            (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ)) * β ^ k := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun lam hlam ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hPbulk lam (Finset.mem_filter.mp hlam).1).1 (by
              dsimp only [β]; rw [← (Finset.mem_filter.mp hlam).2]
              exact TauCeti.randomTranspositionMultiplier_le_rowLen_div lam) k)
            (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul hd_sum hβ_pow (by positivity) (by positivity)
      _ = Real.exp ((n : ℝ) * Real.log 2 + (3 / 2 : ℝ) * Real.sqrt (n : ℝ) +
            ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * (1 - β) +
              (19 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * Real.log β)) := by
          rw [h2n, hnm_eq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hcard_M : (Mbulk.card : ℝ) ≤ (n : ℝ) := by
    have hle : Mbulk.card ≤ n := (Finset.card_filter_le _ _).trans
      ((by simp [Nat.card_Icc] : (Finset.Icc 1 (n - 1)).card = n - 1).trans_le (Nat.sub_le n 1))
    exact_mod_cast hle
  calc _ ≤ (Mbulk.card : ℝ) * Real.exp ((n : ℝ) * Real.log 2 + (3 / 2 : ℝ) * Real.sqrt (n : ℝ) -
          (1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
        (Finset.sum_le_sum hslice).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ Real.exp (Real.log (n : ℝ)) * Real.exp ((n : ℝ) * Real.log 2 +
          (3 / 2 : ℝ) * Real.sqrt (n : ℝ) - (1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.exp_log hn_pos]; exact mul_le_mul_of_nonneg_right hcard_M (Real.exp_pos _).le
    _ = Real.exp (Real.log (n : ℝ) + (n : ℝ) * Real.log 2 + (3 / 2 : ℝ) * Real.sqrt (n : ℝ) -
          (1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hln_le : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
        have hsn_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := sqrt_nat_le_self n
        nlinarith

private lemma inv_factorial_le_exp_div_pow (r : ℕ) (hr : 1 ≤ r) :
    (1 : ℝ) / (r ! : ℝ) ≤ (Real.exp 1 / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrf_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hterm : (r : ℝ) ^ r / (r ! : ℝ) ≤ (Real.exp 1) ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
    exact (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans
      (Real.sum_le_exp_of_nonneg hr_pos.le (r + 1))
  rw [div_le_iff₀ hrf_pos] at hterm
  rw [div_pow, div_le_div_iff₀ hrf_pos (pow_pos hr_pos r), one_mul]; exact hterm

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    Real.sqrt (x ^ r) = Real.sqrt x ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx r), ih]

private lemma inv_sqrt_factorial_le (r : ℕ) (hr : 1 ≤ r) :
    (1 : ℝ) / Real.sqrt (r ! : ℝ) ≤ (Real.sqrt (Real.exp 1) / Real.sqrt (r : ℝ)) ^ r := by
  have h1 := Real.sqrt_le_sqrt (inv_factorial_le_exp_div_pow r hr)
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, sqrt_pow_nonneg (by positivity),
    Real.sqrt_div (Real.exp_pos 1).le] at h1
  exact h1

private lemma summable_pow_div_sqrt_factorial {A : ℝ} (hA : 0 ≤ A) :
    Summable fun r : ℕ ↦ A ^ r / Real.sqrt (r ! : ℝ) := by
  let N : ℕ := Nat.ceil (4 * A ^ 2 * Real.exp 1) + 1
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective N))
  have hr1 : 1 ≤ m + N := by omega
  have hr_ge : 4 * A ^ 2 * Real.exp 1 ≤ ((m + N : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * A ^ 2 * Real.exp 1) ≤ m + N))
  have hratio : A * (Real.sqrt (Real.exp 1) / Real.sqrt ((m + N : ℕ) : ℝ)) ≤ 1 / 2 := by
    have hsq : (A * (Real.sqrt (Real.exp 1) / Real.sqrt ((m + N : ℕ) : ℝ))) ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 := by
      have hr_pos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := by exact_mod_cast hr1
      rw [mul_pow, div_pow, Real.sq_sqrt (Real.exp_pos 1).le, Real.sq_sqrt hr_pos.le,
        mul_div_assoc', div_le_iff₀ hr_pos]; linarith
    nlinarith [mul_nonneg hA (div_nonneg (Real.sqrt_nonneg (Real.exp 1))
      (Real.sqrt_nonneg ((m + N : ℕ) : ℝ)))]
  calc A ^ (m + N) / Real.sqrt ((m + N)! : ℝ)
      = A ^ (m + N) * (1 / Real.sqrt ((m + N)! : ℝ)) := by ring
    _ ≤ A ^ (m + N) * (Real.sqrt (Real.exp 1) / Real.sqrt ((m + N : ℕ) : ℝ)) ^ (m + N) :=
        mul_le_mul_of_nonneg_left (inv_sqrt_factorial_le (m + N) hr1) (by positivity)
    _ = (A * (Real.sqrt (Real.exp 1) / Real.sqrt ((m + N : ℕ) : ℝ))) ^ (m + N) := (mul_pow ..).symm
    _ ≤ (1 / 2 : ℝ) ^ (m + N) := pow_le_pow_left₀ (by positivity) hratio (m + N)

private noncomputable def sliceBase (c : ℝ) : ℝ :=
  Real.exp (-2 * c + 2 + |c| / 2 + 3 / 2)

private noncomputable def nearTerm (c : ℝ) (r : ℕ) : ℝ :=
  (sliceBase c * Real.exp (1 / 4)) ^ r / Real.sqrt (r ! : ℝ)

private lemma near_trivial_slice_le {n k r : ℕ} [NeZero n] {c : ℝ}
    (hn1 : 1 ≤ n) (hr1 : 1 ≤ r) (h4r : 4 * r < n)
    (hk_lo : (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) - 1 ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ))
    (S : Finset n.Partition)
    (hS : ∀ lam ∈ S,
      0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 = n - r) :
    ∑ lam ∈ S, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
        (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ k ≤
      (sliceBase c ^ r / Real.sqrt (r ! : ℝ)) *
        Real.exp ((r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hr_le : r ≤ n := by omega
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have h4r_R : 4 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4r.le
  set x : ℝ := 2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) ^ 2
  have hd_sum := (Finset.sum_le_sum_of_subset_of_nonneg
    (fun lam hlam ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS lam hlam).2⟩)
    fun _ _ _ ↦ Nat.cast_nonneg _).trans (sum_finrank_filter_rowLen_sub_le hr_le)
  have hnr : (n : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log (n : ℝ)) := by
    conv_lhs => rw [← Real.exp_log hn_pos]
    rw [← Real.exp_nat_mul]
  have hθ_pow : ∀ lam ∈ S,
      (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ k ≤ Real.exp (-(k : ℝ) * x) :=
    fun lam hlam ↦ by
      have hq := randomTranspositionMultiplier_le_quad lam
      have hm_eq : ((YoungDiagram.ofPartition lam).rowLen 0 : ℝ) = (n : ℝ) - (r : ℝ) := by
        rw [(hS lam hlam).2, Nat.cast_sub hr_le]
      rw [hm_eq, sub_sub_cancel] at hq
      calc (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ k
          ≤ (Real.exp (-x)) ^ k := pow_le_pow_left₀ (hS lam hlam).1
            (hq.trans (by linarith [Real.add_one_le_exp (-x)])) k
        _ = Real.exp (-(k : ℝ) * x) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_bound : (r : ℝ) * Real.log (n : ℝ) + (3 / 2 : ℝ) * (r : ℝ) + (-(k : ℝ) * x) ≤
      (-2 * c + 2 + |c| / 2 + 3 / 2) * (r : ℝ) +
        (r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ) := by
    have hx_split : -(k : ℝ) * x =
        -(2 * (r : ℝ) / (n : ℝ)) * (k : ℝ) +
          (2 * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) * (k : ℝ) := by
      dsimp only [x]; field_simp [hn_pos.ne']; ring
    have hterm1 : -(2 * (r : ℝ) / (n : ℝ)) * (k : ℝ) ≤
        -(r : ℝ) * Real.log (n : ℝ) - 2 * c * (r : ℝ) + 2 * (r : ℝ) / (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_lo (show 0 ≤ 2 * (r : ℝ) / (n : ℝ) by positivity)
      have heq : (2 * (r : ℝ) / (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) - 1) =
          (r : ℝ) * Real.log (n : ℝ) + 2 * c * (r : ℝ) - 2 * (r : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have hterm2 : (2 * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) * (k : ℝ) ≤
        (r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ) +
          2 * |c| * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) := by
      have hcoef : 0 ≤ 2 * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left
        (show (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + |c| * (n : ℝ) by
          nlinarith [le_abs_self c]) hcoef
      have heq : (2 * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) *
          ((n : ℝ) * Real.log (n : ℝ) / 2 + |c| * (n : ℝ)) =
          (r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ) +
            2 * |c| * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have h2rn : 2 * (r : ℝ) / (n : ℝ) ≤ 2 * (r : ℝ) :=
      div_le_self (by positivity) (by exact_mod_cast hn1)
    have hcr : 2 * |c| * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ≤ |c| / 2 * (r : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have hmul := mul_le_mul_of_nonneg_left (show 4 * ((r : ℝ) - 1) ≤ (n : ℝ) by linarith)
        (show 0 ≤ |c| / 2 * (r : ℝ) by positivity)
      linarith
    linarith
  calc _ ≤ (∑ lam ∈ S, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ)) *
          Real.exp (-(k : ℝ) * x) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun lam hlam ↦
          mul_le_mul_of_nonneg_left (hθ_pow lam hlam) (Nat.cast_nonneg _)
    _ ≤ ((n : ℝ) ^ r * Real.exp ((3 / 2 : ℝ) * (r : ℝ)) / Real.sqrt (r ! : ℝ)) *
          Real.exp (-(k : ℝ) * x) := mul_le_mul_of_nonneg_right hd_sum (Real.exp_pos _).le
    _ = (1 / Real.sqrt (r ! : ℝ)) *
          Real.exp ((r : ℝ) * Real.log (n : ℝ) + (3 / 2 : ℝ) * (r : ℝ) + (-(k : ℝ) * x)) := by
        rw [hnr, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, ← Real.exp_add,
          div_eq_mul_one_div, mul_comm]; congr 2; ring
    _ ≤ (1 / Real.sqrt (r ! : ℝ)) *
          Real.exp ((-2 * c + 2 + |c| / 2 + 3 / 2) * (r : ℝ) +
            (r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by positivity)
    _ = _ := by
        rw [Real.exp_add, show Real.exp ((-2 * c + 2 + |c| / 2 + 3 / 2) * (r : ℝ)) =
          sliceBase c ^ r by dsimp [sliceBase]; rw [← Real.exp_nat_mul]; congr 1; ring]
        ring

private lemma sum_pos_near_tail_le {n k M : ℕ} [NeZero n] {c : ℝ}
    (hn8 : 8 ≤ n)
    (hk_lo : (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) - 1 ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ))
    (hreg3a : 4 * (sliceBase c) ^ 2 * Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 4)
    (hreg3b : 4 * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ))
    (Pnear : Finset n.Partition)
    (hPnear : ∀ lam ∈ Pnear,
      0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ) ∧
        lam ≠ Nat.Partition.indiscrete n ∧
        3 * n < 4 * (YoungDiagram.ofPartition lam).rowLen 0 ∧
        M < n - (YoungDiagram.ofPartition lam).rowLen 0) :
    ∑ lam ∈ Pnear, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
        (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ k ≤
      ((∑' r : ℕ, nearTerm c r) - ∑ r ∈ Finset.range (M + 1), nearTerm c r) +
        2 * (1 / 2 : ℝ) ^ ⌊Real.sqrt (n : ℝ)⌋₊ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let f : n.Partition → ℝ := fun lam ↦
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
      (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ k
  let R : Finset ℕ := (Finset.Icc 1 (n - 1)).filter fun r ↦ 4 * r < n ∧ M < r
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun lam : n.Partition ↦
      n - (YoungDiagram.ofPartition lam).rowLen 0) (t := R) (fun lam hlam ↦ by
    have ⟨_, hne, h3n, hM⟩ := hPnear lam hlam
    have := rowLen_zero_lt_of_ne_indiscrete hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hM⟩)]
  let Ra := R.filter fun r : ℕ ↦ 4 * (r : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ)
  let Rb := R.filter fun r : ℕ ↦ ¬ (4 * (r : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ))
  have hsplit : ∑ r ∈ R,
        ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam =
      (∑ r ∈ Ra, ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r),
          f lam) +
      (∑ r ∈ Rb, ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r),
          f lam) := (Finset.sum_filter_add_sum_filter_not R _ _).symm
  change ∑ r ∈ R,
      ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam ≤ _
  rw [hsplit]
  have hslice_all : ∀ r ∈ R,
      ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam ≤
        (sliceBase c ^ r / Real.sqrt (r ! : ℝ)) *
          Real.exp ((r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ)) := fun r hr ↦ by
    refine near_trivial_slice_le (by omega)
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1 (Finset.mem_filter.mp hr).2.1
      hk_lo hk_hi _ fun lam hlam ↦ ?_
    have h1 := hPnear lam (Finset.mem_filter.mp hlam).1
    have := rowLen_zero_lt_of_ne_indiscrete h1.2.1; have := (Finset.mem_filter.mp hlam).2
    exact ⟨h1.1, by omega⟩
  have hRa : ∑ r ∈ Ra,
        ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam ≤
      (∑' r : ℕ, nearTerm c r) - ∑ r ∈ Finset.range (M + 1), nearTerm c r := by
    have hterm : ∀ r ∈ Ra,
        ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam ≤
          nearTerm c r := fun r hr ↦ by
      have hle := (Finset.mem_filter.mp hr).2
      refine (hslice_all r (Finset.mem_filter.mp hr).1).trans ?_
      have hexp : Real.exp ((r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ)) ≤
          (Real.exp (1 / 4 : ℝ)) ^ r := by
        rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; rw [div_le_iff₀ hn_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      calc _ ≤ (sliceBase c ^ r / Real.sqrt (r ! : ℝ)) * (Real.exp (1 / 4 : ℝ)) ^ r :=
            mul_le_mul_of_nonneg_left hexp (by dsimp [sliceBase]; positivity)
        _ = nearTerm c r := by dsimp [nearTerm]; rw [mul_pow]; ring
    have hdisj : Disjoint Ra (Finset.range (M + 1)) := Finset.disjoint_left.mpr fun r hr hrm ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
      have := Finset.mem_range.mp hrm; omega
    have hsumm : Summable (nearTerm c) :=
      summable_pow_div_sqrt_factorial (by dsimp [sliceBase]; positivity)
    have htot := hsumm.sum_le_tsum (Ra ∪ Finset.range (M + 1)) fun _ _ ↦ by
      dsimp [nearTerm, sliceBase]; positivity
    rw [Finset.sum_union hdisj] at htot
    exact (Finset.sum_le_sum hterm).trans (by linarith)
  have hRb : ∑ r ∈ Rb,
        ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam ≤
      2 * (1 / 2 : ℝ) ^ ⌊Real.sqrt (n : ℝ)⌋₊ := by
    let L : ℕ := ⌊Real.sqrt (n : ℝ)⌋₊
    have hterm : ∀ r ∈ Rb,
        ∑ lam ∈ Pnear.filter (fun lam ↦ n - (YoungDiagram.ofPartition lam).rowLen 0 = r), f lam ≤
          (1 / 2 : ℝ) ^ r := fun r hr ↦ by
      have hrR := (Finset.mem_filter.mp hr).1
      have hgt : (n : ℝ) < 4 * (r : ℝ) * Real.log (n : ℝ) :=
        lt_of_not_ge (Finset.mem_filter.mp hr).2
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrR).1).1
      have h4r : 4 * r < n := (Finset.mem_filter.mp hrR).2.1
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      set s : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
      have hexp : Real.exp ((r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ)) ≤ s ^ r := by
        conv_rhs => rw [← Real.exp_log hs_pos]
        rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
        have hlogs : Real.log s = (1 / 4 : ℝ) * Real.log (n : ℝ) := by
          dsimp only [s]; rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hn_pos.le]; ring
        rw [hlogs, div_le_iff₀ hn_pos]
        have h4r_R : 4 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4r.le
        nlinarith [mul_nonneg hr_pos.le hlog_pos.le]
      have hratio : sliceBase c * Real.sqrt (Real.exp 1) * s / Real.sqrt (r : ℝ) ≤ 1 / 2 := by
        have hsq : (sliceBase c * Real.sqrt (Real.exp 1) * s / Real.sqrt (r : ℝ)) ^ 2 ≤
            (1 / 2 : ℝ) ^ 2 := by
          have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hdiv_le : Real.sqrt (n : ℝ) / (r : ℝ) ≤
              4 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
            rw [div_le_div_iff₀ hr_pos hsn_pos, Real.mul_self_sqrt hn_pos.le]; linarith
          calc (sliceBase c * Real.sqrt (Real.exp 1) * s / Real.sqrt (r : ℝ)) ^ 2
              = (sliceBase c) ^ 2 * Real.exp 1 * (Real.sqrt (n : ℝ) / (r : ℝ)) := by
                rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le,
                  Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hr_pos.le]; ring
            _ ≤ (sliceBase c) ^ 2 * Real.exp 1 * (4 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ = 4 * (sliceBase c) ^ 2 * Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
                ring
            _ ≤ 1 / 4 := hreg3a
            _ = (1 / 2 : ℝ) ^ 2 := by norm_num
        have hnn : 0 ≤ sliceBase c * Real.sqrt (Real.exp 1) * s / Real.sqrt (r : ℝ) := by
          dsimp [sliceBase]; positivity
        nlinarith
      calc _ ≤ (sliceBase c ^ r / Real.sqrt (r ! : ℝ)) *
              Real.exp ((r : ℝ) * ((r : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ)) := hslice_all r hrR
        _ ≤ (sliceBase c ^ r * (Real.sqrt (Real.exp 1) / Real.sqrt (r : ℝ)) ^ r) * s ^ r := by
            refine mul_le_mul ?_ hexp (Real.exp_pos _).le (by dsimp [sliceBase]; positivity)
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left (inv_sqrt_factorial_le r hr1)
              (by dsimp [sliceBase]; positivity)
        _ = (sliceBase c * Real.sqrt (Real.exp 1) * s / Real.sqrt (r : ℝ)) ^ r := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by dsimp [sliceBase]; positivity) hratio r
    have hL_le : ∀ r ∈ Rb, L ≤ r := fun r hr ↦ by
      have hgt : (n : ℝ) < 4 * (r : ℝ) * Real.log (n : ℝ) :=
        lt_of_not_ge (Finset.mem_filter.mp hr).2
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) < (r : ℝ) * Real.sqrt (n : ℝ) := by
        rw [Real.mul_self_sqrt hn_pos.le]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      exact Nat.floor_le_of_le (lt_of_mul_lt_mul_right h1 hsn_pos.le).le
    have hsub_shift : Rb.image (fun r ↦ r - L) ⊆ Finset.range n := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).2
      exact Finset.mem_range.mpr (by omega)
    have hinj_shift : Set.InjOn (fun r ↦ r - L) Rb := fun r₁ h₁ r₂ h₂ heq ↦ by
      dsimp only at heq; have := hL_le r₁ h₁; have := hL_le r₂ h₂; omega
    calc _ ≤ ∑ r ∈ Rb, (1 / 2 : ℝ) ^ r := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) ^ L * ∑ r ∈ Rb, (1 / 2 : ℝ) ^ (r - L) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r hr ↦ by rw [← pow_add, Nat.add_sub_of_le (hL_le r hr)]
      _ = (1 / 2 : ℝ) ^ L * ∑ j ∈ Rb.image (fun r ↦ r - L), (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_image hinj_shift]
      _ ≤ (1 / 2 : ℝ) ^ L * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_shift fun _ _ _ ↦ by positivity)
            (by positivity)
      _ = (1 / 2 : ℝ) ^ L * ((1 - (1 / 2 : ℝ) ^ n) / (1 - 1 / 2 : ℝ)) := by
          rw [geom_sum_eq (by norm_num)]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ L * 2 := mul_le_mul_of_nonneg_left (by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]) (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ L := by ring
  linarith

private lemma sum_neg_multiplier_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : ℕ) :
    ∑ lam ∈ ((Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)).filter
        (fun lam ↦ ¬ 0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ)),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
          |(TauCeti.randomTranspositionMultiplier lam : ℝ)| ^ k ≤
      (1 - 2 / (n : ℝ)) ^ k *
        (1 + ∑ κ ∈ ((Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)).filter
            (fun κ ↦ 0 ≤ (TauCeti.randomTranspositionMultiplier κ : ℝ)),
          (Module.finrank ℂ (TauCeti.spechtModuleℂ κ) : ℝ) *
            (TauCeti.randomTranspositionMultiplier κ : ℝ) ^ k) := by
  let E := (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)
  let P := E.filter fun κ ↦ 0 ≤ (TauCeti.randomTranspositionMultiplier κ : ℝ)
  let N := E.filter fun lam ↦ ¬ 0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ)
  let f : n.Partition → ℝ := fun lam ↦
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
      |(TauCeti.randomTranspositionMultiplier lam : ℝ)| ^ k
  let g : n.Partition → ℝ := fun κ ↦
    (Module.finrank ℂ (TauCeti.spechtModuleℂ κ) : ℝ) *
      (TauCeti.randomTranspositionMultiplier κ : ℝ) ^ k
  let sgn : n.Partition := (Nat.Partition.indiscrete n).conjugate
  have hN_split : ∑ lam ∈ N, f lam ≤ f sgn + ∑ lam ∈ N.erase sgn, f lam := by
    by_cases hsgn : sgn ∈ N
    · rw [Finset.add_sum_erase _ _ hsgn]
    · rw [Finset.erase_eq_of_notMem hsgn]; linarith [show 0 ≤ f sgn by dsimp [f]; positivity]
  have hfsgn : f sgn ≤ (1 - 2 / (n : ℝ)) ^ k := by
    have hdim : Module.finrank ℂ (TauCeti.spechtModuleℂ sgn) = 1 := by
      rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule,
        YoungDiagram.ofPartition_conjugate, TauCeti.standardCount_transpose,
        ← TauCeti.finrank_spechtModule, TauCeti.finrank_spechtModule_indiscrete]
    have hsgn_ne : sgn ≠ Nat.Partition.indiscrete n := fun h ↦ by
      have hc := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).colLen 0) h
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose] at hc
      have hcol1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one n
      have hrow_ind : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
        rw [YoungDiagram.eq_rectangle_of_card_eq_of_rowLen_le_of_colLen_le
          (by rw [YoungDiagram.card_ofPartition, one_mul])
          ((rowLen_zero_le_card _).trans_eq (YoungDiagram.card_ofPartition _)) hcol1,
          YoungDiagram.rowLen_rectangle]; simp
      omega
    dsimp [f]; rw [hdim, Nat.cast_one, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (TauCeti.randomTranspositionMultiplier_abs_le_one_sub_two_div hn hsgn_ne) k
  have hNer_le : ∑ lam ∈ N.erase sgn, f lam ≤ (1 - 2 / (n : ℝ)) ^ k * ∑ κ ∈ P, g κ := by
    have hmaps : ∀ lam ∈ N.erase sgn, lam.conjugate ∈ P := fun lam hlam ↦ by
      have hlt0 : (TauCeti.randomTranspositionMultiplier lam : ℝ) < 0 :=
        lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_erase.mp hlam).2).2
      have hconj := congrArg (Rat.cast (K := ℝ))
        (TauCeti.randomTranspositionMultiplier_conjugate lam)
      push_cast at hconj
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hlam).1
        (by rw [← Nat.Partition.conjugate_conjugate lam, h]), Finset.mem_univ _⟩,
        by linarith [show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity]⟩
    have hinj : Set.InjOn (Nat.Partition.conjugate (n := n)) ↑(N.erase sgn) := fun _ _ _ _ h ↦ by
      simpa [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate h
    have h2n_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
    calc ∑ lam ∈ N.erase sgn, f lam
        ≤ ∑ lam ∈ N.erase sgn, (1 - 2 / (n : ℝ)) ^ k * g lam.conjugate :=
          Finset.sum_le_sum fun lam hlam ↦ by
            have hlt0 : (TauCeti.randomTranspositionMultiplier lam : ℝ) < 0 :=
              lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_erase.mp hlam).2).2
            have hconj := congrArg (Rat.cast (K := ℝ))
              (TauCeti.randomTranspositionMultiplier_conjugate lam)
            push_cast at hconj
            have hle1 : (TauCeti.randomTranspositionMultiplier lam.conjugate : ℝ) ≤ 1 :=
              (abs_le.mp (TauCeti.randomTranspositionMultiplier_abs_le lam.conjugate)).2
            have habs_le : |(TauCeti.randomTranspositionMultiplier lam : ℝ)| ≤
                (1 - 2 / (n : ℝ)) * (TauCeti.randomTranspositionMultiplier lam.conjugate : ℝ) := by
              rw [abs_of_neg hlt0]; nlinarith
            have hdim_eq : Module.finrank ℂ (TauCeti.spechtModuleℂ lam.conjugate) =
                Module.finrank ℂ (TauCeti.spechtModuleℂ lam) := by
              rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModuleℂ,
                TauCeti.finrank_spechtModule, TauCeti.finrank_spechtModule,
                YoungDiagram.ofPartition_conjugate, TauCeti.standardCount_transpose]
            dsimp only [f, g]; rw [hdim_eq]
            calc _ ≤ (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
                    ((1 - 2 / (n : ℝ)) *
                      (TauCeti.randomTranspositionMultiplier lam.conjugate : ℝ)) ^ k :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs_le k)
                    (Nat.cast_nonneg _)
              _ = _ := by rw [mul_pow]; ring
      _ = (1 - 2 / (n : ℝ)) ^ k * ∑ lam ∈ N.erase sgn, g lam.conjugate := (Finset.mul_sum ..).symm
      _ = (1 - 2 / (n : ℝ)) ^ k * ∑ κ ∈ (N.erase sgn).image Nat.Partition.conjugate, g κ := by
          rw [Finset.sum_image hinj]
      _ ≤ (1 - 2 / (n : ℝ)) ^ k * ∑ κ ∈ P, g κ := by
          have h12n : 0 ≤ 1 - 2 / (n : ℝ) := by
            have : 2 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
            linarith
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun κ hκ _ ↦ mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (Finset.mem_filter.mp hκ).2 k))
            (pow_nonneg h12n k)
  linarith

/-! ### 4. Uniform $L^1$ Fourier Bound and Lemma 9 -/

private lemma eventually_tail_regime (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      8 ≤ n ∧
        (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) - 1 ≤ (cutoffStep n c : ℝ) ∧
        (cutoffStep n c : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) ∧
        (19 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (cutoffStep n c : ℝ) ∧
        9 / 2 + Real.log 2 ≤ (1 / 100 : ℝ) * Real.log (n : ℝ) ∧
        4 * (sliceBase c) ^ 2 * Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 4 ∧
        4 * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_sqrt : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n _; simp [Real.sqrt_eq_rpow])
  have hlim_3a : Tendsto (fun n : ℕ ↦
      4 * (sliceBase c) ^ 2 * Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hlog_sqrt.const_mul (4 * (sliceBase c) ^ 2 * Real.exp 1)
  have hlim_3b : Tendsto (fun n : ℕ ↦ 4 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hlog_sqrt.const_mul 4
  filter_upwards [eventually_ge_atTop 8, eventually_cutoffStep_bounds c,
    hlog.eventually (eventually_ge_atTop (40 * (1 - c))),
    hlog.eventually (eventually_ge_atTop (100 * (9 / 2 + Real.log 2))),
    hlim_3a.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hlim_3b.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
      n hn8 hcut hlog1 hlog2 h3a h3b
  have h1940 : (19 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (cutoffStep n c : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [hcut.2.1]
  have h4log : 4 * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    exact ((div_lt_iff₀ hsn).mp h3b).le.trans (by linarith)
  exact ⟨hn8, hcut.2.1.le, hcut.2.2, h1940, by linarith, h3a.le, h4log⟩

private lemma one_sub_two_div_pow_cutoff_le {n : ℕ} {c : ℝ} (hn : 2 ≤ n)
    (hk_lo : (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) - 1 ≤ (cutoffStep n c : ℝ)) :
    (1 - 2 / (n : ℝ)) ^ (cutoffStep n c) ≤ Real.exp (2 - 2 * c) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h12n : 0 ≤ 1 - 2 / (n : ℝ) := by
    have : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
    linarith
  have hpow : (1 - 2 / (n : ℝ)) ^ (cutoffStep n c) ≤
      Real.exp (-(cutoffStep n c : ℝ) * (2 / (n : ℝ))) := by
    calc (1 - 2 / (n : ℝ)) ^ (cutoffStep n c)
        ≤ (Real.exp (-(2 / (n : ℝ)))) ^ (cutoffStep n c) :=
          pow_le_pow_left₀ h12n (by linarith [Real.add_one_le_exp (-(2 / (n : ℝ)))]) _
      _ = Real.exp (-(cutoffStep n c : ℝ) * (2 / (n : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  refine hpow.trans ?_
  rw [show Real.exp (2 - 2 * c) / (n : ℝ) = Real.exp (2 - 2 * c - Real.log (n : ℝ)) by
    symm; rw [Real.exp_sub, Real.exp_log hn_pos]]
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_right hk_lo (show 0 ≤ 2 / (n : ℝ) by positivity)
  have heq : ((n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) - 1) * (2 / (n : ℝ)) =
      Real.log (n : ℝ) + 2 * c - 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have h2n : 2 / (n : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  linarith

private lemma sum_pos_multiplier_unif_le {n : ℕ} [NeZero n] {c : ℝ}
    (hn8 : 8 ≤ n)
    (hk_lo : (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) - 1 ≤ (cutoffStep n c : ℝ))
    (hk_hi : (cutoffStep n c : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ))
    (h1940 : (19 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (cutoffStep n c : ℝ))
    (hlog_n : 9 / 2 + Real.log 2 ≤ (1 / 100 : ℝ) * Real.log (n : ℝ))
    (h3a : 4 * (sliceBase c) ^ 2 * Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 4)
    (h3b : 4 * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ)) :
    ∑ κ ∈ ((Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)).filter
        (fun κ ↦ 0 ≤ (TauCeti.randomTranspositionMultiplier κ : ℝ)),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ κ) : ℝ) *
          (TauCeti.randomTranspositionMultiplier κ : ℝ) ^ (cutoffStep n c) ≤
      3 + ∑' r : ℕ, nearTerm c r := by
  let P := ((Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)).filter
    fun κ ↦ 0 ≤ (TauCeti.randomTranspositionMultiplier κ : ℝ)
  let Pbulk := P.filter fun lam ↦ 4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n
  let Pnear := P.filter fun lam ↦ ¬ (4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n)
  rw [← Finset.sum_filter_add_sum_filter_not P
    (fun lam ↦ 4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n)]
  have hPb : ∑ κ ∈ Pbulk, (Module.finrank ℂ (TauCeti.spechtModuleℂ κ) : ℝ) *
        (TauCeti.randomTranspositionMultiplier κ : ℝ) ^ (cutoffStep n c) ≤ 1 :=
    (sum_pos_bulk_le hn8 h1940 hlog_n Pbulk fun lam hlam ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hlam).1).2,
        (Finset.mem_filter.mp hlam).2⟩).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n)))
  have hPn : ∑ κ ∈ Pnear, (Module.finrank ℂ (TauCeti.spechtModuleℂ κ) : ℝ) *
        (TauCeti.randomTranspositionMultiplier κ : ℝ) ^ (cutoffStep n c) ≤
      (∑' r : ℕ, nearTerm c r) + 2 := by
    have h1 := sum_pos_near_tail_le (M := 0) hn8 hk_lo hk_hi h3a h3b Pnear fun lam hlam ↦ by
      have hlamP := (Finset.mem_filter.mp hlam).1
      have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hlamP).1).1
      have := rowLen_zero_lt_of_ne_indiscrete hne
      exact ⟨(Finset.mem_filter.mp hlamP).2, hne, lt_of_not_ge (Finset.mem_filter.mp hlam).2,
        by omega⟩
    have hsub0 : 0 ≤ ∑ r ∈ Finset.range 1, nearTerm c r :=
      Finset.sum_nonneg fun _ _ ↦ by dsimp [nearTerm, sliceBase]; positivity
    have hpow : (1 / 2 : ℝ) ^ ⌊Real.sqrt (n : ℝ)⌋₊ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  linarith

/-- Uniform $L^1$ Fourier sum bound: for every $c \in \mathbb{R}$, there exist $K > 0$ and
$n_0 \ge 1$ such that for all $n \ge n_0$,
$\sum_{\lambda \neq (n)} d_\lambda |\theta(\lambda)|^{k_n} \le K$. -/
theorem exists_l1_fourier_sum_le (c : ℝ) :
    ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ 1 ≤ n₀ ∧ ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∑ lam ∈ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
          |(TauCeti.randomTranspositionMultiplier lam : ℝ)| ^ (cutoffStep n c) ≤ K := by
  let S_inf : ℝ := ∑' r : ℕ, nearTerm c r
  have hS_nn : 0 ≤ S_inf := tsum_nonneg fun _ ↦ by dsimp [nearTerm, sliceBase]; positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_tail_regime c)
  refine ⟨1 + 2 * (3 + S_inf), max n₀ 8, by linarith, by omega, fun n _ hn ↦ ?_⟩
  obtain ⟨hn8, hk_lo, hk_hi, h1940, hlog_n, h3a, h3b⟩ := hn₀ n (le_trans (le_max_left _ _) hn)
  let E := (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)
  let P := E.filter fun lam ↦ 0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ)
  let N := E.filter fun lam ↦ ¬ 0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ)
  let f : n.Partition → ℝ := fun lam ↦
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
      |(TauCeti.randomTranspositionMultiplier lam : ℝ)| ^ (cutoffStep n c)
  have hsplit_PN : ∑ lam ∈ E, f lam = ∑ lam ∈ P, f lam + ∑ lam ∈ N, f lam :=
    (Finset.sum_filter_add_sum_filter_not E _ f).symm
  have hP_eq : ∑ lam ∈ P, f lam = ∑ lam ∈ P,
      (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
        (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c) :=
    Finset.sum_congr rfl fun lam hlam ↦ by
      dsimp only [f]; rw [abs_of_nonneg (Finset.mem_filter.mp hlam).2]
  have hP_le := sum_pos_multiplier_unif_le hn8 hk_lo hk_hi h1940 hlog_n h3a h3b
  have h12n_le1 : (1 - 2 / (n : ℝ)) ^ (cutoffStep n c) ≤ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2n_le : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 2 ≤ n))
    exact pow_le_one₀ (by linarith) (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hn_pos])
  have hP_nn : 0 ≤ ∑ κ ∈ P, (Module.finrank ℂ (TauCeti.spechtModuleℂ κ) : ℝ) *
      (TauCeti.randomTranspositionMultiplier κ : ℝ) ^ (cutoffStep n c) :=
    Finset.sum_nonneg fun κ hκ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Finset.mem_filter.mp hκ).2 _)
  have hN_le : ∑ lam ∈ N, f lam ≤ 1 + (3 + S_inf) :=
    (sum_neg_multiplier_le (by omega : 2 ≤ n) (cutoffStep n c)).trans
      ((mul_le_mul h12n_le1 (by linarith) (by linarith) zero_le_one).trans_eq (one_mul _))
  change ∑ lam ∈ E, f lam ≤ _
  linarith

/-- **Lemma 9** (`main.tex`, Section 4): for every $\varepsilon > 0$
and every $c \in \mathbb{R}$, there exist $M \ge 1$ and $n_0 \ge 1$ such that for all $n \ge n_0$,
$$\sum_{\lambda \in \widehat{\mathfrak{S}_n}^* \setminus S_M}
  d_\lambda\,|\theta(\lambda)|^{k_n} \le \varepsilon.$$ -/
theorem exists_largeFirstRow_tail_sum_le (ε : ℝ) (hε : 0 < ε) (c : ℝ) :
    ∃ (M : ℕ) (n₀ : ℕ), 1 ≤ M ∧ 1 ≤ n₀ ∧ ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∑ lam ∈ ((Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)) \
          largeFirstRow n M,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
          |(TauCeti.randomTranspositionMultiplier lam : ℝ)| ^ (cutoffStep n c) ≤ ε := by
  have hsumm : Summable (nearTerm c) :=
    summable_pow_div_sqrt_factorial (by dsimp [sliceBase]; positivity)
  let S_inf : ℝ := ∑' r : ℕ, nearTerm c r
  have hS_nn : 0 ≤ S_inf := tsum_nonneg fun _ ↦ by dsimp [nearTerm, sliceBase]; positivity
  have htail_lim : Tendsto (fun M : ℕ ↦ S_inf - ∑ r ∈ Finset.range (M + 1), nearTerm c r)
      atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun M : ℕ ↦ ∑ r ∈ Finset.range (M + 1), nearTerm c r)
        atTop (𝓝 S_inf) :=
      (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := S_inf)).sub hsum_lim
  obtain ⟨M, hM1, hM_tail⟩ : ∃ M : ℕ, 1 ≤ M ∧
      S_inf - ∑ r ∈ Finset.range (M + 1), nearTerm c r ≤ ε / 4 := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
      (htail_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))))
    exact ⟨M₀, (hM₀ M₀ le_rfl).1, (hM₀ M₀ le_rfl).2.le⟩
  have hlim_bulk : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlim_3b : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ ⌊Real.sqrt (n : ℝ)⌋₊) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_nat_floor_atTop.comp tendsto_sqrt_nat_atTop)
    simpa using hpow.const_mul 2
  have hlim_neg : Tendsto (fun n : ℕ ↦
      (Real.exp (2 - 2 * c) / (n : ℝ)) * (4 + S_inf)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const (4 + S_inf)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((eventually_tail_regime c).and
    ((hlim_bulk.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and
      ((hlim_3b.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and
        (hlim_neg.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))))))
  refine ⟨M, max n₀ 8, hM1, by omega, fun n _ hn ↦ ?_⟩
  obtain ⟨⟨hn8, hk_lo, hk_hi, h1940, hlog_n, h3a, h3b⟩, hε_bulk, hε_3b, hε_neg⟩ :=
    hn₀ n (le_trans (le_max_left _ _) hn)
  let E := (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)
  let T := E \ largeFirstRow n M
  let P := E.filter fun lam ↦ 0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ)
  let N := E.filter fun lam ↦ ¬ 0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ)
  let f : n.Partition → ℝ := fun lam ↦
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
      |(TauCeti.randomTranspositionMultiplier lam : ℝ)| ^ (cutoffStep n c)
  let TP := T.filter fun lam ↦ 0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ)
  let TN := T.filter fun lam ↦ ¬ 0 ≤ (TauCeti.randomTranspositionMultiplier lam : ℝ)
  have hT_split : ∑ lam ∈ T, f lam = ∑ lam ∈ TP, f lam + ∑ lam ∈ TN, f lam :=
    (Finset.sum_filter_add_sum_filter_not T _ f).symm
  have hTP_eq : ∑ lam ∈ TP, f lam = ∑ lam ∈ TP,
      (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
        (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c) :=
    Finset.sum_congr rfl fun lam hlam ↦ by
      dsimp only [f]; rw [abs_of_nonneg (Finset.mem_filter.mp hlam).2]
  let TPbulk := TP.filter fun lam ↦ 4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n
  let TPnear := TP.filter fun lam ↦ ¬ (4 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ 3 * n)
  have hTP_split : ∑ lam ∈ TP,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
          (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c) =
      (∑ lam ∈ TPbulk, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
          (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c)) +
      (∑ lam ∈ TPnear, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
          (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c)) :=
    (Finset.sum_filter_add_sum_filter_not TP _ _).symm
  have hTPbulk_le : ∑ lam ∈ TPbulk, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
        (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c) ≤ ε / 4 :=
    (sum_pos_bulk_le hn8 h1940 hlog_n TPbulk fun lam hlam ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hlam).1).2,
        (Finset.mem_filter.mp hlam).2⟩).trans hε_bulk.le
  have hTPnear_le : ∑ lam ∈ TPnear, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
        (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c) ≤ ε / 4 + ε / 4 := by
    have h1 := sum_pos_near_tail_le (M := M) hn8 hk_lo hk_hi h3a h3b TPnear fun lam hlam ↦ by
      have hlamTP := (Finset.mem_filter.mp hlam).1
      have hlamT := (Finset.mem_filter.mp hlamTP).1
      have hnotS := (Finset.mem_sdiff.mp hlamT).2
      rw [mem_largeFirstRow_iff] at hnotS
      have hne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hlamT).1).1
      have := rowLen_zero_lt_of_ne_indiscrete hne
      exact ⟨(Finset.mem_filter.mp hlamTP).2, hne, lt_of_not_ge (Finset.mem_filter.mp hlam).2,
        by omega⟩
    linarith
  have hP_unif := sum_pos_multiplier_unif_le hn8 hk_lo hk_hi h1940 hlog_n h3a h3b
  have hTN_le : ∑ lam ∈ TN, f lam ≤ ε / 4 := by
    have hsub_TN : TN ⊆ N := fun lam hlam ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hlam).1).1,
        (Finset.mem_filter.mp hlam).2⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_TN fun _ _ _ ↦ by
      positivity).trans (sum_neg_multiplier_le (by omega : 2 ≤ n) (cutoffStep n c))
    have hP_nn : 0 ≤ ∑ κ ∈ P, (Module.finrank ℂ (TauCeti.spechtModuleℂ κ) : ℝ) *
        (TauCeti.randomTranspositionMultiplier κ : ℝ) ^ (cutoffStep n c) :=
      Finset.sum_nonneg fun κ hκ ↦
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Finset.mem_filter.mp hκ).2 _)
    calc ∑ lam ∈ TN, f lam
        ≤ (1 - 2 / (n : ℝ)) ^ (cutoffStep n c) *
            (1 + ∑ κ ∈ P, (Module.finrank ℂ (TauCeti.spechtModuleℂ κ) : ℝ) *
              (TauCeti.randomTranspositionMultiplier κ : ℝ) ^ (cutoffStep n c)) := h1
      _ ≤ (Real.exp (2 - 2 * c) / (n : ℝ)) * (4 + S_inf) :=
          mul_le_mul (one_sub_two_div_pow_cutoff_le (by omega) hk_lo) (by linarith)
            (by linarith) (by positivity)
      _ ≤ ε / 4 := hε_neg.le
  change ∑ lam ∈ T, f lam ≤ ε
  linarith

end Papers.arxiv_2112_04655
