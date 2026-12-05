module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ken Kobayashi, Yuichi Takano, and
Kazuhide Nakata, "Cardinality-constrained Distributionally Robust Portfolio Optimization",
arXiv:2112.12454 (2021-12-23), https://arxiv.org/abs/2112.12454. Original paper copyright (c) 2021
Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid

/-!
# Cardinality-Constrained Distributionally Robust Portfolio Optimization: Setup

Formalization of Sections 2.1–2.3 of Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata,
*Cardinality-constrained Distributionally Robust Portfolio Optimization* (`arXiv:2112.12454`).

This module constructs:
1. The portfolio simplex $\mathcal{X}$, $\ell_0$-norm cardinality constraint $\|x\|_0 \le k$,
   binary selection set $\mathcal{Z}_N^k$, and the logical implication representation.
2. Sample mean $\hat{\mu}$ and sample covariance $\hat{\Sigma}$ with symmetry and positive
   semidefiniteness, the second central-moment matrix, the Delage–Ye moment uncertainty set
   $\mathcal{D}(\hat{\mu}, \hat{\Sigma}, \kappa_1, \kappa_2)$, and its LMI characterization.
3. Piecewise-linear concave utility $u(y)$ and convex loss $\mathcal{L}(x, \xi)$, along with
   continuity, measurability, integrability under finite second moments, and worst-case expected
   loss.

## Main declarations

- `Papers.arxiv_2112_12454.portfolioSimplex`, `Papers.arxiv_2112_12454.l0Norm`,
  `Papers.arxiv_2112_12454.binaryCardSet`,
  `Papers.arxiv_2112_12454.exists_binaryCardSet_zero_imp_iff_l0Norm_le`.
- `Papers.arxiv_2112_12454.sampleMean`, `Papers.arxiv_2112_12454.sampleCov`,
  `Papers.arxiv_2112_12454.secondCentralMoment`,
  `Papers.arxiv_2112_12454.momentUncertaintySet`,
  `Papers.arxiv_2112_12454.mem_momentUncertaintySet_iff_lmi`.
- `Papers.arxiv_2112_12454.piecewiseUtility`, `Papers.arxiv_2112_12454.portfolioLoss`,
  `Papers.arxiv_2112_12454.worstCaseExpectedLoss`, `Papers.arxiv_2112_12454.droPortfolioObj`.

## Source correspondence

- `main.tex` Sections 2.1–2.3:
  - Eq. `\eqref{eq:cardinality}` and $\mathcal{X}, \mathcal{Z}_N^k$ (lines 252–280) →
    `portfolioSimplex`, `l0Norm`, `binaryCardSet`, `exists_binaryCardSet_zero_imp_iff_l0Norm_le`.
  - Eq. `\eqref{eq:sample_mean_cov}` (lines 287–290) → `sampleMean`, `sampleCov`,
    `isSymm_sampleCov`, `posSemidef_sampleCov`.
  - Eq. `\eqref{eq:uncertain_set}` and `\label{asp:1}` (lines 295–310) → `secondCentralMoment`,
    `momentUncertaintySet`, `mem_momentUncertaintySet_iff_lmi`,
    `dirac_mem_momentUncertaintySet_of_eq`.
  - Eq. `\eqref{eq:utility_func}` and `\eqref{eq:worst_case_loss}` (lines 315–329) →
    `piecewiseUtility`, `portfolioLoss`, `integrable_portfolioLoss`, `worstCaseExpectedLoss`,
    `droPortfolioObj`.

## Formalization Notes

None in Sections 2.1–2.3.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2112_12454

/-! ### 2.1 Portfolios and Cardinality Constraints -/

section PortfoliosAndCardinality

/-- Standard portfolio simplex
$\mathcal{X} = \{x \in \mathbb{R}^N \mid \sum_n x_n = 1,\, x \ge 0\}$. -/
def portfolioSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∑ n : Fin N, x n) = 1 ∧ ∀ n : Fin N, 0 ≤ x n}

lemma portfolioSimplex_def (N : ℕ) :
    portfolioSimplex N = {x | (∑ n : Fin N, x n) = 1 ∧ ∀ n : Fin N, 0 ≤ x n} := rfl

@[simp, grind =] lemma mem_portfolioSimplex_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ portfolioSimplex N ↔ (∑ n : Fin N, x n) = 1 ∧ ∀ n : Fin N, 0 ≤ x n := Iff.rfl

/-- Every entry of a portfolio `x ∈ portfolioSimplex N` lies in `[0, 1]`. -/
theorem mem_portfolioSimplex_le_one {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ portfolioSimplex N)
    (n : Fin N) : x n ≤ 1 := by
  have hle : x n ≤ ∑ m : Fin N, x m :=
    Finset.single_le_sum (fun m _ ↦ hx.2 m) (Finset.mem_univ n)
  linarith [hx.1]

/-- The portfolio simplex `portfolioSimplex N` is convex. -/
theorem convex_portfolioSimplex (N : ℕ) : Convex ℝ (portfolioSimplex N) := by
  rintro x ⟨hxSum, hxNonneg⟩ y ⟨hySum, hyNonneg⟩ a b ha hb hab
  refine ⟨?_, fun n ↦ add_nonneg (mul_nonneg ha (hxNonneg n)) (mul_nonneg hb (hyNonneg n))⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hxSum, hySum, mul_one]
  exact hab

/-- The portfolio simplex `portfolioSimplex N` is closed. -/
theorem isClosed_portfolioSimplex (N : ℕ) : IsClosed (portfolioSimplex N) := by
  have hEq : portfolioSimplex N =
      {x : Fin N → ℝ | ∑ n : Fin N, x n = 1} ∩ ⋂ n : Fin N, {x : Fin N → ℝ | 0 ≤ x n} := by
    ext x
    simp [mem_portfolioSimplex_iff]
  rw [hEq]
  refine IsClosed.inter ?_
    (isClosed_iInter fun n ↦ isClosed_le continuous_const (continuous_apply n))
  exact isClosed_eq (continuous_finsetSum _ fun n _ ↦ continuous_apply n) continuous_const

/-- The portfolio simplex `portfolioSimplex N` is compact. -/
theorem isCompact_portfolioSimplex (N : ℕ) : IsCompact (portfolioSimplex N) := by
  have hSub : portfolioSimplex N ⊆ Metric.closedBall (0 : Fin N → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro n
    rw [Real.norm_of_nonneg (hx.2 n)]
    exact mem_portfolioSimplex_le_one hx n
  exact (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset
    (isClosed_portfolioSimplex N) hSub

/-- The portfolio simplex `portfolioSimplex N` is nonempty if and only if `0 < N`. -/
theorem portfolioSimplex_nonempty_iff (N : ℕ) :
    (portfolioSimplex N).Nonempty ↔ 0 < N := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hN ↦ ?_⟩
  · by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    simp only [mem_portfolioSimplex_iff, Finset.univ_eq_empty, Finset.sum_empty] at hx
    linarith [hx.1]
  · refine ⟨fun n ↦ if n.val = 0 then 1 else 0, ?_⟩
    rw [mem_portfolioSimplex_iff]
    refine ⟨?_, fun n ↦ by split_ifs <;> norm_num⟩
    have hmem : (⟨0, hN⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · simp
    · intro b _ hb
      have hne : b.val ≠ 0 := fun hval ↦ hb (Fin.ext hval)
      simp [hne]
    · intro habs; exact False.elim (habs hmem)

/-- The $\ell_0$-norm $\|x\|_0$ counting the number of nonzero coordinates of `x : Fin N → ℝ`. -/
noncomputable def l0Norm {N : ℕ} (x : Fin N → ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun n : Fin N ↦ x n ≠ 0).card

lemma l0Norm_def {N : ℕ} (x : Fin N → ℝ) :
    l0Norm x = by classical exact (Finset.univ.filter fun n : Fin N ↦ x n ≠ 0).card := rfl

/-- The $\ell_0$-norm of any `x : Fin N → ℝ` is at most `N`. -/
theorem l0Norm_le {N : ℕ} (x : Fin N → ℝ) : l0Norm x ≤ N := by
  classical
  rw [l0Norm_def]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun n ↦ x n ≠ 0)).trans_eq
    (Fintype.card_fin N)

/-- The $\ell_0$-norm of `0` is `0`. -/
@[simp] theorem l0Norm_zero (N : ℕ) : l0Norm (0 : Fin N → ℝ) = 0 := by
  classical
  simp [l0Norm_def]

/-- The binary cardinality-selection set
$\mathcal{Z}_N^k = \{z \in \{0, 1\}^N \mid \sum_{n \in [N]} z_n = k\}$. -/
def binaryCardSet (N k : ℕ) : Set (Fin N → ℝ) :=
  {z | Optimization.IsBinaryVec z ∧ ∑ n : Fin N, z n = (k : ℝ)}

lemma binaryCardSet_def (N k : ℕ) :
    binaryCardSet N k = {z | Optimization.IsBinaryVec z ∧ ∑ n : Fin N, z n = (k : ℝ)} := rfl

@[simp, grind =] lemma mem_binaryCardSet_iff {N k : ℕ} {z : Fin N → ℝ} :
    z ∈ binaryCardSet N k ↔ Optimization.IsBinaryVec z ∧ ∑ n : Fin N, z n = (k : ℝ) := Iff.rfl

/-- For `z ∈ binaryCardSet N k`, the number of indices with `z n = 1` equals `k`. -/
theorem card_filter_eq_one_of_mem_binaryCardSet {N k : ℕ} {z : Fin N → ℝ}
    (hz : z ∈ binaryCardSet N k) :
    (Finset.univ.filter (fun n : Fin N ↦ by classical exact z n = 1)).card = k := by
  classical
  have hsum : (∑ n : Fin N, z n) =
      ((Finset.univ.filter fun n : Fin N ↦ z n = 1).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases hz.1 n with h0 | h1
    · simp [h0]
    · simp [h1]
  exact Nat.cast_injective (hsum.symm.trans hz.2)

/-- The binary cardinality-selection set `binaryCardSet N k` is finite. -/
theorem finite_binaryCardSet (N k : ℕ) : (binaryCardSet N k).Finite := by
  have hSub : binaryCardSet N k ⊆ {z : Fin N → ℝ | ∀ n, z n ∈ ({0, 1} : Set ℝ)} := by
    intro z hz n
    rcases hz.1 n with h0 | h1
    · simp [h0]
    · simp [h1]
  exact (Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0).subset hSub

/-- The cardinality of `binaryCardSet N k` equals `Nat.choose N k`. -/
theorem ncard_binaryCardSet (N k : ℕ) : (binaryCardSet N k).ncard = Nat.choose N k := by
  classical
  let s : Finset (Finset (Fin N)) := Finset.univ.powersetCard k
  let φ : Finset (Fin N) → (Fin N → ℝ) := fun A n ↦ if n ∈ A then 1 else 0
  have himg : φ '' (s : Set (Finset (Fin N))) = binaryCardSet N k := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, s, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, mem_binaryCardSet_iff]
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨fun n ↦ ?_, ?_⟩
      · dsimp [φ]; split_ifs <;> simp [Optimization.isBinary_iff]
      · simp [φ, hA]
    · intro hz
      refine ⟨Finset.univ.filter fun n ↦ z n = 1, card_filter_eq_one_of_mem_binaryCardSet hz, ?_⟩
      ext n
      dsimp [φ]
      rcases hz.1 n with h0 | h1
      · simp [h0]
      · simp [h1]
  have hinj : Set.InjOn φ (s : Set (Finset (Fin N))) := by
    intro A _ B _ hAB
    ext n
    have hn := congrFun hAB n
    dsimp [φ] at hn
    by_cases hA : n ∈ A <;> by_cases hB : n ∈ B <;> simp_all
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- `binaryCardSet N k` is nonempty if and only if `k ≤ N`. -/
theorem binaryCardSet_nonempty_iff (N k : ℕ) : (binaryCardSet N k).Nonempty ↔ k ≤ N := by
  rw [← Set.ncard_pos (finite_binaryCardSet N k), ncard_binaryCardSet]
  refine ⟨fun h ↦ Nat.le_of_not_lt fun hlt ↦ ?_, Nat.choose_pos⟩
  rw [Nat.choose_eq_zero_iff.mpr hlt] at h
  exact lt_irrefl 0 h

/-- Exact logical representation of the cardinality constraint `‖x‖₀ ≤ k` via `binaryCardSet N k`
for `k ≤ N`. -/
theorem exists_binaryCardSet_zero_imp_iff_l0Norm_le {N k : ℕ} (hk : k ≤ N) (x : Fin N → ℝ) :
    (∃ z ∈ binaryCardSet N k, ∀ n : Fin N, z n = 0 → x n = 0) ↔ l0Norm x ≤ k := by
  classical
  constructor
  · rintro ⟨z, hz, himp⟩
    have hSub : (Finset.univ.filter fun n : Fin N ↦ x n ≠ 0) ⊆
        Finset.univ.filter (fun n : Fin N ↦ z n = 1) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      exact (hz.1 n).eq_one_of_ne_zero fun h0 ↦ hn (himp n h0)
    rw [l0Norm_def, ← card_filter_eq_one_of_mem_binaryCardSet hz]
    exact Finset.card_le_card hSub
  · intro hl0
    let S₀ : Finset (Fin N) := Finset.univ.filter fun n : Fin N ↦ x n ≠ 0
    have hRem_card : k - S₀.card ≤ (Finset.univ \ S₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hRem_card
    have hdisj : Disjoint S₀ T :=
      Finset.disjoint_left.mpr fun n hnS hnT ↦ (Finset.mem_sdiff.mp (hT_sub hnT)).2 hnS
    let U : Finset (Fin N) := S₀ ∪ T
    have hU_card : U.card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hT_card]
      have : S₀.card ≤ k := hl0
      omega
    let z : Fin N → ℝ := fun n ↦ if n ∈ U then 1 else 0
    refine ⟨z, ⟨fun n ↦ ?_, ?_⟩, fun n hn0 ↦ ?_⟩
    · dsimp [z]; split_ifs <;> simp [Optimization.isBinary_iff]
    · simp [z, hU_card]
    · by_contra hx0
      have hnU : n ∈ U :=
        Finset.mem_union_left T (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hx0⟩)
      simp [z, hnU] at hn0

end PortfoliosAndCardinality

/-! ### 2.2 Sample Moments and Delage–Ye Uncertainty Set -/

section MomentsAndUncertainty

/-- Sample mean vector $\hat{\mu} = \frac{1}{M} \sum_{m \in [M]} \xi_m$. -/
noncomputable def sampleMean {M N : ℕ} (ξ : Fin M → Fin N → ℝ) : Fin N → ℝ :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, ξ m

lemma sampleMean_def {M N : ℕ} (ξ : Fin M → Fin N → ℝ) :
    sampleMean ξ = (M : ℝ)⁻¹ • ∑ m : Fin M, ξ m := rfl

@[simp, grind =] lemma sampleMean_apply {M N : ℕ} (ξ : Fin M → Fin N → ℝ) (n : Fin N) :
    sampleMean ξ n = (M : ℝ)⁻¹ * ∑ m : Fin M, ξ m n := by
  simp [sampleMean_def]

/-- Sample covariance matrix
$\hat{\Sigma} = \frac{1}{M} \sum_{m \in [M]} (\xi_m - \hat{\mu})(\xi_m - \hat{\mu})^\top$. -/
noncomputable def sampleCov {M N : ℕ} (ξ : Fin M → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, Matrix.vecMulVec (ξ m - sampleMean ξ) (ξ m - sampleMean ξ)

lemma sampleCov_def {M N : ℕ} (ξ : Fin M → Fin N → ℝ) :
    sampleCov ξ =
      (M : ℝ)⁻¹ • ∑ m : Fin M, Matrix.vecMulVec (ξ m - sampleMean ξ) (ξ m - sampleMean ξ) := rfl

/-- The sample covariance matrix `sampleCov ξ` is symmetric. -/
theorem isSymm_sampleCov {M N : ℕ} (ξ : Fin M → Fin N → ℝ) : (sampleCov ξ).IsSymm := by
  ext i j
  simp only [sampleCov_def, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.vecMulVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- The sample covariance matrix `sampleCov ξ` is positive semidefinite. -/
theorem posSemidef_sampleCov {M N : ℕ} (ξ : Fin M → Fin N → ℝ) : (sampleCov ξ).PosSemidef := by
  have hsum :
      (∑ m : Fin M, Matrix.vecMulVec (ξ m - sampleMean ξ) (ξ m - sampleMean ξ)).PosSemidef :=
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
      fun m _ ↦ by
        simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (ξ m - sampleMean ξ)
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- Second central-moment matrix
$\mathbb{E}_F[(\tilde{\xi} - \hat{\mu})(\tilde{\xi} - \hat{\mu})^\top]$. -/
noncomputable def secondCentralMoment {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (F : Measure Ω) (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (ξRV ω i - μhat i) * (ξRV ω j - μhat j) ∂F

lemma secondCentralMoment_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (F : Measure Ω) (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) :
    secondCentralMoment F ξRV μhat =
      Matrix.of fun i j ↦ ∫ ω, (ξRV ω i - μhat i) * (ξRV ω j - μhat j) ∂F := rfl

@[simp, grind =] lemma secondCentralMoment_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (F : Measure Ω) (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) (i j : Fin N) :
    secondCentralMoment F ξRV μhat i j = ∫ ω, (ξRV ω i - μhat i) * (ξRV ω j - μhat j) ∂F := rfl

/-- The second central-moment matrix is symmetric. -/
theorem isSymm_secondCentralMoment {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (F : Measure Ω) (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) :
    (secondCentralMoment F ξRV μhat).IsSymm := by
  ext i j
  simp [secondCentralMoment_apply, mul_comm]

/-- Coordinatewise integrability of a `MemLp ξRV 2 F` random return vector. -/
lemma integrable_coord_of_memLp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {F : Measure Ω} [IsFiniteMeasure F] {ξRV : Ω → Fin N → ℝ} (hξ : MemLp ξRV 2 F) (i : Fin N) :
    Integrable (fun ω ↦ ξRV ω i) F :=
  (hξ.continuousLinearMap_comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)).integrable one_le_two

/-- Integrability of centered quadratic coordinate products under `MemLp ξRV 2 F`. -/
lemma integrable_sub_mean_mul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {F : Measure Ω} [IsFiniteMeasure F] {ξRV : Ω → Fin N → ℝ} (hξ : MemLp ξRV 2 F)
    (μhat : Fin N → ℝ) (i j : Fin N) :
    Integrable (fun ω ↦ (ξRV ω i - μhat i) * (ξRV ω j - μhat j)) F := by
  have hi : MemLp (fun ω ↦ ξRV ω i - μhat i) 2 F :=
    (hξ.continuousLinearMap_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)).sub (memLp_const (μhat i))
  have hj : MemLp (fun ω ↦ ξRV ω j - μhat j) 2 F :=
    (hξ.continuousLinearMap_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)).sub (memLp_const (μhat j))
  exact hi.integrable_mul hj

/-- Under finite second moments (`MemLp ξRV 2 F`), `secondCentralMoment F ξRV μhat` is positive
semidefinite. -/
theorem posSemidef_secondCentralMoment {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {F : Measure Ω} [IsFiniteMeasure F] {ξRV : Ω → Fin N → ℝ} (hξ : MemLp ξRV 2 F)
    (μhat : Fin N → ℝ) :
    (secondCentralMoment F ξRV μhat).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_secondCentralMoment F ξRV μhat)) fun v ↦ ?_
  have hint_prod : ∀ i j : Fin N,
      Integrable (fun ω ↦ v i * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j) * v j)) F :=
    fun i j ↦ (((integrable_sub_mean_mul_of_memLp hξ μhat i j).mul_const (v j)).const_mul (v i))
  have hint_inner : ∀ i : Fin N,
      Integrable (fun ω ↦ ∑ j : Fin N, v i * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j) * v j))
        F :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j
  have hrew : star v ⬝ᵥ secondCentralMoment F ξRV μhat *ᵥ v =
      ∫ ω, (∑ i : Fin N, v i * (ξRV ω i - μhat i)) ^ 2 ∂F := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, secondCentralMoment_apply]
    have h1 : ∀ i : Fin N,
        v i * ∑ j : Fin N, (∫ ω, (ξRV ω i - μhat i) * (ξRV ω j - μhat j) ∂F) * v j =
          ∫ ω, ∑ j : Fin N, v i * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j) * v j) ∂F := by
      intro i
      rw [Finset.mul_sum]
      calc ∑ j : Fin N, v i * ((∫ ω, (ξRV ω i - μhat i) * (ξRV ω j - μhat j) ∂F) * v j)
          = ∑ j : Fin N, ∫ ω, v i * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j) * v j) ∂F := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← integral_mul_const, ← integral_const_mul]
        _ = ∫ ω, ∑ j : Fin N, v i * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j) * v j) ∂F :=
              (integral_finsetSum _ fun j _ ↦ hint_prod i j).symm
    calc ∑ i : Fin N, v i * ∑ j : Fin N, (∫ ω, (ξRV ω i - μhat i) * (ξRV ω j - μhat j) ∂F) * v j
      _ = ∑ i : Fin N,
            ∫ ω, ∑ j : Fin N, v i * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j) * v j) ∂F :=
          Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = ∫ ω, ∑ i : Fin N, ∑ j : Fin N,
            v i * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j) * v j) ∂F :=
          (integral_finsetSum _ fun i _ ↦ hint_inner i).symm
      _ = ∫ ω, (∑ i : Fin N, v i * (ξRV ω i - μhat i)) ^ 2 ∂F := by
          refine integral_congr_ae (ae_of_all F fun ω ↦ ?_)
          dsimp only
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Delage–Ye moment-based uncertainty set `\eqref{eq:uncertain_set}` on a measurable space
`Ω` with random return vector `ξRV : Ω → Fin N → ℝ`. -/
def momentUncertaintySet {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ : ℝ) : Set (Measure Ω) :=
  {F | IsProbabilityMeasure F ∧ MemLp ξRV 2 F ∧
    ((∫ ω, ξRV ω ∂F) - μhat) ⬝ᵥ (sigmaHat⁻¹ *ᵥ ((∫ ω, ξRV ω ∂F) - μhat)) ≤ κ₁ ∧
    secondCentralMoment F ξRV μhat ≤ κ₂ • sigmaHat}

lemma momentUncertaintySet_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ : ℝ) :
    momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂ =
      {F | IsProbabilityMeasure F ∧ MemLp ξRV 2 F ∧
        ((∫ ω, ξRV ω ∂F) - μhat) ⬝ᵥ (sigmaHat⁻¹ *ᵥ ((∫ ω, ξRV ω ∂F) - μhat)) ≤ κ₁ ∧
        secondCentralMoment F ξRV μhat ≤ κ₂ • sigmaHat} := rfl

@[simp, grind =] lemma mem_momentUncertaintySet_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ξRV : Ω → Fin N → ℝ} {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    {κ₁ κ₂ : ℝ} {F : Measure Ω} :
    F ∈ momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂ ↔
      IsProbabilityMeasure F ∧ MemLp ξRV 2 F ∧
        ((∫ ω, ξRV ω ∂F) - μhat) ⬝ᵥ (sigmaHat⁻¹ *ᵥ ((∫ ω, ξRV ω ∂F) - μhat)) ≤ κ₁ ∧
        secondCentralMoment F ξRV μhat ≤ κ₂ • sigmaHat := Iff.rfl

/-- `1 × 1` `quadOverLin` characterization of `m ⬝ᵥ sigmaHat⁻¹ *ᵥ m ≤ κ₁` as a positive
semidefinite block LMI. -/
theorem quadOverLin_inv_le_iff_fromBlocks {N : ℕ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) (m : Fin N → ℝ) (κ₁ : ℝ) :
    m ⬝ᵥ (sigmaHat⁻¹ *ᵥ m) ≤ κ₁ ↔
      (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit m) (Matrix.replicateRow Unit m)
        (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef := by
  have hT : (Matrix.replicateCol Unit m)ᴴ = Matrix.replicateRow Unit m := by
    ext ⟨⟩ j; simp
  rw [← hT, hSigma.posSemidef_fromBlocks_iff_quadOverLin_le, Matrix.quadOverLin_def,
    Matrix.le_iff]
  have hq : (Matrix.replicateCol Unit m)ᴴ * sigmaHat⁻¹ * Matrix.replicateCol Unit m =
      Matrix.of fun (_ _ : Unit) ↦ m ⬝ᵥ (sigmaHat⁻¹ *ᵥ m) := by
    ext ⟨⟩ ⟨⟩
    rw [hT, Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
      Matrix.replicateRow_mul_replicateCol_apply, Matrix.of_apply]
  rw [hq]
  constructor
  · intro hle
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext ⟨⟩ ⟨⟩; rfl
    · rw [star_trivial, dotProduct, Fintype.sum_unique, Matrix.mulVec, dotProduct,
        Fintype.sum_unique, Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply]
      nlinarith [mul_self_nonneg (x ())]
  · intro hpsd
    have h1 := hpsd.dotProduct_mulVec_nonneg (fun _ : Unit ↦ (1 : ℝ))
    rw [star_trivial, dotProduct, Fintype.sum_unique, Matrix.mulVec, dotProduct,
      Fintype.sum_unique, Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply,
      mul_one, one_mul] at h1
    linarith

/-- LMI characterization of membership in `momentUncertaintySet` when `sigmaHat.PosDef`. -/
theorem mem_momentUncertaintySet_iff_lmi {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ξRV : Ω → Fin N → ℝ} {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} {F : Measure Ω} :
    F ∈ momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂ ↔
      IsProbabilityMeasure F ∧ MemLp ξRV 2 F ∧
        (Matrix.fromBlocks sigmaHat
          (Matrix.replicateCol Unit ((∫ ω, ξRV ω ∂F) - μhat))
          (Matrix.replicateRow Unit ((∫ ω, ξRV ω ∂F) - μhat))
          (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef ∧
        secondCentralMoment F ξRV μhat ≤ κ₂ • sigmaHat := by
  rw [mem_momentUncertaintySet_iff, quadOverLin_inv_le_iff_fromBlocks hSigma]

/-- A measurable function into a second-countable normed Borel space lies in `MemLp` under any
Dirac measure (without requiring `[MeasurableSingletonClass Ω]`). -/
lemma memLp_dirac_of_measurable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → E} (hf : Measurable f) (ω₀ : Ω) (p : ℝ≥0∞) :
    MemLp f p (Measure.dirac ω₀) := by
  have hsm : StronglyMeasurable f := hf.stronglyMeasurable
  have hae : ∀ᵐ ω ∂Measure.dirac ω₀, ‖f ω‖ₑ ≤ ‖f ω₀‖ₑ :=
    (ae_dirac_iff (measurableSet_le hsm.eNorm measurable_const)).mpr le_rfl
  have hle := eLpNorm_le_of_ae_eNorm_bound (p := p) hsm.aestronglyMeasurable hae
  rw [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] at hle
  exact hle.trans_lt eNorm_lt_top

/-- Any Dirac measure `Measure.dirac ω₀` with `ξRV ω₀ = μhat` belongs to `momentUncertaintySet`
whenever `0 ≤ κ₁`, `0 ≤ κ₂`, `sigmaHat.PosSemidef`, and `Measurable ξRV` (requiring no
`[MeasurableSingletonClass Ω]`). -/
theorem dirac_mem_momentUncertaintySet_of_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosSemidef) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) {ω₀ : Ω} (hω₀ : ξRV ω₀ = μhat) :
    Measure.dirac ω₀ ∈ momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂ := by
  have hprob : IsProbabilityMeasure (Measure.dirac ω₀) := inferInstance
  have hmem : MemLp ξRV 2 (Measure.dirac ω₀) := memLp_dirac_of_measurable hξ ω₀ 2
  have hint : ∫ ω, ξRV ω ∂Measure.dirac ω₀ = μhat := by
    rw [integral_dirac' _ ω₀ hξ.stronglyMeasurable, hω₀]
  have hmom2 : secondCentralMoment (Measure.dirac ω₀) ξRV μhat = 0 := by
    ext i j
    have hsm : StronglyMeasurable (fun ω ↦ (ξRV ω i - μhat i) * (ξRV ω j - μhat j)) :=
      (((measurable_pi_apply i).comp hξ).sub_const _).mul
        (((measurable_pi_apply j).comp hξ).sub_const _) |>.stronglyMeasurable
    rw [secondCentralMoment_apply, integral_dirac' _ ω₀ hsm, hω₀]
    simp
  refine ⟨hprob, hmem, ?_, ?_⟩
  · simpa [hint] using hκ₁
  · rw [hmom2, Matrix.le_iff, sub_zero]
    exact hSigma.smul hκ₂

end MomentsAndUncertainty

/-! ### 2.3 Piecewise-Linear Utility, Loss Function, and Worst-Case Expectation -/

section UtilityAndLoss

/-- Piecewise-linear concave utility function
$u(y) = \min_{\ell \in [L]} \{a^{(\ell)} y + b^{(\ell)}\}$ for $0 < L$. -/
def piecewiseUtility {L : ℕ} [NeZero L] (a b : Fin L → ℝ) (y : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin L ↦ a ℓ * y + b ℓ

lemma piecewiseUtility_def {L : ℕ} [NeZero L] (a b : Fin L → ℝ) (y : ℝ) :
    piecewiseUtility a b y =
      Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin L ↦ a ℓ * y + b ℓ := rfl

/-- Each affine piece upper-bounds `piecewiseUtility`. -/
theorem piecewiseUtility_le {L : ℕ} [NeZero L] (a b : Fin L → ℝ) (y : ℝ) (ℓ : Fin L) :
    piecewiseUtility a b y ≤ a ℓ * y + b ℓ :=
  Finset.inf'_le _ (Finset.mem_univ ℓ)

/-- Characterization of lower bounds on `piecewiseUtility`. -/
theorem le_piecewiseUtility_iff {L : ℕ} [NeZero L] (a b : Fin L → ℝ) (y t : ℝ) :
    t ≤ piecewiseUtility a b y ↔ ∀ ℓ : Fin L, t ≤ a ℓ * y + b ℓ := by
  rw [piecewiseUtility_def, Finset.le_inf'_iff]
  exact ⟨fun h ℓ ↦ h ℓ (Finset.mem_univ ℓ), fun h ℓ _ ↦ h ℓ⟩

/-- `piecewiseUtility a b` is concave on `ℝ`. -/
theorem concaveOn_piecewiseUtility {L : ℕ} [NeZero L] (a b : Fin L → ℝ) :
    ConcaveOn ℝ Set.univ (piecewiseUtility a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  rw [le_piecewiseUtility_iff]
  intro ℓ
  have hx : piecewiseUtility a b x ≤ a ℓ * x + b ℓ := piecewiseUtility_le a b x ℓ
  have hy : piecewiseUtility a b y ≤ a ℓ * y + b ℓ := piecewiseUtility_le a b y ℓ
  have hlin : a ℓ * (u • x + v • y) + b ℓ = u * (a ℓ * x + b ℓ) + v * (a ℓ * y + b ℓ) := by
    simp only [smul_eq_mul]
    calc a ℓ * (u * x + v * y) + b ℓ
        = u * (a ℓ * x) + v * (a ℓ * y) + 1 * b ℓ := by ring
      _ = u * (a ℓ * x) + v * (a ℓ * y) + (u + v) * b ℓ := by rw [huv]
      _ = u * (a ℓ * x + b ℓ) + v * (a ℓ * y + b ℓ) := by ring
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)

/-- Portfolio loss function $\mathcal{L}(x, \xi) = -u(\xi^\top x)$. -/
def portfolioLoss {N L : ℕ} [NeZero L] (a b : Fin L → ℝ) (x ξ : Fin N → ℝ) : ℝ :=
  -piecewiseUtility a b (ξ ⬝ᵥ x)

lemma portfolioLoss_def {N L : ℕ} [NeZero L] (a b : Fin L → ℝ) (x ξ : Fin N → ℝ) :
    portfolioLoss a b x ξ = -piecewiseUtility a b (ξ ⬝ᵥ x) := rfl

/-- Representation of `portfolioLoss` as the pointwise maximum over affine loss branches
`-a ℓ * (ξ ⬝ᵥ x) - b ℓ`. -/
theorem portfolioLoss_eq_sup' {N L : ℕ} [NeZero L] (a b : Fin L → ℝ) (x ξ : Fin N → ℝ) :
    portfolioLoss a b x ξ =
      Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin L ↦ -(a ℓ * (ξ ⬝ᵥ x)) - b ℓ := by
  rw [portfolioLoss_def, piecewiseUtility_def]
  have hneg : -Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin L ↦ a ℓ * (ξ ⬝ᵥ x) + b ℓ) =
      Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin L ↦ -(a ℓ * (ξ ⬝ᵥ x) + b ℓ) := by
    refine le_antisymm ?_ ?_
    · rw [neg_le, Finset.le_inf'_iff]
      intro ℓ hℓ
      rw [neg_le]
      exact Finset.le_sup' (fun ℓ ↦ -(a ℓ * (ξ ⬝ᵥ x) + b ℓ)) hℓ
    · rw [Finset.sup'_le_iff]
      intro ℓ hℓ
      rw [neg_le_neg_iff]
      exact Finset.inf'_le (fun ℓ ↦ a ℓ * (ξ ⬝ᵥ x) + b ℓ) hℓ
  rw [hneg]
  congr 1
  funext ℓ
  ring

/-- Each affine branch lower-bounds `portfolioLoss`. -/
theorem le_portfolioLoss {N L : ℕ} [NeZero L] (a b : Fin L → ℝ) (x ξ : Fin N → ℝ) (ℓ : Fin L) :
    -(a ℓ * (ξ ⬝ᵥ x)) - b ℓ ≤ portfolioLoss a b x ξ := by
  rw [portfolioLoss_def, le_neg]
  linarith [piecewiseUtility_le a b (ξ ⬝ᵥ x) ℓ]

/-- Upper-bound characterization of `portfolioLoss`. -/
theorem portfolioLoss_le_iff {N L : ℕ} [NeZero L] (a b : Fin L → ℝ) (x ξ : Fin N → ℝ) (t : ℝ) :
    portfolioLoss a b x ξ ≤ t ↔ ∀ ℓ : Fin L, -(a ℓ * (ξ ⬝ᵥ x)) - b ℓ ≤ t := by
  rw [portfolioLoss_eq_sup', Finset.sup'_le_iff]
  exact ⟨fun h ℓ ↦ h ℓ (Finset.mem_univ ℓ), fun h ℓ _ ↦ h ℓ⟩

/-- Continuity of `ξ ↦ portfolioLoss a b x ξ` on `Fin N → ℝ`. -/
theorem continuous_portfolioLoss {N L : ℕ} [NeZero L] (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    Continuous (portfolioLoss a b x) := by
  have haff : ∀ ℓ : Fin L, Continuous (fun ξ : Fin N → ℝ ↦ a ℓ * (ξ ⬝ᵥ x) + b ℓ) := fun ℓ ↦
    (continuous_const.mul (continuous_finsetSum _ fun n _ ↦
      (continuous_apply n).mul continuous_const)).add continuous_const
  have hinf : ∀ s : Finset (Fin L), (hs : s.Nonempty) →
      Continuous (fun ξ : Fin N → ℝ ↦ s.inf' hs fun ℓ ↦ a ℓ * (ξ ⬝ᵥ x) + b ℓ) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton ℓ =>
      have heq : (fun ξ : Fin N → ℝ ↦ ({ℓ} : Finset (Fin L)).inf' (Finset.singleton_nonempty ℓ)
          fun ℓ' ↦ a ℓ' * (ξ ⬝ᵥ x) + b ℓ') = fun ξ ↦ a ℓ * (ξ ⬝ᵥ x) + b ℓ :=
        funext fun _ ↦ Finset.inf'_singleton _
      rw [heq]
      exact haff ℓ
    | cons ℓ t hℓ hne ih =>
      have heq : (fun ξ : Fin N → ℝ ↦ (Finset.cons ℓ t hℓ).inf' (Finset.cons_nonempty hℓ)
          fun ℓ' ↦ a ℓ' * (ξ ⬝ᵥ x) + b ℓ') = fun ξ ↦ min (a ℓ * (ξ ⬝ᵥ x) + b ℓ)
            (t.inf' hne fun ℓ' ↦ a ℓ' * (ξ ⬝ᵥ x) + b ℓ') :=
        funext fun _ ↦ Finset.inf'_cons hne _
      rw [heq]
      exact (haff ℓ).min ih
  have heq : portfolioLoss a b x = fun ξ ↦
      -(Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin L ↦ a ℓ * (ξ ⬝ᵥ x) + b ℓ) := rfl
  rw [heq]
  exact (hinf Finset.univ Finset.univ_nonempty).neg

/-- Strong measurability of `ω ↦ portfolioLoss a b x (ξRV ω)`. -/
lemma stronglyMeasurable_portfolioLoss {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ}
    [NeZero L] {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    StronglyMeasurable (fun ω ↦ portfolioLoss a b x (ξRV ω)) :=
  ((continuous_portfolioLoss a b x).measurable.comp hξ).stronglyMeasurable

/-- Integrability of `portfolioLoss a b x (ξRV ω)` under any finite measure with finite second
moments (`MemLp ξRV 2 F`). -/
theorem integrable_portfolioLoss {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    {F : Measure Ω} [IsFiniteMeasure F] {ξRV : Ω → Fin N → ℝ} (hξ : MemLp ξRV 2 F)
    (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    Integrable (fun ω ↦ portfolioLoss a b x (ξRV ω)) F := by
  have hint_dot : Integrable (fun ω ↦ ξRV ω ⬝ᵥ x) F := by
    simp_rw [dotProduct]
    exact integrable_finsetSum _ fun n _ ↦ (integrable_coord_of_memLp hξ n).mul_const (x n)
  have hint_piece : ∀ ℓ : Fin L, Integrable (fun ω ↦ -(a ℓ * (ξRV ω ⬝ᵥ x)) - b ℓ) F := fun ℓ ↦
    ((hint_dot.const_mul (a ℓ)).neg).sub (integrable_const (b ℓ))
  have hmeas : AEStronglyMeasurable (fun ω ↦ portfolioLoss a b x (ξRV ω)) F :=
    (continuous_portfolioLoss a b x).comp_aestronglyMeasurable hξ.aestronglyMeasurable
  have hbound : ∀ ω : Ω, ‖portfolioLoss a b x (ξRV ω)‖ ≤
      ∑ ℓ : Fin L, ‖-(a ℓ * (ξRV ω ⬝ᵥ x)) - b ℓ‖ := by
    intro ω
    rw [Real.norm_eq_abs, abs_le]
    have hall : ∀ ℓ : Fin L, -(a ℓ * (ξRV ω ⬝ᵥ x)) - b ℓ ≤
        ∑ ℓ' : Fin L, |-(a ℓ' * (ξRV ω ⬝ᵥ x)) - b ℓ'| := fun ℓ ↦
      (le_abs_self _).trans
        (Finset.single_le_sum (fun ℓ' _ ↦ abs_nonneg (-(a ℓ' * (ξRV ω ⬝ᵥ x)) - b ℓ'))
          (Finset.mem_univ ℓ))
    have hlow : -(∑ ℓ' : Fin L, |-(a ℓ' * (ξRV ω ⬝ᵥ x)) - b ℓ'|) ≤ portfolioLoss a b x (ξRV ω) := by
      have h0 : -|-(a 0 * (ξRV ω ⬝ᵥ x)) - b 0| ≤ -(a 0 * (ξRV ω ⬝ᵥ x)) - b 0 := neg_abs_le _
      have h1 : |-(a 0 * (ξRV ω ⬝ᵥ x)) - b 0| ≤ ∑ ℓ' : Fin L, |-(a ℓ' * (ξRV ω ⬝ᵥ x)) - b ℓ'| :=
        Finset.single_le_sum (fun ℓ' _ ↦ abs_nonneg (-(a ℓ' * (ξRV ω ⬝ᵥ x)) - b ℓ'))
          (Finset.mem_univ 0)
      linarith [le_portfolioLoss a b x (ξRV ω) 0]
    refine ⟨?_, ?_⟩
    · simpa only [Real.norm_eq_abs] using hlow
    · simpa only [Real.norm_eq_abs] using (portfolioLoss_le_iff a b x (ξRV ω) _).mpr hall
  exact Integrable.mono' (integrable_finsetSum _ fun ℓ _ ↦ (hint_piece ℓ).norm) hmeas
    (ae_of_all F hbound)

/-- Worst-case expected portfolio loss `\eqref{eq:worst_case_loss}` over `momentUncertaintySet`. -/
noncomputable def worstCaseExpectedLoss {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ : ℝ) (a b : Fin L → ℝ) (x : Fin N → ℝ) : ℝ :=
  sSup ((fun F : Measure Ω ↦ ∫ ω, portfolioLoss a b x (ξRV ω) ∂F) ''
    momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂)

lemma worstCaseExpectedLoss_def {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ : ℝ) (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x =
      sSup ((fun F : Measure Ω ↦ ∫ ω, portfolioLoss a b x (ξRV ω) ∂F) ''
        momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂) := rfl

/-- Objective function `\eqref{obj}` of the distributionally robust portfolio optimization model
`\eqref{prob:card_constrained_dist_robust}`. -/
noncomputable def droPortfolioObj {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) (x : Fin N → ℝ) : ℝ :=
  (1 / (2 * γ)) * (x ⬝ᵥ x) + worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x

lemma droPortfolioObj_def {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x =
      (1 / (2 * γ)) * (x ⬝ᵥ x) + worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x := rfl

end UtilityAndLoss

end Papers.arxiv_2112_12454
