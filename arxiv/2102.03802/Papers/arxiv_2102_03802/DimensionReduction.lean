module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "Dimension Free
   Generalization Bounds for Non Linear Metric Learning", arXiv:2102.03802 (v1),
   https://arxiv.org/abs/2102.03802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03802.DudleySparseBound

import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Dimension-Reduction Approximation and Bounded-Amplification Rademacher Bound

Random coordinate-restriction approximation of $k$-dimensional bounded-amplification distance
vectors by $l$-dimensional ones (``, with repaired Hoeffding
constant $2\sqrt{2}$) and the resulting dimension-free $O(n^{-1/4})$ Rademacher complexity
bound (``,
``).

## Main declarations

- `colRestriction`, `colRestriction_mem_boundedAmplificationBall`: column selection $A \pi$ and
  invariance of $\mathcal{G}_a$.
- `exists_coordRestriction_sampleDistance_dist_le`,
  `exists_approx_boundedAmplification_sampleDistance_le`: existence of an $l$-column restriction
  approximating all $n$ pairwise distances within
  $2\sqrt{2} a^2 b^2 L^2 \sqrt{\log(4n) / l}$.
- `rademacherComplexity_approx_le`: $\ell_\infty$-approximation stability of Rademacher
  complexity.
- `rademacherComplexity_boundedAmplificationBall_le_sqrt_min_dim`,
  `rademacherComplexity_boundedAmplificationBall_le_dimRed`: ambient-dimension reduction and the
  dimension-free $O(n^{-1/4})$ Rademacher bound via random coordinate restriction.
## Source correspondence

- Section 4.2 (``, Lemma ``):
  `colRestriction`, `colRestriction_mem_boundedAmplificationBall`,
  `exists_coordRestriction_sampleDistance_dist_le`,
  `exists_approx_boundedAmplification_sampleDistance_le`.
- Section 4.2 & Appendix D (``,
  ``): `rademacherComplexity_approx_le`,
  `rademacherComplexity_boundedAmplificationBall_le_sqrt_min_dim`,
  `rademacherComplexity_boundedAmplificationBall_le_dimRed`.

## Formalization Notes

In Section 4.2 (`main.tex`, proof of Lemma ``, lines 386 and
389--400), the coordinatewise squared difference $r_j$ is bounded by
$a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$ rather than the sharp $4 a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$;
using the sharp range in Hoeffding's inequality yields the repaired constant $2\sqrt{2}$ in
`exists_coordRestriction_sampleDistance_dist_le` and
`exists_approx_boundedAmplification_sampleDistance_le`. See `README.md#formalization-notes` and
`Papers/arxiv_2102_03802/Errata.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2102_03802

private lemma univ_pi_units_expect_eq'' {n : ℕ} (d₁ d₂ : DecidableEq (Fin n))
    (f : (Fin n → ℤˣ) → ℝ) :
    (@Finset.univ (Fin n → ℤˣ) (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) d₁ _ _)).expect f =
    (@Finset.univ (Fin n → ℤˣ) (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) d₂ _ _)).expect f := by
  congr!

/-! ### Column Restriction Matrices -/

section ColumnRestriction

/-- Column-selection matrix $A \pi \in \mathbb{R}^{d \times l}$ formed by selecting columns
$\pi(0), \dots, \pi(l-1)$ of $A \in \mathbb{R}^{d \times k}$ via `Matrix.submatrix id idx`. -/
@[expose] def colRestriction {d k l : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (idx : Fin l → Fin k) :
    Matrix (Fin d) (Fin l) ℝ :=
  A.submatrix id idx

/-- Definitional expansion of `colRestriction`. -/
lemma colRestriction_def {d k l : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (idx : Fin l → Fin k) :
    colRestriction A idx = A.submatrix id idx := rfl

/-- `colRestriction A idx` is definitionally `A.submatrix id idx`. -/
theorem colRestriction_eq_submatrix {d k l : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (idx : Fin l → Fin k) : colRestriction A idx = A.submatrix id idx := rfl

@[simp, grind =]
theorem colRestriction_apply {d k l : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (idx : Fin l → Fin k)
    (i : Fin d) (j : Fin l) : colRestriction A idx i j = A i (idx j) := rfl

/-- The $j$-th column vector of `colRestriction A idx` equals `colVec A (idx j)`. -/
@[simp, grind =]
theorem colVec_colRestriction {d k l : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (idx : Fin l → Fin k)
    (j : Fin l) : colVec (colRestriction A idx) j = colVec A (idx j) := by
  ext r
  simp

/-- The Euclidean norm of column `j` of `colRestriction A idx` equals `A.colL2Norm (idx j)`. -/
@[simp]
theorem colL2Norm_colRestriction {d k l : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (idx : Fin l → Fin k)
    (j : Fin l) : (colRestriction A idx).colL2Norm j = A.colL2Norm (idx j) := by
  rw [← norm_colVec_eq_colL2Norm, colVec_colRestriction, norm_colVec_eq_colL2Norm]

/-- Selecting columns preserves membership in the bounded amplification ball $\mathcal{G}_a$. -/
theorem colRestriction_mem_boundedAmplificationBall {d k l : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : A ∈ boundedAmplificationBall d k a)
    (idx : Fin l → Fin k) : colRestriction A idx ∈ boundedAmplificationBall d l a := by
  rw [mem_boundedAmplificationBall_iff,
    (colRestriction A idx).maxColEuclideanNorm_le_iff_colL2Norm ha]
  rw [mem_boundedAmplificationBall_iff] at hA
  intro j
  rw [colL2Norm_colRestriction]
  exact (A.colL2Norm_le_maxColEuclideanNorm (idx j)).trans hA

/-- Induced distance under `colRestriction A idx` is the sample average of the squared column
discrepancies along $\pi(0), \dots, \pi(l-1)$. -/
theorem inducedDistance_colRestriction {d k l : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (idx : Fin l → Fin k) (x x' : EuclideanSpace ℝ (Fin d)) :
    inducedDistance ϕ (colRestriction A idx) x x' =
      (l : ℝ)⁻¹ * ∑ m : Fin l,
        (ϕ ⟪colVec A (idx m), x⟫ - ϕ ⟪colVec A (idx m), x'⟫) ^ 2 := by
  rw [inducedDistance_eq_sum]
  simp only [colVec_colRestriction]

end ColumnRestriction

/-! ### Uniform Coordinate-Restriction Approximation -/

section UniformApproximation

/-- Existence of a deterministic column index map $\pi : \mathrm{Fin}\,l \to \mathrm{Fin}\,k$
approximating all $n$ sample pair distances simultaneously with repaired Hoeffding constant
$2\sqrt{2}$. -/
theorem exists_coordRestriction_sampleDistance_dist_le {n d k l : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hl : 0 < l)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ}
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a : ℝ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : A ∈ boundedAmplificationBall d k a) :
    ∃ idx : Fin l → Fin k, ∀ i : Fin n,
      |inducedDistance ϕ A (rowVec X i) (rowVec X' i) -
        inducedDistance ϕ (colRestriction A idx) (rowVec X i) (rowVec X' i)| ≤
        (2 * Real.sqrt 2 * (a ^ 2 * b ^ 2 * L ^ 2) * Real.sqrt (Real.log (4 * n))) /
          Real.sqrt l := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let M : ℝ := 4 * a ^ 2 * b ^ 2 * L ^ 2
  have hM_nn : 0 ≤ M := by positivity
  let r : Fin n → Fin k → ℝ := fun i j ↦
    (ϕ ⟪colVec A j, rowVec X i⟫ - ϕ ⟪colVec A j, rowVec X' i⟫) ^ 2
  have hr_mem : ∀ (i : Fin n) (j : Fin k), r i j ∈ Set.Icc 0 M := fun i j ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    have h1 := abs_singleLayerEmbedding_apply_le hϕ0 hL hϕlip hA (hX i) j
    have h2 := abs_singleLayerEmbedding_apply_le hϕ0 hL hϕlip hA (hX' i) j
    rw [singleLayerEmbedding_apply] at h1 h2
    have hdiff : |ϕ ⟪colVec A j, rowVec X i⟫ - ϕ ⟪colVec A j, rowVec X' i⟫| ≤
        2 * (a * b * L) := (abs_sub _ _).trans (by linarith)
    dsimp only [r]
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (by dsimp [M]; ring)
  have hlog_pos : 0 < Real.log (4 * n) := by
    refine Real.log_pos ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let t₀ : ℝ := (2 * Real.sqrt 2 * (a ^ 2 * b ^ 2 * L ^ 2) * Real.sqrt (Real.log (4 * n))) /
    Real.sqrt l
  have ht₀_nn : 0 ≤ t₀ := by positivity
  by_cases hM0 : M = 0
  · refine ⟨fun _ ↦ ⟨0, hk⟩, fun i ↦ ?_⟩
    have hr0 : ∀ j : Fin k, r i j = 0 := fun j ↦ by
      have hm := hr_mem i j
      rw [hM0] at hm
      exact le_antisymm hm.2 hm.1
    have hdA : inducedDistance ϕ A (rowVec X i) (rowVec X' i) = 0 := by
      rw [inducedDistance_eq_sum]
      simp [r] at hr0
      simp [hr0]
    have hdidx : inducedDistance ϕ (colRestriction A (fun _ : Fin l ↦ ⟨0, hk⟩))
        (rowVec X i) (rowVec X' i) = 0 := by
      rw [inducedDistance_colRestriction]
      simp [r] at hr0
      simp [hr0]
    rw [hdA, hdidx, sub_zero, abs_zero]
    exact ht₀_nn
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  let P : Measure (Fin k) := Measure.uniformOfFinset (Finset.univ : Finset (Fin k))
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have : IsProbabilityMeasure P := TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  let Pl : Measure (Fin l → Fin k) := Measure.pi (fun _ : Fin l ↦ P)
  have hint_r : ∀ i : Fin n, ∫ j, r i j ∂P =
      inducedDistance ϕ A (rowVec X i) (rowVec X' i) := fun i ↦ by
    have hP_unif : P = uniformOn (Set.univ : Set (Fin k)) := by
      rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    rw [hP_unif, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
      Fintype.card_fin, inducedDistance_eq_sum]
  have hemp_r : ∀ (i : Fin n) (idx : Fin l → Fin k),
      ProbabilityTheory.empiricalExpectation idx (r i) =
        inducedDistance ϕ (colRestriction A idx) (rowVec X i) (rowVec X' i) := fun i idx ↦ by
    rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
      inducedDistance_colRestriction]
  have hexp_eq : 2 * Real.exp (-2 * (l : ℝ) * t₀ ^ 2 / (M - 0) ^ 2) = (2 * (n : ℝ))⁻¹ := by
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsqrtl : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl_pos.le
    have hsqrtlog : Real.sqrt (Real.log (4 * n)) ^ 2 = Real.log (4 * n) :=
      Real.sq_sqrt hlog_pos.le
    have harg : -2 * (l : ℝ) * t₀ ^ 2 / (M - 0) ^ 2 = -Real.log (4 * n) := by
      have ht₀_eq : t₀ = (M / Real.sqrt 2) * Real.sqrt (Real.log (4 * n)) / Real.sqrt l := by
        dsimp [t₀, M]
        have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp
        nlinarith [hsqrt2]
      rw [ht₀_eq, sub_zero, div_pow, mul_pow, div_pow, hsqrt2, hsqrtl, hsqrtlog]
      have hM_ne : M ^ 2 ≠ 0 := (sq_pos_of_pos hM_pos).ne'
      have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
    norm_num
  let bad : Fin n → Set (Fin l → Fin k) := fun i ↦
    {idx : Fin l → Fin k | t₀ ≤ |inducedDistance ϕ A (rowVec X i) (rowVec X' i) -
      inducedDistance ϕ (colRestriction A idx) (rowVec X i) (rowVec X' i)|}
  have hbad_le : ∀ i : Fin n, Pl.real (bad i) ≤ (2 * (n : ℝ))⁻¹ := fun i ↦ by
    have hhoef :=
      ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
        (P := P) hl (measurable_of_finite (r i)) hM_pos
        (ae_of_all P (hr_mem i)) ht₀_nn
    have hset_eq : bad i =
        {idx : Fin l → Fin k | t₀ ≤ |ProbabilityTheory.empiricalExpectation idx (r i) -
          ∫ j, r i j ∂P|} := by
      ext idx
      simp only [bad, Set.mem_ofPred_eq, hemp_r i idx, hint_r i, abs_sub_comm]
    rw [hset_eq]
    exact hhoef.trans_eq hexp_eq
  have hunion_lt : Pl.real (⋃ i : Fin n, bad i) < 1 := by
    calc Pl.real (⋃ i : Fin n, bad i)
        ≤ ∑ i : Fin n, Pl.real (bad i) := MeasureTheory.measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _i : Fin n, (2 * (n : ℝ))⁻¹ := Finset.sum_le_sum fun i _ ↦ hbad_le i
      _ = (n : ℝ) * (2 * (n : ℝ))⁻¹ := by simp
      _ = 1 / 2 := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
      _ < 1 := by norm_num
  have hcompl_ne : (⋃ i : Fin n, bad i)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, probReal_univ] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  obtain ⟨idx, hidx⟩ := hcompl_ne
  refine ⟨idx, fun i ↦ ?_⟩
  have hnot : idx ∉ bad i := fun hmem ↦ hidx (Set.mem_iUnion.mpr ⟨i, hmem⟩)
  exact le_of_not_ge hnot

/-- Uniform $l$-dimensional approximability of bounded-amplification sample distance vectors
(repaired constant $2\sqrt{2}$): for any $n, k, l \ge 1$ and
any $f \in \mathcal{F}_{X, X', k}(\mathcal{G}_a^k)$, there exists
$\hat{f} \in \mathcal{F}_{X, X', l}(\mathcal{G}_a^l)$ such that
$\|f - \hat{f}\|_\infty \le \frac{2\sqrt{2}\,a^2 b^2 L^2 \sqrt{\log(4n)}}{\sqrt{l}}$. -/
theorem exists_approx_boundedAmplification_sampleDistance_le {n d k l : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hl : 0 < l)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ}
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a : ℝ} (ha : 0 ≤ a)
    {f : Fin n → ℝ} (hf : f ∈ sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) :
    ∃ fhat ∈ sampleDistanceVectors X X' ϕ (boundedAmplificationBall d l a),
      ∀ i : Fin n, |f i - fhat i| ≤
        (2 * Real.sqrt 2 * (a ^ 2 * b ^ 2 * L ^ 2) * Real.sqrt (Real.log (4 * n))) /
          Real.sqrt l := by
  obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hf
  obtain ⟨idx, hidx⟩ := exists_coordRestriction_sampleDistance_dist_le
    hn hk hl X X' hX hX' hϕ0 hL hϕlip hA
  refine ⟨fun i ↦ inducedDistance ϕ (colRestriction A idx) (rowVec X i) (rowVec X' i), ?_, hidx⟩
  exact (mem_sampleDistanceVectors_iff _ _ _ _ _).mpr
    ⟨colRestriction A idx, colRestriction_mem_boundedAmplificationBall ha hA idx, rfl⟩

end UniformApproximation

/-! ### Approximation Stability and Dimension-Reduction Rademacher Bound -/

section DimensionReductionBound

/-- Uniform $\ell_\infty$-approximation stability of Rademacher complexity: if every $f \in T$ is
approximated within $t_0$ in $\ell_\infty$ by some $\hat{f} \in \hat{T}$, then
$\mathfrak{R}(T) \le \mathfrak{R}(\hat{T}) + t_0$. -/
theorem rademacherComplexity_approx_le {n : ℕ} {T T_hat : Set (Fin n → ℝ)}
    {C : ℝ} (hT_hat_bdd : ∀ g ∈ T_hat, ∀ i : Fin n, |g i| ≤ C)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (happrox : ∀ f ∈ T, ∃ fhat ∈ T_hat, ∀ i : Fin n, |f i - fhat i| ≤ t₀) :
    ProbabilityTheory.rademacherComplexity T ≤
      ProbabilityTheory.rademacherComplexity T_hat + t₀ := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · rw [ProbabilityTheory.rademacherComplexity_empty]
    have hnn : 0 ≤ ProbabilityTheory.rademacherComplexity T_hat := by
      have heq : ProbabilityTheory.rademacherComplexity T_hat =
          ProbabilityTheory.empiricalRademacherComplexity T_hat id := by
        simpa using (ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
          T_hat id).symm
      rw [heq]
      exact ProbabilityTheory.empiricalRademacherComplexity_nonneg ⟨C, hT_hat_bdd⟩
    linarith
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [ht₀]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let rad : (Fin n → ℤˣ) → (Fin n → ℝ) → ℝ :=
    fun ε v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i
  have hbdd_hat : ∀ ε : Fin n → ℤˣ, BddAbove ((fun g ↦ rad ε g) '' T_hat) := fun ε ↦ by
    refine ⟨C, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans ?_⟩
    dsimp only [rad]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ ↦ C) fun i _ ↦ ?_)) (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    · rcases Int.units_eq_one_or (ε i) with hε | hε <;> simp [hε, hT_hat_bdd g hg i]
    · simp [hn_pos.ne']
  have hpt : ∀ ε : Fin n → ℤˣ,
      sSup ((fun f ↦ rad ε f) '' T) ≤ sSup ((fun g ↦ rad ε g) '' T_hat) + t₀ := fun ε ↦ by
    refine csSup_le (hT_ne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨fhat, hfhat, hdist⟩ := happrox f hf
    have hsplit : rad ε f = rad ε fhat + rad ε (fun i ↦ f i - fhat i) := by
      dsimp only [rad]
      have hsum : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * f i) =
          (∑ i : Fin n, ((ε i : ℤ) : ℝ) * fhat i) +
          (∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f i - fhat i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum, mul_add]
    have herr : rad ε (fun i ↦ f i - fhat i) ≤ t₀ := by
      refine (le_abs_self _).trans ?_
      dsimp only [rad]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (g := fun _ ↦ t₀) fun i _ ↦ ?_)) (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
      · rcases Int.units_eq_one_or (ε i) with hε | hε
        · simp [hε, hdist i]
        · simp only [hε, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
            one_mul, abs_neg]
          exact hdist i
      · simp [hn_pos.ne']
    dsimp only
    rw [hsplit]
    exact add_le_add (le_csSup (hbdd_hat ε) (mem_image_of_mem _ hfhat)) herr
  rw [ProbabilityTheory.rademacherComplexity_def, ProbabilityTheory.rademacherComplexity_def,
    Fintype.card_fin]
  rw [univ_pi_units_expect_eq'' (Classical.decEq (Fin n)) (inferInstance : DecidableEq (Fin n)),
    univ_pi_units_expect_eq'' (Classical.decEq (Fin n)) (inferInstance : DecidableEq (Fin n))]
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin n → ℤˣ))) Finset.univ_nonempty t₀,
    ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun ε _ ↦ hpt ε

/-- Ambient-dimension-reduced bounded-amplification Rademacher complexity bound with $\sqrt{k}$
factor, replacing $d$ by $\min(d, 2n)$ via orthogonal projection onto the sample span (valid for
all $d \ge 0$). -/
theorem rademacherComplexity_boundedAmplificationBall_le_sqrt_min_dim {n d k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) ≤
      (n : ℝ)⁻¹ +
        (768 * Real.sqrt (Real.log (2 * (min d (2 * n) : ℕ) * k)) *
          (a ^ 2 * b ^ 2 * Real.sqrt k * L ^ 2) / Real.sqrt n) *
        Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hzero : ∀ g ∈ sampleDistanceVectors X X' ϕ (boundedAmplificationBall 0 k a), g = 0 := by
      rintro _ ⟨A, _, rfl⟩
      ext i
      have hx0 : rowVec X i = 0 := by ext r; exact Fin.elim0 r
      have hx'0 : rowVec X' i = 0 := by ext r; exact Fin.elim0 r
      simp [hx0, hx'0]
    have hrad0 : ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall 0 k a)) = 0 := by
      have heq : ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors X X' ϕ (boundedAmplificationBall 0 k a)) =
          ProbabilityTheory.empiricalRademacherComplexity
            (sampleDistanceVectors X X' ϕ (boundedAmplificationBall 0 k a)) id := by
        simpa using (ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
          _ id).symm
      rw [heq]
      refine le_antisymm ?_ (ProbabilityTheory.empiricalRademacherComplexity_nonneg
        ⟨0, fun g hg _ ↦ by simp [hzero g hg]⟩)
      refine (ProbabilityTheory.empiricalRademacherComplexity_mono (𝒢 := {0})
        (fun g hg ↦ mem_singleton_iff.mpr (hzero g hg))
        ⟨0, fun g hg _ ↦ by simp [mem_singleton_iff.mp hg]⟩).trans_eq ?_
      simp
    rw [hrad0]
    have hlog_nn : 0 ≤ Real.log (16 * (n : ℝ) * b ^ 2 * a ^ 2 * L ^ 2 + 2) := by
      refine Real.log_nonneg ?_
      have hnn : 0 ≤ 16 * (n : ℝ) * b ^ 2 * a ^ 2 * L ^ 2 := by positivity
      linarith
    positivity
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let a1 : ℝ := (k : ℝ) * a
  let a2 : ℝ := Real.sqrt k * a
  have ha1 : 0 ≤ a1 := mul_nonneg (Nat.cast_nonneg k) ha
  have ha2 : 0 ≤ a2 := mul_nonneg (Real.sqrt_nonneg k) ha
  have hsub : sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a) ⊆
      sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2) := by
    intro v hv
    obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hv
    exact (mem_sampleDistanceVectors_iff _ _ _ _ _).mpr
      ⟨A, boundedAmplificationBall_subset_spectralColL2L1Ball hA, rfl⟩
  have hbdd : ∀ g ∈ sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2),
      ∀ i : Fin n, |g i| ≤ 4 * b ^ 2 * a2 ^ 2 * L ^ 2 / k := by
    intro g hg i
    obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hg
    have hA_op : Matrix.spectralNorm A ≤ a2 := (mem_spectralColL2L1Ball_iff.mp hA).2
    have h1 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX i)
    have h2 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX' i)
    have hdiff : ‖singleLayerEmbedding ϕ A (rowVec X i) -
          singleLayerEmbedding ϕ A (rowVec X' i)‖ ≤ 2 * (b * a2 * L) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [abs_of_nonneg (inducedDistance_nonneg _ _ _ _), inducedDistance_def, normalizedSqDist_def]
    calc (k : ℝ)⁻¹ * ‖singleLayerEmbedding ϕ A (rowVec X i) -
          singleLayerEmbedding ϕ A (rowVec X' i)‖ ^ 2
        ≤ (k : ℝ)⁻¹ * (2 * (b * a2 * L)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
            (inv_nonneg.mpr hk_pos.le)
      _ = 4 * b ^ 2 * a2 ^ 2 * L ^ 2 / k := by ring
  have hmono : ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) ≤
      ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2)) := by
    have heq1 : ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) =
        ProbabilityTheory.empiricalRademacherComplexity
          (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) id := by
      simpa using (ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) id).symm
    have heq2 : ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2)) =
        ProbabilityTheory.empiricalRademacherComplexity
          (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2)) id := by
      simpa using (ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
        (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2)) id).symm
    rw [heq1, heq2]
    exact ProbabilityTheory.empiricalRademacherComplexity_mono hsub
      ⟨4 * b ^ 2 * a2 ^ 2 * L ^ 2 / k, hbdd⟩
  have hthm := rademacherComplexity_spectralColL2L1Ball_le_min_dim hn hd hk X X' hb hX hX'
    hϕ0 hL hϕlip ha1 ha2
  refine hmono.trans (hthm.trans_eq ?_)
  have hsqk : Real.sqrt k ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have h1 : a1 * a2 * b ^ 2 * L ^ 2 / (k * Real.sqrt n) =
      a ^ 2 * b ^ 2 * Real.sqrt k * L ^ 2 / Real.sqrt n := by
    dsimp [a1, a2]
    field_simp
  have h2 : 16 * n * b ^ 2 * a2 ^ 2 * L ^ 2 / k + 2 = 16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2 := by
    dsimp [a2]
    rw [mul_pow, hsqk]
    field_simp
  set L0 := 768 * Real.sqrt (Real.log (2 * (min d (2 * n) : ℕ) * k))
  rw [show L0 * (a1 * a2 * b ^ 2 * L ^ 2) / (k * Real.sqrt n) =
      L0 * (a1 * a2 * b ^ 2 * L ^ 2 / (k * Real.sqrt n)) by ring]
  rw [show L0 * (a ^ 2 * b ^ 2 * Real.sqrt k * L ^ 2) / Real.sqrt n =
      L0 * (a ^ 2 * b ^ 2 * Real.sqrt k * L ^ 2 / Real.sqrt n) by ring]
  rw [h1, h2]

/-- Dimension-free $O(n^{-1/4})$ Rademacher complexity bound in the bounded amplification regime,
obtained via random coordinate restriction onto $l_0 = \lceil \sqrt{n} \rceil$ columns and
subspace projection onto the sample span, completely independent of $d$ and $k$. -/
theorem rademacherComplexity_boundedAmplificationBall_le_dimRed {n d k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) ≤
      (n : ℝ)⁻¹ +
        (a ^ 2 * b ^ 2 * L ^ 2 / Real.sqrt (Real.sqrt n)) *
          (768 * Real.sqrt (2 * Real.log (8 * n ^ 2)) *
              Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2) +
            2 * Real.sqrt (2 * Real.log (4 * n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hq_pos : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hsqrt_n_pos
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_n_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn_ge1
  let l₀ : ℕ := Nat.ceil (Real.sqrt n)
  have hl₀_pos : 0 < l₀ := Nat.ceil_pos.mpr hsqrt_n_pos
  have hsqrt_le_l₀ : Real.sqrt n ≤ (l₀ : ℝ) := Nat.le_ceil (Real.sqrt n)
  have hl₀_le_two_sqrt : (l₀ : ℝ) ≤ 2 * Real.sqrt n := by
    have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg n)
    linarith
  have hl₀_le_2n : l₀ ≤ 2 * n := by
    have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg n) hn_pos.le).mp ?_
      rw [Real.sq_sqrt hn_pos.le]
      nlinarith
    have hcast : (l₀ : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  have hlog8_nn : 0 ≤ Real.log (8 * (n : ℝ) ^ 2) := by
    refine Real.log_nonneg ?_
    nlinarith
  have hlog4_nn : 0 ≤ Real.log (4 * (n : ℝ)) := by
    refine Real.log_nonneg ?_
    linarith
  have hlog16_nn : 0 ≤ Real.log (16 * (n : ℝ) * b ^ 2 * a ^ 2 * L ^ 2 + 2) := by
    refine Real.log_nonneg ?_
    have hnn : 0 ≤ 16 * (n : ℝ) * b ^ 2 * a ^ 2 * L ^ 2 := by positivity
    linarith
  have hsmall : ∀ {j : ℕ}, 0 < j → j ≤ l₀ →
      ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d j a)) ≤
        (n : ℝ)⁻¹ +
          (a ^ 2 * b ^ 2 * L ^ 2 / Real.sqrt (Real.sqrt n)) *
            (768 * Real.sqrt (2 * Real.log (8 * n ^ 2)) *
              Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2)) := by
    intro j hj hj_le
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hj_le_l₀ : (j : ℝ) ≤ (l₀ : ℝ) := Nat.cast_le.mpr hj_le
    have hj_le_2n : (j : ℝ) ≤ 2 * (n : ℝ) := by
      have : j ≤ 2 * n := hj_le.trans hl₀_le_2n
      exact_mod_cast this
    have hsqrt_ratio : Real.sqrt j / Real.sqrt n ≤ Real.sqrt 2 / Real.sqrt (Real.sqrt n) := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, div_pow, Real.sq_sqrt hj_pos.le, Real.sq_sqrt hn_pos.le,
        Real.sq_sqrt zero_le_two, Real.sq_sqrt hsqrt_n_pos.le]
      rw [div_le_div_iff₀ hn_pos hsqrt_n_pos]
      calc (j : ℝ) * Real.sqrt n
          ≤ (2 * Real.sqrt n) * Real.sqrt n :=
            mul_le_mul_of_nonneg_right (hj_le_l₀.trans hl₀_le_two_sqrt) hsqrt_n_pos.le
        _ = 2 * (Real.sqrt n * Real.sqrt n) := by ring
        _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
    have hlog_min_le : Real.log (2 * ((min d (2 * n) : ℕ) : ℝ) * j) ≤
        Real.log (8 * (n : ℝ) ^ 2) := by
      by_cases hm0 : min d (2 * n) = 0
      · simp [hm0, hlog8_nn]
      · have hm_pos : (0 : ℝ) < ((min d (2 * n) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hm_le_2n : ((min d (2 * n) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast Nat.min_le_right d (2 * n)
        refine Real.log_le_log (by positivity) ?_
        calc 2 * ((min d (2 * n) : ℕ) : ℝ) * (j : ℝ)
            ≤ 2 * (2 * (n : ℝ)) * (2 * (n : ℝ)) := by gcongr
          _ = 8 * (n : ℝ) ^ 2 := by ring
    have hsqrt_prod : Real.sqrt (Real.log (2 * ((min d (2 * n) : ℕ) : ℝ) * j)) *
        (Real.sqrt j / Real.sqrt n) ≤
        Real.sqrt (2 * Real.log (8 * (n : ℝ) ^ 2)) / Real.sqrt (Real.sqrt n) := by
      have h1 : Real.sqrt (Real.log (2 * ((min d (2 * n) : ℕ) : ℝ) * j)) *
          (Real.sqrt j / Real.sqrt n) ≤
          Real.sqrt (Real.log (8 * (n : ℝ) ^ 2)) * (Real.sqrt 2 / Real.sqrt (Real.sqrt n)) :=
        mul_le_mul (Real.sqrt_le_sqrt hlog_min_le) hsqrt_ratio (by positivity)
          (Real.sqrt_nonneg _)
      refine h1.trans_eq ?_
      rw [mul_div_assoc', ← Real.sqrt_mul hlog8_nn, mul_comm (Real.log (8 * (n : ℝ) ^ 2)) 2]
    refine (rademacherComplexity_boundedAmplificationBall_le_sqrt_min_dim
      hn hj X X' hb hX hX' hϕ0 hL hϕlip ha).trans ?_
    refine add_le_add le_rfl ?_
    have hrew1 : 768 * Real.sqrt (Real.log (2 * ((min d (2 * n) : ℕ) : ℝ) * j)) *
        (a ^ 2 * b ^ 2 * Real.sqrt j * L ^ 2) / Real.sqrt n *
        Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2) =
        (a ^ 2 * b ^ 2 * L ^ 2) *
          (768 * (Real.sqrt (Real.log (2 * ((min d (2 * n) : ℕ) : ℝ) * j)) *
            (Real.sqrt j / Real.sqrt n)) *
            Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2)) := by ring
    have hrew2 : (a ^ 2 * b ^ 2 * L ^ 2 / Real.sqrt (Real.sqrt n)) *
        (768 * Real.sqrt (2 * Real.log (8 * n ^ 2)) *
          Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2)) =
        (a ^ 2 * b ^ 2 * L ^ 2) *
          (768 * (Real.sqrt (2 * Real.log (8 * (n : ℝ) ^ 2)) / Real.sqrt (Real.sqrt n)) *
            Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2)) := by ring
    rw [hrew1, hrew2]
    gcongr
  by_cases hkl : k ≤ l₀
  · refine (hsmall hk hkl).trans ?_
    refine add_le_add le_rfl ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [show 0 ≤ 2 * Real.sqrt (2 * Real.log (4 * (n : ℝ))) by positivity]
  · let T_hat := sampleDistanceVectors X X' ϕ (boundedAmplificationBall d l₀ a)
    let t₀ : ℝ := (2 * Real.sqrt 2 * (a ^ 2 * b ^ 2 * L ^ 2) * Real.sqrt (Real.log (4 * n))) /
      Real.sqrt l₀
    have ht₀_nn : 0 ≤ t₀ := by positivity
    have hT_hat_bdd : ∀ g ∈ T_hat, ∀ i : Fin n, |g i| ≤ 4 * a ^ 2 * b ^ 2 * L ^ 2 := by
      rintro _ ⟨A, hA, rfl⟩ i
      have hbnd := inducedDistance_le_of_mem_boundedAmplificationBall
        hl₀_pos hϕ0 hL hϕlip hA (hX i) (hX' i)
      rw [abs_of_nonneg hbnd.1]
      exact hbnd.2
    have hrad_approx := rademacherComplexity_approx_le hT_hat_bdd ht₀_nn
      (fun f hf ↦ exists_approx_boundedAmplification_sampleDistance_le
        hn hk hl₀_pos X X' hX hX' hϕ0 hL hϕlip ha hf)
    have ht₀_le : t₀ ≤ (a ^ 2 * b ^ 2 * L ^ 2 / Real.sqrt (Real.sqrt n)) *
        (2 * Real.sqrt (2 * Real.log (4 * n))) := by
      have hsqrt_l₀_ge : Real.sqrt (Real.sqrt n) ≤ Real.sqrt l₀ :=
        Real.sqrt_le_sqrt hsqrt_le_l₀
      have hrew_t : t₀ = (a ^ 2 * b ^ 2 * L ^ 2) *
          (2 * Real.sqrt (2 * Real.log (4 * (n : ℝ)))) / Real.sqrt l₀ := by
        dsimp [t₀]
        rw [Real.sqrt_mul zero_le_two]
        ring
      rw [hrew_t, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hq_pos hsqrt_l₀_ge
    refine hrad_approx.trans ((add_le_add (hsmall hl₀_pos le_rfl) ht₀_le).trans_eq ?_)
    ring

end DimensionReductionBound

end Papers.arxiv_2102_03802
