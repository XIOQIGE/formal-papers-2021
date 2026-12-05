module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan-Qi Ma, Quan-Lin Li, Yi-Han Liu, Yan-Xia
   Chang, "Stochastic Performance Modeling for Practical Byzantine Fault Tolerance Consensus in
   Blockchain", arXiv:2107.00183 (v1), https://arxiv.org/abs/2107.00183. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00183.ModelAndGenerator

/-!
# Stability Condition, Matrix-Geometric Stationary Distribution, and Neuts' Iteration

Formalization of Section 3 Theorems 1 and 2 and the iterative rate-matrix algorithm of Fan-Qi Ma,
Quan-Lin Li, Yi-Han Liu, and Yan-Xia Chang, *Stochastic Performance Modeling for Practical
Byzantine Fault Tolerance Consensus in Blockchain* (`arXiv:2107.00183v1`).

## Main declarations

* `Papers.arxiv_2107_00183.pbftPhaseGenerator`,
  `Papers.arxiv_2107_00183.pbftPhaseStationary`,
  `Papers.arxiv_2107_00183.pbftUpwardDrift`, `Papers.arxiv_2107_00183.pbftDownwardDrift`,
  `Papers.arxiv_2107_00183.pbft_stable_iff`: Theorem 1 necessary and sufficient stability
  condition $\rho = (\lambda/\mu)\sum_{k=0}^{2f}(N - k)^{-1} < 1$, proved both via the paper's
  phase-generator stationary distribution $\theta \mathbf{A} = 0$ and mean-drift criterion
  $\theta A_0 e < \theta A_2 e$ and via the positive recurrence of the uniformized Markov kernel.
* `Papers.arxiv_2107_00183.pbftRateMatrix`, `Papers.arxiv_2107_00183.pbftStationary`,
  `Papers.arxiv_2107_00183.pbftStationaryIdleProb`,
  `Papers.arxiv_2107_00183.pbftStationaryLevelVec`,
  `Papers.arxiv_2107_00183.pbftStationaryLevelVec_eq_vecMul_pow`,
  `Papers.arxiv_2107_00183.pbftStationary_boundary_zero`,
  `Papers.arxiv_2107_00183.pbftStationary_boundary_one`,
  `Papers.arxiv_2107_00183.pbftStationary_norm_eq_one`,
  `Papers.arxiv_2107_00183.existsUnique_pbftStationary`: Theorem 2 matrix-geometric stationary
  probability vector $\pi_k = \pi_1 R^{k-1}$ ($k \ge 1$) and unique boundary equations.
* `Papers.arxiv_2107_00183.pbftRateIter`, `Papers.arxiv_2107_00183.tendsto_pbftRateIter`,
  `Papers.arxiv_2107_00183.exists_linftyOpNorm_pbftRateIter_sub_lt`: Neuts' successive-
  substitution algorithm $R_0 = 0$, $R_{n+1} = (R_n^2 A_2 + A_0)(-A_1)^{-1}$, monotone
  convergence $R_n \uparrow R$, and finite-step $\varepsilon$-stopping guarantee.

## Source correspondence

All references below are to `LiQL-PBFT-2021-0701.tex`
(`arXiv:2107.00183v1`):
* Section 3, Theorem 1 & proof (lines 413–483): `pbftPhaseGenerator`, `pbftPhaseStationary`,
  `pbftPhaseStationary_vecMul_phaseGenerator`, `pbftPhaseStationary_sum_one`,
  `pbftUpwardDrift`, `pbftDownwardDrift`, `pbftUpwardDrift_lt_downwardDrift_iff`,
  `pbft_stable_iff`.
* Section 3, Theorem 2 (lines 508–527): `pbftRateMatrix`, `pbftRateMatrix_quadratic`,
  `pbftStationary`, `pbftStationaryIdleProb`, `pbftStationaryLevelVec`,
  `pbftStationaryLevelVec_eq_vecMul_pow`, `pbftStationary_boundary_zero`,
  `pbftStationary_boundary_one`, `pbftStationary_norm_eq_one`, `existsUnique_pbftStationary`.
* Section 3, Neuts' rate-matrix iteration (lines 539–561): `pbftRateIter`,
  `pbftRateIter_zero`, `pbftRateIter_succ`, `pbftRateIter_mono`, `pbftRateIter_le_rateMatrix`,
  `tendsto_pbftRateIter`, `exists_linftyOpNorm_pbftRateIter_sub_lt`.

## Formalization Notes

None (see `README.md#formalization-notes` for Section 3 state-space and Section 4 numerical-
prose notes).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2107_00183

/-! ### Section 3, Theorem 1: Phase Generator $\mathbf{A}$, Mean Drift, and Stability -/

/-- Phase generator $\mathbf{A} = A_0 + A_1 + A_2$ of size $(2f + 1) \times (2f + 1)$ governing
the cyclic phase transitions of an active consensus package. -/
noncomputable def pbftPhaseGenerator (f : ℕ) (lam μ : ℝ) :
    Matrix (Fin (2 * f + 1)) (Fin (2 * f + 1)) ℝ :=
  pbftBlockA0 f lam + pbftBlockA1 f lam μ + pbftBlockA2 f μ

/-- For $f \ge 1$, the entries of $\mathbf{A} = A_0 + A_1 + A_2$ are independent of the arrival
rate $\lambda$. -/
lemma pbftPhaseGenerator_apply {f : ℕ} (hf : 1 ≤ f) (lam μ : ℝ) (i j : Fin (2 * f + 1)) :
    pbftPhaseGenerator f lam μ i j =
      if i = j then -(((pbftNodeCount f - i.val : ℕ) : ℝ) * μ)
      else if (i.val + 1 = j.val) ∨ (i.val + 1 = 2 * f + 1 ∧ j = 0) then
        ((pbftNodeCount f - i.val : ℕ) : ℝ) * μ
      else 0 := by
  simp only [pbftPhaseGenerator, Matrix.add_apply,
    pbftBlockA0_def, pbftBlockA1_def, pbftBlockA2_def,
    ProbabilityTheory.hypoQBDUpward_apply, ProbabilityTheory.hypoQBDIntra_apply,
    ProbabilityTheory.hypoPhaseMatrix_apply, ProbabilityTheory.hypoQBDDownward_apply,
    pbftServiceRates_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ (i.val + 1 = i.val) := by omega
    have h2 : ¬ (i.val + 1 = 2 * f + 1 ∧ i = 0) := fun h ↦ by
      rcases h with ⟨h1', h2'⟩
      subst h2'
      simp at h1'
      omega
    simp only [↓reduceIte, h2]
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, zero_add]
    by_cases hsup : i.val + 1 = j.val
    · have hnotwrap : ¬ (i.val + 1 = 2 * f + 1 ∧ j = 0) := by omega
      rw [ite_eq_left hsup, ite_eq_right (fun h ↦ absurd h hnotwrap),
        ite_eq_left (Or.inl hsup), neg_neg, add_zero]
    · by_cases hwrap : i.val + 1 = 2 * f + 1 ∧ j = 0
      · rw [ite_eq_right (fun h ↦ absurd h hsup), ite_eq_left hwrap,
          ite_eq_left (Or.inr hwrap), neg_zero, zero_add]
      · have helse : ¬ (i.val + 1 = j.val ∨ (i.val + 1 = 2 * f + 1 ∧ j = 0)) :=
          not_or.mpr ⟨hsup, hwrap⟩
        rw [ite_eq_right (fun h ↦ absurd h hsup), ite_eq_right (fun h ↦ absurd h hwrap),
          ite_eq_right (fun h ↦ absurd h helse), neg_zero, add_zero]

/-- Every row of $\mathbf{A} = A_0 + A_1 + A_2$ sums to zero: $\mathbf{A} e = 0$. -/
lemma pbftPhaseGenerator_mulVec_one (f : ℕ) (lam μ : ℝ) :
    pbftPhaseGenerator f lam μ *ᵥ (1 : Fin (2 * f + 1) → ℝ) = 0 := by
  ext m
  simp only [pbftPhaseGenerator, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
    Matrix.add_apply, Pi.zero_apply]
  have h := pbftBlockA2_add_A1_add_A0_row_sum f lam μ m
  simp only [Finset.sum_add_distrib] at h ⊢
  linarith

/-- Stationary probability vector $\theta = (\theta_0, \theta_1, \dots, \theta_{2f})$ of the
cyclic phase generator $\mathbf{A}$, with
$\theta_m = \frac{N}{N - m} \left(\sum_{k=0}^{2f} \frac{N}{N - k}\right)^{-1}$. -/
noncomputable def pbftPhaseStationary (f : ℕ) (m : Fin (2 * f + 1)) : ℝ :=
  ((pbftNodeCount f : ℝ) / ((pbftNodeCount f - m.val : ℕ) : ℝ)) /
    ∑ k ∈ Finset.range (2 * f + 1),
      (pbftNodeCount f : ℝ) / ((pbftNodeCount f - k : ℕ) : ℝ)

private lemma pbftNodeCount_sub_pos (f : ℕ) {k : ℕ} (hk : k < 2 * f + 1) :
    (0 : ℝ) < ((pbftNodeCount f - k : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega)

private lemma pbftPhaseStationary_denom_pos (f : ℕ) :
    0 < ∑ k ∈ Finset.range (2 * f + 1),
      (pbftNodeCount f : ℝ) / ((pbftNodeCount f - k : ℕ) : ℝ) := by
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hN : (0 : ℝ) < (pbftNodeCount f : ℝ) := Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega)
  exact div_pos hN (pbftNodeCount_sub_pos f (Finset.mem_range.mp hk))

/-- Normalization $\theta \cdot e = \sum_{m=0}^{2f} \theta_m = 1$. -/
theorem pbftPhaseStationary_sum_one (f : ℕ) :
    ∑ m : Fin (2 * f + 1), pbftPhaseStationary f m = 1 := by
  simp only [pbftPhaseStationary, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (pbftNodeCount f : ℝ) / ((pbftNodeCount f - k : ℕ) : ℝ))]
  exact div_self (pbftPhaseStationary_denom_pos f).ne'

/-- Componentwise positivity $\theta_m > 0$ for all $m \in \{0, \dots, 2f\}$. -/
lemma pbftPhaseStationary_pos (f : ℕ) (m : Fin (2 * f + 1)) :
    0 < pbftPhaseStationary f m := by
  rw [pbftPhaseStationary]
  have hN : (0 : ℝ) < (pbftNodeCount f : ℝ) := Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega)
  exact div_pos (div_pos hN (pbftNodeCount_sub_pos f m.isLt)) (pbftPhaseStationary_denom_pos f)

/-- Exact balance equations $-N\theta_0 + (N - 2f)\theta_{2f} = 0$ and
$(N - k)\theta_k - (N - k - 1)\theta_{k+1} = 0$ for all $0 \le k \le 2f - 1$. -/
lemma pbftPhaseStationary_recurrence (f : ℕ) :
    -((pbftNodeCount f : ℝ) * pbftPhaseStationary f 0) +
      ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * pbftPhaseStationary f (Fin.last (2 * f)) = 0 ∧
    ∀ k : Fin (2 * f),
      ((pbftNodeCount f - k.val : ℕ) : ℝ) * pbftPhaseStationary f k.castSucc -
        ((pbftNodeCount f - (k.val + 1) : ℕ) : ℝ) * pbftPhaseStationary f k.succ = 0 := by
  have hd : ∑ r ∈ Finset.range (2 * f + 1),
      (pbftNodeCount f : ℝ) / ((pbftNodeCount f - r : ℕ) : ℝ) ≠ 0 :=
    (pbftPhaseStationary_denom_pos f).ne'
  refine ⟨?_, fun k ↦ ?_⟩
  · simp only [pbftPhaseStationary, Fin.val_zero, Nat.sub_zero, Fin.val_last]
    have hN : (pbftNodeCount f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [pbftNodeCount_apply]; omega)
    have hN2f : ((pbftNodeCount f - 2 * f : ℕ) : ℝ) ≠ 0 :=
      (pbftNodeCount_sub_pos f (by omega)).ne'
    field_simp
    ring
  · simp only [pbftPhaseStationary, Fin.val_castSucc, Fin.val_succ]
    have hk0 : ((pbftNodeCount f - k.val : ℕ) : ℝ) ≠ 0 :=
      (pbftNodeCount_sub_pos f (by omega)).ne'
    have hk1 : ((pbftNodeCount f - (k.val + 1) : ℕ) : ℝ) ≠ 0 :=
      (pbftNodeCount_sub_pos f (by omega)).ne'
    field_simp
    ring

/-- Left-eigenvector balance $\theta \mathbf{A} = 0$ for the phase generator $\mathbf{A}$. -/
theorem pbftPhaseStationary_vecMul_phaseGenerator (f : ℕ) (lam μ : ℝ) :
    pbftPhaseStationary f ᵥ* pbftPhaseGenerator f lam μ = 0 := by
  obtain ⟨hwrap, hstep⟩ := pbftPhaseStationary_recurrence f
  have hA0 : ∀ j : Fin (2 * f + 1),
      (pbftPhaseStationary f ᵥ* pbftBlockA0 f lam) j = pbftPhaseStationary f j * lam := fun j ↦ by
    simp only [vecMul, dotProduct, pbftBlockA0_def, ProbabilityTheory.hypoQBDUpward_apply]
    rw [Fintype.sum_eq_single j]
    · simp
    · intro i hi; simp [hi]
  ext j
  simp only [pbftPhaseGenerator, Matrix.vecMul_add, Pi.add_apply, Pi.zero_apply, hA0]
  by_cases hj0 : j = 0
  · subst hj0
    have hA1 : (pbftPhaseStationary f ᵥ* pbftBlockA1 f lam μ) 0 =
        -(lam + ((pbftNodeCount f : ℝ) * μ)) * pbftPhaseStationary f 0 := by
      simp only [vecMul, dotProduct, pbftBlockA1_def, ProbabilityTheory.hypoQBDIntra_apply,
        ProbabilityTheory.hypoPhaseMatrix_apply, pbftServiceRates_apply]
      rw [Fintype.sum_eq_single 0]
      · simp; ring
      · intro i hi
        have h2 : i.val + 1 ≠ (0 : Fin (2 * f + 1)).val := by simp
        rw [ite_eq_right (fun h ↦ absurd h hi), ite_eq_right (fun h ↦ absurd h h2),
          neg_zero, mul_zero]
    have hA2 : (pbftPhaseStationary f ᵥ* pbftBlockA2 f μ) 0 =
        ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * pbftPhaseStationary f (Fin.last (2 * f)) * μ := by
      simp only [vecMul, dotProduct, pbftBlockA2_def, ProbabilityTheory.hypoQBDDownward_apply,
        pbftServiceRates_apply]
      rw [Fintype.sum_eq_single (Fin.last (2 * f))]
      · simp; ring
      · intro i hi
        have hne : i.val + 1 ≠ 2 * f + 1 := fun h ↦ hi (Fin.ext (by simp; omega))
        rw [ite_eq_right (fun h ↦ absurd h.1 hne), mul_zero]
    rw [hA1, hA2]
    linear_combination μ * hwrap
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
    have hA2 : (pbftPhaseStationary f ᵥ* pbftBlockA2 f μ) k.succ = 0 := by
      simp only [vecMul, dotProduct, pbftBlockA2_def, ProbabilityTheory.hypoQBDDownward_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right (fun h ↦ absurd h.2 (Fin.succ_ne_zero k)), mul_zero]
    have hA1 : (pbftPhaseStationary f ᵥ* pbftBlockA1 f lam μ) k.succ =
        ((pbftNodeCount f - k.val : ℕ) : ℝ) * pbftPhaseStationary f k.castSucc * μ -
        (lam + ((pbftNodeCount f - (k.val + 1) : ℕ) : ℝ) * μ) * pbftPhaseStationary f k.succ := by
      simp only [vecMul, dotProduct, pbftBlockA1_def, ProbabilityTheory.hypoQBDIntra_apply,
        ProbabilityTheory.hypoPhaseMatrix_apply, pbftServiceRates_apply]
      have hterm : ∀ i : Fin (2 * f + 1),
          pbftPhaseStationary f i *
            -(if i = k.succ then lam + ((pbftNodeCount f - k.succ.val : ℕ) : ℝ) * μ
              else if i.val + 1 = k.succ.val then
                -(((pbftNodeCount f - i.val : ℕ) : ℝ) * μ) else 0) =
          (if i = k.castSucc then
            ((pbftNodeCount f - k.val : ℕ) : ℝ) * pbftPhaseStationary f k.castSucc * μ
           else 0) +
          (if i = k.succ then
            -(lam + ((pbftNodeCount f - (k.val + 1) : ℕ) : ℝ) * μ) * pbftPhaseStationary f k.succ
           else 0) := by
        intro i
        by_cases his : i = k.succ
        · subst his
          simp only [↓reduceIte, k.castSucc_lt_succ.ne', Fin.val_succ, zero_add]
          ring
        · by_cases hic : i = k.castSucc
          · subst hic
            have hstep1 : k.castSucc.val + 1 = k.succ.val := by simp
            rw [ite_eq_right (fun h ↦ absurd h k.castSucc_lt_succ.ne),
              ite_eq_left hstep1, ite_eq_left rfl, ite_eq_right (fun h ↦ absurd h his),
              Fin.val_castSucc, add_zero]
            ring
          · have hne2 : i.val + 1 ≠ k.succ.val := fun h ↦ hic (Fin.ext (by simp at h ⊢; omega))
            simp only [his, hic, hne2, ↓reduceIte, neg_zero, mul_zero, add_zero]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hA1, hA2, add_zero]
    linear_combination μ * hstep k

/-- Mean upward drift rate $\theta A_0 e$ into higher queue levels. -/
noncomputable def pbftUpwardDrift (f : ℕ) (lam : ℝ) : ℝ :=
  (pbftPhaseStationary f ᵥ* pbftBlockA0 f lam) ⬝ᵥ (1 : Fin (2 * f + 1) → ℝ)

/-- Closed-form evaluation $\theta A_0 e = \lambda$. -/
theorem pbftUpwardDrift_eq (f : ℕ) (lam : ℝ) : pbftUpwardDrift f lam = lam := by
  simp only [pbftUpwardDrift, vecMul, dotProduct, pbftBlockA0_def,
    ProbabilityTheory.hypoQBDUpward_apply, Pi.one_apply, mul_one]
  have hrow : ∀ i : Fin (2 * f + 1),
      ∑ j : Fin (2 * f + 1), pbftPhaseStationary f i * (if i = j then lam else 0) =
      pbftPhaseStationary f i * lam := fun i ↦ by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj; simp [hj.symm]
  rw [Finset.sum_comm]
  simp_rw [hrow, ← Finset.sum_mul, pbftPhaseStationary_sum_one, one_mul]

/-- Mean downward drift rate $\theta A_2 e$ out of higher queue levels upon block completion. -/
noncomputable def pbftDownwardDrift (f : ℕ) (μ : ℝ) : ℝ :=
  (pbftPhaseStationary f ᵥ* pbftBlockA2 f μ) ⬝ᵥ (1 : Fin (2 * f + 1) → ℝ)

/-- Closed-form evaluation $\theta A_2 e = \theta_{2f}(N - 2f)\mu =
\frac{\mu}{\sum_{k=0}^{2f} \frac{1}{N - k}}$. -/
theorem pbftDownwardDrift_eq (f : ℕ) (μ : ℝ) :
    pbftDownwardDrift f μ =
      μ / ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ) := by
  simp only [pbftDownwardDrift, vecMul, dotProduct, pbftBlockA2_def,
    ProbabilityTheory.hypoQBDDownward_apply, pbftServiceRates_apply, Pi.one_apply, mul_one]
  rw [Finset.sum_comm]
  have hcol : ∀ i : Fin (2 * f + 1),
      ∑ j : Fin (2 * f + 1),
        pbftPhaseStationary f i *
          (if i.val + 1 = 2 * f + 1 ∧ j = 0 then ((pbftNodeCount f - i.val : ℕ) : ℝ) * μ else 0) =
      if i = Fin.last (2 * f) then
        pbftPhaseStationary f (Fin.last (2 * f)) * (((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ)
      else 0 := fun i ↦ by
    by_cases hilast : i = Fin.last (2 * f)
    · subst hilast
      rw [Fintype.sum_eq_single 0]
      · simp
      · intro j hj; simp [hj]
    · have hne : i.val + 1 ≠ 2 * f + 1 := fun h ↦ hilast (Fin.ext (by simp; omega))
      rw [ite_eq_right (fun h ↦ absurd h hilast)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [ite_eq_right (fun h ↦ absurd h.1 hne), mul_zero]
  simp_rw [hcol]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pbftPhaseStationary, Fin.val_last]
  have hN : (pbftNodeCount f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [pbftNodeCount_apply]; omega)
  have hN2f : ((pbftNodeCount f - 2 * f : ℕ) : ℝ) ≠ 0 :=
    (pbftNodeCount_sub_pos f (by omega)).ne'
  have hsum_eq : (∑ k ∈ Finset.range (2 * f + 1),
      (pbftNodeCount f : ℝ) / ((pbftNodeCount f - k : ℕ) : ℝ)) =
      (pbftNodeCount f : ℝ) *
        ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hd : ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ) ≠ 0 := by
    have hpos := pbftPhaseStationary_denom_pos f
    rw [hsum_eq] at hpos
    exact (mul_pos_iff_of_pos_left
      (Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega))).mp hpos |>.ne'
  rw [hsum_eq]
  field_simp

/-- Neuts' mean-drift inequality $\theta A_0 e < \theta A_2 e$ holds if and only if
$\rho = (\lambda/\mu) \sum_{k=0}^{2f} 1/(N - k) < 1$. -/
theorem pbftUpwardDrift_lt_downwardDrift_iff {f : ℕ} {lam μ : ℝ} (hμ : 0 < μ) :
    pbftUpwardDrift f lam < pbftDownwardDrift f μ ↔ pbftTrafficIntensity f lam μ < 1 := by
  rw [pbftUpwardDrift_eq, pbftDownwardDrift_eq, pbftTrafficIntensity_apply]
  have hsum_pos : 0 < ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ) :=
    Finset.sum_pos (fun k hk ↦ one_div_pos.mpr (pbftNodeCount_sub_pos f (Finset.mem_range.mp hk)))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [lt_div_iff₀ hsum_pos, div_mul_eq_mul_div, div_lt_one hμ]

/-- **Theorem 1 (Stability of the PBFT QBD Process)**: for $\lambda > 0$ and $\mu > 0$, the PBFT
QBD process $Q$ is ergodic / positive recurrent (equivalently: admits a stationary probability
distribution $\pi Q = 0$, $\sum_x \pi(x) = 1$; its uniformized Markov kernel is positive
recurrent; and Neuts' mean-drift inequality $\theta A_0 e < \theta A_2 e$ holds) if and only if
$\rho = \frac{\lambda}{\mu} \sum_{k=0}^{2f} \frac{1}{N - k} < 1$. -/
theorem pbft_stable_iff {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    (∃! π : PBFTState f → ℝ,
      ProbabilityTheory.IsHypoInfBalanced lam (pbftServiceRates f μ) π ∧ HasSum π 1) ↔
    pbftTrafficIntensity f lam μ < 1 := by
  rw [ProbabilityTheory.existsUnique_isHypoInfBalanced_hasSum_iff hlam
    (fun m ↦ pbftServiceRates_pos hμ f m), isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ]

/-- Equivalence between the positive recurrence of the uniformized Markov kernel of $Q$, the
mean-drift condition $\theta A_0 e < \theta A_2 e$, and $\rho < 1$. -/
theorem pbft_positiveRecurrent_iff {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (x : PBFTState f) :
    (ProbabilityTheory.hypoInfUniformKernel hlam.le
      fun m ↦ (pbftServiceRates_pos hμ f m).le).IsPositiveRecurrent x ↔
    pbftTrafficIntensity f lam μ < 1 := by
  rw [ProbabilityTheory.isPositiveRecurrent_hypoInfUniformKernel_iff hlam
    (fun m ↦ pbftServiceRates_pos hμ f m) x, isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ]

/-! ### Section 3, Theorem 2: Matrix-Geometric Stationary Probability Vector -/

/-- Rate matrix $R$ of size $(2f + 1) \times (2f + 1)$ for the PBFT QBD process, defined as the
transpose of `ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ)` so that row vectors
satisfy $\pi_k = \pi_1 R^{k-1}$ and $R^2 A_2 + R A_1 + A_0 = 0$. -/
noncomputable def pbftRateMatrix (f : ℕ) (lam μ : ℝ) :
    Matrix (Fin (2 * f + 1)) (Fin (2 * f + 1)) ℝ :=
  (ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ))ᵀ

/-- Definitional equation for `pbftRateMatrix`. -/
lemma pbftRateMatrix_def (f : ℕ) (lam μ : ℝ) :
    pbftRateMatrix f lam μ = (ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ))ᵀ := rfl

/-- Matrix quadratic equation $R^2 A_2 + R A_1 + A_0 = 0$ satisfied by `pbftRateMatrix`. -/
theorem pbftRateMatrix_quadratic {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    pbftRateMatrix f lam μ ^ 2 * pbftBlockA2 f μ +
      pbftRateMatrix f lam μ * pbftBlockA1 f lam μ + pbftBlockA0 f lam = 0 := by
  have hq := ProbabilityTheory.qbd_quadratic_hypoRateMatrix hlam
    (fun m ↦ pbftServiceRates_pos hμ f m)
  rw [pbftRateMatrix_def, pbftBlockA2_def, pbftBlockA1_def, pbftBlockA0_def, ← hq]
  abel

/-- Under $\rho < 1$, the spectral radius of $R$ satisfies $\mathrm{sp}(R) < 1$. -/
theorem realSpectralRadius_pbftRateMatrix_lt_one {f : ℕ} {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hρ : pbftTrafficIntensity f lam μ < 1) :
    (pbftRateMatrix f lam μ).realSpectralRadius < 1 := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  simpa only [pbftRateMatrix, Matrix.realSpectralRadius_transpose] using
    ProbabilityTheory.realSpectralRadius_hypoRateMatrix_lt_one hu

/-- Uniqueness of the PBFT rate matrix: any solution $S$ to $S^2 A_2 + S A_1 + A_0 = 0$ with
$\mathrm{sp}(S) < 1$ coincides with `pbftRateMatrix f lam μ`. -/
theorem eq_pbftRateMatrix_of_quadratic {f : ℕ} {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hρ : pbftTrafficIntensity f lam μ < 1)
    {S : Matrix (Fin (2 * f + 1)) (Fin (2 * f + 1)) ℝ}
    (hquad : S ^ 2 * pbftBlockA2 f μ + S * pbftBlockA1 f lam μ + pbftBlockA0 f lam = 0)
    (hsr : S.realSpectralRadius < 1) :
    S = pbftRateMatrix f lam μ := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  have hq : ProbabilityTheory.IsRateMatrix (pbftBlockA0 f lam) (pbftBlockA1 f lam μ)
      (pbftBlockA2 f μ) S := by
    rw [ProbabilityTheory.isRateMatrix_iff, ← hquad]
    abel
  exact ProbabilityTheory.eq_transpose_hypoRateMatrix_of_isRateMatrix_of_realSpectralRadius_lt_one
    hu.1 hu.2.1 hq hsr

/-- Stationary probability distribution $\pi$ on `PBFTState f`. -/
noncomputable def pbftStationary (f : ℕ) (lam μ : ℝ) : PBFTState f → ℝ :=
  ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ)

/-- Level-0 idle probability $\pi_0 = \pi_{0,0} = 1 - \rho$. -/
noncomputable def pbftStationaryIdleProb (f : ℕ) (lam μ : ℝ) : ℝ :=
  pbftStationary f lam μ none

/-- Level-$k$ ($k \ge 1$) stationary row vector $\pi_k = (\pi_{k,0}, \dots, \pi_{k,2f})$. -/
noncomputable def pbftStationaryLevelVec (f : ℕ) (lam μ : ℝ) (k : ℕ)
    (m : Fin (2 * f + 1)) : ℝ :=
  ProbabilityTheory.hypoInfLevelVec lam (pbftServiceRates f μ) k m

/-- Definitional equation for `pbftStationaryLevelVec`. -/
lemma pbftStationaryLevelVec_def (f : ℕ) (lam μ : ℝ) (k : ℕ) :
    pbftStationaryLevelVec f lam μ k =
      ProbabilityTheory.hypoInfLevelVec lam (pbftServiceRates f μ) k := rfl

/-- Evaluation $\pi_{0,0} = 1 - \rho$. -/
theorem pbftStationaryIdleProb_eq (f : ℕ) (lam μ : ℝ) :
    pbftStationaryIdleProb f lam μ = 1 - pbftTrafficIntensity f lam μ := by
  rw [pbftStationaryIdleProb, pbftStationary, ProbabilityTheory.hypoInfStationary_none,
    pbftTrafficIntensity_eq_hypoQueueUtilization f lam μ]

/-- **Theorem 2 (Matrix-Geometric Form)**: $\pi_k = \pi_1 R^{k-1}$ for all $k \ge 1$. -/
theorem pbftStationaryLevelVec_eq_vecMul_pow (f : ℕ) (lam μ : ℝ) (n : ℕ) :
    pbftStationaryLevelVec f lam μ (n + 1) =
      pbftStationaryLevelVec f lam μ 1 ᵥ* pbftRateMatrix f lam μ ^ n := by
  ext m
  have h1 := congr_fun (ProbabilityTheory.hypoInfLevelVec_succ_eq_hypoRateMatrix_pow_mulVec
    lam (pbftServiceRates f μ) n) m
  simpa only [pbftStationaryLevelVec, pbftRateMatrix, Matrix.mulVec, Matrix.vecMul, dotProduct,
    ← Matrix.transpose_pow, Matrix.transpose_apply, mul_comm] using h1

/-- **Theorem 2 (Boundary Equation 1)**: $\pi_0 B_1 + \pi_1 B_2 = 0$. -/
theorem pbftStationary_boundary_zero {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    pbftStationaryIdleProb f lam μ * pbftBlockB1 lam 0 0 +
      (pbftStationaryLevelVec f lam μ 1 ᵥ* pbftBlockB2 f μ) 0 = 0 := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  have hbal := (ProbabilityTheory.isHypoInfBalanced_iff_hypoInfBalanceResidual.mp
    (ProbabilityTheory.isHypoInfBalanced_hypoInfStationary hu)) none
  rw [ProbabilityTheory.hypoInfBalanceResidual_none, pbftServiceRates_apply] at hbal
  simp only [pbftStationaryIdleProb, pbftStationaryLevelVec, pbftStationary, pbftBlockB1_def,
    pbftBlockB2_def, Matrix.vecMul, dotProduct, ProbabilityTheory.hypoInfLevelVec_succ, Fin.last]
  have hsum : ∑ m : Fin (2 * f + 1),
      ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, m)) *
        (if m = ⟨2 * f, by omega⟩ then ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ else 0) =
      ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ)
        (some (0, ⟨2 * f, by omega⟩)) * (((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  have hlast : (⟨2 * f + 1 - 1, Nat.sub_lt (NeZero.pos (2 * f + 1)) zero_lt_one⟩ :
      Fin (2 * f + 1)) = ⟨2 * f, by omega⟩ := Fin.ext (by simp)
  rw [hlast] at hbal
  linarith

/-- **Theorem 2 (Boundary Equation 2)**: $\pi_0 B_0 + \pi_1 (A_1 + R A_2) = 0$. -/
theorem pbftStationary_boundary_one {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    pbftStationaryIdleProb f lam μ • (pbftBlockB0 f lam 0) +
      pbftStationaryLevelVec f lam μ 1 ᵥ*
        (pbftBlockA1 f lam μ + pbftRateMatrix f lam μ * pbftBlockA2 f μ) = 0 := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  have hbal := ProbabilityTheory.isHypoInfBalanced_iff_hypoInfBalanceResidual.mp
    (ProbabilityTheory.isHypoInfBalanced_hypoInfStationary hu)
  ext m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hR2 : pbftStationaryLevelVec f lam μ 1 ᵥ* pbftRateMatrix f lam μ =
      pbftStationaryLevelVec f lam μ 2 := by
    simpa only [pbftRateMatrix, pow_one] using (pbftStationaryLevelVec_eq_vecMul_pow f lam μ 1).symm
  have hassoc : (pbftStationaryLevelVec f lam μ 1 ᵥ*
      (pbftBlockA1 f lam μ + pbftRateMatrix f lam μ * pbftBlockA2 f μ)) m =
      (pbftStationaryLevelVec f lam μ 1 ᵥ* pbftBlockA1 f lam μ) m +
      (pbftStationaryLevelVec f lam μ 2 ᵥ* pbftBlockA2 f μ) m := by
    rw [Matrix.vecMul_add, Pi.add_apply, ← Matrix.vecMul_vecMul, hR2]
  rw [hassoc]
  by_cases hm0 : m = 0
  · subst hm0
    have hb := hbal (some (0, 0))
    rw [ProbabilityTheory.hypoInfBalanceResidual_some_zero] at hb
    simp only [pbftStationaryIdleProb, pbftStationaryLevelVec, pbftStationary, pbftBlockB0_def,
      pbftBlockA1_def, pbftBlockA2_def, Matrix.vecMul, dotProduct,
      ProbabilityTheory.hypoMeasureLevelVec_zero, ProbabilityTheory.hypoInfLevelVec_succ,
      ProbabilityTheory.hypoQBDIntra_apply, ProbabilityTheory.hypoPhaseMatrix_apply,
      ProbabilityTheory.hypoQBDDownward_apply, pbftServiceRates_apply] at hb ⊢
    have hA1 : ∑ i : Fin (2 * f + 1),
        ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, i)) *
          -(if i = (0 : Fin (2 * f + 1)) then
              lam + ((pbftNodeCount f - (0 : Fin (2 * f + 1)).val : ℕ) : ℝ) * μ
            else if i.val + 1 = (0 : Fin (2 * f + 1)).val then
              -(((pbftNodeCount f - i.val : ℕ) : ℝ) * μ) else 0) =
        -(lam + ((pbftNodeCount f - (0 : Fin (2 * f + 1)).val : ℕ) : ℝ) * μ) *
          ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, 0)) := by
      rw [Fintype.sum_eq_single 0]
      · simp; ring
      · intro i hi
        have h2 : i.val + 1 ≠ (0 : Fin (2 * f + 1)).val := by simp
        rw [ite_eq_right (fun h ↦ absurd h hi), ite_eq_right (fun h ↦ absurd h h2),
          neg_zero, mul_zero]
    have hA2 : ∑ i : Fin (2 * f + 1),
        ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (1, i)) *
          (if i.val + 1 = 2 * f + 1 ∧ True then
            ((pbftNodeCount f - i.val : ℕ) : ℝ) * μ else 0) =
        ((pbftNodeCount f - (2 * f + 1 - 1) : ℕ) : ℝ) * μ *
          ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ)
            (some (1, ⟨2 * f + 1 - 1, Nat.sub_lt (NeZero.pos (2 * f + 1)) zero_lt_one⟩)) := by
      let ilast : Fin (2 * f + 1) :=
        ⟨2 * f + 1 - 1, Nat.sub_lt (NeZero.pos (2 * f + 1)) zero_lt_one⟩
      rw [Fintype.sum_eq_single ilast]
      · simp [ilast]; ring
      · intro i hi
        have hne : i.val + 1 ≠ 2 * f + 1 := fun h ↦ hi (Fin.ext (by dsimp [ilast]; omega))
        rw [ite_eq_right (fun h ↦ absurd h.1 hne), mul_zero]
    rw [hA1, hA2]
    simp only [ite_true, zero_add] at hb ⊢
    linarith
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hm0
    have hb := hbal (some (0, k.succ))
    rw [ProbabilityTheory.hypoInfBalanceResidual_some_of_pos _ _ _ 0 (Nat.succ_pos k.val)] at hb
    simp only [pbftStationaryIdleProb, pbftStationaryLevelVec, pbftStationary, pbftBlockB0_def,
      pbftBlockA1_def, pbftBlockA2_def, Matrix.vecMul, dotProduct, Fin.succ_ne_zero,
      ProbabilityTheory.hypoMeasureLevelVec_zero, ProbabilityTheory.hypoInfLevelVec_succ,
      ProbabilityTheory.hypoQBDIntra_apply, ProbabilityTheory.hypoPhaseMatrix_apply,
      ProbabilityTheory.hypoQBDDownward_apply, pbftServiceRates_apply] at hb ⊢
    have hA2 : ∑ i : Fin (2 * f + 1),
        ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (1, i)) *
          (if i.val + 1 = 2 * f + 1 ∧ False then
            ((pbftNodeCount f - i.val : ℕ) : ℝ) * μ else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right (fun h ↦ h.2), mul_zero]
    have hA1 : ∑ i : Fin (2 * f + 1),
        ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, i)) *
          -(if i = k.succ then lam + ((pbftNodeCount f - k.succ.val : ℕ) : ℝ) * μ
            else if i.val + 1 = k.succ.val then
              -(((pbftNodeCount f - i.val : ℕ) : ℝ) * μ) else 0) =
        ((pbftNodeCount f - (k.succ.val - 1) : ℕ) : ℝ) * μ *
          ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, k.castSucc)) -
        (lam + ((pbftNodeCount f - k.succ.val : ℕ) : ℝ) * μ) *
          ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, k.succ)) := by
      have hsub : k.succ.val - 1 = k.val := rfl
      have hterm : ∀ i : Fin (2 * f + 1),
          ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, i)) *
            -(if i = k.succ then lam + ((pbftNodeCount f - k.succ.val : ℕ) : ℝ) * μ
              else if i.val + 1 = k.succ.val then
                -(((pbftNodeCount f - i.val : ℕ) : ℝ) * μ) else 0) =
          (if i = k.castSucc then
            ((pbftNodeCount f - k.val : ℕ) : ℝ) * μ *
              ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, k.castSucc))
           else 0) +
          (if i = k.succ then
            -(lam + ((pbftNodeCount f - k.succ.val : ℕ) : ℝ) * μ) *
              ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (0, k.succ))
           else 0) := by
        intro i
        by_cases his : i = k.succ
        · subst his
          simp only [↓reduceIte, k.castSucc_lt_succ.ne', zero_add]
          ring
        · by_cases hic : i = k.castSucc
          · subst hic
            have hstep1 : k.castSucc.val + 1 = k.succ.val := by simp
            rw [ite_eq_right (fun h ↦ absurd h k.castSucc_lt_succ.ne),
              ite_eq_left hstep1, ite_eq_left rfl, ite_eq_right (fun h ↦ absurd h his),
              Fin.val_castSucc, add_zero]
            ring
          · have hne2 : i.val + 1 ≠ k.succ.val := fun h ↦ hic (Fin.ext (by simp at h ⊢; omega))
            simp only [his, hic, hne2, ↓reduceIte, neg_zero, mul_zero, add_zero]
      rw [hsub, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hA1, hA2, add_zero]
    have hpred : (⟨k.succ.val - 1, by omega⟩ : Fin (2 * f + 1)) = k.castSucc :=
      Fin.ext (by simp)
    rw [hpred] at hb
    simp only [ite_false, mul_zero, zero_add] at hb ⊢
    linarith

/-- **Theorem 2 (Normalization)**: $\pi_0 + \pi_1 (I - R)^{-1} e = 1$. -/
theorem pbftStationary_norm_eq_one {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    pbftStationaryIdleProb f lam μ +
      (pbftStationaryLevelVec f lam μ 1 ᵥ* (1 - pbftRateMatrix f lam μ)⁻¹) ⬝ᵥ
        (1 : Fin (2 * f + 1) → ℝ) = 1 := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  change pbftStationaryIdleProb f lam μ +
    (ProbabilityTheory.hypoInfLevelVec lam (pbftServiceRates f μ) 1 ᵥ*
      (1 - (ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ))ᵀ)⁻¹) ⬝ᵥ
      (1 : Fin (2 * f + 1) → ℝ) = 1
  rw [pbftStationaryIdleProb_eq,
    ProbabilityTheory.hypoInfLevelVec_one_vecMul_inv_one_sub_dotProduct hu 1]
  simp only [Pi.one_apply, one_mul, ← ProbabilityTheory.hypoQueueUtilization_apply,
    ← pbftTrafficIntensity_eq_hypoQueueUtilization]
  ring

/-- Global balance and uniqueness of the PBFT stationary probability distribution under
$\rho < 1$. -/
theorem existsUnique_pbftStationary {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    ∃! π : PBFTState f → ℝ,
      ProbabilityTheory.IsHypoInfBalanced lam (pbftServiceRates f μ) π ∧ HasSum π 1 :=
  (pbft_stable_iff hlam hμ).mpr hρ

/-! ### Section 3: Neuts' Iterative Algorithm for the Rate Matrix $R$ -/

/-- Neuts' successive-substitution iterates $R_0 = 0$,
$R_{n+1} = (R_n^2 A_2 + A_0)(-A_1)^{-1}$ approximating `pbftRateMatrix f lam μ`. -/
noncomputable def pbftRateIter (f : ℕ) (lam μ : ℝ) (n : ℕ) :
    Matrix (Fin (2 * f + 1)) (Fin (2 * f + 1)) ℝ :=
  ProbabilityTheory.hypoRateIter lam (pbftServiceRates f μ) n

/-- Base step $R_0 = 0$. -/
lemma pbftRateIter_zero (f : ℕ) (lam μ : ℝ) : pbftRateIter f lam μ 0 = 0 := rfl

/-- Recurrence $R_{n+1} = (R_n^2 A_2 + A_0)(-A_1)^{-1}$. -/
theorem pbftRateIter_succ {f : ℕ} {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) (n : ℕ) :
    pbftRateIter f lam μ (n + 1) =
      (pbftRateIter f lam μ n ^ 2 * pbftBlockA2 f μ + pbftBlockA0 f lam) *
        (-pbftBlockA1 f lam μ)⁻¹ :=
  ProbabilityTheory.hypoRateIter_succ_eq_inv hlam (fun m ↦ pbftServiceRates_pos hμ f m) n

/-- Entrywise monotonicity $R_n \le R_{n+1}$ along Neuts' iteration. -/
theorem pbftRateIter_mono {f : ℕ} {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) (n : ℕ)
    (i j : Fin (2 * f + 1)) :
    pbftRateIter f lam μ n i j ≤ pbftRateIter f lam μ (n + 1) i j :=
  ProbabilityTheory.hypoRateIter_mono_succ hlam (fun m ↦ pbftServiceRates_pos hμ f m) n i j

/-- Entrywise upper bound $R_n \le R$ for all $n \ge 0$. -/
theorem pbftRateIter_le_rateMatrix {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (n : ℕ)
    (i j : Fin (2 * f + 1)) :
    pbftRateIter f lam μ n i j ≤ pbftRateMatrix f lam μ i j :=
  ProbabilityTheory.hypoRateIter_le_transpose_hypoRateMatrix hlam
    (fun m ↦ pbftServiceRates_pos hμ f m) n i j

/-- Monotone entrywise convergence $R_n \uparrow R$ as $n \to \infty$ when $\rho < 1$. -/
theorem tendsto_pbftRateIter {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    Tendsto (pbftRateIter f lam μ) atTop (𝓝 (pbftRateMatrix f lam μ)) := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    ProbabilityTheory.tendsto_hypoRateIter hu i j

/-- Finite-step $\varepsilon$-stopping guarantee: for every $\varepsilon > 0$ (such as
$\varepsilon = 10^{-12}$ in Section 3), there exists $n \in \mathbb{N}$ such that
$\|R_{n+1} - R_n\|_\infty < \varepsilon$. -/
theorem exists_linftyOpNorm_pbftRateIter_sub_lt {f : ℕ} {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hρ : pbftTrafficIntensity f lam μ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (pbftRateIter f lam μ (n + 1) - pbftRateIter f lam μ n).linftyOpNorm < ε := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  obtain ⟨n, _, hn⟩ := ProbabilityTheory.exists_linftyOpNorm_hypoRateIter_sub_lt hu hε
  exact ⟨n, hn⟩

end Papers.arxiv_2107_00183
