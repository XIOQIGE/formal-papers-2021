module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09747.AdvectiveTransients

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Small-$\epsilon > 0$ Continuity Transfer and Amplification Dominance

This module formalizes the small-$\epsilon > 0$ continuity transfer and $\rho_{\max} = x_{\max}$
bridge of Section 4 (Eq. (11), lines 514, 521, 530) from
Peter D. Harrington, Mark A. Lewis, and P. van den Driessche, *A Framework for Studying Transients
in Marine Metapopulations* (`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **Compact-window and large-time amplification equivalence**: for small $\epsilon > 0$,
   $\rho(t) = 1^T x(t)$ on any compact $[t_0, T] \subset (0, \infty)$ and on $[t_0, \infty)$.
2. **Exact peak identity and patch-count monotonicity**: $x_{\max} = \rho_{\max}$ and strict
   patch-count increase $x_{\max,n} < x_{\max,m}$ ($3 \le n < m$) persist for small $\epsilon > 0$.

-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Filter Matrix NormedSpace Set
open scoped Matrix Topology

/-! ### 1. Small-$\epsilon > 0$ continuity transfer and $\rho_{\max} = x_{\max}$ bridge -/

section SmallEpsilonBridge

private lemma continuous_sum_aux {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))


private lemma exp_smul_mono_of_isMetzler {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsMetzler) (hle : ∀ i j, A i j ≤ B i j) {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    NormedSpace.exp (t • A) i j ≤ NormedSpace.exp (t • B) i j := by
  obtain ⟨α, _, hAα⟩ := (Matrix.isMetzler_iff_exists_add_smul_one_nonneg A).mp hA
  let P : Matrix (Fin n) (Fin n) ℝ := t • (A + α • 1)
  let Q : Matrix (Fin n) (Fin n) ℝ := t • (B + α • 1)
  have hP0 : ∀ a c, 0 ≤ P a c := fun a c ↦ mul_nonneg ht (hAα a c)
  have hPQ : ∀ a c, P a c ≤ Q a c := fun a c ↦ mul_le_mul_of_nonneg_left
    (by simp only [Matrix.add_apply]; linarith [hle a c]) ht
  have hpow : ∀ (k : ℕ) (a c : Fin n), 0 ≤ (P ^ k) a c ∧ (P ^ k) a c ≤ (Q ^ k) a c := by
    intro k; induction k with
    | zero => exact fun a c ↦ ⟨Matrix.isEntrywiseNonneg_one a c, le_rfl⟩
    | succ k ih =>
      intro a c; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      exact ⟨Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih a l).1 (hP0 l c),
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul (ih a l).2 (hPQ l c) (hP0 l c) ((ih a l).1.trans (ih a l).2)⟩
  have hPQ_exp : NormedSpace.exp P i j ≤ NormedSpace.exp Q i j :=
    le_of_tendsto_of_tendsto (Matrix.exp_series_hasSum_exp_apply P i j).tendsto_sum_nat
      (Matrix.exp_series_hasSum_exp_apply Q i j).tendsto_sum_nat
      (Eventually.of_forall fun _ ↦ Finset.sum_le_sum fun k _ ↦ by
        rw [Rat.smul_def, Rat.smul_def]
        exact mul_le_mul_of_nonneg_left (hpow k i j).2 (by positivity))
  have hsplit : ∀ M : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp (t • M) i j =
      Real.exp (-(t * α)) * NormedSpace.exp (t • (M + α • 1)) i j := fun M ↦ by
    have heq : t • M = (-(t * α)) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • (M + α • 1) := by
      simp [smul_add, smul_smul, add_comm]
    rw [heq, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
      Matrix.exp_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [hsplit A, hsplit B]
  exact mul_le_mul_of_nonneg_left hPQ_exp (Real.exp_pos _).le

private lemma l1AmplificationEnvelope_mono_eps (n : ℕ) [NeZero n] (b d : ℝ) {b₂ ε ε' t : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) (hεε' : ε ≤ ε') (ht : 0 ≤ t) :
    l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε) t ≤
      l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε') t := by
  have : Nonempty (Fin n) := ⟨0⟩
  rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂ hε) ht,
    l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂ (hε.trans hεε')) ht]
  refine Finset.sup'_le _ _ fun j _ ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.le_sup' (fun k : Fin n ↦ ∑ i : Fin n,
      NormedSpace.exp (t • advectiveMatrix n b d b₂ ε') i k) (Finset.mem_univ j))
  refine exp_smul_mono_of_isMetzler (isMetzler_advectiveMatrix n b d hb₂ hε) (fun a c ↦ ?_) ht i j
  rw [advectiveMatrix_apply, advectiveMatrix_apply]
  split_ifs <;> linarith

private lemma continuous_colSum_advectiveMatrix (n : ℕ) (b d b₂ : ℝ) (j : Fin n) :
    Continuous (fun p : ℝ × ℝ ↦
      ∑ i : Fin n, NormedSpace.exp (p.2 • advectiveMatrix n b d b₂ p.1) i j) := by
  refine continuous_sum_aux Finset.univ fun i _ ↦ ?_
  open scoped Matrix.Norms.Operator in
  have hmat : Continuous (fun p : ℝ × ℝ ↦ p.2 • advectiveMatrix n b d b₂ p.1) := by
    refine continuous_snd.smul (continuous_matrix fun a c ↦ ?_)
    rw [funext fun p : ℝ × ℝ ↦ advectiveMatrix_apply n b d b₂ p.1 a c]
    split_ifs <;> [exact continuous_const; exact continuous_const; exact continuous_fst;
      exact continuous_const]
  open scoped Matrix.Norms.Operator in
  exact (continuous_apply_apply i j).comp (NormedSpace.exp_continuous.comp hmat)

private lemma exists_colSum_uniform_close (n : ℕ) (b d b₂ T : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ico 0 ε₀, ∀ t ∈ Set.Icc 0 T, ∀ j : Fin n,
      |(∑ i : Fin n, NormedSpace.exp (t • advectiveMatrix n b d b₂ ε) i j) -
        (∑ i : Fin n, NormedSpace.exp (t • advectiveMatrix n b d b₂ 0) i j)| < r := by
  let col (ε t : ℝ) (j : Fin n) : ℝ :=
    ∑ i : Fin n, NormedSpace.exp (t • advectiveMatrix n b d b₂ ε) i j
  let err (p : ℝ × ℝ) : ℝ := ∑ j : Fin n, |col p.1 p.2 j - col 0 p.2 j|
  have herr_cont : Continuous err :=
    continuous_sum_aux Finset.univ fun j _ ↦ ((continuous_colSum_advectiveMatrix n b d b₂ j).sub
      ((continuous_colSum_advectiveMatrix n b d b₂ j).comp
        (continuous_const.prodMk continuous_snd))).abs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1).prod
      (isCompact_Icc (a := 0) (b := T))).uniformContinuousOn_of_continuous herr_cont.continuousOn)
    r hr
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun ε ⟨hε0, hε_lt⟩ t ht j ↦ ?_⟩
  have hdist : dist (ε, t) (0, t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg hε0]
    exact hε_lt.trans_le (min_le_right 1 δ)
  have hd := hδ (ε, t) ⟨⟨hε0, hε_lt.le.trans (min_le_left 1 δ)⟩, ht⟩
    (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩ hdist
  have h0 : err (0, t) = 0 := by simp [err]
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hd
  exact (Finset.single_le_sum (f := fun k : Fin n ↦ |col ε t k - col 0 t k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans_lt hd

private lemma exists_hurwitz_majorant (n : ℕ) [NeZero n] {b d b₂ : ℝ}
    (hb₂ : 0 < b₂) (hbd : b - d < 0) :
    ∃ ε₁ T₁ M₁ : ℝ, 0 < ε₁ ∧ 0 < T₁ ∧
      (∀ t : ℝ, T₁ ≤ t → l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε₁) t ≤ 1 / 2) ∧
      (∀ t : ℝ, 0 ≤ t → l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε₁) t ≤ M₁) ∧
      (∀ δ : ℝ, 0 < δ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Icc 0 t₀,
        l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε₁) t < 1 + δ) := by
  let ε₁ : ℝ := (b - d) ^ 2 / (16 * b₂)
  have hε₁_pos : 0 < ε₁ := div_pos (sq_pos_of_ne_zero hbd.ne) (by positivity)
  have hstab₁ : (advectiveMatrix n b d b₂ ε₁).IsHurwitzStable := by
    refine isHurwitzStable_advectiveMatrix_of_lt_zero (NeZero.pos n) hb₂ hε₁_pos ?_
    have hmul : b₂ * ε₁ = ((d - b) / 4) ^ 2 := by dsimp [ε₁]; field_simp [hb₂.ne']; ring
    rw [hmul, Real.sqrt_sq (by linarith)]; linarith
  let A₁ := advectiveMatrix n b d b₂ ε₁
  let col₁ (j : Fin n) (t : ℝ) : ℝ := ∑ i : Fin n, NormedSpace.exp (t • A₁) i j
  have hcol_eq : ∀ j t, col₁ j t = ∑ i : Fin n, metapopSolution A₁ (Pi.single j 1) t i :=
    fun j t ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [metapopSolution_def, Matrix.mulVec_single_one]; rfl
  have hcol_cont : ∀ j, Continuous (col₁ j) := fun j ↦
    (continuous_colSum_advectiveMatrix n b d b₂ j).comp (continuous_const.prodMk continuous_id)
  have hcol_atTop : ∀ᶠ t : ℝ in atTop, ∀ j : Fin n, col₁ j t ≤ 1 / 2 := by
    rw [Filter.eventually_all]; intro j
    have hvec := hstab₁.tendsto_atTop_zero (hasDerivAt_metapopSolution A₁ (Pi.single j 1))
    have hlim : Tendsto (col₁ j) atTop (𝓝 0) := by
      have hfun : col₁ j = fun t ↦ ∑ i : Fin n, metapopSolution A₁ (Pi.single j 1) t i :=
        funext (hcol_eq j)
      rw [hfun]
      simpa using tendsto_finset_sum_advective Finset.univ fun i _ ↦ tendsto_pi_nhds.mp hvec i
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hcol_atTop
  let T₁ : ℝ := max 1 T₀
  have : Nonempty (Fin n) := ⟨0⟩
  have hM₁ := ((isCompact_Icc (a := (0 : ℝ)) (b := T₁)).image_of_continuousOn
    (continuous_sum_aux Finset.univ fun j _ ↦ hcol_cont j).continuousOn).bddAbove
  obtain ⟨B, hB⟩ := hM₁
  have hM₁_pos : ∀ t ∈ Set.Icc 0 T₁, l1AmplificationEnvelope A₁ t ≤ B := fun t ht ↦ by
    rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂.le hε₁_pos.le)
      ht.1]
    refine (Finset.sup'_le _ _ fun j _ ↦ Finset.single_le_sum (f := fun k ↦ col₁ k t)
      (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ (Matrix.isMetzler_iff_forall_exp_nonneg A₁).mp
        (isMetzler_advectiveMatrix n b d hb₂.le hε₁_pos.le) t ht.1 i k)
      (Finset.mem_univ j)).trans (hB ⟨t, ht, rfl⟩)
  have htail : ∀ t : ℝ, T₁ ≤ t → l1AmplificationEnvelope A₁ t ≤ 1 / 2 := fun t ht ↦ by
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left 1 T₀).trans ht)
    rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂.le hε₁_pos.le)
      ht0]
    exact Finset.sup'_le _ _ fun j _ ↦ hT₀ t ((le_max_right 1 T₀).trans ht) j
  refine ⟨ε₁, T₁, max B 1, hε₁_pos, lt_of_lt_of_le zero_lt_one (le_max_left 1 T₀), htail,
    fun t ht ↦ ?_, fun δ hδ ↦ ?_⟩
  · by_cases htT : t ≤ T₁
    · exact (hM₁_pos t ⟨ht, htT⟩).trans (le_max_left B 1)
    · exact (htail t (not_le.mp htT).le).trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans
        (le_max_right B 1))
  · have hev0 : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin n, col₁ j t < 1 + δ := by
      rw [Filter.eventually_all]; intro j
      have h0 : col₁ j 0 = 1 := by
        simp only [col₁, zero_smul, NormedSpace.exp_zero]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Matrix.one_apply_ne hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      exact ((hcol_cont j).tendsto 0).eventually (Iio_mem_nhds (by rw [h0]; linarith))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev0
    refine ⟨r / 2, half_pos hr_pos, fun t ht ↦ ?_⟩
    rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂.le hε₁_pos.le)
      ht.1, Finset.sup'_lt_iff]
    intro j _
    refine hr (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]) j

/-- **Compact-window amplification dominance for small $\epsilon > 0$ (line 514)**: for
`[NeZero n]`, `0 < b₂`, `0 < t₀`, and `T : ℝ`, there exists $\epsilon_0 > 0$ such that for all
$\epsilon \in (0, \epsilon_0)$ and $t \in [t_0, T]$,
`l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε) t = advectiveTotalPop n b d b₂ ε t`. -/
theorem exists_advective_l1AmplificationEnvelope_eq_totalPop_on_Icc (n : ℕ) [NeZero n]
    (b d : ℝ) {b₂ t₀ : ℝ} (T : ℝ) (hb₂ : 0 < b₂) (ht₀ : 0 < t₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc t₀ T,
      l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε) t =
        advectiveTotalPop n b d b₂ ε t := by
  let m : ℝ := min (Real.exp ((b - d) * t₀)) (Real.exp ((b - d) * T))
  let gap : ℝ := m * ((b₂ * t₀) ^ (n - 1) / ((n - 1).factorial : ℝ))
  have hgap_pos : 0 < gap := mul_pos (lt_min (Real.exp_pos _) (Real.exp_pos _))
    (div_pos (pow_pos (mul_pos hb₂ ht₀) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  obtain ⟨ε₀, hε₀_pos, hclose⟩ := exists_colSum_uniform_close n b d b₂ T (half_pos hgap_pos)
  refine ⟨ε₀, hε₀_pos, fun ε hε t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht₀.le.trans ht.1
  refine le_antisymm ?_ (advectiveTotalPop_le_l1AmplificationEnvelope n b d hb₂.le hε.1.le ht0)
  have : Nonempty (Fin n) := ⟨0⟩
  rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂.le hε.1.le) ht0,
    advectiveTotalPop_eq_colSum_zero]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  by_cases hj : j = 0
  · subst hj; exact le_rfl
  · have hexp_ge : m ≤ Real.exp ((b - d) * t) := by
      rcases le_total 0 (b - d) with hbd0 | hbd0
      · exact (min_le_left _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hbd0))
      · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 hbd0))
    have hpow_ge : (b₂ * t₀) ^ (n - 1) / ((n - 1).factorial : ℝ) ≤
        (b₂ * t) ^ (n - 1) / ((n - 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_pos hb₂ ht₀).le
        (mul_le_mul_of_nonneg_left ht.1 hb₂.le) _) (Nat.cast_nonneg _)
    have h1 := mul_le_mul hexp_ge hpow_ge
      (div_nonneg (pow_nonneg (mul_pos hb₂ ht₀).le _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
    have h2 := pureAdvection_colSum_zero_sub_colSum_ge n b d hb₂.le ht0 hj
    rw [advectiveTotalPop_eq_colSum_zero] at h2
    linarith [h1.trans h2, (abs_lt.mp (hclose ε ⟨hε.1.le, hε.2⟩ t ⟨ht0, ht.2⟩ j)).2,
      (abs_lt.mp (hclose ε ⟨hε.1.le, hε.2⟩ t ⟨ht0, ht.2⟩ 0)).1]

/-- **Large-time amplification equivalence for small $\epsilon > 0$ (line 514)**: whenever
`0 < b₂` and `0 < ε < b₂ * sin(π / (n + 1)) ^ 2`, there exists $t_0 > 0$ such that for all
$t \ge t_0$,
`l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε) t = advectiveTotalPop n b d b₂ ε t`. -/
theorem exists_atTop_l1AmplificationEnvelope_eq_advectiveTotalPop (n : ℕ) [NeZero n]
    (b d : ℝ) {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε)
    (hε_lt : ε < b₂ * Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 2) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε) t =
        advectiveTotalPop n b d b₂ ε t := by
  let lam := advectiveEigenvalue n b d b₂ ε
  let col (t : ℝ) (j : Fin n) : ℝ :=
    ∑ i : Fin n, NormedSpace.exp (t • advectiveMatrix n b d b₂ ε) i j
  have hcol_lim : ∀ j : Fin n, Tendsto (fun t : ℝ ↦ Real.exp (-(t * lam 0)) * col t j) atTop
      (𝓝 ((∑ i : Fin n, advectiveEigenMatrix n b₂ ε i 0) *
        (advectiveEigenMatrix n b₂ ε)⁻¹ 0 j)) := fun j ↦ by
    have hfun : (fun t : ℝ ↦ Real.exp (-(t * lam 0)) * col t j) = fun t ↦
        ∑ i : Fin n, ∑ h : Fin n, advectiveEigenMatrix n b₂ ε i h *
          Real.exp (t * (lam h - lam 0)) * (advectiveEigenMatrix n b₂ ε)⁻¹ h j := by
      funext t; dsimp only [col]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [exp_smul_advectiveMatrix n b d hb₂ hε t, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.mul_diagonal]
      have hexp : Real.exp (-(t * lam 0)) * Real.exp (t * lam h) =
          Real.exp (t * (lam h - lam 0)) := by rw [← Real.exp_add]; congr 1; ring
      linear_combination advectiveEigenMatrix n b₂ ε i h *
        (advectiveEigenMatrix n b₂ ε)⁻¹ h j * hexp
    rw [hfun]
    have hinner : ∀ (i h : Fin n), Tendsto (fun t : ℝ ↦ advectiveEigenMatrix n b₂ ε i h *
        Real.exp (t * (lam h - lam 0)) * (advectiveEigenMatrix n b₂ ε)⁻¹ h j) atTop
        (𝓝 (advectiveEigenMatrix n b₂ ε i h * (if h = 0 then 1 else 0) *
          (advectiveEigenMatrix n b₂ ε)⁻¹ h j)) := fun i h ↦ by
      by_cases hh : h = 0
      · subst hh; simp only [↓reduceIte, mul_one, sub_self, mul_zero, Real.exp_zero]
        exact tendsto_const_nhds
      · have hlt : lam h - lam 0 < 0 := sub_neg.mpr
          (strictAnti_advectiveEigenvalue n b d hb₂ hε (Fin.pos_iff_ne_zero.mpr hh))
        have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (t * (lam h - lam 0))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hlt)
        simpa only [hh, ↓reduceIte, mul_zero, zero_mul] using
          (hexp0.const_mul (advectiveEigenMatrix n b₂ ε i h)).mul_const
            ((advectiveEigenMatrix n b₂ ε)⁻¹ h j)
    have hsum := tendsto_finset_sum_advective Finset.univ fun i _ ↦
      tendsto_finset_sum_advective Finset.univ fun h _ ↦ hinner i h
    simpa [ite_mul, mul_ite, ← Finset.sum_mul] using hsum
  have hSW_pos : 0 < ∑ i : Fin n, advectiveEigenMatrix n b₂ ε i 0 := by
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
    rw [advectiveEigenMatrix_apply, advectiveEigenvector_apply]
    simpa only [Fin.val_zero, zero_add, Nat.cast_one, one_mul] using
      mul_pos (Real.rpow_pos_of_pos (div_pos hb₂ hε) _) (sin_advective_mode_pos i.2)
  let θ : ℝ := Real.pi / ((n : ℝ) + 1)
  have hsinθ_pos : 0 < Real.sin θ := by simpa [θ] using sin_advective_mode_pos (NeZero.pos n)
  let r : ℝ := (b₂ / ε) ^ ((1 : ℝ) / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hb₂ hε) _
  have hr_sq : r ^ 2 = b₂ / ε := by
    dsimp [r]; rw [sq, ← Real.rpow_add (div_pos hb₂ hε), show (1 : ℝ) / 2 + 1 / 2 = 1 by ring,
      Real.rpow_one]
  have hprod_gt : 1 < (r * Real.sin θ) ^ 2 := by
    rw [mul_pow, hr_sq, div_mul_eq_mul_div, one_lt_div hε]; exact hε_lt
  have hr_sin : r⁻¹ < Real.sin θ :=
    (inv_lt_iff_one_lt_mul₀ hr_pos).mpr (by nlinarith [mul_pos hr_pos hsinθ_pos])
  have hb₂ε_ge_one : 1 ≤ b₂ / ε := by
    have hle : Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
      dsimp [θ] at hsinθ_pos; nlinarith [Real.sin_le_one (Real.pi / ((n : ℝ) + 1)), hsinθ_pos]
    exact ((one_lt_div hε).mpr (hε_lt.trans_le (mul_le_of_le_one_right hb₂.le hle))).le
  have hWinv_lt : ∀ j : Fin n, j ≠ 0 →
      (advectiveEigenMatrix n b₂ ε)⁻¹ 0 j < (advectiveEigenMatrix n b₂ ε)⁻¹ 0 0 := fun j hj ↦ by
    have hj_pos : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj)
    rw [advectiveEigenMatrix_inv n hb₂ hε]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.dstOneMatrix_apply,
      Matrix.discreteSineMode_apply, Fin.val_zero, zero_add, one_mul]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [mul_assoc, mul_assoc]; refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hexp_ge : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / 2 := by
      have : (2 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hj_pos
      linarith
    have hrpow_ge : b₂ / ε ≤ (b₂ / ε) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb₂ε_ge_one hexp_ge
    have hinv_le : ((b₂ / ε) ^ (((j.1 + 1 : ℕ) : ℝ) / 2))⁻¹ ≤ r⁻¹ ^ 2 := by
      rw [inv_pow, hr_sq]; exact inv_anti₀ (div_pos hb₂ hε) hrpow_ge
    have hlhs : Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) *
        ((b₂ / ε) ^ (((j.1 + 1 : ℕ) : ℝ) / 2))⁻¹ ≤ r⁻¹ ^ 2 :=
      (mul_le_mul_of_nonneg_right (Real.sin_le_one _)
        (inv_nonneg.mpr (Real.rpow_pos_of_pos (div_pos hb₂ hε) _).le)).trans
          (by simpa only [one_mul] using hinv_le)
    have hrhs : r⁻¹ ^ 2 < Real.sin (((0 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) *
        ((b₂ / ε) ^ (((0 + 1 : ℕ) : ℝ) / 2))⁻¹ := by
      have harg : (((0 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) = θ := by simp [θ]
      rw [harg, show (((0 + 1 : ℕ) : ℝ) / 2) = (1 : ℝ) / 2 by norm_num,
        show ((b₂ / ε) ^ ((1 : ℝ) / 2))⁻¹ = r⁻¹ from rfl, sq, mul_comm (Real.sin θ)]
      exact mul_lt_mul_of_pos_left hr_sin (inv_pos.mpr hr_pos)
    exact hlhs.trans_lt hrhs
  have hev_all : ∀ᶠ t : ℝ in atTop, ∀ j : Fin n,
      Real.exp (-(t * lam 0)) * col t j ≤ Real.exp (-(t * lam 0)) * col t 0 := by
    rw [Filter.eventually_all]; intro j
    by_cases hj : j = 0
    · subst hj; exact Eventually.of_forall fun _ ↦ le_rfl
    · exact ((hcol_lim 0).sub (hcol_lim j)).eventually
        (Ioi_mem_nhds (sub_pos.mpr (mul_lt_mul_of_pos_left (hWinv_lt j hj) hSW_pos))) |>.mono
          fun _ ht ↦ by linarith
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨max 1 T₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 T₀), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left 1 T₀).trans ht)
  refine le_antisymm ?_ (advectiveTotalPop_le_l1AmplificationEnvelope n b d hb₂.le hε.le ht0)
  have : Nonempty (Fin n) := ⟨0⟩
  rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂.le hε.le) ht0,
    advectiveTotalPop_eq_colSum_zero]
  exact Finset.sup'_le _ _ fun j _ ↦
    le_of_mul_le_mul_left (hT₀ t ((le_max_right 1 T₀).trans ht) j) (Real.exp_pos _)

/-- Right-continuity of `advectiveMaxPop n b d b₂ ε` as $\epsilon \to 0^+$ when `0 < b₂` and
`b - d < 0`. -/
theorem tendsto_advectiveMaxPop_nhdsGE_zero (n : ℕ) [NeZero n] {b d b₂ : ℝ}
    (hb₂ : 0 < b₂) (hbd : b - d < 0) :
    Tendsto (advectiveMaxPop n b d b₂) (𝓝[≥] 0) (𝓝 (advectiveMaxPop n b d b₂ 0)) := by
  obtain ⟨ε₁, T₁, M₁, hε₁_pos, _, htail, hM₁, _⟩ := exists_hurwitz_majorant n hb₂ hbd
  have h0_stab := isHurwitzStable_advectiveMatrix_zero_eps n hb₂.le hbd
  obtain ⟨t_pk, htpk0, htpk⟩ := exists_advectiveTotalPop_eq_advectiveMaxPop h0_stab
  rw [Metric.tendsto_nhdsWithin_nhds]; intro r hr
  obtain ⟨ε₂, hε₂_pos, hclose⟩ := exists_colSum_uniform_close n b d b₂ (max T₁ t_pk) (half_pos hr)
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun ε hε0 hdist ↦ ?_⟩
  have hε_lt : ε < min ε₁ ε₂ := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hε0] at hdist
  have hε1 : ε ≤ ε₁ := hε_lt.le.trans (min_le_left ε₁ ε₂)
  have hε2 : ε < ε₂ := hε_lt.trans_le (min_le_right ε₁ ε₂)
  have hbdd_ε : BddAbove (advectiveTotalPop n b d b₂ ε '' Set.Ici 0) := ⟨M₁, by
    rintro _ ⟨t, ht, rfl⟩
    exact (advectiveTotalPop_le_l1AmplificationEnvelope n b d hb₂.le hε0 ht).trans
      ((l1AmplificationEnvelope_mono_eps n b d hb₂.le hε0 hε1 ht).trans (hM₁ t ht))⟩
  have hbdd_0 := bddAbove_advectiveTotalPop_image_Ici h0_stab
  have h1_le0 : 1 ≤ advectiveMaxPop n b d b₂ 0 :=
    le_csSup hbdd_0 ⟨0, le_rfl, advectiveTotalPop_zero n b d b₂ 0⟩
  have hlow : advectiveMaxPop n b d b₂ 0 - r / 2 < advectiveMaxPop n b d b₂ ε := by
    have hpt := hclose ε ⟨hε0, hε2⟩ t_pk ⟨htpk0, le_max_right T₁ t_pk⟩ 0
    simp only [← advectiveTotalPop_eq_colSum_zero] at hpt
    have hle : advectiveTotalPop n b d b₂ ε t_pk ≤ advectiveMaxPop n b d b₂ ε :=
      le_csSup hbdd_ε ⟨t_pk, htpk0, rfl⟩
    linarith [(abs_lt.mp hpt).1]
  have hhigh : advectiveMaxPop n b d b₂ ε ≤ advectiveMaxPop n b d b₂ 0 + r / 2 := by
    refine csSup_le ⟨1, 0, le_rfl, advectiveTotalPop_zero n b d b₂ ε⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases htT : t ≤ T₁
    · have hpt := hclose ε ⟨hε0, hε2⟩ t ⟨ht, htT.trans (le_max_left T₁ t_pk)⟩ 0
      simp only [← advectiveTotalPop_eq_colSum_zero] at hpt
      have hle : advectiveTotalPop n b d b₂ 0 t ≤ advectiveMaxPop n b d b₂ 0 :=
        le_csSup hbdd_0 ⟨t, ht, rfl⟩
      linarith [(abs_lt.mp hpt).2]
    · have hlt := (advectiveTotalPop_le_l1AmplificationEnvelope n b d hb₂.le hε0 ht).trans
        ((l1AmplificationEnvelope_mono_eps n b d hb₂.le hε0 hε1 ht).trans
          (htail t (not_le.mp htT).le))
      linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Exact peak identity $x_{\max} = \rho_{\max}$ for small $\epsilon > 0$ (line 521)**: for
`2 ≤ n` (`[NeZero n]`), `0 < b₂`, `b - d < 0`, and `0 < b - d + b₂`, there exists $\epsilon_0 > 0$
such that for all $\epsilon \in (0, \epsilon_0)$,
`advectiveMaxPop n b d b₂ ε = l1MaxAmplification (advectiveMatrix n b d b₂ ε)`. -/
theorem exists_advectiveMaxPop_eq_l1MaxAmplification {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {b d b₂ : ℝ} (hb₂ : 0 < b₂) (hbd : b - d < 0) (hfirst : 0 < b - d + b₂) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      advectiveMaxPop n b d b₂ ε = l1MaxAmplification (advectiveMatrix n b d b₂ ε) := by
  obtain ⟨ε₁, T₁, M₁, hε₁_pos, _, htail, hM₁, hsmall⟩ := exists_hurwitz_majorant n hb₂ hbd
  let M₀ : ℝ := advectiveMaxPop n b d b₂ 0
  have h1_lt : 1 < M₀ :=
    one_lt_advectiveMaxPop hn hfirst (isHurwitzStable_advectiveMatrix_zero_eps n hb₂.le hbd)
  let δ : ℝ := (M₀ - 1) / 3
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := hsmall δ (by dsimp [δ]; linarith)
  let T : ℝ := max t₀ T₁
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_advective_l1AmplificationEnvelope_eq_totalPop_on_Icc n b d
    T hb₂ ht₀_pos
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (tendsto_advectiveMaxPop_nhdsGE_zero n hb₂ hbd).eventually
      (Ioi_mem_nhds (show M₀ - δ < M₀ by dsimp [δ]; linarith))
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos), fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ ε := hε.1.le
  have hε1 : ε ≤ ε₁ := hε.2.le.trans (min_le_left _ _)
  have hε2 : ε < ε₂ := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε < ε₃ := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hM₀_sub_lt : M₀ - δ < advectiveMaxPop n b d b₂ ε := hε₃
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε3, hε0⟩
  have hbdd_amp : BddAbove (l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε) '' Set.Ici 0) :=
    ⟨M₁, by rintro _ ⟨t, ht, rfl⟩; exact
      (l1AmplificationEnvelope_mono_eps n b d hb₂.le hε0 hε1 ht).trans (hM₁ t ht)⟩
  have hbdd_pop : BddAbove (advectiveTotalPop n b d b₂ ε '' Set.Ici 0) := ⟨M₁, by
    rintro _ ⟨t, ht, rfl⟩
    exact (advectiveTotalPop_le_l1AmplificationEnvelope n b d hb₂.le hε0 ht).trans
      ((l1AmplificationEnvelope_mono_eps n b d hb₂.le hε0 hε1 ht).trans (hM₁ t ht))⟩
  have : Nonempty (Fin n) := ⟨0⟩
  rw [advectiveMaxPop_def, l1MaxAmplification_def]
  refine le_antisymm (csSup_le ⟨1, 0, le_rfl, advectiveTotalPop_zero n b d b₂ ε⟩ ?_)
    (csSup_le ⟨1, 0, le_rfl, l1AmplificationEnvelope_zero _⟩ ?_)
  · rintro _ ⟨t, ht, rfl⟩
    exact (advectiveTotalPop_le_l1AmplificationEnvelope n b d hb₂.le hε0 ht).trans
      (le_csSup hbdd_amp ⟨t, ht, rfl⟩)
  · rintro _ ⟨t, ht, rfl⟩
    by_cases ht_lo : t < t₀
    · have hlt := (l1AmplificationEnvelope_mono_eps n b d hb₂.le hε0 hε1 ht).trans_lt
        (ht₀ t ⟨ht, ht_lo.le⟩)
      rw [← advectiveMaxPop_def]
      have : 1 + δ < M₀ - δ := by dsimp [δ]; linarith
      linarith
    · by_cases ht_hi : t ≤ T
      · rw [hε₂ ε ⟨hε.1, hε2⟩ t ⟨not_lt.mp ht_lo, ht_hi⟩]
        exact le_csSup hbdd_pop ⟨t, ht, rfl⟩
      · have hlt := (l1AmplificationEnvelope_mono_eps n b d hb₂.le hε0 hε1 ht).trans
          (htail t ((le_max_right t₀ T₁).trans (not_le.mp ht_hi).le))
        rw [← advectiveMaxPop_def]
        have : (1 / 2 : ℝ) < M₀ - δ := by dsimp [δ]; linarith
        linarith

/-- **Small-$\epsilon > 0$ transient bridge and patch-count peak monotonicity (lines 514, 521,
530)**: for `3 ≤ n < m` (`[NeZero n]`, `[NeZero m]`) with `0 < b₂`, `b - d < 0`, and
`0 < b - d + b₂`, there exists $\epsilon_0 > 0$ such that for all $\epsilon \in (0, \epsilon_0)$,
`(∃ t₀ > 0, ∀ t ≥ t₀, ρ_n(t) = 1^T x_n(t))`, `x_{\max,n} = \rho_{\max,n}`,
`x_{\max,m} = \rho_{\max,m}`, and `x_{\max,n} < x_{\max,m}`. -/
theorem exists_small_eps_advectiveMaxPop_strictMono {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hnm : n < m) {b d b₂ : ℝ} (hb₂ : 0 < b₂) (hbd : b - d < 0)
    (hfirst : 0 < b - d + b₂) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε) t =
          advectiveTotalPop n b d b₂ ε t) ∧
      advectiveMaxPop n b d b₂ ε = l1MaxAmplification (advectiveMatrix n b d b₂ ε) ∧
      advectiveMaxPop m b d b₂ ε = l1MaxAmplification (advectiveMatrix m b d b₂ ε) ∧
      advectiveMaxPop n b d b₂ ε < advectiveMaxPop m b d b₂ ε := by
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_advectiveMaxPop_eq_l1MaxAmplification (by omega) hb₂ hbd
    hfirst (n := n)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_advectiveMaxPop_eq_l1MaxAmplification (by omega) hb₂ hbd
    hfirst (n := m)
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ := Metric.mem_nhdsWithin_iff.mp <|
    ((tendsto_advectiveMaxPop_nhdsGE_zero m hb₂ hbd).sub
      (tendsto_advectiveMaxPop_nhdsGE_zero n hb₂ hbd)).eventually
        (Ioi_mem_nhds (sub_pos.mpr (advectiveMaxPop_zero_eps_strictMono hnm hb₂ hbd hfirst)))
  let ε₄ : ℝ := b₂ * Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 2
  have hsin_pos : 0 < Real.sin (Real.pi / ((n : ℝ) + 1)) := by
    simpa using sin_advective_mode_pos (show 0 < n by omega)
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁_pos hε₂_pos)
    (lt_min hε₃_pos (mul_pos hb₂ (sq_pos_of_pos hsin_pos))), fun ε hε ↦ ?_⟩
  have hlt1 : ε < ε₁ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt2 : ε < ε₂ := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt3 : ε < ε₃ := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt4 : ε < ε₄ := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hstrict : advectiveMaxPop n b d b₂ ε < advectiveMaxPop m b d b₂ ε := by
    have hd : 0 < advectiveMaxPop m b d b₂ ε - advectiveMaxPop n b d b₂ ε := hε₃
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hlt3, hε.1.le⟩
    linarith
  exact ⟨exists_atTop_l1AmplificationEnvelope_eq_advectiveTotalPop n b d hb₂ hε.1 hlt4,
    hε₁ ε ⟨hε.1, hlt1⟩, hε₂ ε ⟨hε.1, hlt2⟩, hstrict⟩

end SmallEpsilonBridge

end Papers.arxiv_2103_09747
