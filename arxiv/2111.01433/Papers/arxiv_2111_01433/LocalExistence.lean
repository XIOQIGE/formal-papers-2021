module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01433.Defs
public import Papers.arxiv_2111_01433.LinearInhomogeneous

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.CompactConvergence
import Papers.arxiv_2111_01433.LinearHomogeneous
import Papers.arxiv_2111_01433.PowerNonlinearity
import TauCeti.Analysis.ODE.Gronwall

/-!
# Local Well-Posedness, Maximal Mild Solution, and Blow-Up Alternative

Local existence, uniqueness, maximal continuation, and the finite-time blow-up alternative for the
semilinear strongly damped wave equation `u_{tt} - Δu - (1 + t)^{-β} Δu_t = |u|^p` on `ℝⁿ`
(`n ≥ 1`, `β ∈ ℝ`, admissible `p`):

* Uniqueness of semilinear mild solutions on `[0, T]` (`IsMildSolutionOn.eqOn`).
* Shifted contraction mapping local existence on `[t₀, t₀ + δ]` with step `δ > 0` depending only on
  a norm bound on `(v₀, v₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)`.
* Maximal lifespan `T_max ∈ (0, ∞]`, canonical maximal mild solution `maximalMildSolution`, and the
  blow-up alternative (`‖u(t)‖_{H¹} + ‖u_t(t)‖_{L²} → ∞` as `t → T_max⁻` whenever `T_max < ∞`).

## Main declarations

* `Papers.arxiv_2111_01433.IsMildSolutionOn.eqOn`,
  `exists_isMildSolutionOn_of_pos`: uniqueness on `[0, T]` and local existence
  from `(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)`.
* `maximalLifespan`, `maximalMildSolution`: maximal existence
  time `T_max ∈ (0, ∞]` and canonical maximal mild solution.
* `Papers.arxiv_2111_01433.zero_lt_maximalLifespan`,
  `Papers.arxiv_2111_01433.isMildSolutionOn_maximalMildSolution`,
  `Papers.arxiv_2111_01433.isGlobalMildSolution_maximalMildSolution_of_eq_top`,
  `Papers.arxiv_2111_01433.continuousOn_maximalMildSolution`,
  `Papers.arxiv_2111_01433.contDiffOn_h1ValueL_maximalMildSolution`,
  `Papers.arxiv_2111_01433.tendsto_norm_add_vel_maximalMildSolution`,
  `Papers.arxiv_2111_01433.existsUnique_maximalMildSolution`: maximal mild solution properties,
  uniqueness, and blow-up alternative.

## Source correspondence

* Proposition `\ref{prop1}` in Subsection 3.3 of `arXiv:2111.01433v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2111_01433

/-! ### Uniqueness on compact intervals `[0, T]` -/

/-- Two semilinear mild solutions on `[0, T]` with the same initial data `(u₀, u₁)` agree on
`[0, T]`. -/
theorem IsMildSolutionOn.eqOn {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {T : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {u v : ℝ → H1Space n} (hu : IsMildSolutionOn hn β hp T u₀ u₁ u)
    (hv : IsMildSolutionOn hn β hp T u₀ u₁ v) :
    EqOn u v (Icc 0 T) := by
  have hT : 0 < T := hu.1
  have hdiff_cont : ContinuousOn (fun t ↦ ‖u t - v t‖) (Icc 0 T) := (hu.2.1.sub hv.2.1).norm
  have hIcc_cpt : IsCompact (Icc 0 T) := isCompact_Icc
  obtain ⟨Mu, hMu⟩ := hIcc_cpt.exists_bound_of_continuousOn hu.2.1
  obtain ⟨Mv, hMv⟩ := hIcc_cpt.exists_bound_of_continuousOn hv.2.1
  let M : ℝ := max (max Mu Mv) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have huM : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M := fun t ht ↦
    (hMu t ht).trans ((le_max_left Mu Mv).trans (le_max_left _ _))
  have hvM : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M := fun t ht ↦
    (hMv t ht).trans ((le_max_right Mu Mv).trans (le_max_left _ _))
  let L : ℝ := p * (gnTwoMulConst n p hn hp) ^ p * (2 * M ^ (p - 1))
  let K : ℝ := √(1 + T ^ 2) * L
  have hp1 : 1 < p := hp.one_lt
  have hpm1 : 0 ≤ p - 1 := sub_nonneg.mpr hp1.le
  have hK0 : 0 ≤ K := by
    have hp0 : 0 ≤ p := (zero_lt_one.trans hp1).le
    have hC0 : 0 ≤ gnTwoMulConst n p hn hp := (gnTwoMulConst_pos hn hp).le
    positivity
  have hgron : ∀ t ∈ Icc 0 T, ‖u t - v t‖ ≤ 0 + K * ∫ s in (0 : ℝ)..t, ‖u s - v s‖ := by
    intro t ht
    have hFu : ContinuousOn (fun s ↦ powerNonlinL2 n p hn hp (u s)) (Icc 0 T) :=
      (continuous_powerNonlinL2 hn hp).comp_continuousOn hu.2.1
    have hFv : ContinuousOn (fun s ↦ powerNonlinL2 n p hn hp (v s)) (Icc 0 T) :=
      (continuous_powerNonlinL2 hn hp).comp_continuousOn hv.2.1
    have hKu : IntervalIntegrable
        (fun s ↦ duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))) volume 0 t :=
      ((continuousOn_duhamelKernel_comp_Icc n β hFu).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hs ↦ ⟨ht, Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs)⟩)).intervalIntegrable
    have hKv : IntervalIntegrable
        (fun s ↦ duhamelKernel n β t s (powerNonlinL2 n p hn hp (v s))) volume 0 t :=
      ((continuousOn_duhamelKernel_comp_Icc n β hFv).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hs ↦ ⟨ht, Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs)⟩)).intervalIntegrable
    have hsub : u t - v t = ∫ s in (0 : ℝ)..t,
        duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s) - powerNonlinL2 n p hn hp (v s)) := by
      rw [hu.2.2.2.2.2 t ht, hv.2.2.2.2.2 t ht, inhomFlow_def, inhomFlow_def,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hKu hKv]
      refine intervalIntegral.integral_congr fun s _ ↦ ((duhamelKernel n β t s).map_sub _ _).symm
    have hdiff_int : IntervalIntegrable (fun s ↦ K * ‖u s - v s‖) volume 0 t :=
      ((hdiff_cont.mono (Icc_subset_Icc_right ht.2)).const_mul K).intervalIntegrable_of_Icc ht.1
    have hnorm_le : ‖u t - v t‖ ≤ ∫ s in (0 : ℝ)..t, K * ‖u s - v s‖ := by
      rw [hsub]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hdiff_int
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hker := norm_duhamelKernel_le n β hs.1.le hs.2
        (powerNonlinL2 n p hn hp (u s) - powerNonlinL2 n p hn hp (v s))
      have hsq : √(1 + (t - s) ^ 2) ≤ √(1 + T ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have htsT : t - s ≤ T := by linarith [ht.2, hs.1]
        have hpow : (t - s) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hts0 htsT 2
        linarith only [hpow]
      have hnl := norm_powerNonlinL2_sub_le hn hp (u s) (v s)
      have hpow : ‖u s‖ ^ (p - 1) + ‖v s‖ ^ (p - 1) ≤ 2 * M ^ (p - 1) := by
        have h1 : ‖u s‖ ^ (p - 1) ≤ M ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) (huM s hs_mem) hpm1
        have h2 : ‖v s‖ ^ (p - 1) ≤ M ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) (hvM s hs_mem) hpm1
        linarith
      have hnl' : ‖powerNonlinL2 n p hn hp (u s) - powerNonlinL2 n p hn hp (v s)‖ ≤
          L * ‖u s - v s‖ := by
        refine hnl.trans ?_
        have hC0 : 0 ≤ p * (gnTwoMulConst n p hn hp) ^ p := by
          have hp0 : 0 ≤ p := (zero_lt_one.trans hp1).le
          have hC : 0 ≤ gnTwoMulConst n p hn hp := (gnTwoMulConst_pos hn hp).le
          positivity
        have hmul := mul_le_mul_of_nonneg_left hpow hC0
        exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      calc ‖duhamelKernel n β t s
              (powerNonlinL2 n p hn hp (u s) - powerNonlinL2 n p hn hp (v s))‖
          ≤ √(1 + (t - s) ^ 2) *
              ‖powerNonlinL2 n p hn hp (u s) - powerNonlinL2 n p hn hp (v s)‖ := hker
        _ ≤ √(1 + T ^ 2) * (L * ‖u s - v s‖) :=
              mul_le_mul hsq hnl' (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = K * ‖u s - v s‖ := (mul_assoc _ _ _).symm
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    linarith [hnorm_le]
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hdiff_cont hK0 hgron
  intro t ht
  have hzero : ‖u t - v t‖ ≤ 0 := by simpa only [zero_mul] using hle t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-! ### Shifted Duhamel contraction and local existence -/

private lemma continuousOn_intervalIntegral_duhamel_Icc {n : ℕ} (β : ℝ) {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, duhamelKernel n β t s (F s)) (Icc a b) := by
  have hK := continuousOn_duhamelKernel_comp n β hF
  intro t₀ ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hbox_cpt : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hbox_cpt.exists_bound_of_continuousOn hK
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ p ∈ Icc a b ×ˢ Icc a b, ‖duhamelKernel n β p.1 p.2 (F p.2)‖ ≤ M :=
    fun p hp ↦ (hM₀ p hp).trans (le_trans (le_max_left _ _) (by linarith))
  let η : ℝ := ε / (2 * ((b - a) + 1))
  have hη_pos : 0 < η := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  have huc := hbox_cpt.uniformContinuousOn_of_continuous hK
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁_pos (by positivity), fun t ht hdist ↦ ?_⟩
  have hdist1 : dist t t₀ < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist2 : dist t t₀ < ε / (2 * M) := hdist.trans_le (min_le_right _ _)
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hint_slice : ∀ τ u v, τ ∈ Icc a b → u ∈ Icc a b → v ∈ Icc a b →
      IntervalIntegrable (fun s ↦ duhamelKernel n β τ s (F s)) volume u v :=
    fun τ u v hτ hu hv ↦
      ((hK.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hτ, hs⟩).mono
        (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hi0 := hint_slice t a t₀ ht ha_mem ht₀
  have hi1 := hint_slice t t₀ t ht ht₀ ht
  have hi_t₀ := hint_slice t₀ a t₀ ht₀ ha_mem ht₀
  have hsplit : (∫ s in a..t, duhamelKernel n β t s (F s)) -
        ∫ s in a..t₀, duhamelKernel n β t₀ s (F s) =
      (∫ s in a..t₀, duhamelKernel n β t s (F s) - duhamelKernel n β t₀ s (F s)) +
        ∫ s in t₀..t, duhamelKernel n β t s (F s) := by
    have hadj : ∫ s in a..t, duhamelKernel n β t s (F s) =
        (∫ s in a..t₀, duhamelKernel n β t s (F s)) +
          ∫ s in t₀..t, duhamelKernel n β t s (F s) :=
      (intervalIntegral.integral_add_adjacent_intervals hi0 hi1).symm
    have hsub : (∫ s in a..t₀, duhamelKernel n β t s (F s)) -
        ∫ s in a..t₀, duhamelKernel n β t₀ s (F s) =
        ∫ s in a..t₀, duhamelKernel n β t s (F s) - duhamelKernel n β t₀ s (F s) :=
      (intervalIntegral.integral_sub hi0 hi_t₀).symm
    exact (congrArg (· - ∫ s in a..t₀, duhamelKernel n β t₀ s (F s)) hadj).trans
      ((add_sub_right_comm _ _ _).trans (congrArg (· + _) hsub))
  have hterm1 :
      ‖∫ s in a..t₀, duhamelKernel n β t s (F s) - duhamelKernel n β t₀ s (F s)‖ < ε / 2 := by
    have hle0 :
        ‖∫ s in a..t₀, duhamelKernel n β t s (F s) - duhamelKernel n β t₀ s (F s)‖ ≤
          η * |t₀ - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_mem : s ∈ Icc a b := uIcc_subset_Icc ha_mem ht₀ (uIoc_subset_uIcc hs)
      have hpd : dist (t, s) (t₀, s) < δ₁ := by
        simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist1
      simpa only [dist_eq_norm] using (hδ₁ (t, s) ⟨ht, hs_mem⟩ (t₀, s) ⟨ht₀, hs_mem⟩ hpd).le
    have hle1 : |t₀ - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht₀.1)]
      linarith [ht₀.2]
    have hba1 : (b - a) + 1 ≠ 0 := by linarith [sub_nonneg.mpr hab]
    calc ‖∫ s in a..t₀, duhamelKernel n β t s (F s) - duhamelKernel n β t₀ s (F s)‖
        ≤ η * |t₀ - a| := hle0
      _ ≤ η * (b - a) := mul_le_mul_of_nonneg_left hle1 hη_pos.le
      _ < η * ((b - a) + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
      _ = ε / 2 := by dsimp only [η]; field_simp [hba1]
  have hterm2 : ‖∫ s in t₀..t, duhamelKernel n β t s (F s)‖ < ε / 2 := by
    have hle2 : ‖∫ s in t₀..t, duhamelKernel n β t s (F s)‖ ≤ M * |t - t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      exact hM_bound (t, s) ⟨ht, uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hs)⟩
    calc ‖∫ s in t₀..t, duhamelKernel n β t s (F s)‖ ≤ M * |t - t₀| := hle2
      _ = M * dist t t₀ := by rw [Real.dist_eq]
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdist2 hM_pos
      _ = ε / 2 := by field_simp
  exact (dist_eq_norm _ _).trans_lt
    ((congrArg norm hsplit).trans_lt
      (((norm_add_le _ _).trans_lt (add_lt_add hterm1 hterm2)).trans_eq (add_halves ε)))

private lemma norm_homFlow_le_three_mul {n : ℕ} (β : ℝ) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t)
    (ht : t ≤ t₀ + 1) (v₀ : H1Space n) (v₁ : L2Space n) :
    ‖homFlow n β t t₀ (v₀, v₁)‖ ≤ 3 * (‖v₀‖ + ‖v₁‖) := by
  have h1 : ‖h1GradL n (homFlow n β t t₀ (v₀, v₁))‖ ^ 2 ≤ ‖v₁‖ ^ 2 + ‖h1GradL n v₀‖ ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((norm_sq_homVel_add_norm_sq_h1GradL_le n β ht₀ ht₀t (v₀, v₁)).trans_eq rfl)
  have hgrad : ‖h1GradL n (homFlow n β t t₀ (v₀, v₁))‖ ≤ ‖v₀‖ + ‖v₁‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hg : ‖h1GradL n v₀‖ ≤ ‖v₀‖ := norm_h1GradL_le v₀
    have hg2 : ‖h1GradL n v₀‖ ^ 2 ≤ ‖v₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
    nlinarith [norm_nonneg v₀, norm_nonneg v₁]
  have hval : ‖h1ValueL n (homFlow n β t t₀ (v₀, v₁))‖ ≤ 2 * ‖v₀‖ + ‖v₁‖ := by
    have hv := norm_h1ValueL_homFlow_le n β ht₀ ht₀t (v₀, v₁)
    have hval0 : ‖h1ValueL n ((v₀, v₁) : H1Space n × L2Space n).1‖ ≤ ‖v₀‖ :=
      norm_h1ValueL_le v₀
    have hrt : √(‖((v₀, v₁) : H1Space n × L2Space n).2‖ ^ 2 +
        ‖h1GradL n ((v₀, v₁) : H1Space n × L2Space n).1‖ ^ 2) ≤ ‖v₀‖ + ‖v₁‖ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hg : ‖h1GradL n v₀‖ ≤ ‖v₀‖ := norm_h1GradL_le v₀
      have hg2 : ‖h1GradL n v₀‖ ^ 2 ≤ ‖v₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
      have hsq1 : ‖((v₀, v₁) : H1Space n × L2Space n).2‖ ^ 2 = ‖v₁‖ ^ 2 := rfl
      have hsq2 : ‖h1GradL n ((v₀, v₁) : H1Space n × L2Space n).1‖ ^ 2 = ‖h1GradL n v₀‖ ^ 2 := rfl
      rw [hsq1, hsq2]
      nlinarith [norm_nonneg v₀, norm_nonneg v₁]
    have hmul : (t - t₀) * √(‖((v₀, v₁) : H1Space n × L2Space n).2‖ ^ 2 +
        ‖h1GradL n ((v₀, v₁) : H1Space n × L2Space n).1‖ ^ 2) ≤ 1 * (‖v₀‖ + ‖v₁‖) :=
      mul_le_mul (by linarith) hrt (Real.sqrt_nonneg _) (by positivity)
    linarith only [hv, hval0, hmul]
  have hsum := norm_le_norm_h1ValueL_add_norm_h1GradL (homFlow n β t t₀ (v₀, v₁))
  have h12 : ‖h1ValueL n (homFlow n β t t₀ (v₀, v₁))‖ +
      ‖h1GradL n (homFlow n β t t₀ (v₀, v₁))‖ ≤ (2 * ‖v₀‖ + ‖v₁‖) + (‖v₀‖ + ‖v₁‖) :=
    add_le_add hval hgrad
  have h3 : (2 * ‖v₀‖ + ‖v₁‖) + (‖v₀‖ + ‖v₁‖) ≤ 3 * (‖v₀‖ + ‖v₁‖) := by
    linarith [norm_nonneg v₀, norm_nonneg v₁]
  exact hsum.trans (h12.trans h3)

private noncomputable def localStep (n : ℕ) (p : ℝ) (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (M : ℝ) : ℝ :=
  let R : ℝ := 6 * max M 0 + 2
  let C : ℝ := gnTwoMulConst n p hn hp
  min 1 (min (R / (2 * (√2 * (C ^ p * R ^ p) + 1)))
    (1 / (2 * (√2 * (p * C ^ p * (2 * R ^ (p - 1))) + 1))))

private lemma localStep_pos {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (M : ℝ) : 0 < localStep n p hn hp M := by
  dsimp only [localStep]
  have hp0 : 0 < p := zero_lt_one.trans hp.one_lt
  have hC : 0 ≤ gnTwoMulConst n p hn hp := (gnTwoMulConst_pos hn hp).le
  have hR : 0 < 6 * max M 0 + 2 := by positivity
  positivity

private lemma localStep_le_one {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (M : ℝ) : localStep n p hn hp M ≤ 1 :=
  min_le_left _ _

private lemma localStep_mul_nonlin_le {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    {M : ℝ} (hM : 0 ≤ M) :
    localStep n p hn hp M * (√2 * (gnTwoMulConst n p hn hp ^ p * (6 * M + 2) ^ p)) ≤
      (6 * M + 2) / 2 := by
  let R : ℝ := 6 * M + 2
  let C : ℝ := gnTwoMulConst n p hn hp
  have hR_eq : 6 * max M 0 + 2 = R := by rw [max_eq_left hM]
  have hR_pos : 0 < R := by positivity
  have hC0 : 0 ≤ C := (gnTwoMulConst_pos hn hp).le
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp.one_lt).le
  have hstep : localStep n p hn hp M ≤ R / (2 * (√2 * (C ^ p * R ^ p) + 1)) := by
    dsimp only [localStep]
    rw [hR_eq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hdenom : 0 < √2 * (C ^ p * R ^ p) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ √2 * (C ^ p * R ^ p))
  refine hmul.trans ?_
  calc R / (2 * (√2 * (C ^ p * R ^ p) + 1)) * (√2 * (C ^ p * R ^ p))
      ≤ R / (2 * (√2 * (C ^ p * R ^ p) + 1)) * (√2 * (C ^ p * R ^ p) + 1) := by
        gcongr
        linarith
    _ = R / 2 := by
        have hne : √2 * (C ^ p * R ^ p) + 1 ≠ 0 := hdenom.ne'
        field_simp

private lemma localStep_mul_lip_le {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    {M : ℝ} (hM : 0 ≤ M) :
    localStep n p hn hp M *
        (√2 * (p * gnTwoMulConst n p hn hp ^ p * (2 * (6 * M + 2) ^ (p - 1)))) ≤ 1 / 2 := by
  let R : ℝ := 6 * M + 2
  let C : ℝ := gnTwoMulConst n p hn hp
  have hR_eq : 6 * max M 0 + 2 = R := by rw [max_eq_left hM]
  have hR_pos : 0 < R := by positivity
  have hC0 : 0 ≤ C := (gnTwoMulConst_pos hn hp).le
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp.one_lt).le
  have hstep : localStep n p hn hp M ≤ 1 / (2 * (√2 * (p * C ^ p * (2 * R ^ (p - 1))) + 1)) := by
    dsimp only [localStep]
    rw [hR_eq]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hA0 : 0 ≤ √2 * (p * C ^ p * (2 * R ^ (p - 1))) := by positivity
  have hdenom : 0 < √2 * (p * C ^ p * (2 * R ^ (p - 1))) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hstep hA0
  refine hmul.trans ?_
  calc 1 / (2 * (√2 * (p * C ^ p * (2 * R ^ (p - 1))) + 1)) *
        (√2 * (p * C ^ p * (2 * R ^ (p - 1))))
      ≤ 1 / (2 * (√2 * (p * C ^ p * (2 * R ^ (p - 1))) + 1)) *
        (√2 * (p * C ^ p * (2 * R ^ (p - 1))) + 1) := by
        gcongr
        linarith
    _ = 1 / 2 := by
        have hne : √2 * (p * C ^ p * (2 * R ^ (p - 1))) + 1 ≠ 0 := hdenom.ne'
        field_simp

private def extNonlin {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : IsAdmissibleExponent n p)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (v : C(Icc t₀ T, H1Space n)) (s : ℝ) : L2Space n :=
  powerNonlinL2 n p hn hp (v (projIcc t₀ T ht₀T s))

private lemma continuousOn_extNonlin {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : IsAdmissibleExponent n p)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (v : C(Icc t₀ T, H1Space n)) :
    ContinuousOn (extNonlin hn hp ht₀T v) (Icc t₀ T) :=
  ((continuous_powerNonlinL2 hn hp).comp (v.continuous.comp continuous_projIcc)).continuousOn

private def shiftedDuhamelMap {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (t₀ T : ℝ) (ht₀T : t₀ ≤ T) (v₀ : H1Space n) (v₁ : L2Space n)
    (w : C(Icc t₀ T, H1Space n)) : C(Icc t₀ T, H1Space n) :=
  let hhom_cont : Continuous (fun t : Icc t₀ T ↦ homFlow n β t.1 t₀ (v₀, v₁)) :=
    (continuous_homFlow_uncurry n β (v₀, v₁)).comp (continuous_subtype_val.prodMk continuous_const)
  let hint_cont :
      Continuous (fun t : Icc t₀ T ↦ ∫ s in t₀..t.1, duhamelKernel n β t.1 s
        (extNonlin hn hp ht₀T w s)) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_intervalIntegral_duhamel_Icc β ht₀T (continuousOn_extNonlin hn hp ht₀T w))
  ⟨fun t ↦ homFlow n β t.1 t₀ (v₀, v₁) +
      ∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T w s),
    hhom_cont.add hint_cont⟩

private lemma shiftedDuhamelMap_mapsTo {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) {t₀ M : ℝ} (ht₀ : 0 ≤ t₀) (hM : 0 ≤ M)
    (v₀ : H1Space n) (v₁ : L2Space n) (hv : ‖v₀‖ + ‖v₁‖ ≤ M) :
    let T := t₀ + localStep n p hn hp M
    have ht₀T : t₀ ≤ T := by linarith [localStep_pos hn hp M]
    MapsTo (shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁)
      (Metric.closedBall (0 : C(Icc t₀ T, H1Space n)) (6 * M + 2))
      (Metric.closedBall (0 : C(Icc t₀ T, H1Space n)) (6 * M + 2)) := by
  intro T ht₀T w hwB
  let δ := localStep n p hn hp M
  let R : ℝ := 6 * M + 2
  have hδ_le1 : δ ≤ 1 := localStep_le_one hn hp M
  have hR_pos : 0 < R := by positivity
  rw [mem_closedBall_zero_iff] at hwB ⊢
  rw [ContinuousMap.norm_le _ hR_pos.le]
  intro t
  have ht_le1 : t.1 ≤ t₀ + 1 := by linarith [t.2.2]
  have hhom : ‖homFlow n β t.1 t₀ (v₀, v₁)‖ ≤ R / 2 := by
    have h1 := norm_homFlow_le_three_mul β ht₀ t.2.1 ht_le1 v₀ v₁
    have h2 : 3 * (‖v₀‖ + ‖v₁‖) ≤ 3 * M := by linarith
    dsimp only [R]
    linarith only [h1, h2]
  have hK_int : IntervalIntegrable
      (fun _ ↦ √2 * (gnTwoMulConst n p hn hp ^ p * R ^ p)) volume t₀ t.1 :=
    intervalIntegrable_const
  have hint : ‖∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T w s)‖ ≤ R / 2 := by
    have h1 : ‖∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T w s)‖ ≤
        ∫ _ in t₀..t.1, √2 * (gnTwoMulConst n p hn hp ^ p * R ^ p) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_ hK_int
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_mem : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hs0 : 0 ≤ s := ht₀.trans hs_mem.1
      have hker := norm_duhamelKernel_le n β hs0 hs.2 (extNonlin hn hp ht₀T w s)
      have hsq : √(1 + (t.1 - s) ^ 2) ≤ √2 := by
        refine Real.sqrt_le_sqrt ?_
        have hts0 : 0 ≤ t.1 - s := sub_nonneg.mpr hs.2
        have hts1 : t.1 - s ≤ 1 := by linarith [t.2.2, hs.1]
        nlinarith
      have hnl := norm_powerNonlinL2_le hn hp (w (projIcc t₀ T ht₀T s))
      have hw_le : ‖w (projIcc t₀ T ht₀T s)‖ ≤ R := (w.norm_coe_le_norm _).trans hwB
      have hpow : ‖w (projIcc t₀ T ht₀T s)‖ ^ p ≤ R ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hw_le (zero_lt_one.trans hp.one_lt).le
      have hC0 : 0 ≤ gnTwoMulConst n p hn hp ^ p :=
        Real.rpow_nonneg (gnTwoMulConst_pos hn hp).le p
      have hnl' : ‖extNonlin hn hp ht₀T w s‖ ≤ gnTwoMulConst n p hn hp ^ p * R ^ p := by
        dsimp only [extNonlin]
        exact hnl.trans (mul_le_mul_of_nonneg_left hpow hC0)
      exact hker.trans (mul_le_mul hsq hnl' (norm_nonneg _) (Real.sqrt_nonneg _))
    let c₀ : ℝ := √2 * (gnTwoMulConst n p hn hp ^ p * R ^ p)
    have hconst : (∫ _ in t₀..t.1, c₀) = (t.1 - t₀) * c₀ :=
      (intervalIntegral.integral_const (a := t₀) (b := t.1) (c := c₀)).trans
        (smul_eq_mul (t.1 - t₀) c₀)
    have hc0 : 0 ≤ c₀ := by
      have hC0 : 0 ≤ gnTwoMulConst n p hn hp ^ p :=
        Real.rpow_nonneg (gnTwoMulConst_pos hn hp).le p
      positivity
    have hts_le : t.1 - t₀ ≤ δ := by linarith [t.2.2]
    have hmul : (t.1 - t₀) * c₀ ≤ δ * c₀ := mul_le_mul_of_nonneg_right hts_le hc0
    exact (h1.trans_eq hconst).trans (hmul.trans (localStep_mul_nonlin_le hn hp hM))
  have hΦ : shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ w t =
      homFlow n β t.1 t₀ (v₀, v₁) +
        ∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T w s) := rfl
  exact (congrArg norm hΦ).trans_le ((norm_add_le _ _).trans (by linarith only [hhom, hint]))

private lemma shiftedDuhamelMap_dist_le {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) {t₀ M : ℝ} (ht₀ : 0 ≤ t₀) (hM : 0 ≤ M)
    (v₀ : H1Space n) (v₁ : L2Space n)
    {u v : C(Icc t₀ (t₀ + localStep n p hn hp M), H1Space n)}
    (huB : ‖u‖ ≤ 6 * M + 2) (hvB : ‖v‖ ≤ 6 * M + 2)
    (t : Icc t₀ (t₀ + localStep n p hn hp M)) :
    let T := t₀ + localStep n p hn hp M
    have ht₀T : t₀ ≤ T := by linarith [localStep_pos hn hp M]
    ‖shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ u t -
        shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ v t‖ ≤ (1 / 2 : ℝ) * dist u v := by
  intro T ht₀T
  let δ := localStep n p hn hp M
  let R : ℝ := 6 * M + 2
  have hKu : IntervalIntegrable
      (fun s ↦ duhamelKernel n β t.1 s (extNonlin hn hp ht₀T u s)) volume t₀ t.1 :=
    ((continuousOn_duhamelKernel_comp n β (continuousOn_extNonlin hn hp ht₀T u)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs ↦ ⟨t.2, Icc_subset_Icc_right t.2.2 (uIcc_of_le t.2.1 ▸ hs)⟩)).intervalIntegrable
  have hKv : IntervalIntegrable
      (fun s ↦ duhamelKernel n β t.1 s (extNonlin hn hp ht₀T v s)) volume t₀ t.1 :=
    ((continuousOn_duhamelKernel_comp n β (continuousOn_extNonlin hn hp ht₀T v)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs ↦ ⟨t.2, Icc_subset_Icc_right t.2.2 (uIcc_of_le t.2.1 ▸ hs)⟩)).intervalIntegrable
  have hsub :
      shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ u t -
          shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ v t =
        ∫ s in t₀..t.1, duhamelKernel n β t.1 s
          (extNonlin hn hp ht₀T u s - extNonlin hn hp ht₀T v s) := by
    have huΦ : shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ u t = homFlow n β t.1 t₀ (v₀, v₁) +
        ∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T u s) := rfl
    have hvΦ : shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ v t = homFlow n β t.1 t₀ (v₀, v₁) +
        ∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T v s) := rfl
    have h1 :
        shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ u t -
            shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁ v t =
          (∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T u s)) -
            ∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T v s) :=
      (congrArg₂ (· - ·) huΦ hvΦ).trans (add_sub_add_left_eq_sub _ _ _)
    have h2 :
        (∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T u s)) -
          ∫ s in t₀..t.1, duhamelKernel n β t.1 s (extNonlin hn hp ht₀T v s) =
        ∫ s in t₀..t.1,
          duhamelKernel n β t.1 s (extNonlin hn hp ht₀T u s) -
            duhamelKernel n β t.1 s (extNonlin hn hp ht₀T v s) :=
      (intervalIntegral.integral_sub hKu hKv).symm
    have h3 :
        (∫ s in t₀..t.1,
          duhamelKernel n β t.1 s (extNonlin hn hp ht₀T u s) -
            duhamelKernel n β t.1 s (extNonlin hn hp ht₀T v s)) =
        ∫ s in t₀..t.1, duhamelKernel n β t.1 s
          (extNonlin hn hp ht₀T u s - extNonlin hn hp ht₀T v s) :=
      intervalIntegral.integral_congr fun s _ ↦ ((duhamelKernel n β t.1 s).map_sub _ _).symm
    exact h1.trans (h2.trans h3)
  let L : ℝ := √2 * (p * gnTwoMulConst n p hn hp ^ p * (2 * R ^ (p - 1)))
  have hL0 : 0 ≤ L := by
    have hp0 : 0 ≤ p := (zero_lt_one.trans hp.one_lt).le
    have hC0 : 0 ≤ gnTwoMulConst n p hn hp := (gnTwoMulConst_pos hn hp).le
    positivity
  have hint_le :
      ‖∫ s in t₀..t.1, duhamelKernel n β t.1 s
          (extNonlin hn hp ht₀T u s - extNonlin hn hp ht₀T v s)‖ ≤
        ∫ _ in t₀..t.1, L * dist u v := by
    refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_ intervalIntegrable_const
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs0 : 0 ≤ s := ht₀.trans hs.1.le
    have hker := norm_duhamelKernel_le n β hs0 hs.2
      (extNonlin hn hp ht₀T u s - extNonlin hn hp ht₀T v s)
    have hsq : √(1 + (t.1 - s) ^ 2) ≤ √2 := by
      refine Real.sqrt_le_sqrt ?_
      have hts0 : 0 ≤ t.1 - s := sub_nonneg.mpr hs.2
      have hts1 : t.1 - s ≤ 1 := by linarith [t.2.2, hs.1, localStep_le_one hn hp M]
      have hsq1 : (t.1 - s) ^ 2 ≤ 1 := by nlinarith only [hts0, hts1]
      linarith only [hsq1]
    have hnl := norm_powerNonlinL2_sub_le hn hp
      (u (projIcc t₀ T ht₀T s)) (v (projIcc t₀ T ht₀T s))
    have hpm1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.one_lt.le
    have hu_pow : ‖u (projIcc t₀ T ht₀T s)‖ ^ (p - 1) ≤ R ^ (p - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) ((u.norm_coe_le_norm _).trans huB) hpm1
    have hv_pow : ‖v (projIcc t₀ T ht₀T s)‖ ^ (p - 1) ≤ R ^ (p - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) ((v.norm_coe_le_norm _).trans hvB) hpm1
    have huv_dist : ‖u (projIcc t₀ T ht₀T s) - v (projIcc t₀ T ht₀T s)‖ ≤ dist u v :=
      (dist_eq_norm _ _).symm.trans_le
        (ContinuousMap.dist_apply_le_dist (f := u) (g := v) (projIcc t₀ T ht₀T s))
    have hC0 : 0 ≤ p * gnTwoMulConst n p hn hp ^ p := by
      have hp0 : 0 ≤ p := (zero_lt_one.trans hp.one_lt).le
      have hC : 0 ≤ gnTwoMulConst n p hn hp := (gnTwoMulConst_pos hn hp).le
      positivity
    have hnl' : ‖extNonlin hn hp ht₀T u s - extNonlin hn hp ht₀T v s‖ ≤
        p * gnTwoMulConst n p hn hp ^ p * (2 * R ^ (p - 1)) * dist u v := by
      dsimp only [extNonlin]
      refine hnl.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC0) huv_dist
        (norm_nonneg _) (by positivity)
    calc ‖duhamelKernel n β t.1 s (extNonlin hn hp ht₀T u s - extNonlin hn hp ht₀T v s)‖
        ≤ √(1 + (t.1 - s) ^ 2) *
            ‖extNonlin hn hp ht₀T u s - extNonlin hn hp ht₀T v s‖ := hker
      _ ≤ √2 * (p * gnTwoMulConst n p hn hp ^ p * (2 * R ^ (p - 1)) * dist u v) :=
            mul_le_mul hsq hnl' (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = L * dist u v := by dsimp only [L]; ring
  let c : ℝ := L * dist u v
  have hconst : (∫ _ in t₀..t.1, c) = (t.1 - t₀) * c :=
    (intervalIntegral.integral_const (a := t₀) (b := t.1) (c := c)).trans
      (smul_eq_mul (t.1 - t₀) c)
  have hts_le : t.1 - t₀ ≤ δ := by linarith [t.2.2]
  have h1 : (t.1 - t₀) * L ≤ δ * L := mul_le_mul_of_nonneg_right hts_le hL0
  have h2 : δ * L ≤ 1 / 2 := localStep_mul_lip_le hn hp hM
  have h3 : (t.1 - t₀) * c ≤ (1 / 2 : ℝ) * dist u v :=
    (mul_assoc (t.1 - t₀) L (dist u v)).symm.trans_le
      (mul_le_mul_of_nonneg_right (h1.trans h2) dist_nonneg)
  exact (congrArg norm hsub).trans_le ((hint_le.trans_eq hconst).trans h3)

private lemma shiftedDuhamelMap_contracting {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) {t₀ M : ℝ} (ht₀ : 0 ≤ t₀) (hM : 0 ≤ M)
    (v₀ : H1Space n) (v₁ : L2Space n)
    (hmaps : MapsTo
      (shiftedDuhamelMap hn β hp t₀ (t₀ + localStep n p hn hp M)
        (by linarith [localStep_pos hn hp M]) v₀ v₁)
      (Metric.closedBall (0 : C(Icc t₀ (t₀ + localStep n p hn hp M), H1Space n)) (6 * M + 2))
      (Metric.closedBall (0 : C(Icc t₀ (t₀ + localStep n p hn hp M), H1Space n)) (6 * M + 2))) :
    ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict _ _ _) := by
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  refine ⟨hhalf, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe]
  have huB : ‖u.1‖ ≤ 6 * M + 2 := mem_closedBall_zero_iff.mp u.2
  have hvB : ‖v.1‖ ≤ 6 * M + 2 := mem_closedBall_zero_iff.mp v.2
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
  exact (dist_eq_norm _ _).trans_le
    (shiftedDuhamelMap_dist_le hn β hp ht₀ hM v₀ v₁ huB hvB t)

private lemma exists_shifted_fixedPoint {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) {t₀ M : ℝ} (ht₀ : 0 ≤ t₀) (hM : 0 ≤ M)
    (v₀ : H1Space n) (v₁ : L2Space n) (hv : ‖v₀‖ + ‖v₁‖ ≤ M) :
    ∃ w : ℝ → H1Space n, ContinuousOn w (Icc t₀ (t₀ + localStep n p hn hp M)) ∧
      w t₀ = v₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + localStep n p hn hp M),
        w t = homFlow n β t t₀ (v₀, v₁) +
          ∫ s in t₀..t, duhamelKernel n β t s (powerNonlinL2 n p hn hp (w s)) := by
  let δ := localStep n p hn hp M
  let T := t₀ + δ
  have hδ_pos : 0 < δ := localStep_pos hn hp M
  have ht₀T : t₀ ≤ T := by linarith
  let R : ℝ := 6 * M + 2
  have hR_pos : 0 < R := by positivity
  let Φ : C(Icc t₀ T, H1Space n) → C(Icc t₀ T, H1Space n) :=
    shiftedDuhamelMap hn β hp t₀ T ht₀T v₀ v₁
  let B : Set C(Icc t₀ T, H1Space n) := Metric.closedBall 0 R
  have hB_cpt : IsComplete B := Metric.isClosed_closedBall.isComplete
  have h0B : (0 : C(Icc t₀ T, H1Space n)) ∈ B := mem_closedBall_self hR_pos.le
  have hmaps : MapsTo Φ B B := shiftedDuhamelMap_mapsTo hn β hp ht₀ hM v₀ v₁ hv
  have hlip : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Φ B B) :=
    shiftedDuhamelMap_contracting hn β hp ht₀ hM v₀ v₁ hmaps
  obtain ⟨w, -, hw_fix, -⟩ := hlip.exists_fixedPoint' hB_cpt hmaps h0B (edist_ne_top _ _)
  let W : ℝ → H1Space n := fun t ↦ w (projIcc t₀ T ht₀T t)
  have hW_eq : ∀ t ∈ Icc t₀ T, W t = homFlow n β t t₀ (v₀, v₁) +
      ∫ s in t₀..t, duhamelKernel n β t s (powerNonlinL2 n p hn hp (W s)) := by
    intro t ht
    have hwt : w ⟨t, ht⟩ = Φ w ⟨t, ht⟩ := congrFun (congrArg DFunLike.coe hw_fix.symm) ⟨t, ht⟩
    have hproj : W t = w ⟨t, ht⟩ := congrArg w (projIcc_of_mem ht₀T ht)
    have hint_eq : ∫ s in t₀..t, duhamelKernel n β t s (extNonlin hn hp ht₀T w s) =
        ∫ s in t₀..t, duhamelKernel n β t s (powerNonlinL2 n p hn hp (W s)) :=
      intervalIntegral.integral_congr fun _ _ ↦ rfl
    exact hproj.trans (hwt.trans (congrArg (homFlow n β t t₀ (v₀, v₁) + ·) hint_eq))
  refine ⟨W, (w.continuous.comp continuous_projIcc).continuousOn, ?_, hW_eq⟩
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀T
  exact (hW_eq t₀ ht₀_mem).trans
    (by rw [intervalIntegral.integral_same, add_zero, homFlow_self])

/-- Local existence of a semilinear mild solution on `[0, T]` for some `T > 0` given any
initial data `(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)`. -/
theorem exists_isMildSolutionOn_of_pos {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) :
    ∃ T > 0, ∃ u : ℝ → H1Space n, IsMildSolutionOn hn β hp T u₀ u₁ u := by
  let M := ‖u₀‖ + ‖u₁‖
  let δ := localStep n p hn hp M
  have hδ : 0 < δ := localStep_pos hn hp M
  obtain ⟨u, hu_cont, hu0, hu_eq⟩ := exists_shifted_fixedPoint hn β hp le_rfl (by positivity)
    u₀ u₁ (le_refl M)
  have h0δ : 0 + δ = δ := zero_add δ
  rw [h0δ] at hu_cont hu_eq
  have hF_cont : ContinuousOn (fun s ↦ powerNonlinL2 n p hn hp (u s)) (Icc 0 δ) :=
    (continuous_powerNonlinL2 hn hp).comp_continuousOn hu_cont
  have hu_inhom : ∀ t ∈ Icc 0 δ,
      u t = inhomFlow n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) t := by
    intro t ht
    rw [hu_eq t ht, inhomFlow_def]
  have hu_cd : ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (u t)) (Icc 0 δ) :=
    (contDiffOn_h1ValueL_inhomFlow_Icc n β u₀ u₁ hδ hF_cont).congr
      fun t ht ↦ congrArg (h1ValueL n) (hu_inhom t ht)
  have hu_d0 : derivWithin (fun t ↦ h1ValueL n (u t)) (Icc 0 δ) 0 = u₁ := by
    have hd := (hasDerivWithinAt_h1ValueL_inhomFlow_Icc n β u₀ u₁ hδ hF_cont
      (left_mem_Icc.mpr hδ.le)).congr
      (fun t ht ↦ congrArg (h1ValueL n) (hu_inhom t ht))
      (congrArg (h1ValueL n) (hu_inhom 0 (left_mem_Icc.mpr hδ.le)))
    rw [hd.derivWithin (uniqueDiffOn_Icc hδ 0 (left_mem_Icc.mpr hδ.le)), inhomVel_zero]
  exact ⟨δ, hδ, u, ⟨hδ, hu_cont, hu_cd, hu0, hu_d0, hu_inhom⟩⟩

/-! ### Maximal lifespan, canonical maximal mild solution, and blow-up alternative -/

/-- Maximal existence time `T_max ∈ (0, ∞]` for the semilinear mild solution starting at
`(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)`. -/
@[expose] def maximalLifespan {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ u, IsMildSolutionOn hn β hp T u₀ u₁ u), ENNReal.ofReal T

theorem maximalLifespan_def {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) :
    maximalLifespan hn β hp u₀ u₁ =
      ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ u, IsMildSolutionOn hn β hp T u₀ u₁ u), ENNReal.ofReal T :=
  rfl

/-- Positivity of the maximal lifespan: `0 < maximalLifespan hn β hp u₀ u₁`. -/
theorem zero_lt_maximalLifespan {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) :
    0 < maximalLifespan hn β hp u₀ u₁ := by
  obtain ⟨T, hT, u, hu⟩ := exists_isMildSolutionOn_of_pos hn β hp u₀ u₁
  have hT_pos : (0 : ℝ≥0∞) < ENNReal.ofReal T := ENNReal.ofReal_pos.mpr hT
  exact hT_pos.trans_le
    (le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le ⟨u, hu⟩ le_rfl)))

/-- Any finite lifespan `T > 0` with a mild solution satisfies
`ENNReal.ofReal T ≤ maximalLifespan`. -/
theorem IsMildSolutionOn.le_maximalLifespan {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {T : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} (hu : IsMildSolutionOn hn β hp T u₀ u₁ u) :
    ENNReal.ofReal T ≤ maximalLifespan hn β hp u₀ u₁ :=
  le_iSup_of_le T (le_iSup_of_le hu.1 (le_iSup_of_le ⟨u, hu⟩ le_rfl))

/-- For every `T > 0` with `ENNReal.ofReal T < maximalLifespan`, there exists a mild solution on
`[0, T]`. -/
theorem exists_isMildSolutionOn_of_lt_maximalLifespan {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {T : ℝ} (hT : 0 < T)
    (hTmax : ENNReal.ofReal T < maximalLifespan hn β hp u₀ u₁) :
    ∃ u : ℝ → H1Space n, IsMildSolutionOn hn β hp T u₀ u₁ u := by
  rw [maximalLifespan_def] at hTmax
  obtain ⟨T', hT'⟩ := lt_iSup_iff.mp hTmax
  obtain ⟨hT'_pos, hT'⟩ := lt_iSup_iff.mp hT'
  obtain ⟨⟨u, hu⟩, hTT'⟩ := lt_iSup_iff.mp hT'
  have hle : T ≤ T' := ((ENNReal.ofReal_lt_ofReal_iff hT'_pos).mp hTT').le
  exact ⟨u, hu.mono hT hle⟩

private lemma exists_gt_lt_maximalLifespan {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {t : ℝ} (ht0 : 0 ≤ t)
    (htmax : ENNReal.ofReal t < maximalLifespan hn β hp u₀ u₁) :
    ∃ T : ℝ, t < T ∧ 0 < T ∧ ENNReal.ofReal T < maximalLifespan hn β hp u₀ u₁ := by
  obtain ⟨r, _, htr_enn, hr_max⟩ := ENNReal.lt_iff_exists_real_btwn.mp htmax
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le htr_enn)
  have htr : t < r := (ENNReal.ofReal_lt_ofReal_iff hr0).mp htr_enn
  exact ⟨r, htr, ht0.trans_lt htr, hr_max⟩

/-- Canonical maximal mild solution defined on `[0, T_max)` (extended by `0` outside `[0, T_max)`).
At each `t ≥ 0` with `ENNReal.ofReal t < maximalLifespan`, it evaluates a mild solution extending
past `t`, which is independent of the chosen horizon by uniqueness (`IsMildSolutionOn.eqOn`). -/
def maximalMildSolution {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) (t : ℝ) : H1Space n :=
  if ht : 0 ≤ t ∧ ENNReal.ofReal t < maximalLifespan hn β hp u₀ u₁ then
    (exists_isMildSolutionOn_of_lt_maximalLifespan
      (exists_gt_lt_maximalLifespan ht.1 ht.2).choose_spec.2.1
      (exists_gt_lt_maximalLifespan ht.1 ht.2).choose_spec.2.2).choose t
  else 0

/-- Any mild solution on `[0, T]` agrees with `maximalMildSolution` on `[0, T)`. -/
theorem maximalMildSolution_eq_of_isMildSolutionOn {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {T : ℝ}
    {v : ℝ → H1Space n} (hv : IsMildSolutionOn hn β hp T u₀ u₁ v) :
    EqOn (maximalMildSolution hn β hp u₀ u₁) v (Ico 0 T) := by
  intro t ht
  have htmax : ENNReal.ofReal t < maximalLifespan hn β hp u₀ u₁ :=
    ((ENNReal.ofReal_lt_ofReal_iff hv.1).mpr ht.2).trans_le hv.le_maximalLifespan
  have hcond : 0 ≤ t ∧ ENNReal.ofReal t < maximalLifespan hn β hp u₀ u₁ := ⟨ht.1, htmax⟩
  have hd : maximalMildSolution hn β hp u₀ u₁ t =
      (exists_isMildSolutionOn_of_lt_maximalLifespan
        (exists_gt_lt_maximalLifespan hcond.1 hcond.2).choose_spec.2.1
        (exists_gt_lt_maximalLifespan hcond.1 hcond.2).choose_spec.2.2).choose t :=
    dite_eq_left hcond
  rw [hd]
  let T' := (exists_gt_lt_maximalLifespan hcond.1 hcond.2).choose
  have hT' := (exists_gt_lt_maximalLifespan hcond.1 hcond.2).choose_spec
  let u' := (exists_isMildSolutionOn_of_lt_maximalLifespan hT'.2.1 hT'.2.2).choose
  have hu' : IsMildSolutionOn hn β hp T' u₀ u₁ u' :=
    (exists_isMildSolutionOn_of_lt_maximalLifespan hT'.2.1 hT'.2.2).choose_spec
  let T₀ := min T T'
  have hT₀ : 0 < T₀ := lt_min hv.1 hT'.2.1
  have ht0 : t ∈ Icc 0 T₀ := ⟨ht.1, le_min ht.2.le hT'.1.le⟩
  exact (hu'.mono hT₀ (min_le_right T T')).eqOn (hv.mono hT₀ (min_le_left T T')) ht0

/-- Any mild solution on `[0, T]` with `ENNReal.ofReal T < maximalLifespan` agrees with
`maximalMildSolution` on `[0, T]`. -/
theorem maximalMildSolution_eq_of_lt_maximalLifespan {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {T : ℝ}
    {v : ℝ → H1Space n} (hv : IsMildSolutionOn hn β hp T u₀ u₁ v)
    (hTmax : ENNReal.ofReal T < maximalLifespan hn β hp u₀ u₁) :
    EqOn (maximalMildSolution hn β hp u₀ u₁) v (Icc 0 T) := by
  obtain ⟨T', hTT', -, hT'max⟩ := exists_gt_lt_maximalLifespan hv.1.le hTmax
  obtain ⟨w, hw⟩ := exists_isMildSolutionOn_of_lt_maximalLifespan (hv.1.trans hTT') hT'max
  have hsub : Icc 0 T ⊆ Ico 0 T' := fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hTT'⟩
  intro t ht
  exact (maximalMildSolution_eq_of_isMildSolutionOn hw (hsub ht)).trans
    ((hw.mono hv.1 hTT'.le).eqOn hv ht)

/-- For every `T > 0` with `ENNReal.ofReal T < maximalLifespan`, the canonical
`maximalMildSolution` is a semilinear mild solution on `[0, T]`. -/
theorem isMildSolutionOn_maximalMildSolution {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) {T : ℝ} (hT : 0 < T)
    (hTmax : ENNReal.ofReal T < maximalLifespan hn β hp u₀ u₁) :
    IsMildSolutionOn hn β hp T u₀ u₁ (maximalMildSolution hn β hp u₀ u₁) := by
  classical
  obtain ⟨v, hv⟩ := exists_isMildSolutionOn_of_lt_maximalLifespan hT hTmax
  have heq : EqOn (maximalMildSolution hn β hp u₀ u₁) v (Icc 0 T) :=
    maximalMildSolution_eq_of_lt_maximalLifespan hv hTmax
  have hev : (fun t ↦ h1ValueL n (maximalMildSolution hn β hp u₀ u₁ t)) =ᶠ[𝓝[Icc 0 T] 0]
      fun t ↦ h1ValueL n (v t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact congrArg (h1ValueL n) (heq ht)
  have hcont : ContinuousOn (maximalMildSolution hn β hp u₀ u₁) (Icc 0 T) := hv.2.1.congr heq
  have hcd : ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (maximalMildSolution hn β hp u₀ u₁ t))
      (Icc 0 T) :=
    hv.2.2.1.congr fun t ht ↦ congrArg (h1ValueL n) (heq ht)
  have h0 : maximalMildSolution hn β hp u₀ u₁ 0 = u₀ :=
    (heq (left_mem_Icc.mpr hT.le)).trans hv.2.2.2.1
  have hd0 : derivWithin (fun t ↦ h1ValueL n (maximalMildSolution hn β hp u₀ u₁ t))
      (Icc 0 T) 0 = u₁ :=
    (hev.derivWithin_eq (congrArg (h1ValueL n) (heq (left_mem_Icc.mpr hT.le)))).trans
      hv.2.2.2.2.1
  have hint : ∀ t ∈ Icc 0 T, maximalMildSolution hn β hp u₀ u₁ t =
      inhomFlow n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp
        (maximalMildSolution hn β hp u₀ u₁ s)) t := by
    intro t ht
    rw [heq ht, hv.2.2.2.2.2 t ht, inhomFlow_def, inhomFlow_def]
    refine congrArg (homFlow n β t 0 (u₀, u₁) + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht.1] at hs
    exact congrArg (duhamelKernel n β t s)
      (congrArg (powerNonlinL2 n p hn hp) (heq ⟨hs.1, hs.2.trans ht.2⟩).symm)
  exact ⟨hT, hcont, hcd, h0, hd0, hint⟩

/-- When `maximalLifespan = ⊤`, `maximalMildSolution` is a global mild solution on `[0, ∞)`. -/
theorem isGlobalMildSolution_maximalMildSolution_of_eq_top {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n)
    (hmax : maximalLifespan hn β hp u₀ u₁ = ⊤) :
    IsGlobalMildSolution hn β hp u₀ u₁ (maximalMildSolution hn β hp u₀ u₁) :=
  fun _ hT ↦ isMildSolutionOn_maximalMildSolution hn β hp u₀ u₁ hT
    (hmax ▸ ENNReal.ofReal_lt_top)

private lemma mem_nhdsWithin_Icc_of_mem_maximal {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {t : ℝ} (ht0 : 0 ≤ t)
    (htmax : ENNReal.ofReal t < maximalLifespan hn β hp u₀ u₁) :
    ∃ T > t, ENNReal.ofReal T < maximalLifespan hn β hp u₀ u₁ ∧
      Icc 0 T ∈ 𝓝[{τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < maximalLifespan hn β hp u₀ u₁}] t := by
  obtain ⟨T, hT, -, hTmax⟩ := exists_gt_lt_maximalLifespan ht0 htmax
  refine ⟨T, hT, hTmax, mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hT, fun _ hx ↦ ⟨hx.2.1, hx.1.le⟩⟩⟩

/-- Continuity of `maximalMildSolution` on its maximal interval `[0, T_max)` in `H¹(ℝⁿ)`. -/
theorem continuousOn_maximalMildSolution {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) :
    ContinuousOn (maximalMildSolution hn β hp u₀ u₁)
      {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < maximalLifespan hn β hp u₀ u₁} := by
  intro t ht
  obtain ⟨T, hT, hTmax, hmem⟩ := mem_nhdsWithin_Icc_of_mem_maximal ht.1 ht.2
  have hsol := isMildSolutionOn_maximalMildSolution hn β hp u₀ u₁ (ht.1.trans_lt hT) hTmax
  exact (hsol.2.1 t ⟨ht.1, hT.le⟩).mono_of_mem_nhdsWithin hmem

/-- `C¹([0, T_max); L²(ℝⁿ))` regularity of `t ↦ h1ValueL n (maximalMildSolution ... t)`. -/
theorem contDiffOn_h1ValueL_maximalMildSolution {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) :
    ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (maximalMildSolution hn β hp u₀ u₁ t))
      {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < maximalLifespan hn β hp u₀ u₁} := by
  intro t ht
  obtain ⟨T, hT, hTmax, hmem⟩ := mem_nhdsWithin_Icc_of_mem_maximal ht.1 ht.2
  have hsol := isMildSolutionOn_maximalMildSolution hn β hp u₀ u₁ (ht.1.trans_lt hT) hTmax
  exact (hsol.2.2.1 t ⟨ht.1, hT.le⟩).mono_of_mem_nhdsWithin hmem

/-- On `[0, T_max)`, the time derivative of `maximalMildSolution` within `[0, T_max)` agrees with
`derivWithin ... (Icc 0 T)` for every `T` with `t < T` and `ENNReal.ofReal T < maximalLifespan`. -/
theorem derivWithin_h1ValueL_maximalMildSolution_eq {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {t T : ℝ}
    (htT : t < T) (hTmax : ENNReal.ofReal T < maximalLifespan hn β hp u₀ u₁) :
    derivWithin (fun τ ↦ h1ValueL n (maximalMildSolution hn β hp u₀ u₁ τ))
        {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < maximalLifespan hn β hp u₀ u₁} t =
      derivWithin (fun τ ↦ h1ValueL n (maximalMildSolution hn β hp u₀ u₁ τ)) (Icc 0 T) t := by
  have hev : (Icc 0 T) =ᶠ[𝓝 t]
      {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < maximalLifespan hn β hp u₀ u₁} := by
    filter_upwards [Iio_mem_nhds htT] with τ hτ
    have hτmax : ENNReal.ofReal τ < maximalLifespan hn β hp u₀ u₁ :=
      (ENNReal.ofReal_le_ofReal hτ.le).trans_lt hTmax
    exact ⟨fun h ↦ ⟨h.1, hτmax⟩, fun h ↦ ⟨h.1, hτ.le⟩⟩
  exact (derivWithin_congr_set hev).symm

/-- Finite-time blow-up alternative: if `T_max < ⊤`, then
`‖u(t)‖_{H¹} + ‖u_t(t)‖_{L²} → ∞` as `t → T_max⁻`. -/
theorem tendsto_norm_add_vel_maximalMildSolution {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n)
    (hfin : maximalLifespan hn β hp u₀ u₁ < ⊤) :
    Tendsto
      (fun t ↦ ‖maximalMildSolution hn β hp u₀ u₁ t‖ +
        ‖derivWithin (fun τ ↦ h1ValueL n (maximalMildSolution hn β hp u₀ u₁ τ))
          {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < maximalLifespan hn β hp u₀ u₁} t‖)
      (𝓝[<] (maximalLifespan hn β hp u₀ u₁).toReal) atTop := by
  let Tmax := maximalLifespan hn β hp u₀ u₁
  let T₁ := Tmax.toReal
  have hT₁_pos : 0 < T₁ := ENNReal.toReal_pos (zero_lt_maximalLifespan hn β hp u₀ u₁).ne' hfin.ne
  have hTmax_eq : ENNReal.ofReal T₁ = Tmax := ENNReal.ofReal_toReal hfin.ne
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  let δ := localStep n p hn hp M
  have hδ_pos : 0 < δ := localStep_pos hn hp M
  let a : ℝ := max (T₁ / 2) (T₁ - δ / 2)
  have ha_lt : a < T₁ := max_lt (half_lt_self hT₁_pos) (by linarith)
  have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hT₁_pos) (le_max_left _ _)
  filter_upwards [Ioo_mem_nhdsLT ha_lt] with t ht
  have ht_lt : t < T₁ := ht.2
  have ht_pos : 0 < t := ha_pos.trans ht.1
  have htmax : ENNReal.ofReal t < Tmax := by
    rw [← hTmax_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hT₁_pos).mpr ht_lt
  by_contra hnot
  have hbound :
      ‖maximalMildSolution hn β hp u₀ u₁ t‖ +
        ‖derivWithin (fun τ ↦ h1ValueL n (maximalMildSolution hn β hp u₀ u₁ τ))
          {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < Tmax} t‖ ≤ M :=
    (lt_of_not_ge hnot).le.trans (le_max_left B 0)
  let u := maximalMildSolution hn β hp u₀ u₁
  have hu : IsMildSolutionOn hn β hp t u₀ u₁ u :=
    isMildSolutionOn_maximalMildSolution hn β hp u₀ u₁ ht_pos htmax
  obtain ⟨T', htT', -, hT'max⟩ := exists_gt_lt_maximalLifespan ht_pos.le htmax
  have hdv_eq :
      derivWithin (fun τ ↦ h1ValueL n (u τ)) {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < Tmax} t =
        derivWithin (fun τ ↦ h1ValueL n (u τ)) (Icc 0 t) t := by
    have hT'sol := isMildSolutionOn_maximalMildSolution hn β hp u₀ u₁ (ht_pos.trans htT') hT'max
    have h1 := derivWithin_h1ValueL_maximalMildSolution_eq htT' hT'max
    have h2 : derivWithin (fun τ ↦ h1ValueL n (u τ)) (Icc 0 T') t =
        inhomVel n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) t :=
      hT'sol.vel_eq ⟨ht_pos.le, htT'.le⟩
    have h3 : derivWithin (fun τ ↦ h1ValueL n (u τ)) (Icc 0 t) t =
        inhomVel n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) t :=
      hu.vel_eq (right_mem_Icc.mpr ht_pos.le)
    exact h1.trans (h2.trans h3.symm)
  rw [hdv_eq] at hbound
  obtain ⟨w, hw_cont, hw0, hw_eq⟩ := exists_shifted_fixedPoint hn β hp ht_pos.le hM
    (u t) (derivWithin (fun τ ↦ h1ValueL n (u τ)) (Icc 0 t) t) hbound
  have hglue := isMildSolutionOn_glue hu (by linarith : t ≤ t + δ) hw_cont hw0 hw_eq
  have hle_max : ENNReal.ofReal (t + δ) ≤ Tmax := hglue.le_maximalLifespan
  have ht_ge : T₁ - δ / 2 ≤ t := (le_max_right (T₁ / 2) (T₁ - δ / 2)).trans ht.1.le
  have hgt_T₁ : T₁ < t + δ := by linarith
  have hgt_max : Tmax < ENNReal.ofReal (t + δ) := by
    rw [← hTmax_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt_T₁
  exact (not_le_of_gt hgt_max) hle_max

/-- Combined maximal well-posedness and blow-up alternative on `[0, T_max)`:
* `0 < maximalLifespan hn β hp u₀ u₁ ≤ ⊤`,
* `u := maximalMildSolution hn β hp u₀ u₁` is a mild solution on `[0, T]` for every `0 < T < T_max`
  and is the unique solution on `[0, T]` for any mild solution on `[0, T]`,
* `u ∈ C([0, T_max); H¹(ℝⁿ)) ∩ C¹([0, T_max); L²(ℝⁿ))`,
* if `T_max < ⊤`, then `‖u(t)‖_{H¹} + ‖u_t(t)‖_{L²} → ∞` as `t → T_max⁻`. -/
theorem existsUnique_maximalMildSolution {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n) :
    let Tmax := maximalLifespan hn β hp u₀ u₁
    let u := maximalMildSolution hn β hp u₀ u₁
    0 < Tmax ∧
      (∀ T > 0, ENNReal.ofReal T < Tmax → IsMildSolutionOn hn β hp T u₀ u₁ u) ∧
      (∀ T > 0, ∀ v : ℝ → H1Space n, IsMildSolutionOn hn β hp T u₀ u₁ v →
        ENNReal.ofReal T ≤ Tmax ∧ EqOn v u (Ico 0 T)) ∧
      ContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax} ∧
      ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (u t)) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax} ∧
      (Tmax < ⊤ → Tendsto (fun t ↦ ‖u t‖ +
        ‖derivWithin (fun τ ↦ h1ValueL n (u τ)) {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < Tmax} t‖)
        (𝓝[<] Tmax.toReal) atTop) := by
  refine ⟨zero_lt_maximalLifespan hn β hp u₀ u₁,
    fun _ hT hTmax ↦ isMildSolutionOn_maximalMildSolution hn β hp u₀ u₁ hT hTmax,
    fun _ _ _ hv ↦ ⟨hv.le_maximalLifespan,
      (maximalMildSolution_eq_of_isMildSolutionOn hv).symm⟩,
    continuousOn_maximalMildSolution hn β hp u₀ u₁,
    contDiffOn_h1ValueL_maximalMildSolution hn β hp u₀ u₁,
    tendsto_norm_add_vel_maximalMildSolution hn β hp u₀ u₁⟩

end Papers.arxiv_2111_01433
