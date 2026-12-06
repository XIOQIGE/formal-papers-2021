module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03429.OneDimMomentsAndTails
public import Papers.arxiv_2110_03429.QuantileHelpers

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Section 1 Monte Carlo Remark and Section 2 One-Dimensional Examples I–III

This module formalizes the Section 1 Monte Carlo empirical-mean confidence estimate and the
Section 2 one-dimensional uniform tail bounds (Examples I, II, and III) from M. R. Formica,
E. Ostrovsky, and L. Sirota, *Non-asymptotic tails estimations for sums of random vectors having
moderate decreasing tails* (`arXiv:2110.03429v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_03429.monteCarloMean`,
  `Papers.arxiv_2110_03429.normedSum_sub_eq_monteCarloMean`,
  `Papers.arxiv_2110_03429.isWeaklyCentered_sub_bochner`,
  `Papers.arxiv_2110_03429.tailProb_monteCarloMean_le`,
  `Papers.arxiv_2110_03429.monteCarlo_confidence_bound_of_gt_neg_one`: empirical Monte Carlo
  mean definitions, centering, and non-asymptotic tail bounds via Example I.
- `Papers.arxiv_2110_03429.example_1_uniformTail_le`,
  `Papers.arxiv_2110_03429.example_1_lower_bound`,
  `Papers.arxiv_2110_03429.example_1_lower_bound_of_tailProb_ge`,
  `Papers.arxiv_2110_03429.exists_iid_mdt_exact_witness_of_lt_beta`,
  `Papers.arxiv_2110_03429.exists_iid_mdt_asymptotic_witness`: Example I ($\gamma > -1$) upper
  bound (Eq. (15)) and i.i.d. centered quantile sharpness witnesses
  (Eq. (16)).
- `Papers.arxiv_2110_03429.example_2_uniformTail_sharp`,
  `Papers.arxiv_2110_03429.example_2_uniformTail_literal`,
  `Papers.arxiv_2110_03429.example_2_uniformTail_bddBelow_quasi`,
  `Papers.arxiv_2110_03429.example_2_lower_bound`: Example II ($\gamma = -1$) sharp, literal,
  and bounded-below quasi-monotone uniform tail estimates.
- `Papers.arxiv_2110_03429.example_3_uniformTail_sharp`,
  `Papers.arxiv_2110_03429.example_3_uniformTail_literal`,
  `Papers.arxiv_2110_03429.example_3_uniformTail_bddBelow`,
  `Papers.arxiv_2110_03429.example_3_lower_bound`: Example III ($\gamma < -1$) sharp, literal,
  and bounded-below uniform tail estimates.

## Source correspondence

- `main.tex` (`arXiv:2110.03429v1`): Section 1 Monte Carlo remark
  (lines 165–183) and Section 2 Examples I–III (lines 491–549), including Eq. (15)
  and Eq. (16).
-/

public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

section MonteCarloSetup

/-- Empirical Monte Carlo mean $a_n = n^{-1} \sum_{i=0}^{n-1} g(\zeta_i)$ in a real vector space
$E$. -/
@[expose] noncomputable def monteCarloMean {Ω B E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : B → E) (ζ : ℕ → Ω → B) (n : ℕ) (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (ζ i ω)

/-- Unapplied definitional equality for `monteCarloMean`. -/
theorem monteCarloMean_def {Ω B E : Type*} [AddCommMonoid E] [Module ℝ E] :
    (monteCarloMean : (B → E) → (ℕ → Ω → B) → ℕ → Ω → E) =
      fun g ζ (n : ℕ) ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (ζ i ω) := rfl

/-- Pointwise evaluation formula for `monteCarloMean`. -/
@[simp]
theorem monteCarloMean_apply {Ω B E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : B → E) (ζ : ℕ → Ω → B) (n : ℕ) (ω : Ω) :
    monteCarloMean g ζ n ω = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (ζ i ω) := rfl

/-- Scaling identity relating the centered Monte Carlo error $a_n - a$ and the normalized partial
sum $S_n = n^{-1/2} \sum_{i=0}^{n-1} (g(\zeta_i) - a)$ for $n \ge 1$. -/
theorem normedSum_sub_eq_monteCarloMean {Ω B E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : B → E) (ζ : ℕ → Ω → B) (a : E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (n : ℝ) ^ (1 / 2 : ℝ) • (monteCarloMean g ζ n ω - a) =
      normedSum (fun i ω ↦ g (ζ i ω) - a) n ω := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : a = (n : ℝ)⁻¹ • ∑ _ ∈ Finset.range n, a := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hn_pos.ne', one_smul]
  rw [monteCarloMean_apply, normedSum_apply]
  conv_lhs =>
    arg 2
    rw [ha, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [smul_smul, show (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
    ← Real.rpow_add hn_pos]
  norm_num

/-- Subtracting the Bochner expectation $a = \mathbf{E}[g(\zeta)]$ yields a weakly centered
random vector in any Banach space $E$. -/
theorem isWeaklyCentered_sub_bochner {Ω B E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : B → E} {ζ : Ω → B} {a : E}
    (hint : Integrable (fun ω ↦ g (ζ ω)) μ) (ha : ∫ ω, g (ζ ω) ∂μ = a) :
    IsWeaklyCentered μ (fun ω ↦ g (ζ ω) - a) := by
  intro y
  have hint_sub : Integrable (fun ω ↦ g (ζ ω) - a) μ := hint.sub (integrable_const a)
  refine ⟨y.integrable_comp hint_sub, ?_⟩
  rw [y.integral_comp_comm hint_sub, integral_sub hint (integrable_const a),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, ha, sub_self,
    map_zero]

/-- Reduction of the Monte Carlo estimation error tail at threshold $u / \sqrt{n}$ to the uniform
normalized partial-sum tail $Q[g(\zeta) - a](u)$. -/
theorem tailProb_monteCarloMean_le {Ω B E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : B → E) (ζ : ℕ → Ω → B) (a : E)
    {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    tailProb μ (fun ω ↦ monteCarloMean g ζ n ω - a) (u / Real.sqrt n) ≤
      uniformTail μ (fun i ω ↦ g (ζ i ω) - a) u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hnorm_eq : normedSum (fun i ω ↦ g (ζ i ω) - a) n =
      fun ω ↦ Real.sqrt n • (monteCarloMean g ζ n ω - a) := by
    ext ω
    rw [Real.sqrt_eq_rpow]
    exact (normedSum_sub_eq_monteCarloMean g ζ a hn ω).symm
  have htail_eq :
      tailProb μ (fun ω ↦ monteCarloMean g ζ n ω - a) (u / Real.sqrt n) =
        tailProb μ (normedSum (fun i ω ↦ g (ζ i ω) - a) n) u := by
    rw [hnorm_eq, tailProb_const_smul _ _ hsqrt_ne u,
      abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
  rw [htail_eq]
  exact tailProb_normedSum_le_uniformTail μ (fun i ω ↦ g (ζ i ω) - a) hn u

end MonteCarloSetup

section PotterAndMonotonicity

private lemma exists_potter_bound_Ioi {V : ℝ → ℝ}
    (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, (∀ x ≥ T, 0 < V x) ∧
      ∀ x ≥ T, ∀ y ≥ T, V y / V x ≤ 2 * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  let V₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).piecewise V 0
  have hV₀_sv : Asymptotics.IsSlowlyVarying V₀ :=
    hV_sv.congr ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by simp [V₀, hy])
  obtain ⟨T, hT_pos_gt, hT_pos, hpotter⟩ := hV₀_sv.exists_potter_bound
    (hV_cont.measurable_piecewise continuousOn_const measurableSet_Ioi)
    (by norm_num : (1 : ℝ) < 2) hδ
  refine ⟨T, hT_pos_gt, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa [V₀, hT_pos_gt.trans_le hx] using hT_pos x hx
  · simpa [V₀, hT_pos_gt.trans_le hx, hT_pos_gt.trans_le hy] using hpotter x hx y hy

private lemma uniformTail_anti {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → E) :
    Antitone (uniformTail μ ξ) := by
  intro u v huv
  rw [uniformTail_def]
  refine ciSup_le fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · simpa [hn] using
      (tailProb_anti μ (normedSum ξ n) huv).trans (tailProb_normedSum_le_uniformTail μ ξ hn u)
  · simpa [hn] using uniformTail_nonneg μ ξ u

private lemma one_le_log_of_exp_le {u : ℝ} (hu : Real.exp 1 ≤ u) : 1 ≤ Real.log u := by
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu

private lemma exp_le_log_of_exp_exp_le {u : ℝ} (hu : Real.exp (Real.exp 1) ≤ u) :
    Real.exp 1 ≤ Real.log u := by
  rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hu

private lemma continuousOn_log_mul_sv {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Ioi 0))
    {a b : ℝ} (ha : Real.exp 1 ≤ a) :
    ContinuousOn (fun u : ℝ ↦ V (Real.log u)) (Set.Icc a b) :=
  hV_cont.comp (Real.continuousOn_log.mono fun _ hu ↦
    ((Real.exp_pos 1).trans_le (ha.trans hu.1)).ne')
    fun _ hu ↦ zero_lt_one.trans_le (one_le_log_of_exp_le (ha.trans hu.1))

private lemma log_le_self_of_pos {u : ℝ} (hu : 0 < u) : Real.log u ≤ u := by
  have h := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h
  linarith

private lemma rpow_neg_mul_log_le_one {β u : ℝ} (hβ : 2 < β) (hu : Real.exp 1 ≤ u) :
    u ^ (-β) * Real.log u ≤ 1 := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  calc u ^ (-β) * Real.log u
      ≤ u ^ (-β) * u := mul_le_mul_of_nonneg_left (log_le_self_of_pos hu_pos)
          (Real.rpow_nonneg hu_pos.le _)
    _ = u ^ (-β + 1) := by
        rw [show u ^ (-β) * u = u ^ (-β) * u ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hu_pos]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ((Real.one_le_exp zero_le_one).trans hu)
        (by linarith)

private lemma integrableOn_inv_mul_Ioo {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Ioi 0))
    (b : ℝ) : IntegrableOn (fun y : ℝ ↦ y⁻¹ * V y) (Set.Ioo 1 b) :=
  (((continuousOn_id (s := Set.Icc (1 : ℝ) b)).inv₀ fun _ hy ↦
    (zero_lt_one.trans_le hy.1).ne').mul
    (hV_cont.mono fun _ hy ↦ zero_lt_one.trans_le hy.1)).integrableOn_Icc.mono_set
    Set.Ioo_subset_Icc_self

private lemma two_le_sub_inv_of_bp_le {β K L : ℝ} (hβ : 2 < β) (hK_bp : 1 / (β - 2) ≤ K)
    (hKL : K ≤ L) (hL_pos : 0 < L) : 2 ≤ β - 1 / L := by
  have hβ2 : 0 < β - 2 := sub_pos.mpr hβ
  have hinv : 1 / L ≤ β - 2 := (div_le_iff₀ hL_pos).mpr <|
    calc (1 : ℝ) ≤ K * (β - 2) := (div_le_iff₀ hβ2).mp hK_bp
      _ ≤ L * (β - 2) := mul_le_mul_of_nonneg_right hKL hβ2.le
      _ = (β - 2) * L := mul_comm _ _
  linarith

private lemma tendsto_zero_of_le_mul_rpow_neg {F : ℝ → ℝ} {C α : ℝ} (hα : 0 < α)
    (hF_nn : ∀ u ≥ Real.exp 1, 0 ≤ F u) (hF_le : ∀ u ≥ Real.exp 1, F u ≤ C * u ^ (-α)) :
    Tendsto F atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_rpow_neg_atTop hα).const_mul C)
    ((eventually_ge_atTop (Real.exp 1)).mono fun u hu ↦ hF_nn u hu)
    ((eventually_ge_atTop (Real.exp 1)).mono fun u hu ↦ hF_le u hu)

end PotterAndMonotonicity

section ExampleOne

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma yf_optimizer_of_gt_neg_one {Q : ℝ → ℝ} {β γ C : ℝ} {V : ℝ → ℝ}
    (hβ : 2 < β) (hγ : -1 < γ) (hC : 0 < C)
    (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0))
    (hV_pos : ∀ y > 0, 0 < V y)
    (hQ_le : ∀ u ≥ Real.exp 1, Q u ≤ 1)
    (hQF : ∀ w ≥ Real.exp 1, ∀ r : ℝ,
      (r : EReal) ≤ regionalYoungFenchel (β : EReal)
        (fun p ↦ Real.log (thetaProfile β γ V p)) (Real.log w) →
      Q (C * w) ≤ Real.exp (-r)) :
    ∃ C₁ > 0, ∀ u ≥ Real.exp 1,
      Q u ≤ C₁ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u) := by
  obtain ⟨T, hT_pos, _, hpotter⟩ := exists_potter_bound_Ioi hV_sv hV_cont zero_lt_one
  set K : ℝ := max (max (1 : ℝ) (1 / (β - 2))) T
  have hK_one : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK_bp : 1 / (β - 2) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK_T : T ≤ K := le_max_right _ _
  set u₀ : ℝ := max (Real.exp 1) (max (C * Real.exp K) (Real.exp (max (2 * |Real.log C|) T)))
  have hu₀_exp : Real.exp 1 ≤ u₀ := le_max_left _ _
  let f : ℝ → ℝ := fun u ↦ u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)
  have hf_cont : ContinuousOn f (Set.Icc (Real.exp 1) u₀) := by
    have hu_ne : ∀ u ∈ Set.Icc (Real.exp 1) u₀, u ≠ 0 :=
      fun _ hu ↦ ((Real.exp_pos 1).trans_le hu.1).ne'
    have hlog_pos : ∀ u ∈ Set.Icc (Real.exp 1) u₀, 0 < Real.log u :=
      fun _ hu ↦ zero_lt_one.trans_le (one_le_log_of_exp_le hu.1)
    refine ((continuousOn_id.rpow_const fun u hu ↦ Or.inl (hu_ne u hu)).mul
      ((Real.continuousOn_log.mono hu_ne).rpow_const
        fun u hu ↦ Or.inl (hlog_pos u hu).ne')).mul (continuousOn_log_mul_sv hV_cont le_rfl)
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨Real.exp 1, Set.left_mem_Icc.mpr hu₀_exp⟩ hf_cont
  have hu_min_pos : 0 < u_min := (Real.exp_pos 1).trans_le hu_min_mem.1
  have hlog_min_pos : 0 < Real.log u_min :=
    zero_lt_one.trans_le (one_le_log_of_exp_le hu_min_mem.1)
  set m : ℝ := f u_min
  have hm_pos : 0 < m := mul_pos
    (mul_pos (Real.rpow_pos_of_pos hu_min_pos _) (Real.rpow_pos_of_pos hlog_min_pos _))
    (hV_pos _ hlog_min_pos)
  set C_big : ℝ := Real.exp 1 * C ^ β * (2 : ℝ) ^ (γ + 1) * 4
  have hC_big_pos : 0 < C_big := by positivity
  refine ⟨max C_big (1 / m), by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hlog_u_ge1 : 1 ≤ Real.log u := one_le_log_of_exp_le hu
  have hlog_u_pos : 0 < Real.log u := zero_lt_one.trans_le hlog_u_ge1
  have hfu_nn : 0 ≤ f u := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hlog_u_pos.le _))
    (hV_pos _ hlog_u_pos).le
  by_cases hu_big : u₀ ≤ u
  · set w : ℝ := u / C
    have hw_expK : Real.exp K ≤ w := (le_div_iff₀ hC).mpr <| by
      calc Real.exp K * C = C * Real.exp K := mul_comm _ _
        _ ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ u := hu_big
    have hw_exp1 : Real.exp 1 ≤ w := (Real.exp_le_exp.mpr hK_one).trans hw_expK
    have hw_pos : 0 < w := (Real.exp_pos 1).trans_le hw_exp1
    have hlog_w_geK : K ≤ Real.log w := by
      rw [← Real.log_exp K]
      exact Real.log_le_log (Real.exp_pos K) hw_expK
    have hlog_w_ge1 : 1 ≤ Real.log w := hK_one.trans hlog_w_geK
    have hlog_w_pos : 0 < Real.log w := zero_lt_one.trans_le hlog_w_ge1
    have hlog_w_geT : T ≤ Real.log w := hK_T.trans hlog_w_geK
    have hlog_u_ge : max (2 * |Real.log C|) T ≤ Real.log u := by
      rw [← Real.log_exp (max (2 * |Real.log C|) T)]
      exact Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hu_big)
    have hlog_u_geT : T ≤ Real.log u := (le_max_right _ _).trans hlog_u_ge
    have hlog_C_le : |Real.log C| ≤ (1 / 2 : ℝ) * Real.log u := by
      linarith [(le_max_left (2 * |Real.log C|) T).trans hlog_u_ge]
    have hlog_w_eq : Real.log w = Real.log u - Real.log C := Real.log_div hu_pos.ne' hC.ne'
    have hlog_w_lo : (1 / 2 : ℝ) * Real.log u ≤ Real.log w := by linarith [(abs_le.mp hlog_C_le).2]
    have hlog_w_hi : Real.log w ≤ 2 * Real.log u := by linarith [(abs_le.mp hlog_C_le).1]
    set p : ℝ := β - 1 / Real.log w
    have hp_ge2 : 2 ≤ p := two_le_sub_inv_of_bp_le hβ hK_bp hlog_w_geK hlog_w_pos
    have hp_ltβ : p < β := by dsimp only [p]; linarith [one_div_pos.mpr hlog_w_pos]
    have hbp_eq : β - p = 1 / Real.log w := by dsimp only [p]; ring
    have hθ_eq : thetaProfile β γ V p = (Real.log w) ^ (γ + 1) * V (Real.log w) := by
      rw [thetaProfile_of_gt_neg_one hγ, hbp_eq, one_div_one_div, one_div,
        Real.inv_rpow hlog_w_pos.le, ← Real.rpow_neg hlog_w_pos.le,
        show -(-γ - 1) = γ + 1 by ring]
    have hθ_pos : 0 < thetaProfile β γ V p :=
      thetaProfile_pos_of_gt_neg_one hγ hV_pos hp_ltβ
    set r : ℝ := p * Real.log w - Real.log (thetaProfile β γ V p)
    have hr_le : (r : EReal) ≤ regionalYoungFenchel (β : EReal)
        (fun q ↦ Real.log (thetaProfile β γ V q)) (Real.log w) :=
      le_regionalYoungFenchel (y := Real.log w)
        (ν := fun q ↦ Real.log (thetaProfile β γ V q))
        hp_ge2 (EReal.coe_lt_coe_iff.mpr hp_ltβ)
    have hQu : Q u ≤ Real.exp (-r) := by
      have hCw : C * w = u := mul_div_cancel₀ u hC.ne'
      rw [← hCw]
      exact hQF w hw_exp1 r hr_le
    have hexp_r_eq : Real.exp (-r) =
        Real.exp 1 * w ^ (-β) * (Real.log w) ^ (γ + 1) * V (Real.log w) := by
      have hpr : p * Real.log w = β * Real.log w - 1 := by
        dsimp only [p]
        rw [sub_mul, one_div_mul_cancel hlog_w_pos.ne']
      have hlogθ : Real.log (thetaProfile β γ V p) =
          (γ + 1) * Real.log (Real.log w) + Real.log (V (Real.log w)) := by
        rw [hθ_eq, Real.log_mul (Real.rpow_pos_of_pos hlog_w_pos _).ne'
          (hV_pos _ hlog_w_pos).ne', Real.log_rpow hlog_w_pos]
      have hr_neg : -r = 1 + (-β) * Real.log w + (γ + 1) * Real.log (Real.log w) +
          Real.log (V (Real.log w)) := by
        dsimp only [r]; rw [hpr, hlogθ]; ring
      rw [hr_neg, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_log (hV_pos _ hlog_w_pos),
        mul_comm (-β) (Real.log w), ← Real.rpow_def_of_pos hw_pos,
        mul_comm (γ + 1) (Real.log (Real.log w)), ← Real.rpow_def_of_pos hlog_w_pos]
    have hw_rpow : w ^ (-β) = C ^ β * u ^ (-β) := by
      dsimp only [w]
      rw [Real.div_rpow hu_pos.le hC.le, div_eq_mul_inv, Real.rpow_neg hC.le, inv_inv,
        mul_comm]
    have hlog_rpow : (Real.log w) ^ (γ + 1) ≤ (2 : ℝ) ^ (γ + 1) * (Real.log u) ^ (γ + 1) := by
      calc (Real.log w) ^ (γ + 1)
          ≤ (2 * Real.log u) ^ (γ + 1) :=
            Real.rpow_le_rpow hlog_w_pos.le hlog_w_hi (by linarith)
        _ = (2 : ℝ) ^ (γ + 1) * (Real.log u) ^ (γ + 1) :=
            Real.mul_rpow zero_le_two hlog_u_pos.le
    have hV_le : V (Real.log w) ≤ 4 * V (Real.log u) := by
      have hpot := hpotter (Real.log u) hlog_u_geT (Real.log w) hlog_w_geT
      have hratio_le : Real.log w / Real.log u ≤ 2 :=
        (div_le_iff₀ hlog_u_pos).mpr hlog_w_hi
      have hratio_inv : (Real.log w / Real.log u)⁻¹ ≤ 2 := by
        rw [inv_div, div_le_iff₀ hlog_w_pos]
        linarith
      have hmax_le : max ((Real.log w / Real.log u) ^ (1 : ℝ))
          ((Real.log w / Real.log u) ^ (-1 : ℝ)) ≤ 2 := by
        rw [Real.rpow_one, Real.rpow_neg_one]
        exact max_le hratio_le hratio_inv
      rw [div_le_iff₀ (hV_pos _ hlog_u_pos)] at hpot
      refine hpot.trans ?_
      calc 2 * max ((Real.log w / Real.log u) ^ (1 : ℝ))
              ((Real.log w / Real.log u) ^ (-1 : ℝ)) * V (Real.log u)
          ≤ 2 * 2 * V (Real.log u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le zero_le_two)
              (hV_pos _ hlog_u_pos).le
        _ = 4 * V (Real.log u) := by norm_num
    have hbound : Real.exp (-r) ≤ C_big * f u := by
      rw [hexp_r_eq, hw_rpow]
      dsimp only [C_big, f]
      have h1 : Real.exp 1 * (C ^ β * u ^ (-β)) * (Real.log w) ^ (γ + 1) * V (Real.log w) ≤
          Real.exp 1 * (C ^ β * u ^ (-β)) * ((2 : ℝ) ^ (γ + 1) * (Real.log u) ^ (γ + 1)) *
            (4 * V (Real.log u)) := by
        gcongr
        exact (hV_pos _ hlog_w_pos).le
      exact h1.trans_eq (by ring)
    exact ((hQu.trans hbound).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hfu_nn)).trans_eq (by dsimp [f]; ring)
  · push Not at hu_big
    have hm_le : m ≤ f u := hu_min_le ⟨hu, hu_big.le⟩
    have h1 : Q u ≤ (1 / m) * f u := by
      calc Q u ≤ 1 := hQ_le u hu
        _ = (1 / m) * m := (one_div_mul_cancel hm_pos.ne').symm
        _ ≤ (1 / m) * f u := mul_le_mul_of_nonneg_left hm_le (one_div_nonneg.mpr hm_pos.le)
    exact (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hfu_nn)).trans_eq
      (by dsimp [f]; ring)

/-- Example I (Eq. (15), $\gamma > -1$): for i.i.d. weakly centered real random
variables $(\xi_i)$ in $\mathrm{MDT}(\beta, \gamma, V)$ with $\gamma > -1$, the uniform tail
satisfies $Q[\xi](u) \le C_1 u^{-\beta} (\ln u)^{\gamma+1} V(\ln u)$ for all $u \ge e$. -/
theorem example_1_uniformTail_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β γ : ℝ} (hγ : -1 < γ) {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β γ V) :
    ∃ C₁ > 0, ∀ u ≥ Real.exp 1,
      uniformTail μ ξ u ≤ C₁ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u) := by
  obtain ⟨C, hC_pos, hC⟩ := theorem_2_1_of_gt_neg_one hξ_indep hξ_id hξ_cent hγ hmdt
  refine yf_optimizer_of_gt_neg_one hmdt.two_lt_beta hγ hC_pos hmdt.isSlowlyVarying
    hmdt.continuousOn (fun _ hy ↦ hmdt.pos hy) (fun u _ ↦ uniformTail_le_one μ ξ u) hC

/-- Section 1 Monte Carlo confidence estimate (via Example I, $\gamma > -1$): for i.i.d.
random elements $(\zeta_i)$ and measurable $g : B \to \mathbb{R}$ with
$\mathbf{E}[g(\zeta_0)] = a$ and $g(\zeta_0) - a \in \mathrm{MDT}(\beta, \gamma, V)$, the
empirical mean satisfies
$\mathbf{P}(\|a_n - a\| > u / \sqrt{n}) \le C_1 u^{-\beta} (\ln u)^{\gamma+1} V(\ln u)$
uniformly in $n \ge 1$ and $u \ge e$. -/
theorem monteCarlo_confidence_bound_of_gt_neg_one {B : Type*} [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ζ : ℕ → Ω → B} (hζ_indep : iIndepFun ζ μ)
    (hζ_id : ∀ i, IdentDistrib (ζ i) (ζ 0) μ μ)
    {g : B → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (ζ 0 ω)) μ)
    {a : ℝ} (ha : a = ∫ ω, g (ζ 0 ω) ∂μ)
    {β γ : ℝ} (hγ : -1 < γ) {V : ℝ → ℝ}
    (hmdt : HasMDT μ (fun ω ↦ g (ζ 0 ω) - a) β γ V) :
    ∃ C₁ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ u ≥ Real.exp 1,
      μ.real {ω | u / Real.sqrt n < ‖monteCarloMean g ζ n ω - a‖} ≤
        C₁ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u) := by
  let ξ : ℕ → Ω → ℝ := fun i ω ↦ g (ζ i ω) - a
  have hξ_indep : iIndepFun ξ μ :=
    Kernel.iIndepFun.comp hζ_indep (fun _ b ↦ g b - a) (fun _ ↦ hg.sub_const a)
  have hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ :=
    fun i ↦ (hζ_id i).comp (hg.sub_const a)
  have hξ_cent : IsWeaklyCentered μ (ξ 0) :=
    isWeaklyCentered_sub_bochner hint ha.symm
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := example_1_uniformTail_le hξ_indep hξ_id hξ_cent hγ hmdt
  refine ⟨C₁, hC₁_pos, fun n hn u hu ↦ ?_⟩
  rw [← tailProb_def]
  exact (tailProb_monteCarloMean_le μ g ζ a hn u).trans (hC₁ u hu)

/-- Lower bound for Example I: the single-variable tail $T[\xi_0](u)$ always bounds the uniform
tail $Q[\xi](u)$ from below. -/
theorem example_1_lower_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (u : ℝ) :
    tailProb μ (ξ 0) u ≤ uniformTail μ ξ u :=
  tailProb_zero_le_uniformTail μ ξ u

/-- Lower bound (Eq. (16)) for Example I: any lower bound on $T[\xi_0](u)$ passes
directly to the uniform tail $Q[\xi](u)$. -/
theorem example_1_lower_bound_of_tailProb_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} {β γ : ℝ} {V : ℝ → ℝ} {c₀ : ℝ}
    (hlow : ∀ u ≥ Real.exp 1,
      c₀ * u ^ (-β) * (Real.log u) ^ γ * V (Real.log u) ≤ tailProb μ (ξ 0) u) :
    ∀ u ≥ Real.exp 1,
      c₀ * u ^ (-β) * (Real.log u) ^ γ * V (Real.log u) ≤ uniformTail μ ξ u :=
  fun u hu ↦ (hlow u hu).trans (tailProb_zero_le_uniformTail μ ξ u)

end ExampleOne

section SharpnessWitnesses

private lemma isWeaklyCentered_symmQuantileRV_of_le_mul_rpow {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)))
    (hF_pos : ∀ u ≥ Real.exp 1, 0 < F u)
    (hF_top : F (Real.exp 1) < 1)
    (hF_lim : Tendsto F atTop (𝓝 0))
    {C α : ℝ} (hC : 0 ≤ C) (hα : α < -1)
    (hF_le : ∀ u ≥ Real.exp 1, F u ≤ C * u ^ α) :
    IsWeaklyCentered ceUnitProb (symmQuantileRV F) := by
  have hm := measurable_symmQuantileRV hF_cont hF_anti hF_pos hF_lim
  have h1_mem : MemLp (symmQuantileRV F) 1 ceUnitProb := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top one_ne_zero ENNReal.one_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_one]
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul
      (μ := ceUnitProb) (f := fun ω ↦ |symmQuantileRV F ω|)
      (ae_of_all _ fun _ ↦ abs_nonneg _) hm.norm.aemeasurable zero_lt_one
    have heq : (∫⁻ ω, ‖symmQuantileRV F ω‖ₑ ^ (1 : ℝ) ∂ceUnitProb) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ceUnitProb {ω | t < |symmQuantileRV F ω|} := by
      calc (∫⁻ ω, ‖symmQuantileRV F ω‖ₑ ^ (1 : ℝ) ∂ceUnitProb)
          = ∫⁻ ω, ENNReal.ofReal (|symmQuantileRV F ω| ^ (1 : ℝ)) ∂ceUnitProb := by
            refine lintegral_congr fun ω ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_one]
        _ = ENNReal.ofReal 1 * ∫⁻ t in Set.Ioi (0 : ℝ),
              ceUnitProb {ω | t < |symmQuantileRV F ω|} * ENNReal.ofReal (t ^ ((1 : ℝ) - 1)) :=
            hlc
        _ = ∫⁻ t in Set.Ioi (0 : ℝ), ceUnitProb {ω | t < |symmQuantileRV F ω|} := by
            rw [ENNReal.ofReal_one, one_mul]
            refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            rw [sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    rw [heq, ← Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have hle1 : ∫⁻ t in Set.Ioc (0 : ℝ) (Real.exp 1),
          ceUnitProb {ω | t < |symmQuantileRV F ω|} ≤
          ∫⁻ _ in Set.Ioc (0 : ℝ) (Real.exp 1), (1 : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ ?_
        have := isProbabilityMeasure_ceUnitProb
        exact prob_le_one
      refine hle1.trans_lt ?_
      rw [setLIntegral_const, one_mul]
      exact measure_Ioc_lt_top
    · have hle2 : ∫⁻ t in Set.Ioi (Real.exp 1),
          ceUnitProb {ω | t < |symmQuantileRV F ω|} ≤
          ∫⁻ t in Set.Ioi (Real.exp 1), ENNReal.ofReal (C * t ^ α) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : Real.exp 1 < t) ↦ ?_
        have htp := tailProb_symmQuantileRV hF_cont hF_anti hF_pos hF_top hF_lim ht.le
        rw [tailProb_def, measureReal_def] at htp
        have := isProbabilityMeasure_ceUnitProb
        have hfin : ceUnitProb {ω | t < ‖symmQuantileRV F ω‖} ≠ ⊤ := measure_ne_top _ _
        have h1 : ENNReal.ofReal (F t) = ceUnitProb {ω | t < |symmQuantileRV F ω|} := by
          have h2 : ENNReal.ofReal (ceUnitProb {ω | t < ‖symmQuantileRV F ω‖}).toReal =
              ceUnitProb {ω | t < ‖symmQuantileRV F ω‖} := ENNReal.ofReal_toReal hfin
          rw [htp] at h2
          simpa [Real.norm_eq_abs] using h2
        rw [← h1]
        exact ENNReal.ofReal_le_ofReal (hF_le t ht.le)
      refine hle2.trans_lt ?_
      have hint := (integrableOn_Ioi_rpow_of_lt hα (Real.exp_pos 1)).const_mul C
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (Real.exp 1))] fun t : ℝ ↦ C * t ^ α :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : Real.exp 1 < t) ↦
          mul_nonneg hC (Real.rpow_nonneg ((Real.exp_pos 1).trans ht).le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      exact ENNReal.ofReal_lt_top
  rw [isWeaklyCentered_real_iff]
  refine ⟨memLp_one_iff_integrable.mp h1_mem, ?_⟩
  refine integral_eq_zero_of_symm_Ioo fun ω _ ↦ ?_
  by_cases hhalf : ω < 1 / 2
  · have h1' : ¬ (1 - ω < 1 / 2) := by linarith
    rw [symmQuantileRV_apply, symmQuantileRV_apply, ite_eq_right h1', ite_eq_left hhalf]
    ring_nf
  · push Not at hhalf
    rcases eq_or_lt_of_le hhalf with rfl | hgt
    · rw [symmQuantileRV_apply, symmQuantileRV_apply, ite_eq_right (lt_irrefl _)]
      have h21 : 2 * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
      have h21' : 2 * (1 - (1 - (1 / 2 : ℝ))) = 1 := by norm_num
      have h1_lt : ¬ (1 - (1 / 2 : ℝ) < 1 / 2) := by norm_num
      rw [ite_eq_right h1_lt, h21, h21', upperQuantile_apply, ite_eq_left (Or.inr hF_top)]
      norm_num
    · have h1' : 1 - ω < 1 / 2 := by linarith
      rw [symmQuantileRV_apply, symmQuantileRV_apply,
        ite_eq_left h1', ite_eq_right (not_lt.mpr hhalf)]
      ring_nf

private lemma iid_symmQuantileRV_realization {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)))
    (hF_pos : ∀ u ≥ Real.exp 1, 0 < F u)
    (hF_top : F (Real.exp 1) < 1)
    (hF_lim : Tendsto F atTop (𝓝 0))
    {C α : ℝ} (hC : 0 ≤ C) (hα : α < -1)
    (hF_le : ∀ u ≥ Real.exp 1, F u ≤ C * u ^ α) :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ceUnitProb)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ symmQuantileRV F (ω i)
    IsProbabilityMeasure μ ∧ iIndepFun ξ μ ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) ∧
      IsWeaklyCentered μ (ξ 0) ∧
      ∀ u ≥ Real.exp 1, tailProb μ (ξ 0) u = F u := by
  have : IsProbabilityMeasure ceUnitProb := isProbabilityMeasure_ceUnitProb
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ceUnitProb)
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ symmQuantileRV F (ω i)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hm := measurable_symmQuantileRV hF_cont hF_anti hF_pos hF_lim
  have h_indep : iIndepFun ξ μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ceUnitProb) (X := fun _ ↦ symmQuantileRV F)
      (fun _ ↦ hm)
  have hid_ce : ∀ i, IdentDistrib (ξ i) (symmQuantileRV F) μ ceUnitProb := fun i ↦ by
    refine ⟨(hm.comp (measurable_pi_apply i)).aemeasurable, hm.aemeasurable, ?_⟩
    change μ.map (symmQuantileRV F ∘ Function.eval i) = ceUnitProb.map (symmQuantileRV F)
    rw [← Measure.map_map hm (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have h_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ := fun i ↦ (hid_ce i).trans (hid_ce 0).symm
  have hcent_ce : IsWeaklyCentered ceUnitProb (symmQuantileRV F) :=
    isWeaklyCentered_symmQuantileRV_of_le_mul_rpow hF_cont hF_anti hF_pos hF_top hF_lim
      hC hα hF_le
  have h_cent : IsWeaklyCentered μ (ξ 0) := by
    rw [isWeaklyCentered_real_iff] at hcent_ce ⊢
    exact ⟨(hid_ce 0).integrable_iff.mpr hcent_ce.1,
      (hid_ce 0).integral_eq.trans hcent_ce.2⟩
  have h_tail : ∀ u ≥ Real.exp 1, tailProb μ (ξ 0) u = F u := fun u hu ↦ by
    have hset : MeasurableSet {x : ℝ | u < ‖x‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    have hm_eq := (hid_ce 0).measure_mem_eq hset
    rw [tailProb_def, measureReal_def, show {ω | u < ‖ξ 0 ω‖} = ξ 0 ⁻¹' {x : ℝ | u < ‖x‖} from rfl,
      hm_eq]
    exact (tailProb_symmQuantileRV hF_cont hF_anti hF_pos hF_top hF_lim hu)
  exact ⟨hμ_prob, h_indep, h_id, h_cent, h_tail⟩

private lemma mdt_rpow_log_le_mul_rpow {β γ : ℝ} (hβ : 2 < β) :
    ∃ C > 0, ∀ u ≥ Real.exp 1,
      u ^ (-β) * (Real.log u) ^ γ ≤ C * u ^ (-((β + 2) / 2)) := by
  by_cases hγ0 : γ ≤ 0
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
    have hlog_le1 : (Real.log u) ^ γ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_log_of_exp_le hu) hγ0
    have hpow_le : u ^ (-β) ≤ u ^ (-((β + 2) / 2)) :=
      Real.rpow_le_rpow_of_exponent_le ((Real.one_le_exp zero_le_one).trans hu) (by linarith)
    calc u ^ (-β) * (Real.log u) ^ γ
        ≤ u ^ (-β) * 1 := mul_le_mul_of_nonneg_left hlog_le1 (Real.rpow_nonneg hu_pos.le _)
      _ = u ^ (-β) := mul_one _
      _ ≤ 1 * u ^ (-((β + 2) / 2)) := by simpa using hpow_le
  · push Not at hγ0
    set ε : ℝ := (β - 2) / (2 * γ)
    have hε : 0 < ε := by positivity
    refine ⟨ε ^ (-γ), by positivity, fun u hu ↦ ?_⟩
    have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
    have hlog_pos : 0 < Real.log u :=
      Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hu)
    have hlog_le : Real.log u ≤ u ^ ε / ε := Real.log_le_rpow_div hu_pos.le hε
    have hlog_rpow : (Real.log u) ^ γ ≤ ε ^ (-γ) * u ^ ((β - 2) / 2) := by
      have h1 := Real.rpow_le_rpow hlog_pos.le hlog_le hγ0.le
      rw [Real.div_rpow (Real.rpow_nonneg hu_pos.le ε) hε.le, div_eq_mul_inv,
        ← Real.rpow_neg hε.le, ← Real.rpow_mul hu_pos.le, mul_comm,
        show ε * γ = (β - 2) / 2 by dsimp [ε]; field_simp [hγ0.ne']] at h1
      exact h1
    calc u ^ (-β) * (Real.log u) ^ γ
        ≤ u ^ (-β) * (ε ^ (-γ) * u ^ ((β - 2) / 2)) :=
          mul_le_mul_of_nonneg_left hlog_rpow (Real.rpow_nonneg hu_pos.le _)
      _ = ε ^ (-γ) * (u ^ (-β) * u ^ ((β - 2) / 2)) := by ring
      _ = ε ^ (-γ) * u ^ (-((β + 2) / 2)) := by
          rw [← Real.rpow_add hu_pos, show -β + (β - 2) / 2 = -((β + 2) / 2) by ring]

/-- Example I exact sharpness witness (Eq. (16)) for $\gamma < \beta$:
constructs an explicit i.i.d. centered real sequence $(\xi_i)$ in $\mathrm{MDT}(\beta, \gamma, 1)$
satisfying $T[\xi_0](u) = u^{-\beta} (\ln u)^\gamma$ for all $u \ge e$. -/
theorem exists_iid_mdt_exact_witness_of_lt_beta {β γ : ℝ}
    (hβ : 2 < β) (hγβ : γ < β) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ξ : ℕ → Ω → ℝ),
      iIndepFun ξ μ ∧ (∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) ∧
        IsWeaklyCentered μ (ξ 0) ∧ HasMDT μ (ξ 0) β γ (fun _ ↦ 1) ∧
        (∀ u ≥ Real.exp 1, tailProb μ (ξ 0) u = u ^ (-β) * (Real.log u) ^ γ) ∧
        (∀ u ≥ Real.exp 1, u ^ (-β) * (Real.log u) ^ γ ≤ uniformTail μ ξ u) := by
  let F : ℝ → ℝ := fun u ↦ u ^ (-β) * (Real.log u) ^ γ
  have hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)) := by
    have hu_ne : ∀ u ∈ Set.Ici (Real.exp 1), u ≠ 0 :=
      fun u (hu : Real.exp 1 ≤ u) ↦ ((Real.exp_pos 1).trans_le hu).ne'
    have hlog_ne : ∀ u ∈ Set.Ici (Real.exp 1), Real.log u ≠ 0 :=
      fun u (hu : Real.exp 1 ≤ u) ↦ (zero_lt_one.trans_le (one_le_log_of_exp_le hu)).ne'
    exact (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hu_ne u hu)).mul
      ((Real.continuousOn_log.mono hu_ne).rpow_const fun u hu ↦ Or.inl (hlog_ne u hu))
  have hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)) := by
    let F' : ℝ → ℝ := fun u ↦
      u ^ (-β) * u⁻¹ * (Real.log u) ^ (γ - 1) * (-β * Real.log u + γ)
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := F')
      (convex_Ici (Real.exp 1)) hF_cont ?_ ?_
    · intro u hu
      rw [interior_Ici] at hu
      have hu_gt : Real.exp 1 < u := hu
      have hu_pos : 0 < u := (Real.exp_pos 1).trans hu_gt
      have hlog_gt1 : 1 < Real.log u := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hu_gt
      have hlog_pos : 0 < Real.log u := zero_lt_one.trans hlog_gt1
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (-β)) ((-β) * u ^ (-β - 1)) u := by
        simpa using (hasDerivAt_id u).rpow_const (p := -β) (Or.inl hu_pos.ne')
      have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ γ)
          (u⁻¹ * γ * (Real.log u) ^ (γ - 1)) u :=
        (Real.hasDerivAt_log hu_pos.ne').rpow_const (Or.inl hlog_pos.ne')
      have hmul := hd1.mul hd2
      have hF'_eq : ((-β) * u ^ (-β - 1)) * (Real.log u) ^ γ +
          u ^ (-β) * (u⁻¹ * γ * (Real.log u) ^ (γ - 1)) = F' u := by
        have h1 : u ^ (-β - 1) = u ^ (-β) * u⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_neg_one]
        have h2 : (Real.log u) ^ γ = Real.log u * (Real.log u) ^ (γ - 1) := by
          rw [show Real.log u * (Real.log u) ^ (γ - 1) =
              (Real.log u) ^ (1 : ℝ) * (Real.log u) ^ (γ - 1) by rw [Real.rpow_one],
            ← Real.rpow_add hlog_pos]
          congr 1; ring
        rw [h1, h2]
        dsimp only [F']; ring
      rw [hF'_eq] at hmul
      exact hmul.hasDerivWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu_gt : Real.exp 1 < u := hu
      have hu_pos : 0 < u := (Real.exp_pos 1).trans hu_gt
      have hlog_gt1 : 1 < Real.log u := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hu_gt
      have hlog_pos : 0 < Real.log u := zero_lt_one.trans hlog_gt1
      have hneg : -β * Real.log u + γ < 0 := by nlinarith
      have hpos_pre : 0 < u ^ (-β) * u⁻¹ * (Real.log u) ^ (γ - 1) :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos hu_pos _) (inv_pos.mpr hu_pos))
          (Real.rpow_pos_of_pos hlog_pos _)
      exact mul_neg_of_pos_of_neg hpos_pre hneg
  have hF_pos : ∀ u ≥ Real.exp 1, 0 < F u := fun u hu ↦ by
    have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
    have hlog_pos : 0 < Real.log u :=
      Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hu)
    exact mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hlog_pos _)
  have hF_top : F (Real.exp 1) < 1 := by
    dsimp only [F]
    rw [Real.log_exp, Real.one_rpow, mul_one, Real.rpow_neg (Real.exp_pos 1).le]
    exact inv_lt_one_of_one_lt₀
      (Real.one_lt_rpow (Real.one_lt_exp_iff.mpr zero_lt_one) (by linarith))
  obtain ⟨C_maj, hC_maj_pos, h_maj⟩ := mdt_rpow_log_le_mul_rpow (γ := γ) hβ
  have hF_lim : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_rpow_neg (by linarith : 0 < (β + 2) / 2)
      (fun u hu ↦ (hF_pos u hu).le) h_maj
  obtain ⟨hprob, h_indep, h_id, h_cent, h_tail⟩ := iid_symmQuantileRV_realization
    hF_cont hF_anti hF_pos hF_top hF_lim hC_maj_pos.le (by linarith) h_maj
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi (fun _ : ℕ ↦ ceUnitProb), hprob,
    fun i ω ↦ symmQuantileRV F (ω i), h_indep, h_id, h_cent, ?_, h_tail, ?_⟩
  · refine ⟨hβ, Asymptotics.isSlowlyVarying_const zero_lt_one, continuousOn_const,
      fun _ _ ↦ zero_lt_one, fun u hu ↦ ?_⟩
    rw [h_tail u hu, mul_one]
  · intro u hu
    change F u ≤ uniformTail (Measure.infinitePi (fun _ : ℕ ↦ ceUnitProb))
      (fun i ω ↦ symmQuantileRV F (ω i)) u
    rw [← h_tail u hu]
    exact tailProb_zero_le_uniformTail (Measure.infinitePi (fun _ : ℕ ↦ ceUnitProb))
      (fun i ω ↦ symmQuantileRV F (ω i)) u

/-- Example I sharpness witness (Eq. (16)) for all $\beta > 2$ and
$\gamma \in \mathbb{R}$ (including $\gamma \ge \beta$): constructs an i.i.d. centered real sequence
$(\xi_i)$ in $\mathrm{MDT}(\beta, \gamma, 1)$ whose single-variable and uniform tails satisfy
$c_0 u^{-\beta} (\ln u)^\gamma \le T[\xi_0](u) \le Q[\xi](u)$ for all $u \ge e$. -/
theorem exists_iid_mdt_asymptotic_witness {β γ : ℝ} (hβ : 2 < β) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ξ : ℕ → Ω → ℝ) (c₀ : ℝ), 0 < c₀ ∧
      iIndepFun ξ μ ∧ (∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) ∧
        IsWeaklyCentered μ (ξ 0) ∧ HasMDT μ (ξ 0) β γ (fun _ ↦ 1) ∧
        (∀ u ≥ Real.exp 1, c₀ * u ^ (-β) * (Real.log u) ^ γ ≤ tailProb μ (ξ 0) u) ∧
        (∀ u ≥ Real.exp 1, c₀ * u ^ (-β) * (Real.log u) ^ γ ≤ uniformTail μ ξ u) := by
  by_cases hγβ : γ < β
  · obtain ⟨Ω, mΩ, μ, hprob, ξ, hindep, hid, hcent, hmdt, htail, hq⟩ :=
      exists_iid_mdt_exact_witness_of_lt_beta hβ hγβ
    refine ⟨Ω, mΩ, μ, hprob, ξ, 1, zero_lt_one, hindep, hid, hcent, hmdt, ?_, ?_⟩
    · intro u hu; rw [one_mul, htail u hu]
    · intro u hu; rw [one_mul]; exact hq u hu
  · push Not at hγβ
    have hγ_nn : 0 ≤ γ := by linarith
    set K : ℝ := Real.exp (max 1 (γ / β))
    have hK_exp1 : Real.exp 1 ≤ K := Real.exp_le_exp.mpr (le_max_left _ _)
    have hK_pos : 0 < K := Real.exp_pos _
    set c₀ : ℝ := ((Real.log (1 + K) + 1) ^ γ)⁻¹
    have hlogK1_pos : 0 < Real.log (1 + K) + 1 := by
      have : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
      linarith
    have hc₀_pos : 0 < c₀ := inv_pos.mpr (Real.rpow_pos_of_pos hlogK1_pos _)
    let F : ℝ → ℝ := fun u ↦ c₀ * u ^ (-β) * (Real.log (u + K)) ^ γ
    have hlog_uK_gt1 : ∀ u ≥ Real.exp 1, 1 < Real.log (u + K) := fun u hu ↦ by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
    have hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)) := by
      have hu_ne : ∀ u ∈ Set.Ici (Real.exp 1), u ≠ 0 :=
        fun u (hu : Real.exp 1 ≤ u) ↦ ((Real.exp_pos 1).trans_le hu).ne'
      have huK_ne : ∀ u ∈ Set.Ici (Real.exp 1), u + K ≠ 0 :=
        fun u (hu : Real.exp 1 ≤ u) ↦
          (lt_add_of_lt_of_pos ((Real.exp_pos 1).trans_le hu) hK_pos).ne'
      have hlog_ne : ∀ u ∈ Set.Ici (Real.exp 1), Real.log (u + K) ≠ 0 :=
        fun u hu ↦ (zero_lt_one.trans (hlog_uK_gt1 u hu)).ne'
      have hlog_uK : ContinuousOn (fun u : ℝ ↦ Real.log (u + K)) (Set.Ici (Real.exp 1)) :=
        Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) huK_ne
      exact (continuousOn_const.mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hu_ne u hu))).mul
        (hlog_uK.rpow_const fun u hu ↦ Or.inl (hlog_ne u hu))
    have hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)) := by
      let F' : ℝ → ℝ := fun u ↦
        c₀ * u ^ (-β) * u⁻¹ * (Real.log (u + K)) ^ (γ - 1) *
          (-β * Real.log (u + K) + γ * (u / (u + K)))
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := F')
        (convex_Ici (Real.exp 1)) hF_cont ?_ ?_
      · intro u hu
        rw [interior_Ici] at hu
        have hu_gt : Real.exp 1 < u := hu
        have hu_pos : 0 < u := (Real.exp_pos 1).trans hu_gt
        have huK_pos : 0 < u + K := by positivity
        have hlog_pos : 0 < Real.log (u + K) := zero_lt_one.trans (hlog_uK_gt1 u hu_gt.le)
        have hd1 : HasDerivAt (fun x : ℝ ↦ c₀ * x ^ (-β)) (c₀ * ((-β) * u ^ (-β - 1))) u := by
          simpa using ((hasDerivAt_id u).rpow_const (p := -β) (Or.inl hu_pos.ne')).const_mul c₀
        have hd_add : HasDerivAt (fun x : ℝ ↦ x + K) 1 u := by
          simpa using (hasDerivAt_id u).add_const K
        have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (x + K)) ((u + K)⁻¹) u := by
          simpa [Function.comp_def] using (Real.hasDerivAt_log huK_pos.ne').comp u hd_add
        have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.log (x + K)) ^ γ)
            ((u + K)⁻¹ * γ * (Real.log (u + K)) ^ (γ - 1)) u :=
          hd_log.rpow_const (Or.inl hlog_pos.ne')
        have hmul := hd1.mul hd2
        have hF'_eq : (c₀ * ((-β) * u ^ (-β - 1))) * (Real.log (u + K)) ^ γ +
            (c₀ * u ^ (-β)) * ((u + K)⁻¹ * γ * (Real.log (u + K)) ^ (γ - 1)) = F' u := by
          have h1 : u ^ (-β - 1) = u ^ (-β) * u⁻¹ := by
            rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_neg_one]
          have h2 : (Real.log (u + K)) ^ γ =
              Real.log (u + K) * (Real.log (u + K)) ^ (γ - 1) := by
            rw [show Real.log (u + K) * (Real.log (u + K)) ^ (γ - 1) =
                (Real.log (u + K)) ^ (1 : ℝ) * (Real.log (u + K)) ^ (γ - 1) by
                  rw [Real.rpow_one],
              ← Real.rpow_add hlog_pos]
            congr 1; ring
          have h3 : (u + K)⁻¹ = u⁻¹ * (u / (u + K)) := by
            field_simp [hu_pos.ne', huK_pos.ne']
          rw [h1, h2, h3]
          dsimp only [F']; ring
        rw [hF'_eq] at hmul
        exact hmul.hasDerivWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu_gt : Real.exp 1 < u := hu
        have hu_pos : 0 < u := (Real.exp_pos 1).trans hu_gt
        have huK_pos : 0 < u + K := by positivity
        have hlog_pos : 0 < Real.log (u + K) := zero_lt_one.trans (hlog_uK_gt1 u hu_gt.le)
        have hlog_gt_ratio : γ / β < Real.log (u + K) := by
          have h1 : Real.exp (γ / β) ≤ K := Real.exp_le_exp.mpr (le_max_right _ _)
          have h2 : Real.exp (γ / β) < u + K := by linarith
          rw [← Real.log_exp (γ / β)]
          exact Real.log_lt_log (Real.exp_pos _) h2
        have hratio_lt1 : u / (u + K) ≤ 1 := (div_le_one huK_pos).mpr (by linarith)
        have hneg : -β * Real.log (u + K) + γ * (u / (u + K)) < 0 := by
          have h1 : γ < β * Real.log (u + K) := by
            rw [mul_comm]
            exact (div_lt_iff₀ (by linarith : 0 < β)).mp hlog_gt_ratio
          have h2 : γ * (u / (u + K)) ≤ γ := mul_le_of_le_one_right hγ_nn hratio_lt1
          linarith
        have hpos_pre : 0 < c₀ * u ^ (-β) * u⁻¹ * (Real.log (u + K)) ^ (γ - 1) :=
          mul_pos (mul_pos (mul_pos hc₀_pos (Real.rpow_pos_of_pos hu_pos _))
            (inv_pos.mpr hu_pos)) (Real.rpow_pos_of_pos hlog_pos _)
        exact mul_neg_of_pos_of_neg hpos_pre hneg
    have hF_pos : ∀ u ≥ Real.exp 1, 0 < F u := fun u hu ↦ by
      have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
      have hlog_pos : 0 < Real.log (u + K) := zero_lt_one.trans (hlog_uK_gt1 u hu)
      exact mul_pos (mul_pos hc₀_pos (Real.rpow_pos_of_pos hu_pos _))
        (Real.rpow_pos_of_pos hlog_pos _)
    have hF_le_mdt : ∀ u ≥ Real.exp 1, F u ≤ u ^ (-β) * (Real.log u) ^ γ := fun u hu ↦ by
      have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
      have hu_ge1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans hu
      have hlog_u_ge1 : 1 ≤ Real.log u := one_le_log_of_exp_le hu
      have hlog_u_pos : 0 < Real.log u := zero_lt_one.trans_le hlog_u_ge1
      have huK_le : u + K ≤ (1 + K) * u := by nlinarith [hK_pos]
      have hlog_uK_le : Real.log (u + K) ≤ (Real.log (1 + K) + 1) * Real.log u := by
        have h1 : Real.log (u + K) ≤ Real.log ((1 + K) * u) :=
          Real.log_le_log (by positivity) huK_le
        rw [Real.log_mul (by positivity) hu_pos.ne'] at h1
        have h2 : Real.log (1 + K) ≤ Real.log (1 + K) * Real.log u :=
          le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hlog_u_ge1
        linarith
      have hrpow_le : (Real.log (u + K)) ^ γ ≤
          (Real.log (1 + K) + 1) ^ γ * (Real.log u) ^ γ := by
        calc (Real.log (u + K)) ^ γ
            ≤ ((Real.log (1 + K) + 1) * Real.log u) ^ γ :=
              Real.rpow_le_rpow (zero_lt_one.trans (hlog_uK_gt1 u hu)).le hlog_uK_le hγ_nn
          _ = (Real.log (1 + K) + 1) ^ γ * (Real.log u) ^ γ :=
              Real.mul_rpow hlogK1_pos.le hlog_u_pos.le
      calc F u = u ^ (-β) * (c₀ * (Real.log (u + K)) ^ γ) := by dsimp [F]; ring
        _ ≤ u ^ (-β) * (c₀ * ((Real.log (1 + K) + 1) ^ γ * (Real.log u) ^ γ)) := by gcongr
        _ = u ^ (-β) * ((c₀ * (Real.log (1 + K) + 1) ^ γ) * (Real.log u) ^ γ) := by ring
        _ = u ^ (-β) * (Real.log u) ^ γ := by
            dsimp only [c₀]
            rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hlogK1_pos _).ne', one_mul]
    have hF_top : F (Real.exp 1) < 1 := by
      have h1 := hF_le_mdt (Real.exp 1) le_rfl
      rw [Real.log_exp, Real.one_rpow, mul_one, Real.rpow_neg (Real.exp_pos 1).le] at h1
      exact h1.trans_lt (inv_lt_one_of_one_lt₀
        (Real.one_lt_rpow (Real.one_lt_exp_iff.mpr zero_lt_one) (by linarith)))
    obtain ⟨C_maj, hC_maj_pos, h_maj⟩ := mdt_rpow_log_le_mul_rpow (γ := γ) hβ
    have hF_maj : ∀ u ≥ Real.exp 1, F u ≤ C_maj * u ^ (-((β + 2) / 2)) :=
      fun u hu ↦ (hF_le_mdt u hu).trans (h_maj u hu)
    have hF_lim : Tendsto F atTop (𝓝 0) :=
      tendsto_zero_of_le_mul_rpow_neg (by linarith : 0 < (β + 2) / 2)
        (fun u hu ↦ (hF_pos u hu).le) hF_maj
    obtain ⟨hprob, h_indep, h_id, h_cent, h_tail⟩ := iid_symmQuantileRV_realization
      hF_cont hF_anti hF_pos hF_top hF_lim hC_maj_pos.le (by linarith) hF_maj
    have hlow_F : ∀ u ≥ Real.exp 1, c₀ * u ^ (-β) * (Real.log u) ^ γ ≤ F u := fun u hu ↦ by
      have hlog_u_pos : 0 < Real.log u :=
        Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hu)
      have hlog_le : Real.log u ≤ Real.log (u + K) :=
        Real.log_le_log ((Real.exp_pos 1).trans_le hu) (by linarith)
      have hrpow_le : (Real.log u) ^ γ ≤ (Real.log (u + K)) ^ γ :=
        Real.rpow_le_rpow hlog_u_pos.le hlog_le hγ_nn
      dsimp only [F]
      exact mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hc₀_pos.le
        (Real.rpow_nonneg ((Real.exp_pos 1).trans_le hu).le _))
    refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi (fun _ : ℕ ↦ ceUnitProb), hprob,
      fun i ω ↦ symmQuantileRV F (ω i), c₀, hc₀_pos, h_indep, h_id, h_cent, ?_, ?_, ?_⟩
    · refine ⟨hβ, Asymptotics.isSlowlyVarying_const zero_lt_one, continuousOn_const,
        fun _ _ ↦ zero_lt_one, fun u hu ↦ ?_⟩
      rw [h_tail u hu, mul_one]
      exact hF_le_mdt u hu
    · intro u hu; rw [h_tail u hu]; exact hlow_F u hu
    · intro u hu; exact (hlow_F u hu).trans ((h_tail u hu).symm.trans_le
        (tailProb_zero_le_uniformTail (Measure.infinitePi (fun _ : ℕ ↦ ceUnitProb))
          (fun i ω ↦ symmQuantileRV F (ω i)) u))

end SharpnessWitnesses

section ExampleTwo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Example II sharp uniform tail bound ($\gamma = -1$): for i.i.d. weakly centered real random
variables $(\xi_i)$ in $\mathrm{MDT}(\beta, -1, V)$,
$Q[\xi](u) \le C_2 u^{-\beta} \bigl(1 + \int_1^{\ln u} y^{-1} V(y)\,dy\bigr)$ for $u \ge e$. -/
theorem example_2_uniformTail_sharp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β : ℝ} {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β (-1) V) :
    ∃ C₂ > 0, ∀ u ≥ Real.exp 1,
      uniformTail μ ξ u ≤
        C₂ * u ^ (-β) * (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) := by
  obtain ⟨C, hC_pos, hC⟩ := theorem_2_1_corrected hξ_indep hξ_id hξ_cent hmdt
  set C' : ℝ := max C 1
  have hC'_ge1 : 1 ≤ C' := le_max_right C 1
  have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'_ge1
  have hβ : 2 < β := hmdt.two_lt_beta
  set K : ℝ := max (1 : ℝ) (1 / (β - 2))
  have hK_one : 1 ≤ K := le_max_left _ _
  have hK_bp : 1 / (β - 2) ≤ K := le_max_right _ _
  set u₀ : ℝ := C' * Real.exp K
  have hu₀_ge : Real.exp 1 ≤ u₀ := by
    calc Real.exp 1 ≤ 1 * Real.exp K := by simpa using Real.exp_le_exp.mpr hK_one
      _ ≤ C' * Real.exp K := mul_le_mul_of_nonneg_right hC'_ge1 (Real.exp_pos _).le
  refine ⟨max (Real.exp 1 * C' ^ β) (u₀ ^ β), by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hint_u_nn : 0 ≤ ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y :=
    setIntegral_nonneg measurableSet_Ioo fun y hy ↦
      mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hy.1).le)
        (hmdt.pos (zero_lt_one.trans hy.1)).le
  have hL_u_ge1 : 1 ≤ 1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y := by linarith
  by_cases hu_big : u₀ ≤ u
  · set w : ℝ := u / C'
    have hw_expK : Real.exp K ≤ w := (le_div_iff₀ hC'_pos).mpr <| by
      calc Real.exp K * C' = C' * Real.exp K := mul_comm _ _
        _ = u₀ := rfl
        _ ≤ u := hu_big
    have hw_exp1 : Real.exp 1 ≤ w := (Real.exp_le_exp.mpr hK_one).trans hw_expK
    have hw_pos : 0 < w := (Real.exp_pos 1).trans_le hw_exp1
    have hlog_w_geK : K ≤ Real.log w := by
      rw [← Real.log_exp K]; exact Real.log_le_log (Real.exp_pos K) hw_expK
    have hlog_w_ge1 : 1 ≤ Real.log w := hK_one.trans hlog_w_geK
    have hlog_w_pos : 0 < Real.log w := zero_lt_one.trans_le hlog_w_ge1
    set p : ℝ := β - 1 / Real.log w
    have hp_ge2 : 2 ≤ p := two_le_sub_inv_of_bp_le hβ hK_bp hlog_w_geK hlog_w_pos
    have hp_ltβ : p < β := by dsimp only [p]; linarith [one_div_pos.mpr hlog_w_pos]
    have hbp_eq : 1 / (β - p) = Real.log w := by dsimp only [p]; ring_nf; rw [inv_inv]
    set L_w : ℝ := 1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log w), y⁻¹ * V y
    have hθ_eq : thetaProfileCorrected β (-1) V p = L_w := by
      rw [thetaProfileCorrected_of_eq_neg_one, hbp_eq]
    have hint_w_nn : 0 ≤ ∫ y in Set.Ioo (1 : ℝ) (Real.log w), y⁻¹ * V y :=
      setIntegral_nonneg measurableSet_Ioo fun y hy ↦
        mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hy.1).le)
          (hmdt.pos (zero_lt_one.trans hy.1)).le
    have hLw_pos : 0 < L_w := by dsimp [L_w]; linarith
    set r : ℝ := p * Real.log w - Real.log (thetaProfileCorrected β (-1) V p)
    have hr_le : (r : EReal) ≤ regionalYoungFenchel (β : EReal)
        (fun q ↦ Real.log (thetaProfileCorrected β (-1) V q)) (Real.log w) :=
      le_regionalYoungFenchel (y := Real.log w)
        (ν := fun q ↦ Real.log (thetaProfileCorrected β (-1) V q))
        hp_ge2 (EReal.coe_lt_coe_iff.mpr hp_ltβ)
    have hQ_Cw : uniformTail μ ξ u ≤ Real.exp (-r) := by
      have hC'w : C' * w = u := mul_div_cancel₀ u hC'_pos.ne'
      have hCw_le : C * w ≤ u := by
        rw [← hC'w]
        exact mul_le_mul_of_nonneg_right (le_max_left C 1) hw_pos.le
      exact (uniformTail_anti μ ξ hCw_le).trans (hC w hw_exp1 r hr_le)
    have hexp_r_eq : Real.exp (-r) = Real.exp 1 * w ^ (-β) * L_w := by
      have hpr : p * Real.log w = β * Real.log w - 1 := by
        dsimp only [p]; rw [sub_mul, one_div_mul_cancel hlog_w_pos.ne']
      have hr_neg : -r = 1 + (-β) * Real.log w + Real.log L_w := by
        dsimp only [r]; rw [hpr, hθ_eq]; ring
      rw [hr_neg, Real.exp_add, Real.exp_add, Real.exp_log hLw_pos,
        mul_comm (-β) (Real.log w), ← Real.rpow_def_of_pos hw_pos]
    have hw_rpow : w ^ (-β) = C' ^ β * u ^ (-β) := by
      dsimp only [w]
      rw [Real.div_rpow hu_pos.le hC'_pos.le, div_eq_mul_inv, Real.rpow_neg hC'_pos.le, inv_inv,
        mul_comm]
    have hLw_le_Lu : L_w ≤ 1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y := by
      have hlog_le : Real.log w ≤ Real.log u := by
        rw [Real.log_div hu_pos.ne' hC'_pos.ne']
        linarith [Real.log_nonneg hC'_ge1]
      have hint_u := integrableOn_inv_mul_Ioo hmdt.continuousOn (Real.log u)
      have hnn_u : 0 ≤ᵐ[volume.restrict (Set.Ioo (1 : ℝ) (Real.log u))]
          fun y : ℝ ↦ y⁻¹ * V y :=
        (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦
          mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hy.1).le)
            (hmdt.pos (zero_lt_one.trans hy.1)).le
      have hsub := setIntegral_mono_set hint_u hnn_u
        (ae_of_all _ fun _ hx ↦ Set.Ioo_subset_Ioo le_rfl hlog_le hx)
      dsimp only [L_w]; linarith
    calc uniformTail μ ξ u
        ≤ Real.exp 1 * (C' ^ β * u ^ (-β)) * L_w := by rwa [hexp_r_eq, hw_rpow] at hQ_Cw
      _ ≤ (Real.exp 1 * C' ^ β) * u ^ (-β) *
            (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) := by
          calc Real.exp 1 * (C' ^ β * u ^ (-β)) * L_w
              ≤ Real.exp 1 * (C' ^ β * u ^ (-β)) *
                  (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) :=
                mul_le_mul_of_nonneg_left hLw_le_Lu (by positivity)
            _ = (Real.exp 1 * C' ^ β) * u ^ (-β) *
                  (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) := by ring
      _ ≤ max (Real.exp 1 * C' ^ β) (u₀ ^ β) * u ^ (-β) *
            (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) := by
          gcongr; exact le_max_left _ _
  · push Not at hu_big
    have hu_le_u₀ : u ^ (-β) * u₀ ^ β ≥ 1 := by
      have h1 : 1 ≤ (u₀ / u) ^ β :=
        Real.one_le_rpow ((one_le_div hu_pos).mpr hu_big.le) (by linarith)
      rwa [Real.div_rpow ((Real.exp_pos 1).trans_le hu₀_ge).le hu_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hu_pos.le, mul_comm] at h1
    calc uniformTail μ ξ u ≤ 1 := uniformTail_le_one μ ξ u
      _ ≤ u₀ ^ β * u ^ (-β) * 1 := by nlinarith
      _ ≤ u₀ ^ β * u ^ (-β) *
            (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) := by
          gcongr
      _ ≤ max (Real.exp 1 * C' ^ β) (u₀ ^ β) * u ^ (-β) *
            (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) := by
          gcongr; exact le_max_right _ _

/-- Example II literal bound (`\gamma = -1`, `main.tex:530`): under i.i.d. centered
$\mathrm{MDT}(\beta, -1, V)$, $Q[\xi](u) \le C_2 \ln(\ln u)\,V(\ln u)$ for all
$u \ge e^e$. -/
theorem example_2_uniformTail_literal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β : ℝ} {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β (-1) V) :
    ∃ C₂ > 0, ∀ u ≥ Real.exp (Real.exp 1),
      uniformTail μ ξ u ≤ C₂ * Real.log (Real.log u) * V (Real.log u) := by
  obtain ⟨C_s, hC_s_pos, hC_s⟩ := example_2_uniformTail_sharp hξ_indep hξ_id hξ_cent hmdt
  obtain ⟨T, _, _, hpotter⟩ := exists_potter_bound_Ioi
    hmdt.isSlowlyVarying hmdt.continuousOn (by norm_num : (0 : ℝ) < 1 / 2)
  set y₀ : ℝ := max T 1
  have hy₀_T : T ≤ y₀ := le_max_left _ _
  have hy₀_1 : 1 ≤ y₀ := le_max_right _ _
  have hy₀_pos : 0 < y₀ := zero_lt_one.trans_le hy₀_1
  have hVy₀_pos : 0 < V y₀ := hmdt.pos hy₀_pos
  have hcont_loc : ContinuousOn (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ)) * V y) (Set.Icc 1 y₀) :=
    ((continuousOn_id (s := Set.Icc (1 : ℝ) y₀)).rpow_const fun _ hy ↦
      Or.inl (zero_lt_one.trans_le hy.1).ne').mul
      (hmdt.continuousOn.mono fun _ hy ↦ zero_lt_one.trans_le hy.1)
  obtain ⟨y_m, _, hy_m_ge⟩ := isCompact_Icc.exists_isMaxOn
    ⟨1, Set.left_mem_Icc.mpr hy₀_1⟩ hcont_loc
  set M_loc : ℝ := max 1 (y_m ^ (-(1 / 2 : ℝ)) * V y_m)
  set A₁ : ℝ := max M_loc (2 * V y₀ * y₀ ^ (-(1 / 2 : ℝ)))
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (le_max_left _ _)
  have hV_upper : ∀ y ≥ 1, V y ≤ A₁ * y ^ (1 / 2 : ℝ) := fun y hy ↦ by
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    by_cases hy_le : y ≤ y₀
    · have h1 : y ^ (-(1 / 2 : ℝ)) * V y ≤ A₁ := (hy_m_ge ⟨hy, hy_le⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy_pos.le (1 / 2 : ℝ))
      rwa [mul_assoc, mul_comm (V y), ← mul_assoc, ← Real.rpow_add hy_pos,
        neg_add_cancel, Real.rpow_zero, one_mul] at h2
    · push Not at hy_le
      have hpot := hpotter y₀ hy₀_T y (hy₀_T.trans hy_le.le)
      rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hy₀_pos).mpr hy_le.le) (by norm_num),
        div_le_iff₀ hVy₀_pos, Real.div_rpow hy_pos.le hy₀_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hy₀_pos.le] at hpot
      calc V y ≤ 2 * (y ^ (1 / 2 : ℝ) * y₀ ^ (-(1 / 2 : ℝ))) * V y₀ := hpot
        _ = (2 * V y₀ * y₀ ^ (-(1 / 2 : ℝ))) * y ^ (1 / 2 : ℝ) := by ring
        _ ≤ A₁ * y ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy_pos.le _)
  set c_V : ℝ := V y₀ / (2 * y₀ ^ (1 / 2 : ℝ))
  have hc_V_pos : 0 < c_V := by positivity
  set u₀ : ℝ := Real.exp (max y₀ (Real.exp 1))
  have hu₀_ee : Real.exp (Real.exp 1) ≤ u₀ := Real.exp_le_exp.mpr (le_max_right _ _)
  let f : ℝ → ℝ := fun u ↦ Real.log (Real.log u) * V (Real.log u)
  have hf_cont : ContinuousOn f (Set.Icc (Real.exp (Real.exp 1)) u₀) := by
    have hu_ne : ∀ u ∈ Set.Icc (Real.exp (Real.exp 1)) u₀, u ≠ 0 :=
      fun u hu ↦ ((Real.exp_pos _).trans_le hu.1).ne'
    have hlog_ne : ∀ u ∈ Set.Icc (Real.exp (Real.exp 1)) u₀, Real.log u ≠ 0 :=
      fun u hu ↦ ((Real.exp_pos 1).trans_le (exp_le_log_of_exp_exp_le hu.1)).ne'
    have hlog_cont : ContinuousOn Real.log (Set.Icc (Real.exp (Real.exp 1)) u₀) :=
      Real.continuousOn_log.mono hu_ne
    exact (Real.continuousOn_log.comp hlog_cont hlog_ne).mul
      (continuousOn_log_mul_sv hmdt.continuousOn
        (Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)))
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨Real.exp (Real.exp 1), Set.left_mem_Icc.mpr hu₀_ee⟩ hf_cont
  have hlog_min_e : Real.exp 1 ≤ Real.log u_min := exp_le_log_of_exp_exp_le hu_min_mem.1
  have hlog_min_pos : 0 < Real.log u_min := (Real.exp_pos 1).trans_le hlog_min_e
  have hloglog_min : 1 ≤ Real.log (Real.log u_min) := one_le_log_of_exp_le hlog_min_e
  set m : ℝ := f u_min
  have hm_pos : 0 < m := mul_pos (zero_lt_one.trans_le hloglog_min) (hmdt.pos hlog_min_pos)
  set C_big : ℝ := C_s * (1 + 2 * A₁) / c_V
  refine ⟨max C_big (1 / m), by positivity, fun u hu ↦ ?_⟩
  have hu_e : Real.exp 1 ≤ u := (Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)).trans hu
  have hlog_ge_e : Real.exp 1 ≤ Real.log u := exp_le_log_of_exp_exp_le hu
  have hlog_gt1 : 1 < Real.log u := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hlog_ge_e
  have hlog_pos : 0 < Real.log u := zero_lt_one.trans hlog_gt1
  have hloglog_ge1 : 1 ≤ Real.log (Real.log u) := one_le_log_of_exp_le hlog_ge_e
  have hfu_nn : 0 ≤ f u :=
    mul_nonneg (zero_le_one.trans hloglog_ge1) (hmdt.pos hlog_pos).le
  by_cases hu_big : u₀ ≤ u
  · have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu_e
    have hlog_ge_y₀ : y₀ ≤ Real.log u := by
      have h1 : Real.exp y₀ ≤ u₀ := Real.exp_le_exp.mpr (le_max_left _ _)
      rw [← Real.log_exp y₀]; exact Real.log_le_log (Real.exp_pos _) (h1.trans hu_big)
    have hint_le : ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y ≤
        2 * A₁ * (Real.log u) ^ (1 / 2 : ℝ) := by
      have hint_u := integrableOn_inv_mul_Ioo hmdt.continuousOn (Real.log u)
      have hint_rhs : IntegrableOn (fun y : ℝ ↦ A₁ * y ^ (-(1 / 2 : ℝ)))
          (Set.Ioo (1 : ℝ) (Real.log u)) :=
        ((continuousOn_const.mul ((continuousOn_id (s := Set.Icc (1 : ℝ) (Real.log u))).rpow_const
          fun _ hy ↦ Or.inl (zero_lt_one.trans_le hy.1).ne')).integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have hmono := setIntegral_mono_on hint_u hint_rhs measurableSet_Ioo fun y hy ↦ by
        have hy_pos : 0 < y := zero_lt_one.trans hy.1
        calc y⁻¹ * V y ≤ y⁻¹ * (A₁ * y ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hV_upper y hy.1.le) (inv_nonneg.mpr hy_pos.le)
          _ = A₁ * (y ^ (-1 : ℝ) * y ^ (1 / 2 : ℝ)) := by rw [Real.rpow_neg_one]; ring
          _ = A₁ * y ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hy_pos, show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num]
      have heval : ∫ y in Set.Ioo (1 : ℝ) (Real.log u), A₁ * y ^ (-(1 / 2 : ℝ)) =
          A₁ * (2 * (Real.log u) ^ (1 / 2 : ℝ) - 2) := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hlog_gt1.le,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
          Real.one_rpow, show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num]
        ring
      have h2 :
          A₁ * (2 * (Real.log u) ^ (1 / 2 : ℝ) - 2) ≤ 2 * A₁ * (Real.log u) ^ (1 / 2 : ℝ) := by
        nlinarith [hA₁_pos]
      exact hmono.trans (heval.trans_le h2)
    have h1_int_le : 1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y ≤
        (1 + 2 * A₁) * (Real.log u) ^ (1 / 2 : ℝ) := by
      have hsqrt_ge1 : (1 : ℝ) ≤ (Real.log u) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow hlog_gt1.le (by norm_num)
      linarith
    have hV_low : c_V * (Real.log u) ^ (-(1 / 2 : ℝ)) ≤ V (Real.log u) := by
      have hpot := hpotter (Real.log u) (hy₀_T.trans hlog_ge_y₀) y₀ hy₀_T
      rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hy₀_pos hlog_pos)
          ((div_le_one hlog_pos).mpr hlog_ge_y₀) (by norm_num),
        Real.rpow_neg (div_pos hy₀_pos hlog_pos).le,
        ← Real.inv_rpow (div_pos hy₀_pos hlog_pos).le, inv_div,
        Real.div_rpow hlog_pos.le hy₀_pos.le,
        div_le_iff₀ (hmdt.pos hlog_pos)] at hpot
      dsimp only [c_V]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), Real.rpow_neg hlog_pos.le]
      calc V y₀ * ((Real.log u) ^ (1 / 2 : ℝ))⁻¹
          ≤ 2 * ((Real.log u) ^ (1 / 2 : ℝ) / y₀ ^ (1 / 2 : ℝ)) * V (Real.log u) *
              ((Real.log u) ^ (1 / 2 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hpot (inv_nonneg.mpr (Real.rpow_nonneg hlog_pos.le _))
        _ = V (Real.log u) * (2 / y₀ ^ (1 / 2 : ℝ)) := by
            field_simp [(Real.rpow_pos_of_pos hlog_pos (1 / 2 : ℝ)).ne',
              (Real.rpow_pos_of_pos hy₀_pos (1 / 2 : ℝ)).ne']
        _ = V (Real.log u) * (2 * y₀ ^ (1 / 2 : ℝ)) / (y₀ ^ (1 / 2 : ℝ) * y₀ ^ (1 / 2 : ℝ)) := by
            field_simp [(Real.rpow_pos_of_pos hy₀_pos (1 / 2 : ℝ)).ne']
        _ ≤ V (Real.log u) * (2 * y₀ ^ (1 / 2 : ℝ)) := by
            have hy₀_sqrt_ge1 : (1 : ℝ) ≤ y₀ ^ (1 / 2 : ℝ) * y₀ ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hy₀_pos]; norm_num; exact hy₀_1
            exact div_le_self (mul_nonneg (hmdt.pos hlog_pos).le (by positivity)) hy₀_sqrt_ge1
    have hu_log_le : u ^ (-β) * Real.log u ≤ 1 :=
      rpow_neg_mul_log_le_one hmdt.two_lt_beta hu_e
    have h_step : C_s * u ^ (-β) * (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) ≤
        C_big * f u := by
      have hsqrt_id : (Real.log u) ^ (1 / 2 : ℝ) =
          Real.log u * (Real.log u) ^ (-(1 / 2 : ℝ)) := by
        rw [show Real.log u * (Real.log u) ^ (-(1 / 2 : ℝ)) =
            (Real.log u) ^ (1 : ℝ) * (Real.log u) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hlog_pos]
        congr 1; norm_num
      have hV_mul : (Real.log u) ^ (-(1 / 2 : ℝ)) ≤ c_V⁻¹ * V (Real.log u) := by
        have h1 := mul_le_mul_of_nonneg_left hV_low (inv_nonneg.mpr hc_V_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_V_pos.ne', one_mul] at h1
      calc C_s * u ^ (-β) * (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y)
          ≤ C_s * u ^ (-β) * ((1 + 2 * A₁) * (Real.log u) ^ (1 / 2 : ℝ)) := by gcongr
        _ = C_s * (1 + 2 * A₁) * (u ^ (-β) * Real.log u) * (Real.log u) ^ (-(1 / 2 : ℝ)) := by
            rw [hsqrt_id]; ring
        _ ≤ C_s * (1 + 2 * A₁) * 1 * (c_V⁻¹ * V (Real.log u)) := by
            gcongr
        _ = C_big * (1 * V (Real.log u)) := by dsimp [C_big]; ring
        _ ≤ C_big * f u := by
            dsimp only [f]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hloglog_ge1 (hmdt.pos hlog_pos).le)
              (by dsimp [C_big]; positivity)
    exact (((hC_s u hu_e).trans h_step).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hfu_nn)).trans_eq (by dsimp [f]; ring)
  · push Not at hu_big
    have hm_le : m ≤ f u := hu_min_le ⟨hu, hu_big.le⟩
    have h1 : uniformTail μ ξ u ≤ max C_big (1 / m) * f u :=
      calc uniformTail μ ξ u ≤ 1 := uniformTail_le_one μ ξ u
        _ = (1 / m) * m := (one_div_mul_cancel hm_pos.ne').symm
        _ ≤ (1 / m) * f u := mul_le_mul_of_nonneg_left hm_le (one_div_nonneg.mpr hm_pos.le)
        _ ≤ max C_big (1 / m) * f u := mul_le_mul_of_nonneg_right (le_max_right _ _) hfu_nn
    exact h1.trans_eq (by dsimp [f]; ring)

/-- Example II uniform tail bound ($\gamma = -1$) when $V$ is bounded below by $v_0 > 0$ on
$[1, \infty)$ and quasi-monotone ($V(x) \le C_V V(y)$ for $1 \le x \le y$):
$Q[\xi](u) \le C_2 u^{-\beta} \ln(\ln u)\,V(\ln u)$ for all $u \ge e^e$. -/
theorem example_2_uniformTail_bddBelow_quasi {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β : ℝ} {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β (-1) V)
    (hv₀ : ∃ v₀ > 0, ∀ y ≥ 1, v₀ ≤ V y)
    (hV_quasi : ∃ C_V > 0, ∀ x y, 1 ≤ x → x ≤ y → V x ≤ C_V * V y) :
    ∃ C₂ > 0, ∀ u ≥ Real.exp (Real.exp 1),
      uniformTail μ ξ u ≤ C₂ * u ^ (-β) * Real.log (Real.log u) * V (Real.log u) := by
  obtain ⟨v₀, hv₀_pos, hv₀_le⟩ := hv₀
  obtain ⟨C_V, hCV_pos, hCV⟩ := hV_quasi
  obtain ⟨C_s, hC_s_pos, hC_s⟩ := example_2_uniformTail_sharp hξ_indep hξ_id hξ_cent hmdt
  refine ⟨C_s * (v₀⁻¹ + C_V), mul_pos hC_s_pos (by positivity), fun u hu ↦ ?_⟩
  have hu_e : Real.exp 1 ≤ u :=
    (Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)).trans hu
  have hlog_ge_e : Real.exp 1 ≤ Real.log u := exp_le_log_of_exp_exp_le hu
  have hlog_gt1 : 1 < Real.log u := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hlog_ge_e
  have hlog_pos : 0 < Real.log u := zero_lt_one.trans hlog_gt1
  have hloglog_ge1 : 1 ≤ Real.log (Real.log u) := one_le_log_of_exp_le hlog_ge_e
  have h1_le : 1 ≤ v₀⁻¹ * (Real.log (Real.log u) * V (Real.log u)) := by
    have h1 : v₀ ≤ V (Real.log u) := hv₀_le _ hlog_gt1.le
    have h2 : v₀ ≤ Real.log (Real.log u) * V (Real.log u) :=
      h1.trans (le_mul_of_one_le_left (hmdt.pos hlog_pos).le hloglog_ge1)
    rw [inv_mul_eq_div, one_le_div hv₀_pos]
    exact h2
  have hint_le : ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y ≤
      C_V * Real.log (Real.log u) * V (Real.log u) := by
    have hint_u := integrableOn_inv_mul_Ioo hmdt.continuousOn (Real.log u)
    have hint_rhs : IntegrableOn (fun y : ℝ ↦ (C_V * V (Real.log u)) * y⁻¹)
        (Set.Ioo (1 : ℝ) (Real.log u)) :=
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun _ (hy : _ ∈ Set.Icc 1 (Real.log u)) ↦
        (zero_lt_one.trans_le hy.1).ne')).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hmono := setIntegral_mono_on hint_u hint_rhs measurableSet_Ioo fun y hy ↦ by
      calc y⁻¹ * V y ≤ y⁻¹ * (C_V * V (Real.log u)) :=
            mul_le_mul_of_nonneg_left (hCV y (Real.log u) hy.1.le hy.2.le)
              (inv_nonneg.mpr (zero_lt_one.trans hy.1).le)
        _ = (C_V * V (Real.log u)) * y⁻¹ := mul_comm _ _
    have heval : ∫ y in Set.Ioo (1 : ℝ) (Real.log u), (C_V * V (Real.log u)) * y⁻¹ =
        C_V * Real.log (Real.log u) * V (Real.log u) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlog_gt1.le,
        integral_inv_of_pos zero_lt_one hlog_pos, div_one]
      ring
    exact hmono.trans_eq heval
  have hsum_le : 1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y ≤
      (v₀⁻¹ + C_V) * Real.log (Real.log u) * V (Real.log u) := by
    calc 1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y
        ≤ v₀⁻¹ * (Real.log (Real.log u) * V (Real.log u)) +
            C_V * Real.log (Real.log u) * V (Real.log u) := add_le_add h1_le hint_le
      _ = (v₀⁻¹ + C_V) * Real.log (Real.log u) * V (Real.log u) := by ring
  have hCs_u := hC_s u hu_e
  have h_pos : 0 ≤ C_s * u ^ (-β) :=
    mul_nonneg hC_s_pos.le (Real.rpow_nonneg ((Real.exp_pos 1).trans_le hu_e).le _)
  calc uniformTail μ ξ u
      ≤ C_s * u ^ (-β) * (1 + ∫ y in Set.Ioo (1 : ℝ) (Real.log u), y⁻¹ * V y) := hCs_u
    _ ≤ C_s * u ^ (-β) * ((v₀⁻¹ + C_V) * Real.log (Real.log u) * V (Real.log u)) :=
        mul_le_mul_of_nonneg_left hsum_le h_pos
    _ = (C_s * (v₀⁻¹ + C_V)) * u ^ (-β) * Real.log (Real.log u) * V (Real.log u) := by ring

/-- Lower bound for Example II ($\gamma = -1$, `main.tex:544–548`):
$T[\xi_0](u) \le Q[\xi](u)$ for all $u \ge e^e$. -/
theorem example_2_lower_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) :
    ∀ u ≥ Real.exp (Real.exp 1), tailProb μ (ξ 0) u ≤ uniformTail μ ξ u :=
  fun u _ ↦ tailProb_zero_le_uniformTail μ ξ u

end ExampleTwo

section ExampleThree

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Example III sharp uniform tail bound ($\gamma < -1$): for i.i.d. weakly centered real
random variables $(\xi_i)$ in $\mathrm{MDT}(\beta, \gamma, V)$ with $\gamma < -1$, the uniform
tail satisfies $Q[\xi](u) \le C_3 u^{-\beta}$ for all $u \ge e$. -/
theorem example_3_uniformTail_sharp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β γ : ℝ} (hγ : γ < -1) {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β γ V) :
    ∃ C₃ > 0, ∀ u ≥ Real.exp 1, uniformTail μ ξ u ≤ C₃ * u ^ (-β) := by
  obtain ⟨C, hC_pos, hC⟩ := theorem_2_1_corrected hξ_indep hξ_id hξ_cent hmdt
  set C' : ℝ := max C 1
  have hC'_ge1 : 1 ≤ C' := le_max_right C 1
  have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'_ge1
  have hβ : 2 < β := hmdt.two_lt_beta
  set K : ℝ := max (1 : ℝ) (1 / (β - 2))
  have hK_one : 1 ≤ K := le_max_left _ _
  have hK_bp : 1 / (β - 2) ≤ K := le_max_right _ _
  set u₀ : ℝ := C' * Real.exp K
  have hu₀_ge : Real.exp 1 ≤ u₀ := by
    calc Real.exp 1 ≤ 1 * Real.exp K := by simpa using Real.exp_le_exp.mpr hK_one
      _ ≤ C' * Real.exp K := mul_le_mul_of_nonneg_right hC'_ge1 (Real.exp_pos _).le
  refine ⟨max (Real.exp 1 * C' ^ β) (u₀ ^ β), by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  by_cases hu_big : u₀ ≤ u
  · set w : ℝ := u / C'
    have hw_expK : Real.exp K ≤ w := (le_div_iff₀ hC'_pos).mpr <| by
      calc Real.exp K * C' = C' * Real.exp K := mul_comm _ _
        _ = u₀ := rfl
        _ ≤ u := hu_big
    have hw_exp1 : Real.exp 1 ≤ w := (Real.exp_le_exp.mpr hK_one).trans hw_expK
    have hw_pos : 0 < w := (Real.exp_pos 1).trans_le hw_exp1
    have hlog_w_geK : K ≤ Real.log w := by
      rw [← Real.log_exp K]; exact Real.log_le_log (Real.exp_pos K) hw_expK
    have hlog_w_pos : 0 < Real.log w := zero_lt_one.trans_le (hK_one.trans hlog_w_geK)
    set p : ℝ := β - 1 / Real.log w
    have hp_ge2 : 2 ≤ p := two_le_sub_inv_of_bp_le hβ hK_bp hlog_w_geK hlog_w_pos
    have hp_ltβ : p < β := by dsimp only [p]; linarith [one_div_pos.mpr hlog_w_pos]
    set r : ℝ := p * Real.log w - Real.log (thetaProfileCorrected β γ V p)
    have hr_le : (r : EReal) ≤ regionalYoungFenchel (β : EReal)
        (fun q ↦ Real.log (thetaProfileCorrected β γ V q)) (Real.log w) :=
      le_regionalYoungFenchel (y := Real.log w)
        (ν := fun q ↦ Real.log (thetaProfileCorrected β γ V q))
        hp_ge2 (EReal.coe_lt_coe_iff.mpr hp_ltβ)
    have hQ_Cw : uniformTail μ ξ u ≤ Real.exp (-r) := by
      have hC'w : C' * w = u := mul_div_cancel₀ u hC'_pos.ne'
      have hCw_le : C * w ≤ u := by
        rw [← hC'w]
        exact mul_le_mul_of_nonneg_right (le_max_left C 1) hw_pos.le
      exact (uniformTail_anti μ ξ hCw_le).trans (hC w hw_exp1 r hr_le)
    have hexp_r_eq : Real.exp (-r) = Real.exp 1 * C' ^ β * u ^ (-β) := by
      have hpr : p * Real.log w = β * Real.log w - 1 := by
        dsimp only [p]; rw [sub_mul, one_div_mul_cancel hlog_w_pos.ne']
      have hθ : thetaProfileCorrected β γ V p = 1 :=
        thetaProfileCorrected_of_lt_neg_one hγ V p
      have hr_neg : -r = 1 + (-β) * Real.log w := by
        dsimp only [r]; rw [hpr, hθ, Real.log_one, sub_zero]; ring
      rw [hr_neg, Real.exp_add, mul_comm (-β) (Real.log w), ← Real.rpow_def_of_pos hw_pos]
      dsimp only [w]
      rw [Real.div_rpow hu_pos.le hC'_pos.le, div_eq_mul_inv, Real.rpow_neg hC'_pos.le, inv_inv]
      ring
    rw [hexp_r_eq] at hQ_Cw
    exact hQ_Cw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hu_pos.le _))
  · push Not at hu_big
    have hu_le_u₀ : 1 ≤ u₀ ^ β * u ^ (-β) := by
      have h1 : 1 ≤ (u₀ / u) ^ β :=
        Real.one_le_rpow ((one_le_div hu_pos).mpr hu_big.le) (by linarith)
      rwa [Real.div_rpow ((Real.exp_pos 1).trans_le hu₀_ge).le hu_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hu_pos.le] at h1
    calc uniformTail μ ξ u ≤ 1 := uniformTail_le_one μ ξ u
      _ ≤ u₀ ^ β * u ^ (-β) := hu_le_u₀
      _ ≤ max (Real.exp 1 * C' ^ β) (u₀ ^ β) * u ^ (-β) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu_pos.le _)

/-- Example III literal bound ($\gamma < -1$, `main.tex:539`): under i.i.d. centered
$\mathrm{MDT}(\beta, \gamma, V)$ with $\gamma < -1$, $Q[\xi](u) \le C_3 V(\ln u)$ for all
$u \ge e$. Note that this holds even without the extra hypothesis $\lim_{y \to \infty} V(y) = 0$
stated in `main.tex:536` (and hence in particular when $\lim_{y \to \infty} V(y) = 0$). -/
theorem example_3_uniformTail_literal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β γ : ℝ} (hγ : γ < -1) {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β γ V) :
    ∃ C₃ > 0, ∀ u ≥ Real.exp 1, uniformTail μ ξ u ≤ C₃ * V (Real.log u) := by
  obtain ⟨C_s, hC_s_pos, hC_s⟩ := example_3_uniformTail_sharp hξ_indep hξ_id hξ_cent hγ hmdt
  obtain ⟨T, _, _, hpotter⟩ := exists_potter_bound_Ioi
    hmdt.isSlowlyVarying hmdt.continuousOn zero_lt_one
  set y₀ : ℝ := max T 1
  have hy₀_T : T ≤ y₀ := le_max_left _ _
  have hy₀_1 : 1 ≤ y₀ := le_max_right _ _
  have hy₀_pos : 0 < y₀ := zero_lt_one.trans_le hy₀_1
  set c_V : ℝ := V y₀ / (2 * y₀)
  have hc_V_pos : 0 < c_V := by have := hmdt.pos hy₀_pos; positivity
  set u₀ : ℝ := Real.exp y₀
  have hu₀_e : Real.exp 1 ≤ u₀ := Real.exp_le_exp.mpr hy₀_1
  have hf_cont : ContinuousOn (fun u : ℝ ↦ V (Real.log u)) (Set.Icc (Real.exp 1) u₀) :=
    continuousOn_log_mul_sv hmdt.continuousOn le_rfl
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨Real.exp 1, Set.left_mem_Icc.mpr hu₀_e⟩ hf_cont
  have hlog_min_pos : 0 < Real.log u_min := zero_lt_one.trans_le (one_le_log_of_exp_le hu_min_mem.1)
  set m : ℝ := V (Real.log u_min)
  have hm_pos : 0 < m := hmdt.pos hlog_min_pos
  set C_big : ℝ := C_s / c_V
  refine ⟨max C_big (1 / m), by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hlog_pos : 0 < Real.log u := zero_lt_one.trans_le (one_le_log_of_exp_le hu)
  have hVu_nn : 0 ≤ V (Real.log u) := (hmdt.pos hlog_pos).le
  by_cases hu_big : u₀ ≤ u
  · have hlog_ge_y₀ : y₀ ≤ Real.log u := by
      rw [← Real.log_exp y₀]; exact Real.log_le_log (Real.exp_pos y₀) hu_big
    have hV_low : c_V * (Real.log u)⁻¹ ≤ V (Real.log u) := by
      have hpot := hpotter (Real.log u) (hy₀_T.trans hlog_ge_y₀) y₀ hy₀_T
      rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hy₀_pos hlog_pos)
          ((div_le_one hlog_pos).mpr hlog_ge_y₀) zero_lt_one,
        Real.rpow_neg_one, inv_div, div_le_iff₀ (hmdt.pos hlog_pos)] at hpot
      dsimp only [c_V]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc V y₀ * (Real.log u)⁻¹
          ≤ 2 * (Real.log u / y₀) * V (Real.log u) * (Real.log u)⁻¹ :=
            mul_le_mul_of_nonneg_right hpot (inv_nonneg.mpr hlog_pos.le)
        _ = V (Real.log u) * (2 / y₀) := by field_simp [hlog_pos.ne', hy₀_pos.ne']
        _ = V (Real.log u) * (2 * y₀) / (y₀ * y₀) := by field_simp [hy₀_pos.ne']
        _ ≤ V (Real.log u) * (2 * y₀) := by
            have hy₀_sq : 1 ≤ y₀ * y₀ := by nlinarith [hy₀_1]
            exact div_le_self (mul_nonneg hVu_nn (by positivity)) hy₀_sq
    have hu_log_le : u ^ (-β) * Real.log u ≤ 1 := rpow_neg_mul_log_le_one hmdt.two_lt_beta hu
    have h1_le : 1 ≤ c_V⁻¹ * Real.log u * V (Real.log u) := by
      have h1 : Real.log u * c_V⁻¹ * V (Real.log u) ≥ 1 := by
        have hinv := mul_le_mul_of_nonneg_left hV_low hlog_pos.le
        rw [← mul_assoc, mul_comm (Real.log u) c_V, mul_assoc, mul_inv_cancel₀ hlog_pos.ne',
          mul_one] at hinv
        rw [mul_assoc, mul_comm c_V⁻¹ (V (Real.log u)), ← mul_assoc]
        exact (one_le_div hc_V_pos).mpr (by linarith)
      linarith
    have h_step : C_s * u ^ (-β) ≤ C_big * V (Real.log u) := by
      calc C_s * u ^ (-β)
          ≤ C_s * u ^ (-β) * (c_V⁻¹ * Real.log u * V (Real.log u)) :=
            le_mul_of_one_le_right (mul_nonneg hC_s_pos.le (Real.rpow_nonneg hu_pos.le _)) h1_le
        _ = (C_s / c_V) * (u ^ (-β) * Real.log u) * V (Real.log u) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ C_big * 1 * V (Real.log u) := by dsimp only [C_big]; gcongr
        _ = C_big * V (Real.log u) := by ring
    exact ((hC_s u hu).trans h_step).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hVu_nn)
  · push Not at hu_big
    have hm_le : m ≤ V (Real.log u) := hu_min_le ⟨hu, hu_big.le⟩
    calc uniformTail μ ξ u ≤ 1 := uniformTail_le_one μ ξ u
      _ = (1 / m) * m := (one_div_mul_cancel hm_pos.ne').symm
      _ ≤ (1 / m) * V (Real.log u) :=
          mul_le_mul_of_nonneg_left hm_le (one_div_nonneg.mpr hm_pos.le)
      _ ≤ max C_big (1 / m) * V (Real.log u) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hVu_nn

/-- Example III uniform tail bound ($\gamma < -1$) when $V$ is bounded below by $v_0 > 0$ on
$[1, \infty)$: $Q[\xi](u) \le C_3 u^{-\beta} V(\ln u)$ for all $u \ge e$. -/
theorem example_3_uniformTail_bddBelow {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β γ : ℝ} (hγ : γ < -1) {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β γ V)
    (hv₀ : ∃ v₀ > 0, ∀ y ≥ 1, v₀ ≤ V y) :
    ∃ C₃ > 0, ∀ u ≥ Real.exp 1, uniformTail μ ξ u ≤ C₃ * u ^ (-β) * V (Real.log u) := by
  obtain ⟨v₀, hv₀_pos, hv₀_le⟩ := hv₀
  obtain ⟨C_s, hC_s_pos, hC_s⟩ := example_3_uniformTail_sharp hξ_indep hξ_id hξ_cent hγ hmdt
  refine ⟨C_s * v₀⁻¹, mul_pos hC_s_pos (inv_pos.mpr hv₀_pos), fun u hu ↦ ?_⟩
  have h1_le : 1 ≤ v₀⁻¹ * V (Real.log u) := by
    rw [inv_mul_eq_div, one_le_div hv₀_pos]
    exact hv₀_le _ (one_le_log_of_exp_le hu)
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  calc uniformTail μ ξ u
      ≤ C_s * u ^ (-β) := hC_s u hu
    _ ≤ C_s * u ^ (-β) * (v₀⁻¹ * V (Real.log u)) :=
        le_mul_of_one_le_right (mul_nonneg hC_s_pos.le (Real.rpow_nonneg hu_pos.le _)) h1_le
    _ = (C_s * v₀⁻¹) * u ^ (-β) * V (Real.log u) := by ring

/-- Lower bound for Example III ($\gamma < -1$, `main.tex:544–548`):
$T[\xi_0](u) \le Q[\xi](u)$ for all $u \ge e^e$. -/
theorem example_3_lower_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) :
    ∀ u ≥ Real.exp (Real.exp 1), tailProb μ (ξ 0) u ≤ uniformTail μ ξ u :=
  fun u _ ↦ tailProb_zero_le_uniformTail μ ξ u

end ExampleThree

end Papers.arxiv_2110_03429
