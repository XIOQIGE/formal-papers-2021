module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v2, 2021-11-30), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.AgentDynamics
public import Papers.arxiv_2110_08099.DiscrepancyWasserstein
public import Papers.arxiv_2110_08099.IntermediateWasserstein
public import Papers.arxiv_2110_08099.MeanFieldWellPosedness

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Section 5: Quantitative Mean-Field Limit (``, ``)

This module completes Section 5 (`main.tex:1092-1241`) of Benedetto–Caglioti–Rossi
(`arXiv:2110.08099v2`), establishing the quantitative $1$-Wasserstein mean-field limit for the
topological Cucker–Smale $N$-agent system toward the kinetic PDE:

1. **Crossing-free rank-mass comparison (`abs_resolvedRankMass_sub_rankMass_le_discrepancyDist`)**:
   uniform bound $|M_{\mathrm{res}}(X, V, \mathrm{sgn}, k, j) - M[\rho](X_k, |X_k - X_j|)| \le
   \mathscr{D}(\mu_{\mathrm{sp}}, \rho)$ valid at all times, including iso-rank crossing instants,
   whenever $\rho$ has bounded Lebesgue density on $\mathbb{R}^d$.
2. **Empirical Wasserstein bound (`wassersteinEDist_empirical_le_intermediateAgentDist`,
   `wassersteinEDist_toReal_empirical_le_intermediateAgentDist`)**:
   $\mathscr{W}_1(\nu^N_t, \mu^N_t) \le \delta(t)$ (`main.tex:1240`).
3. **Proposition 5.1(ii) (`prop51ParticleConst`, `intermediateAgentDist_le`,
   ``, ``)**:
   $\delta(t) \le C_2(T)\sqrt{\mathscr{W}_1(f_0, \mu^N_0)}$ for all $t \in [0, T]$.
4. **Theorem 5.1 (`meanFieldLimitConst`, `meanFieldLimit_wasserstein_le`, ``) and
   weak propagation of chaos (`tendsto_empirical_weakTopCuckerSmaleSol`)**:
   $$\mathscr{W}_1(f_t, \mu^N_t) \le
     C(T)\,\max\bigl\{\mathscr{W}_1(f_0, \mu^N_0), \sqrt{\mathscr{W}_1(f_0, \mu^N_0)}\bigr\},$$
   and weak convergence $\mu^N_0 \rightharpoonup f_0$ on bounded support implies uniform
   $\mathscr{W}_1$-convergence and $\mu^N_t \rightharpoonup f_t$ for all $t \in [0, T]$.

## Main declarations

* `abs_resolvedRankMass_sub_rankMass_le_discrepancyDist`
* `wassersteinEDist_empirical_le_intermediateAgentDist`,
  `wassersteinEDist_toReal_empirical_le_intermediateAgentDist`
* `prop51ParticleConst`, `prop51ParticleConst_pos`, `intermediateAgentDist_le`
* `meanFieldLimitConst`, `meanFieldLimitConst_pos`, `meanFieldLimit_wasserstein_le`
* `tendsto_empirical_weakTopCuckerSmaleSol`

## Source correspondence

* Proposition 5.1(ii) (`main.tex:1142-1154`, `1181-1217`, ``,
  ``):
  `Papers.arxiv_2110_08099.prop51ParticleConst`,
  `Papers.arxiv_2110_08099.intermediateAgentDist_le`.
* Theorem 5.1 (`main.tex:1219-1241`, ``):
  `Papers.arxiv_2110_08099.meanFieldLimitConst`,
  `Papers.arxiv_2110_08099.meanFieldLimit_wasserstein_le`,
  `Papers.arxiv_2110_08099.tendsto_empirical_weakTopCuckerSmaleSol`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PhaseSpace (d : ℕ) := Space d × Space d

/-! ### 1. Crossing-Free Rank-Mass Comparison and Empirical Wasserstein Bounds -/
section RankAndEmpiricalTools

/-- Crossing-free comparison between the velocity-resolved empirical rank mass
`resolvedRankMass X V sgn k j` and the continuum rank mass `rankMass ρ (X k) (dist (X k) (X j))`
for any finite measure `ρ` on `ℝ^d` (`d ≥ 1`) with bounded Lebesgue density `≤ M_ρ`:
`|resolvedRankMass X V sgn k j - rankMass ρ (X k) (dist (X k) (X j))| ≤ discrepancyDist μ_sp ρ`,
holding uniformly at all configurations (including iso-rank crossing instants). -/
theorem abs_resolvedRankMass_sub_rankMass_le_discrepancyDist {N d : ℕ} [NeZero N] [NeZero d]
    (X V : Fin N → EuclideanSpace ℝ (Fin d)) (sgn : ℝ) (k j : Fin N)
    {M_ρ : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : HasBoundedDensity ρ M_ρ) (hM : 0 ≤ M_ρ) :
    let μ_sp := (TauCeti.Probability.empiricalMeasureOfFintype X :
      Measure (EuclideanSpace ℝ (Fin d)))
    |resolvedRankMass X V sgn k j - rankMass ρ (X k) (dist (X k) (X j))| ≤
      discrepancyDist μ_sp ρ := by
  intro μ_sp
  set r : ℝ := dist (X j) (X k)
  set c_d : ℝ := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  let err (s : ℝ) : ℝ := c_d * M_ρ * |s ^ d - r ^ d|
  have herr_nn (s : ℝ) : 0 ≤ err s := by dsimp only [err]; positivity
  have herr_cont : Continuous err :=
    continuous_const.mul ((continuous_pow d).sub continuous_const).abs
  have herr_self : err r = 0 := by simp [err]
  have hres_le_emp : resolvedRankMass X V sgn k j ≤ rankMass μ_sp (X k) r := by
    rw [resolvedRankMass_def, rankMass_empiricalMeasureOfFintype]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
  have hupper : resolvedRankMass X V sgn k j - rankMass ρ (X k) r ≤ discrepancyDist μ_sp ρ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp herr_cont.continuousAt ε hε
    let s : ℝ := r + δ / 2
    have hs_pos : 0 < s := by
      have hr_nn : 0 ≤ r := dist_nonneg
      dsimp only [s]; linarith
    have hds : dist s r < δ := by
      dsimp only [s]
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have herr_lt : err s < ε := by
      have h1 := hδ hds
      rwa [herr_self, Real.dist_eq, sub_zero, abs_of_nonneg (herr_nn s)] at h1
    have hm_mono : rankMass μ_sp (X k) r ≤ rankMass μ_sp (X k) s :=
      rankMass_mono μ_sp (X k) (by dsimp only [s]; linarith)
    have hdisc := (le_abs_self _).trans
      (abs_rankMass_sub_rankMass_le_discrepancyDist μ_sp ρ (X k) hs_pos)
    have hrad := (le_abs_self _).trans
      (abs_rankMass_radius_sub_le hρ hM (X k) hs_pos.le (dist_nonneg (x := X j) (y := X k)))
    change rankMass ρ (X k) s - rankMass ρ (X k) r ≤ err s at hrad
    linarith
  have hlower : rankMass ρ (X k) r - resolvedRankMass X V sgn k j ≤ discrepancyDist μ_sp ρ := by
    rcases eq_or_lt_of_le (dist_nonneg (x := X j) (y := X k)) with hr0 | hr_pos
    · have hρ0 : rankMass ρ (X k) 0 = 0 := by
        rw [rankMass_def, Metric.closedBall_zero]
        have hs : ρ {X k} = 0 := by
          simpa [Metric.sphere_zero] using hρ.measure_sphere_eq_zero (X k) 0
        simp [hs]
      change rankMass ρ (X k) (dist (X j) (X k)) - resolvedRankMass X V sgn k j ≤
        discrepancyDist μ_sp ρ
      rw [← hr0, hρ0]
      linarith [(resolvedRankMass_mem_Icc X V sgn k j).1, discrepancyDist_nonneg μ_sp ρ]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp herr_cont.continuousAt ε hε
      let η : ℝ := min (δ / 2) (r / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hr_pos)
      let s : ℝ := r - η
      have hs_pos : 0 < s := by
        have hη_r : η ≤ r / 2 := min_le_right _ _
        dsimp only [s]; linarith
      have hs_lt : s < r := sub_lt_self r hη_pos
      have hds : dist s r < δ := by
        have hη_δ : η ≤ δ / 2 := min_le_left _ _
        dsimp only [s]
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
        linarith
      have herr_lt : err s < ε := by
        have h1 := hδ hds
        rwa [herr_self, Real.dist_eq, sub_zero, abs_of_nonneg (herr_nn s)] at h1
      have hemp_le_res : rankMass μ_sp (X k) s ≤ resolvedRankMass X V sgn k j := by
        rw [rankMass_empiricalMeasureOfFintype, resolvedRankMass_def]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
        exact_mod_cast Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact Or.inl (hi.trans_lt hs_lt)
      have hdisc := (le_abs_self _).trans
        (abs_rankMass_sub_rankMass_le_discrepancyDist ρ μ_sp (X k) hs_pos)
      rw [discrepancyDist_comm ρ μ_sp] at hdisc
      have hrad := (le_abs_self _).trans
        (abs_rankMass_radius_sub_le hρ hM (X k) hr_pos.le hs_pos.le)
      rw [abs_sub_comm (r ^ d) (s ^ d)] at hrad
      change rankMass ρ (X k) r - rankMass ρ (X k) s ≤ err s at hrad
      linarith
  rw [dist_comm (X k) (X j), abs_le]
  exact ⟨by linarith, hupper⟩

/-- The `ℝ≥0∞`-valued $1$-Wasserstein distance between two $N$-particle empirical phase-space
measures is bounded by `ENNReal.ofReal (intermediateAgentDist Xf Vf XN VN)`
(`main.tex:1240`, $\mathscr{W}_1(\nu^N_t, \mu^N_t) \le \delta(t)$). -/
theorem wassersteinEDist_empirical_le_intermediateAgentDist {N d : ℕ} [NeZero N]
    (Xf Vf XN VN : Fin N → EuclideanSpace ℝ (Fin d)) :
    let νN := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (Xf i, Vf i)) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    let μN := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (XN i, VN i)) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    TauCeti.wassersteinEDist 1 νN μN ≤
      ENNReal.ofReal (intermediateAgentDist Xf Vf XN VN) := by
  intro νN μN
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
    max ‖(Xf i, Vf i)‖ ‖(XN i, VN i)‖
  have hsupp_emp (P : Fin N → PhaseSpace d) (hP : ∀ i, ‖P i‖ ≤ R) :
      (TauCeti.Probability.empiricalMeasureOfFintype P : Measure (PhaseSpace d))
        (Metric.closedBall (0 : PhaseSpace d) R)ᶜ = 0 := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      Metric.isClosed_closedBall.measurableSet.compl]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem ?_ _))
    intro hmem; apply hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hP i
  have hν_supp : νN (Metric.closedBall (0 : PhaseSpace d) R)ᶜ = 0 :=
    hsupp_emp _ fun i ↦ (le_max_left _ _).trans
      (Finset.le_sup' (fun j ↦ max ‖(Xf j, Vf j)‖ ‖(XN j, VN j)‖) (Finset.mem_univ i))
  have hμ_supp : μN (Metric.closedBall (0 : PhaseSpace d) R)ᶜ = 0 :=
    hsupp_emp _ fun i ↦ (le_max_right _ _).trans
      (Finset.le_sup' (fun j ↦ max ‖(Xf j, Vf j)‖ ‖(XN j, VN j)‖) (Finset.mem_univ i))
  have hν_mom := hasFiniteMoment_one_of_compl_closedBall_eq_zero hν_supp
  have hμ_mom := hasFiniteMoment_one_of_compl_closedBall_eq_zero hμ_supp
  have hemp_int (P : Fin N → PhaseSpace d) (φ : PhaseSpace d → ℝ) :
      ∫ p, φ p ∂(TauCeti.Probability.empiricalMeasureOfFintype P : Measure (PhaseSpace d)) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, φ (P i) := by
    rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    simp [smul_eq_mul]
  rw [TauCeti.wassersteinEDist_one_eq_iSup hν_mom hμ_mom]
  refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
  dsimp only [νN, μN]
  rw [hemp_int, hemp_int, ← mul_sub, ← Finset.sum_sub_distrib]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm (i : Fin N) :
      φ (Xf i, Vf i) - φ (XN i, VN i) ≤ intermediateAgentDist Xf Vf XN VN := by
    have h1 := hφ.dist_le_mul (Xf i, Vf i) (XN i, VN i)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Prod.dist_eq] at h1
    have hmax : max (dist (Xf i) (XN i)) (dist (Vf i) (VN i)) ≤
        ‖Xf i - XN i‖ + ‖Vf i - VN i‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    exact (le_abs_self _).trans ((h1.trans hmax).trans (le_intermediateAgentDist Xf Vf XN VN i))
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, (φ (Xf i, Vf i) - φ (XN i, VN i))
      ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, intermediateAgentDist Xf Vf XN VN :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hN_pos.le)
    _ = intermediateAgentDist Xf Vf XN VN := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- Real-valued version of `wassersteinEDist_empirical_le_intermediateAgentDist`:
$\mathscr{W}_1(\nu^N_t, \mu^N_t) \le \delta(t)$ (`main.tex:1240`). -/
theorem wassersteinEDist_toReal_empirical_le_intermediateAgentDist {N d : ℕ} [NeZero N]
    (Xf Vf XN VN : Fin N → EuclideanSpace ℝ (Fin d)) :
    let νN := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (Xf i, Vf i)) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    let μN := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (XN i, VN i)) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (TauCeti.wassersteinEDist 1 νN μN).toReal ≤ intermediateAgentDist Xf Vf XN VN := by
  intro νN μN
  have hle := wassersteinEDist_empirical_le_intermediateAgentDist Xf Vf XN VN
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (intermediateAgentDist_nonneg Xf Vf XN VN)] at htr

end RankAndEmpiricalTools

/-! ### 2. Proposition 5.1(ii): Trajectory Estimate `` -/
section Proposition51Part2

private theorem pow_sub_pow_le_of_le {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) (d : ℕ) :
    b ^ d - a ^ d ≤ (d : ℝ) * R ^ (d - 1) * (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  have haR : a ≤ R := hab.trans hbR
  rw [← geom_sum₂_mul b a d]
  have hsum : (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i)) ≤ (d : ℝ) * R ^ (d - 1) := by
    calc (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i))
        ≤ ∑ _ ∈ Finset.range d, R ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          calc b ^ i * a ^ (d - 1 - i)
              ≤ R ^ i * R ^ (d - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ hb hbR i) (pow_le_pow_left₀ ha haR _)
                  (pow_nonneg ha _) (pow_nonneg (ha.trans haR) i)
            _ = R ^ (d - 1) := by rw [← pow_add, Nat.add_sub_of_le hid]
      _ = (d : ℝ) * R ^ (d - 1) := by simp
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hab)

private theorem abs_pow_sub_pow_le {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haR : a ≤ R)
    (hbR : b ≤ R) (d : ℕ) : |a ^ d - b ^ d| ≤ (d : ℝ) * R ^ (d - 1) * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha hab d)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact pow_sub_pow_le_of_le ha hab hbR d
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba d)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact pow_sub_pow_le_of_le hb hba haR d

private theorem volume_real_closedBall_euclidean (d : ℕ) (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space d)).real (Metric.closedBall x r) =
      (volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d := by
  rw [Measure.real_def, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real_def, mul_comm]

private lemma wassersteinEDist_one_ne_top_of_prod_closedBall {d : ℕ} {Rx Rv : ℝ}
    {μ ν : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ∞ := by
  set R : ℝ := max (max Rx 0) (max Rv 0)
  have hsub : Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
      Metric.closedBall (0 : PhaseSpace d) R := fun p hp ↦ by
    have hp1 : dist p.1 0 ≤ max Rx 0 := (Metric.mem_closedBall.mp hp.1).trans (le_max_left Rx 0)
    have hp2 : dist p.2 0 ≤ max Rv 0 := (Metric.mem_closedBall.mp hp.2).trans (le_max_left Rv 0)
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero]
    exact max_le (hp1.trans (le_max_left _ _)) (hp2.trans (le_max_right _ _))
  have hdirac_lt (η : Measure (PhaseSpace d)) [IsProbabilityMeasure η]
      (hη : η (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
      TauCeti.wassersteinEDist 1 (Measure.dirac (0 : PhaseSpace d)) η < ∞ := by
    have hη_R : η (Metric.closedBall 0 R)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsub) hη
    have haesm : AEStronglyMeasurable (fun y : PhaseSpace d ↦ edist (0 : PhaseSpace d) y) η :=
      (Measurable.edist measurable_const measurable_id).aestronglyMeasurable
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1 0 η,
      eLpNorm_one_eq_lintegral_eNorm haesm]
    have hae : ∀ᵐ y ∂η, ‖edist (0 : PhaseSpace d) y‖ₑ ≤ ENNReal.ofReal R := by
      filter_upwards [ae_iff.mpr hη_R] with y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [eNorm_eq_self, edist_comm 0 y, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_le_ofReal hy
    calc ∫⁻ y, ‖edist (0 : PhaseSpace d) y‖ₑ ∂η
        ≤ ∫⁻ _, ENNReal.ofReal R ∂η := lintegral_mono_ae hae
      _ = ENNReal.ofReal R := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ne_top_of_le_ne_top ?_
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ (Measure.dirac 0) ν)
  rw [TauCeti.wassersteinEDist_comm measurable_edist 1 μ (Measure.dirac 0)]
  exact ENNReal.add_ne_top.mpr ⟨(hdirac_lt μ hμ).ne, (hdirac_lt ν hν).ne⟩

/-- Explicit constant $C_2(T)$ in Proposition 5.1(ii) (``,
`main.tex:1151`), depending only on $(d, K(0), L_K, \gamma, T, R_x, R_v, M_0)$ and independent of
the particle count $N$. -/
def prop51ParticleConst (d : ℕ) (K0 : ℝ) (L_K : ℝ≥0) (γ T Rx Rv M₀ : ℝ) : ℝ :=
  let RxT := max Rx 0 + max T 0 * max Rv 0
  let M_f := max M₀ 0 * Real.exp ((d : ℝ) * max γ 0 * max T 0)
  let c_d := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1)
  let M_ρ := M_f * c_d * max Rv 0 ^ d
  let C_vel := (L_K : ℝ) * (3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) +
    2 * radialShellConst d * RxT ^ (d - 1) * M_ρ) * (2 * max Rv 0) + 2 * max K0 0
  let E_src := 3 * (L_K : ℝ) * (2 * max Rv 0) * discrepancyWassersteinConst d M_ρ RxT *
    Real.sqrt (prop51WassersteinConst d K0 L_K γ T Rx Rv M₀)
  let m_δ := ⌈2 * max T 0 * (1 + C_vel)⌉₊ + 1
  (2 : ℝ) ^ m_δ * (2 * max T 0 * E_src + 1)

theorem prop51ParticleConst_pos (d : ℕ) (K0 : ℝ) (L_K : ℝ≥0) (γ T Rx Rv M₀ : ℝ) :
    0 < prop51ParticleConst d K0 L_K γ T Rx Rv M₀ := by
  unfold prop51ParticleConst
  dsimp only
  rw [discrepancyWassersteinConst_def]
  positivity

private lemma smul_sub_smul_eq {d : ℕ} (a b : ℝ) (v w : Space d) :
    a • v - b • w = (a - b) • v + b • (v - w) := by
  rw [sub_smul, smul_sub]
  abel

private lemma intermediateAgentDist_gronwall_le {N d : ℕ} [NeZero N]
    {T C_vel E_src S₀ : ℝ} (hT : 0 < T) (hCvel : 0 ≤ C_vel) (hEsrc : 0 ≤ E_src) (hS₀ : 0 ≤ S₀)
    {Xf Vf XN VN : ℝ → Fin N → Space d}
    (hX_cont : ∀ i, ContinuousOn (fun s ↦ Xf s i - XN s i) (Icc 0 T))
    (hV_cont : ∀ i, ContinuousOn (fun s ↦ Vf s i - VN s i) (Icc 0 T))
    (h0_eq : intermediateAgentDist (Xf 0) (Vf 0) (XN 0) (VN 0) = 0)
    (hX_deriv : ∀ u ∈ Ioo 0 T, ∀ i,
      HasDerivWithinAt (fun s ↦ Xf s i - XN s i) (Vf u i - VN u i) (Ici u) u)
    (hV_deriv : ∀ u ∈ Ioo 0 T, ∀ i, ∃ D_i : Space d,
      HasDerivWithinAt (fun s ↦ Vf s i - VN s i) D_i (Ici u) u ∧
      ‖D_i‖ ≤ C_vel * intermediateAgentDist (Xf u) (Vf u) (XN u) (VN u) + E_src * S₀) :
    let m_δ : ℕ := ⌈2 * T * (1 + C_vel)⌉₊ + 1
    ∀ t ∈ Icc 0 T,
      intermediateAgentDist (Xf t) (Vf t) (XN t) (VN t) ≤
        ((2 : ℝ) ^ m_δ * (2 * T * E_src + 1)) * S₀ := by
  intro m_δ
  let δ_fn (s : ℝ) : ℝ := intermediateAgentDist (Xf s) (Vf s) (XN s) (VN s)
  have hδ_nn (s : ℝ) : 0 ≤ δ_fn s := intermediateAgentDist_nonneg _ _ _ _
  have hδ_cont : ContinuousOn δ_fn (Icc 0 T) := by
    have hcont_i (i : Fin N) :
        ContinuousOn (fun s ↦ ‖Xf s i - XN s i‖ + ‖Vf s i - VN s i‖) (Icc 0 T) :=
      (hX_cont i).norm.add (hV_cont i).norm
    have hgen : ∀ S : Finset (Fin N), ∀ hS : S.Nonempty,
        ContinuousOn (fun s ↦ S.sup' hS fun i ↦ ‖Xf s i - XN s i‖ + ‖Vf s i - VN s i‖)
          (Icc 0 T) := by
      intro S; induction S using Finset.cons_induction_on with
      | empty => rintro ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
      | cons a S ha ih =>
          intro hS
          rcases S.eq_empty_or_nonempty with rfl | hSne
          · simpa using hcont_i a
          · have heq : (fun s ↦ (Finset.cons a S ha).sup' hS
                fun i ↦ ‖Xf s i - XN s i‖ + ‖Vf s i - VN s i‖) =
                fun s ↦ (‖Xf s a - XN s a‖ + ‖Vf s a - VN s a‖) ⊔
                  S.sup' hSne fun i ↦ ‖Xf s i - XN s i‖ + ‖Vf s i - VN s i‖ :=
              funext fun s ↦ Finset.sup'_cons hSne _
            rw [heq]
            exact (hcont_i a).sup (ih hSne)
    exact hgen Finset.univ Finset.univ_nonempty
  have hm_pos : 0 < m_δ := Nat.succ_pos _
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [h0_eq]
    positivity
  · let h : ℝ := t / (m_δ : ℝ)
    have hm_cast_pos : (0 : ℝ) < (m_δ : ℝ) := Nat.cast_pos.mpr hm_pos
    have hh_pos : 0 < h := div_pos ht_pos hm_cast_pos
    have hm_h : (m_δ : ℝ) * h = t := mul_div_cancel₀ t hm_cast_pos.ne'
    have hsmall : (1 + C_vel) * h ≤ 1 / 2 := by
      have hceil : 2 * T * (1 + C_vel) ≤ (m_δ : ℝ) := by
        dsimp only [m_δ]; push_cast
        linarith [Nat.le_ceil (2 * T * (1 + C_vel))]
      have hprod : (2 * ((1 + C_vel) * h)) * (m_δ : ℝ) ≤ 1 * (m_δ : ℝ) := by
        calc (2 * ((1 + C_vel) * h)) * (m_δ : ℝ)
            = 2 * ((m_δ : ℝ) * h) * (1 + C_vel) := by ring
          _ = 2 * t * (1 + C_vel) := by rw [hm_h]
          _ ≤ 2 * T * (1 + C_vel) := by nlinarith [ht.2, hCvel]
          _ ≤ 1 * (m_δ : ℝ) := by rw [one_mul]; exact hceil
      have h1 := le_of_mul_le_mul_right hprod hm_cast_pos
      linarith
    set B_step : ℝ := 2 * E_src * h * S₀
    have hB_nn : 0 ≤ B_step := by dsimp only [B_step]; positivity
    have hstep_one : ∀ k < m_δ,
        δ_fn (((k + 1 : ℕ) : ℝ) * h) ≤ 2 * δ_fn ((k : ℝ) * h) + B_step := by
      intro k hk
      set a : ℝ := (k : ℝ) * h
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith [hh_pos]
      have hb_sub : b - a = h := by dsimp only [a, b]; push_cast; ring
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
      have hbT : b ≤ T := by
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (m_δ : ℝ) := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * h ≤ (m_δ : ℝ) * h :=
              mul_le_mul_of_nonneg_right hk_le hh_pos.le
          _ = t := hm_h
          _ ≤ T := ht.2
      obtain ⟨r_star, hr_mem, hr_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩
          (hδ_cont.mono (Icc_subset_Icc ha0 hbT))
      set M_k : ℝ := δ_fn r_star
      have hMk_nn : 0 ≤ M_k := hδ_nn r_star
      have hr_sub_le : r_star - a ≤ h := by linarith [hr_mem.2, hb_sub]
      have hr_sub_nn : 0 ≤ r_star - a := sub_nonneg.mpr hr_mem.1
      have hi_bound : ∀ i : Fin N,
          ‖Xf r_star i - XN r_star i‖ + ‖Vf r_star i - VN r_star i‖ ≤
            δ_fn a + (1 + C_vel) * h * M_k + E_src * S₀ * h := fun i ↦ by
        have hX_lip := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hr_mem.1 hMk_nn
          ((hX_cont i).mono (Icc_subset_Icc ha0 (hr_mem.2.trans hbT)))
          fun u hu ↦ by
            have hu_Ioo : u ∈ Ioo 0 T := ⟨ha0.trans_lt hu.1, hu.2.trans_le (hr_mem.2.trans hbT)⟩
            refine ⟨Vf u i - VN u i, hX_deriv u hu_Ioo i, ?_⟩
            exact ((le_add_of_nonneg_left (norm_nonneg _)).trans
              (le_intermediateAgentDist (Xf u) (Vf u) (XN u) (VN u) i)).trans
              (hr_max ⟨hu.1.le, hu.2.le.trans hr_mem.2⟩)
        have hX_d := hX_lip.dist_le_mul r_star ⟨hr_mem.1, le_rfl⟩ a ⟨le_rfl, hr_mem.1⟩
        rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg hr_sub_nn,
          Real.coe_toNNReal M_k hMk_nn] at hX_d
        have hX_norm : ‖Xf r_star i - XN r_star i‖ ≤ ‖Xf a i - XN a i‖ + M_k * h := by
          calc ‖Xf r_star i - XN r_star i‖
              = ‖(Xf a i - XN a i) + ((Xf r_star i - XN r_star i) - (Xf a i - XN a i))‖ := by
                congr 1; abel
            _ ≤ ‖Xf a i - XN a i‖ + ‖(Xf r_star i - XN r_star i) - (Xf a i - XN a i)‖ :=
                norm_add_le _ _
            _ ≤ ‖Xf a i - XN a i‖ + M_k * (r_star - a) := add_le_add le_rfl hX_d
            _ ≤ ‖Xf a i - XN a i‖ + M_k * h :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hr_sub_le hMk_nn)
        set C_V : ℝ := C_vel * M_k + E_src * S₀
        have hCV_nn : 0 ≤ C_V := by dsimp only [C_V]; positivity
        have hV_lip := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hr_mem.1 hCV_nn
          ((hV_cont i).mono (Icc_subset_Icc ha0 (hr_mem.2.trans hbT)))
          fun u hu ↦ by
            have hu_Ioo : u ∈ Ioo 0 T := ⟨ha0.trans_lt hu.1, hu.2.trans_le (hr_mem.2.trans hbT)⟩
            obtain ⟨D_i, hD_deriv, hD_norm⟩ := hV_deriv u hu_Ioo i
            refine ⟨D_i, hD_deriv, hD_norm.trans ?_⟩
            dsimp only [C_V]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hr_max ⟨hu.1.le, hu.2.le.trans hr_mem.2⟩) hCvel)
              le_rfl
        have hV_d := hV_lip.dist_le_mul r_star ⟨hr_mem.1, le_rfl⟩ a ⟨le_rfl, hr_mem.1⟩
        rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg hr_sub_nn,
          Real.coe_toNNReal C_V hCV_nn] at hV_d
        have hV_norm : ‖Vf r_star i - VN r_star i‖ ≤ ‖Vf a i - VN a i‖ + C_V * h := by
          calc ‖Vf r_star i - VN r_star i‖
              = ‖(Vf a i - VN a i) + ((Vf r_star i - VN r_star i) - (Vf a i - VN a i))‖ := by
                congr 1; abel
            _ ≤ ‖Vf a i - VN a i‖ + ‖(Vf r_star i - VN r_star i) - (Vf a i - VN a i)‖ :=
                norm_add_le _ _
            _ ≤ ‖Vf a i - VN a i‖ + C_V * (r_star - a) := add_le_add le_rfl hV_d
            _ ≤ ‖Vf a i - VN a i‖ + C_V * h :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hr_sub_le hCV_nn)
        have ha_le : ‖Xf a i - XN a i‖ + ‖Vf a i - VN a i‖ ≤ δ_fn a :=
          le_intermediateAgentDist (Xf a) (Vf a) (XN a) (VN a) i
        dsimp only [C_V] at hV_norm
        linarith
      have hMk_self : M_k ≤ δ_fn a + (1 + C_vel) * h * M_k + E_src * S₀ * h :=
        Finset.sup'_le _ _ fun i _ ↦ hi_bound i
      have hhalf : (1 + C_vel) * h * M_k ≤ (1 / 2) * M_k :=
        mul_le_mul_of_nonneg_right hsmall hMk_nn
      have hMk_bound : M_k ≤ 2 * δ_fn a + B_step := by
        dsimp only [B_step]; linarith
      exact (hr_max ⟨hab, le_rfl⟩).trans hMk_bound
    have hind : ∀ k ≤ m_δ, δ_fn ((k : ℝ) * h) ≤ ((2 : ℝ) ^ k - 1) * B_step := by
      intro k; induction k with
      | zero =>
          intro _
          simp [δ_fn, h0_eq]
      | succ k ih =>
          intro hk1
          calc δ_fn (((k + 1 : ℕ) : ℝ) * h)
              ≤ 2 * δ_fn ((k : ℝ) * h) + B_step := hstep_one k hk1
            _ ≤ 2 * (((2 : ℝ) ^ k - 1) * B_step) + B_step :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk1)) zero_le_two) le_rfl
            _ = ((2 : ℝ) ^ (k + 1) - 1) * B_step := by rw [pow_succ']; ring
    have hfinal := hind m_δ le_rfl
    rw [hm_h] at hfinal
    calc δ_fn t
        ≤ ((2 : ℝ) ^ m_δ - 1) * B_step := hfinal
      _ ≤ (2 : ℝ) ^ m_δ * B_step :=
          mul_le_mul_of_nonneg_right (by linarith) hB_nn
      _ = ((2 : ℝ) ^ m_δ * (2 * h * E_src)) * S₀ := by
          dsimp only [B_step]; ring
      _ ≤ ((2 : ℝ) ^ m_δ * (2 * T * E_src + 1)) * S₀ := by
          have hh_le_T : h ≤ T := by
            calc t / (m_δ : ℝ) ≤ T / 1 :=
                  div_le_div₀ hT.le ht.2 zero_lt_one (by exact_mod_cast hm_pos)
              _ = T := div_one T
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) hS₀
          nlinarith [hEsrc, hh_le_T]

/-- **Proposition 5.1(ii) (``, ``,
`main.tex:1142-1154` & `1181-1217`)**: for any $t \in [0, T]$, the trajectory discrepancy
$\delta(t) = \max_{i=1,\dots,N} (\|X^f_i(t) - X^N_i(t)\| + \|V^f_i(t) - V^N_i(t)\|)$ between the
intermediate system `\eqref{eq:flussoeffe}` and the $N$-agent system `\eqref{eq:particelle}`
satisfies $\delta(t) \le C_2(T)\sqrt{\mathscr{W}_1(f_0, \mu^N_0)}$. -/
theorem intermediateAgentDist_le {N d : ℕ} [NeZero N] [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {M₀ Rx Rv T : ℝ} (hT : 0 < T)
    (hf₀_dens : HasBoundedDensity
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hf_sol : IsWeakTopCuckerSmaleSol K f₀ f T)
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    {M_g R_g : ℝ}
    (hf_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_g)
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 R_g ×ˢ Metric.closedBall 0 R_g)ᶜ = 0)
    {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ Rx) (hV₀ : ∀ i, ‖V₀ i‖ ≤ Rv)
    {Xf Vf : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hinter : IsIntermediateAgentSol K f T X₀ V₀ Xf Vf)
    {I : Set ℝ} {XN VN : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsub : Set.Icc 0 T ⊆ I) (hagent : IsAgentTrajectory K I XN VN)
    (hXN0 : XN 0 = X₀) (hVN0 : VN 0 = V₀) :
    let μN₀ := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (X₀ i, V₀ i)) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    ∀ t ∈ Set.Icc 0 T,
      intermediateAgentDist (Xf t) (Vf t) (XN t) (VN t) ≤
        prop51ParticleConst d (K 0) L_K γ T Rx Rv M₀ *
          Real.sqrt (TauCeti.wassersteinEDist 1
            (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) μN₀).toReal := by
  intro μN₀
  have hsharp := support_and_density_of_isWeakTopCuckerSmaleSol hK hT hf₀_dens hf₀_supp
    hf_sol hf_cont hf_dens hf_supp
  have hW_inter := wasserstein_intermediate_le hK hT hf₀_dens hf₀_supp
    hf_sol hf_cont hf_dens hf_supp hX₀ hV₀ hinter
  have hM₀_nn : 0 ≤ M₀ := hf₀_dens.nonneg
  have hRx_nn : 0 ≤ Rx := (norm_nonneg (X₀ ⟨0, NeZero.pos N⟩)).trans (hX₀ _)
  have hRv_nn : 0 ≤ Rv := (norm_nonneg (V₀ ⟨0, NeZero.pos N⟩)).trans (hV₀ _)
  have hK0_nn : 0 ≤ K 0 := hK.nonneg ⟨le_rfl, zero_le_one⟩
  have hγ_pos : 0 < γ := hK.gamma_pos
  set RxT : ℝ := Rx + T * Rv; have hRxT_nn : 0 ≤ RxT := by positivity
  set M_f : ℝ := M₀ * Real.exp ((d : ℝ) * γ * T); have hMf_nn : 0 ≤ M_f := by positivity
  set c_d : ℝ := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  set M_ρ : ℝ := M_f * c_d * Rv ^ d; have hM_ρ : 0 ≤ M_ρ := by positivity
  have hf_dens_Mf : ∀ t ∈ Icc 0 T, HasBoundedDensity (f t : Measure (PhaseSpace d)) M_f :=
    fun t ht ↦ hasBoundedDensity_mono
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (Nat.cast_nonneg d) hγ_pos.le)))
        hM₀_nn) (hsharp t ht).1
  have hf_supp_T : ∀ t ∈ Icc 0 T,
      (f t : Measure (PhaseSpace d)) (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
    fun t ht ↦ measure_mono_null (compl_subset_compl.mpr (prod_mono
      (Metric.closedBall_subset_closedBall (by dsimp only [RxT]; nlinarith [ht.2]))
      subset_rfl)) (hsharp t ht).2
  have hρ_bound (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasBoundedDensity (spatialMarginal (f t : Measure (PhaseSpace d))) M_ρ := by
    have hsupp_v : (f t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp_T t ht)
    have h1 := hasBoundedDensity_spatialMarginal hsupp_v (hf_dens_Mf t ht)
    rwa [volume_real_closedBall_euclidean d 0 hRv_nn, ← mul_assoc] at h1
  have hρ_supp (t : ℝ) (ht : t ∈ Icc 0 T) :
      (spatialMarginal (f t : Measure (PhaseSpace d))) (Metric.closedBall 0 RxT)ᶜ = 0 := by
    rw [spatialMarginal_def, Measure.map_apply measurable_fst
      Metric.isClosed_closedBall.measurableSet.compl]
    exact measure_mono_null (t := (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ)
      (fun p hp hmem ↦ hp hmem.1) (hf_supp_T t ht)
  have hb_inter := norm_intermediateAgentSol_le hK hRv_nn hX₀ hV₀ hinter
  have hX0_N : ∀ i, ‖XN 0 i‖ ≤ Rx := fun i ↦ by rw [hXN0]; exact hX₀ i
  have hV0_N : ∀ i, ‖VN 0 i‖ ≤ Rv := fun i ↦ by rw [hVN0]; exact hV₀ i
  have hb_agent_X : ∀ s ∈ Icc 0 T, ∀ i, ‖XN s i‖ ≤ RxT := fun s hs i ↦
    (norm_agentPos_le_of_isAgentTrajectory hK hagent hsub hX0_N hV0_N hs i).trans
      (by dsimp only [RxT]; nlinarith [hs.2])
  have hb_agent_V : ∀ s ∈ Icc 0 T, ∀ i, ‖VN s i‖ ≤ Rv := fun s hs i ↦
    norm_agentVel_le_of_isAgentTrajectory hK hagent hsub hV0_N hs i
  set C₁ : ℝ := prop51WassersteinConst d (K 0) L_K γ T Rx Rv M₀
  have hC₁_pos : 0 < C₁ := prop51WassersteinConst_pos d (K 0) L_K γ T Rx Rv M₀
  set W₀ : ℝ := (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d)) μN₀).toReal
  have hW₀_nn : 0 ≤ W₀ := ENNReal.toReal_nonneg
  set C_vel : ℝ := (L_K : ℝ) * (3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) +
    2 * radialShellConst d * RxT ^ (d - 1) * M_ρ) * (2 * Rv) + 2 * K 0
  have hCvel_nn : 0 ≤ C_vel := by
    have := radialShellConst_pos d
    dsimp only [C_vel]; positivity
  set E_src : ℝ := 3 * (L_K : ℝ) * (2 * Rv) * discrepancyWassersteinConst d M_ρ RxT *
    Real.sqrt C₁
  have hEsrc_nn : 0 ≤ E_src := by
    dsimp only [E_src]; rw [discrepancyWassersteinConst_def]; positivity
  let δ_fn (s : ℝ) : ℝ := intermediateAgentDist (Xf s) (Vf s) (XN s) (VN s)
  have hδ_nn (s : ℝ) : 0 ≤ δ_fn s := intermediateAgentDist_nonneg _ _ _ _
  have hδ0 : δ_fn 0 = 0 := by
    dsimp only [δ_fn]
    rw [intermediateAgentDist_def, hinter.1, hinter.2.1, hXN0, hVN0]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
      ((by simp : (0 : ℝ) ≤ ‖X₀ ⟨0, NeZero.pos N⟩ - X₀ ⟨0, NeZero.pos N⟩‖ +
        ‖V₀ ⟨0, NeZero.pos N⟩ - V₀ ⟨0, NeZero.pos N⟩‖).trans
        (Finset.le_sup' (fun i ↦ ‖X₀ i - X₀ i‖ + ‖V₀ i - V₀ i‖) (Finset.mem_univ _)))
  -- Bound `discrepancyDist Sμ_s ρ_s` on `Icc 0 T` via Propositions 2.2, 2.3, and 5.1(i)
  have hdisc_bound : ∀ s ∈ Icc 0 T,
      let Sμ_s := (TauCeti.Probability.empiricalMeasureOfFintype (XN s) : Measure (Space d))
      let ρ_s := spatialMarginal (f s : Measure (PhaseSpace d))
      discrepancyDist Sμ_s ρ_s ≤
        2 * radialShellConst d * RxT ^ (d - 1) * M_ρ * δ_fn s +
          3 * discrepancyWassersteinConst d M_ρ RxT * Real.sqrt C₁ * Real.sqrt W₀ := by
    intro s hs Sμ_s ρ_s
    let Sν_s : Measure (Space d) := TauCeti.Probability.empiricalMeasureOfFintype (Xf s)
    let νNs : Measure (PhaseSpace d) :=
      TauCeti.Probability.empiricalMeasureOfFintype (fun k ↦ (Xf s k, Vf s k))
    have hSν_supp : Sν_s (Metric.closedBall 0 RxT)ᶜ = 0 := by
      dsimp only [Sν_s]
      rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
        Metric.isClosed_closedBall.measurableSet.compl]
      refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem ?_ _))
      intro hmem; apply hmem
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hb_inter s hs k).1.trans (by dsimp only [RxT]; nlinarith [hs.2])
    have hνNs_supp : νNs (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 := by
      dsimp only [νNs]
      rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
        (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.compl]
      refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem ?_ _))
      intro hmem; apply hmem
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]
                exact (hb_inter s hs k).1.trans (by dsimp only [RxT]; nlinarith [hs.2]),
        by rw [Metric.mem_closedBall, dist_zero_right]; exact (hb_inter s hs k).2⟩
    have hXY : ∀ k : Fin N, dist (Xf s k) (XN s k) ≤ δ_fn s := fun k ↦ by
      rw [dist_eq_norm]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans
        (le_intermediateAgentDist (Xf s) (Vf s) (XN s) (VN s) k)
    have hemp_le := discrepancyDist_empirical_le (Xf s) (XN s) (hδ_nn s) hXY
      (hρ_supp s hs) (hρ_bound s hs)
    have htri : discrepancyDist Sμ_s ρ_s ≤
        discrepancyDist Sν_s Sμ_s + discrepancyDist Sν_s ρ_s := by
      rw [discrepancyDist_comm Sν_s Sμ_s]
      exact discrepancyDist_triangle Sμ_s Sν_s ρ_s
    have hdw1 := discrepancyDist_le_const_mul_sqrt_wasserstein hSν_supp (hρ_supp s hs)
      (hρ_bound s hs)
    have hsp_eq : spatialMarginal νNs = Sν_s :=
      spatialMarginal_empiricalMeasureOfFintype (fun k ↦ (Xf s k, Vf s k))
    have hW_sp_le : (TauCeti.wassersteinEDist 1 Sν_s ρ_s).toReal ≤ C₁ * W₀ := by
      have hed : TauCeti.wassersteinEDist 1 Sν_s ρ_s ≤
          TauCeti.wassersteinEDist 1 (f s : Measure (PhaseSpace d)) νNs := by
        rw [TauCeti.wassersteinEDist_comm measurable_edist 1 Sν_s ρ_s, ← hsp_eq]
        exact wassersteinEDist_spatialMarginal_le 1 (f s : Measure (PhaseSpace d)) νNs
      have hfin := wassersteinEDist_one_ne_top_of_prod_closedBall (hf_supp_T s hs) hνNs_supp
      exact (ENNReal.toReal_mono hfin hed).trans (hW_inter s hs)
    have hsqrt_le : Real.sqrt (TauCeti.wassersteinEDist 1 Sν_s ρ_s).toReal ≤
        Real.sqrt C₁ * Real.sqrt W₀ := by
      calc Real.sqrt (TauCeti.wassersteinEDist 1 Sν_s ρ_s).toReal
          ≤ Real.sqrt (C₁ * W₀) := Real.sqrt_le_sqrt hW_sp_le
        _ = Real.sqrt C₁ * Real.sqrt W₀ := Real.sqrt_mul hC₁_pos.le W₀
    have hd_ν : discrepancyDist Sν_s ρ_s ≤
        discrepancyWassersteinConst d M_ρ RxT * (Real.sqrt C₁ * Real.sqrt W₀) := by
      refine hdw1.trans (mul_le_mul_of_nonneg_left hsqrt_le ?_)
      rw [discrepancyWassersteinConst_def]; positivity
    dsimp only [Sν_s, Sμ_s] at hemp_le ⊢
    linarith
  -- Right-derivative bound on `u ↦ Vf u i - VN u i` at every `s ∈ Ioo 0 T`
  have hemp_vec (P : Fin N → PhaseSpace d) (g : PhaseSpace d → Space d) :
      ∫ p, g p ∂(TauCeti.Probability.empiricalMeasureOfFintype P : Measure (PhaseSpace d)) =
        (N : ℝ)⁻¹ • ∑ j : Fin N, g (P j) := by
    rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    simp [Fintype.card_fin]
  have hvel_deriv : ∀ s ∈ Ioo 0 T, ∀ i : Fin N,
      ∃ D_i : Space d,
        HasDerivWithinAt (fun u ↦ Vf u i - VN u i) D_i (Ici s) s ∧
        ‖D_i‖ ≤ C_vel * δ_fn s + E_src * Real.sqrt W₀ := by
    intro s hs i
    have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    have hs_int : s ∈ interior I := interior_mono hsub (by rw [interior_Icc]; exact hs)
    let νNs : Measure (PhaseSpace d) :=
      TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ (Xf s j, Vf s j))
    let ρ_s : Measure (Space d) := spatialMarginal (f s : Measure (PhaseSpace d))
    let Sμ_s : Measure (Space d) := TauCeti.Probability.empiricalMeasureOfFintype (XN s)
    let F_inter : Space d := topCuckerSmaleField K ρ_s νNs (Xf s i) (Vf s i)
    let F_agent : Space d := resolvedAgentVelField K (XN s) (VN s) 1 i
    refine ⟨F_inter - F_agent,
      (hinter.2.2.2 i s hs).2.hasDerivWithinAt.sub (hagent.2.2.2 i s hs_int).1, ?_⟩
    have hFi_eq : F_inter = (N : ℝ)⁻¹ • ∑ j : Fin N,
        K (rankMass ρ_s (Xf s i) (dist (Xf s i) (Xf s j))) • (Vf s j - Vf s i) := by
      dsimp only [F_inter, νNs]
      rw [topCuckerSmaleField_def, hemp_vec]
    dsimp only [F_agent]
    rw [hFi_eq, resolvedAgentVelField_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), ← Finset.sum_sub_distrib]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hρ_s := hρ_bound s hsIcc
    have hterm (j : Fin N) :
        ‖K (rankMass ρ_s (Xf s i) (dist (Xf s i) (Xf s j))) • (Vf s j - Vf s i) -
          resolvedWeightMatrix K (XN s) (VN s) 1 i j • (VN s j - VN s i)‖ ≤
          C_vel * δ_fn s + E_src * Real.sqrt W₀ := by
      rw [resolvedWeightMatrix_def]
      set m_f := rankMass ρ_s (Xf s i) (dist (Xf s i) (Xf s j))
      set m_mid := rankMass ρ_s (XN s i) (dist (XN s i) (XN s j))
      set m_N := resolvedRankMass (XN s) (VN s) 1 i j
      set u_f := Vf s j - Vf s i
      set u_N := VN s j - VN s i
      have hxf_i : Xf s i ∈ Metric.closedBall 0 RxT := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hb_inter s hsIcc i).1.trans (by dsimp only [RxT]; nlinarith [hsIcc.2])
      have hxf_j : Xf s j ∈ Metric.closedBall 0 RxT := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hb_inter s hsIcc j).1.trans (by dsimp only [RxT]; nlinarith [hsIcc.2])
      have hxn_i : XN s i ∈ Metric.closedBall 0 RxT := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hb_agent_X s hsIcc i
      have hxn_j : XN s j ∈ Metric.closedBall 0 RxT := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hb_agent_X s hsIcc j
      have hd_xi : dist (Xf s i) (XN s i) ≤ δ_fn s := by
        rw [dist_eq_norm]
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans
          (le_intermediateAgentDist (Xf s) (Vf s) (XN s) (VN s) i)
      have hd_xj : dist (Xf s j) (XN s j) ≤ δ_fn s := by
        rw [dist_eq_norm]
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans
          (le_intermediateAgentDist (Xf s) (Vf s) (XN s) (VN s) j)
      have hrm_shift1 := abs_rankMass_dist_sub_le hρ_s hM_ρ hRxT_nn hRxT_nn hxf_i hxn_i hxf_j
      rw [show RxT + RxT = 2 * RxT by ring] at hrm_shift1
      have hrm_shift2 :
          |rankMass ρ_s (XN s i) (dist (XN s i) (Xf s j)) - m_mid| ≤
            (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist (Xf s j) (XN s j) := by
        have hxj_le : ‖Xf s j‖ ≤ RxT :=
          (hb_inter s hsIcc j).1.trans (by dsimp only [RxT]; nlinarith [hsIcc.2])
        have hr1 : dist (XN s i) (Xf s j) ≤ 2 * RxT :=
          (dist_le_norm_add_norm _ _).trans (by linarith [hb_agent_X s hsIcc i, hxj_le])
        have hr2 : dist (XN s i) (XN s j) ≤ 2 * RxT :=
          (dist_le_norm_add_norm _ _).trans
            (by linarith [hb_agent_X s hsIcc i, hb_agent_X s hsIcc j])
        calc |rankMass ρ_s (XN s i) (dist (XN s i) (Xf s j)) - m_mid|
            ≤ c_d * M_ρ * |(dist (XN s i) (Xf s j)) ^ d - (dist (XN s i) (XN s j)) ^ d| :=
              abs_rankMass_radius_sub_le hρ_s hM_ρ (XN s i) dist_nonneg dist_nonneg
          _ ≤ c_d * M_ρ * ((d : ℝ) * (2 * RxT) ^ (d - 1) *
                |dist (XN s i) (Xf s j) - dist (XN s i) (XN s j)|) := by
              gcongr; exact abs_pow_sub_pow_le dist_nonneg dist_nonneg hr1 hr2 d
          _ ≤ c_d * M_ρ * ((d : ℝ) * (2 * RxT) ^ (d - 1) * dist (Xf s j) (XN s j)) := by
              gcongr
              rw [dist_comm (XN s i) (Xf s j), dist_comm (XN s i) (XN s j)]
              exact abs_dist_sub_le (Xf s j) (XN s j) (XN s i)
          _ = (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist (Xf s j) (XN s j) := by ring
      have hrm_res : |m_mid - m_N| ≤ discrepancyDist Sμ_s ρ_s := by
        rw [abs_sub_comm]
        exact abs_resolvedRankMass_sub_rankMass_le_discrepancyDist (XN s) (VN s) 1 i j hρ_s hM_ρ
      have hrm_tot : |m_f - m_N| ≤
          3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * δ_fn s +
            discrepancyDist Sμ_s ρ_s := by
        have h12 : |m_f - m_mid| ≤
            3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * δ_fn s := by
          calc |m_f - m_mid|
              ≤ |m_f - rankMass ρ_s (XN s i) (dist (XN s i) (Xf s j))| +
                  |rankMass ρ_s (XN s i) (dist (XN s i) (Xf s j)) - m_mid| := abs_sub_le _ _ _
            _ ≤ 2 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * δ_fn s +
                  (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * δ_fn s :=
                add_le_add (hrm_shift1.trans (by gcongr)) (hrm_shift2.trans (by gcongr))
            _ = 3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * δ_fn s := by ring
        exact (abs_sub_le m_f m_mid m_N).trans (add_le_add h12 hrm_res)
      have hmf_mem : m_f ∈ Icc (0 : ℝ) 1 := rankMass_mem_Icc ρ_s _ _
      have hmN_mem : m_N ∈ Icc (0 : ℝ) 1 := resolvedRankMass_mem_Icc (XN s) (VN s) 1 i j
      have hK_diff : |K m_f - K m_N| ≤
          (L_K : ℝ) * (3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * δ_fn s +
            discrepancyDist Sμ_s ρ_s) := by
        rw [← Real.dist_eq]
        exact (hK.2.2.1.dist_le_mul _ hmf_mem _ hmN_mem).trans
          (mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ hrm_tot) L_K.coe_nonneg)
      have huf_norm : ‖u_f‖ ≤ 2 * Rv :=
        (norm_sub_le _ _).trans (by linarith [(hb_inter s hsIcc j).2, (hb_inter s hsIcc i).2])
      have hu_diff : ‖u_f - u_N‖ ≤ 2 * δ_fn s := by
        change ‖(Vf s j - Vf s i) - (VN s j - VN s i)‖ ≤ 2 * δ_fn s
        rw [show (Vf s j - Vf s i) - (VN s j - VN s i) =
          (Vf s j - VN s j) - (Vf s i - VN s i) by abel]
        have hvj : ‖Vf s j - VN s j‖ ≤ δ_fn s :=
          (le_add_of_nonneg_left (norm_nonneg _)).trans
            (le_intermediateAgentDist (Xf s) (Vf s) (XN s) (VN s) j)
        have hvi : ‖Vf s i - VN s i‖ ≤ δ_fn s :=
          (le_add_of_nonneg_left (norm_nonneg _)).trans
            (le_intermediateAgentDist (Xf s) (Vf s) (XN s) (VN s) i)
        exact (norm_sub_le _ _).trans (by linarith)
      have hd_s := hdisc_bound s hsIcc
      dsimp only [Sμ_s, ρ_s] at hK_diff hd_s
      rw [smul_sub_smul_eq (K m_f) (K m_N) u_f u_N]
      calc ‖(K m_f - K m_N) • u_f + K m_N • (u_f - u_N)‖
          ≤ |K m_f - K m_N| * ‖u_f‖ + |K m_N| * ‖u_f - u_N‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ((L_K : ℝ) * (3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * δ_fn s +
              discrepancyDist
                (TauCeti.Probability.empiricalMeasureOfFintype (XN s) : Measure (Space d))
                (spatialMarginal (f s : Measure (PhaseSpace d))))) * (2 * Rv) +
              K 0 * (2 * δ_fn s) := by
            have hdisc_nn := discrepancyDist_nonneg
              (TauCeti.Probability.empiricalMeasureOfFintype (XN s) : Measure (Space d))
              (spatialMarginal (f s : Measure (PhaseSpace d)))
            have hδs_nn : 0 ≤ δ_fn s := hδ_nn s
            refine add_le_add (mul_le_mul hK_diff huf_norm (norm_nonneg _) (by positivity)) ?_
            rw [abs_of_nonneg (hK.nonneg hmN_mem)]
            exact mul_le_mul (hK.le_zero hmN_mem) hu_diff (norm_nonneg _) hK0_nn
        _ ≤ ((L_K : ℝ) * (3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * δ_fn s +
              (2 * radialShellConst d * RxT ^ (d - 1) * M_ρ * δ_fn s +
                3 * discrepancyWassersteinConst d M_ρ RxT * Real.sqrt C₁ * Real.sqrt W₀))) *
              (2 * Rv) + K 0 * (2 * δ_fn s) := by
            gcongr
        _ = C_vel * δ_fn s + E_src * Real.sqrt W₀ := by
            dsimp only [C_vel, E_src]; ring
    calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, _‖
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (C_vel * δ_fn s + E_src * Real.sqrt W₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j)
            (inv_nonneg.mpr hN_pos.le)
      _ = C_vel * δ_fn s + E_src * Real.sqrt W₀ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  -- Conclude via `intermediateAgentDist_gronwall_le`
  let m_δ : ℕ := ⌈2 * T * (1 + C_vel)⌉₊ + 1
  have hC2_eq : prop51ParticleConst d (K 0) L_K γ T Rx Rv M₀ =
      (2 : ℝ) ^ m_δ * (2 * T * E_src + 1) := by
    unfold prop51ParticleConst
    simp only [max_eq_left hRx_nn, max_eq_left hT.le, max_eq_left hRv_nn,
      max_eq_left hM₀_nn, max_eq_left hγ_pos.le, max_eq_left hK0_nn]
    rfl
  intro t ht
  rw [hC2_eq]
  exact intermediateAgentDist_gronwall_le hT hCvel_nn hEsrc_nn (Real.sqrt_nonneg W₀)
    (fun i ↦ (hinter.2.2.1 i).1.sub ((hagent.1 i).1.mono hsub))
    (fun i ↦ (hinter.2.2.1 i).2.sub ((hagent.1 i).2.mono hsub))
    hδ0
    (fun u hu i ↦ by
      have hu_int : u ∈ interior I := interior_mono hsub (by rw [interior_Icc]; exact hu)
      exact ((hinter.2.2.2 i u hu).1.sub (hagent.2.1 i u hu_int)).hasDerivWithinAt)
    hvel_deriv t ht

end Proposition51Part2

/-! ### 3. Theorem 5.1 (``) and Weak Mean-Field Convergence -/
section MainMeanFieldTheorem

/-- Explicit constant $C(T) := C_1(T) + C_2(T)$ in Theorem 5.1 (``,
`main.tex:1229-1231`), depending only on $(d, K(0), L_K, \gamma, T, R_x, R_v, M_0)$ and
independent of $N$. -/
def meanFieldLimitConst (d : ℕ) (K0 : ℝ) (L_K : ℝ≥0) (γ T Rx Rv M₀ : ℝ) : ℝ :=
  prop51WassersteinConst d K0 L_K γ T Rx Rv M₀ +
    prop51ParticleConst d K0 L_K γ T Rx Rv M₀

theorem meanFieldLimitConst_pos (d : ℕ) (K0 : ℝ) (L_K : ℝ≥0) (γ T Rx Rv M₀ : ℝ) :
    0 < meanFieldLimitConst d K0 L_K γ T Rx Rv M₀ :=
  add_pos (prop51WassersteinConst_pos d K0 L_K γ T Rx Rv M₀)
    (prop51ParticleConst_pos d K0 L_K γ T Rx Rv M₀)

/-- **Theorem 5.1 (``, `main.tex:1219-1241`)**: Quantitative $1$-Wasserstein
mean-field limit for topological Cucker–Smale dynamics. For any $T > 0$, weak PDE solution $f_t$
with bounded initial density $\le M_0$ and initial support in $\overline{B}_{R_x} \times
\overline{B}_{R_v}$, and any velocity-resolved $N$-agent trajectory $(X^N_t, V^N_t)$ with initial
configuration supported in $\overline{B}_{R_x} \times \overline{B}_{R_v}$, we have for all
$t \in [0, T]$:
$$\mathscr{W}_1(f_t, \mu^N_t) \le
  C(T)\,\max\bigl\{\mathscr{W}_1(f_0, \mu^N_0), \sqrt{\mathscr{W}_1(f_0, \mu^N_0)}\bigr\}.$$ -/
theorem meanFieldLimit_wasserstein_le {N d : ℕ} [NeZero N] [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {M₀ Rx Rv T : ℝ} (hT : 0 < T)
    (hf₀_dens : HasBoundedDensity
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hf_sol : IsWeakTopCuckerSmaleSol K f₀ f T)
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    {M_g R_g : ℝ}
    (hf_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_g)
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 R_g ×ˢ Metric.closedBall 0 R_g)ᶜ = 0)
    {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ Rx) (hV₀ : ∀ i, ‖V₀ i‖ ≤ Rv)
    {I : Set ℝ} {XN VN : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsub : Set.Icc 0 T ⊆ I) (hagent : IsAgentTrajectory K I XN VN)
    (hXN0 : XN 0 = X₀) (hVN0 : VN 0 = V₀) :
    let μN₀ := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (X₀ i, V₀ i)) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    ∀ t ∈ Set.Icc 0 T,
      let μNt := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (XN t i, VN t i)) :
        Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (TauCeti.wassersteinEDist 1
        (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) μNt).toReal ≤
        meanFieldLimitConst d (K 0) L_K γ T Rx Rv M₀ *
          max (TauCeti.wassersteinEDist 1
            (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) μN₀).toReal
            (Real.sqrt (TauCeti.wassersteinEDist 1
              (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
              μN₀).toReal) := by
  intro μN₀
  have hsharp := support_and_density_of_isWeakTopCuckerSmaleSol hK hT hf₀_dens hf₀_supp
    hf_sol hf_cont hf_dens hf_supp
  have hM₀_nn : 0 ≤ M₀ := hf₀_dens.nonneg
  have hRx_nn : 0 ≤ Rx := (norm_nonneg (X₀ ⟨0, NeZero.pos N⟩)).trans (hX₀ _)
  have hRv_nn : 0 ≤ Rv := (norm_nonneg (V₀ ⟨0, NeZero.pos N⟩)).trans (hV₀ _)
  have hγ_pos : 0 < γ := hK.gamma_pos
  set M_f : ℝ := M₀ * Real.exp ((d : ℝ) * γ * T)
  have hMf_nn : 0 ≤ M_f := by positivity
  have hf_dens_Mf : ∀ t ∈ Icc 0 T, HasBoundedDensity (f t : Measure (PhaseSpace d)) M_f :=
    fun t ht ↦ hasBoundedDensity_mono
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (Nat.cast_nonneg d) hγ_pos.le)))
        hM₀_nn) (hsharp t ht).1
  obtain ⟨Xf, Vf, hinter, hb_inter, _⟩ :=
    exists_unique_intermediateAgentSol hK hT hMf_nn hRx_nn hRv_nn hf_cont hf_dens_Mf
      (fun t ht ↦ (hsharp t ht).2) hX₀ hV₀
  have hW_inter := wasserstein_intermediate_le hK hT hf₀_dens hf₀_supp
    hf_sol hf_cont hf_dens hf_supp hX₀ hV₀ hinter
  have hδ_bound := intermediateAgentDist_le hK hT hf₀_dens hf₀_supp
    hf_sol hf_cont hf_dens hf_supp hX₀ hV₀ hinter hsub hagent hXN0 hVN0
  set RxT : ℝ := Rx + T * Rv
  intro t ht μNt
  let νNt : Measure (PhaseSpace d) :=
    TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (Xf t i, Vf t i))
  have hf_supp_t :
      (f t : Measure (PhaseSpace d)) (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (prod_mono
      (Metric.closedBall_subset_closedBall (by dsimp only [RxT]; nlinarith [ht.2]))
      subset_rfl)) (hsharp t ht).2
  have hν_supp_t : νNt (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 := by
    dsimp only [νNt]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.compl]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem ?_ _))
    intro hmem; apply hmem
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]
              exact (hb_inter t ht i).1.trans (by dsimp only [RxT]; nlinarith [ht.2]),
      by rw [Metric.mem_closedBall, dist_zero_right]; exact (hb_inter t ht i).2⟩
  have hfin1 := wassersteinEDist_one_ne_top_of_prod_closedBall hf_supp_t hν_supp_t
  have hfin2 : TauCeti.wassersteinEDist 1 νNt μNt ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (wassersteinEDist_empirical_le_intermediateAgentDist (Xf t) (Vf t) (XN t) (VN t))
  have htri_edist := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
    (f t : Measure (PhaseSpace d)) νNt μNt
  have htri_real : (TauCeti.wassersteinEDist 1 (f t : Measure (PhaseSpace d)) μNt).toReal ≤
      (TauCeti.wassersteinEDist 1 (f t : Measure (PhaseSpace d)) νNt).toReal +
        (TauCeti.wassersteinEDist 1 νNt μNt).toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) htri_edist
    rwa [ENNReal.toReal_add hfin1 hfin2] at htr
  have h1 : (TauCeti.wassersteinEDist 1 (f t : Measure (PhaseSpace d)) νNt).toReal ≤
      prop51WassersteinConst d (K 0) L_K γ T Rx Rv M₀ *
        (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d)) μN₀).toReal := hW_inter t ht
  have h2 : (TauCeti.wassersteinEDist 1 νNt μNt).toReal ≤
      prop51ParticleConst d (K 0) L_K γ T Rx Rv M₀ *
        Real.sqrt (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d)) μN₀).toReal :=
    (wassersteinEDist_toReal_empirical_le_intermediateAgentDist (Xf t) (Vf t) (XN t) (VN t)).trans
      (hδ_bound t ht)
  set C₁ := prop51WassersteinConst d (K 0) L_K γ T Rx Rv M₀
  set C₂ := prop51ParticleConst d (K 0) L_K γ T Rx Rv M₀
  set W₀ := (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d)) μN₀).toReal
  have hC₁_pos : 0 < C₁ := prop51WassersteinConst_pos d (K 0) L_K γ T Rx Rv M₀
  have hC₂_pos : 0 < C₂ := prop51ParticleConst_pos d (K 0) L_K γ T Rx Rv M₀
  calc (TauCeti.wassersteinEDist 1 (f t : Measure (PhaseSpace d)) μNt).toReal
      ≤ C₁ * W₀ + C₂ * Real.sqrt W₀ := htri_real.trans (add_le_add h1 h2)
    _ ≤ C₁ * max W₀ (Real.sqrt W₀) + C₂ * max W₀ (Real.sqrt W₀) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁_pos.le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₂_pos.le)
    _ = meanFieldLimitConst d (K 0) L_K γ T Rx Rv M₀ * max W₀ (Real.sqrt W₀) := by
        rw [meanFieldLimitConst]; ring

/-- **Propagation of weak convergence (``, Section 1 & Section 5)**: if a sequence
of $N_n$-agent initial empirical measures $\mu^{N_n}_0$ supported in $\overline{B}_{R_x}(0) \times
\overline{B}_{R_v}(0)$ converges weakly (`ProbabilityMeasure`) to $f_0$, then for every
$t \in [0, T]$ both $\mathscr{W}_1(f_t, \mu^{N_n}_t) \to 0$ and $\mu^{N_n}_t \rightharpoonup f_t$
weakly in `ProbabilityMeasure`. -/
theorem tendsto_empirical_weakTopCuckerSmaleSol {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {M₀ Rx Rv T : ℝ} (hT : 0 < T)
    (hf₀_dens : HasBoundedDensity
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hf_sol : IsWeakTopCuckerSmaleSol K f₀ f T)
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    {M_g R_g : ℝ}
    (hf_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_g)
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 R_g ×ˢ Metric.closedBall 0 R_g)ᶜ = 0)
    {Ns : ℕ → ℕ} [∀ n, NeZero (Ns n)]
    {X₀ V₀ : ∀ n, Fin (Ns n) → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ n i, ‖X₀ n i‖ ≤ Rx) (hV₀ : ∀ n i, ‖V₀ n i‖ ≤ Rv)
    {I : ℕ → Set ℝ} {XN VN : ∀ n, ℝ → Fin (Ns n) → EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ n, Set.Icc 0 T ⊆ I n)
    (hagent : ∀ n, IsAgentTrajectory K (I n) (XN n) (VN n))
    (hXN0 : ∀ n, XN n 0 = X₀ n) (hVN0 : ∀ n, VN n 0 = V₀ n)
    (hinit_weak : Tendsto
      (fun n ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (X₀ n i, V₀ n i)))
      atTop (𝓝 f₀)) :
    ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun n ↦ (TauCeti.wassersteinEDist 1
        (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (XN n t i, VN n t i)) :
          Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))).toReal)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (XN n t i, VN n t i)))
        atTop (𝓝 (f t)) := by
  have hsharp := support_and_density_of_isWeakTopCuckerSmaleSol hK hT hf₀_dens hf₀_supp
    hf_sol hf_cont hf_dens hf_supp
  set RxT : ℝ := Rx + T * Rv
  set R_all : ℝ := max (max RxT 0) (max Rv 0)
  have hRv_nn : 0 ≤ Rv := (norm_nonneg (V₀ 0 ⟨0, NeZero.pos (Ns 0)⟩)).trans (hV₀ 0 _)
  have hsub_0 : Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
      Metric.closedBall (0 : PhaseSpace d) R_all := fun p hp ↦ by
    have hRx_le : Rx ≤ RxT := by dsimp only [RxT]; nlinarith [hT.le]
    have hp1 : dist p.1 0 ≤ max RxT 0 :=
      ((Metric.mem_closedBall.mp hp.1).trans hRx_le).trans (le_max_left RxT 0)
    have hp2 : dist p.2 0 ≤ max Rv 0 :=
      (Metric.mem_closedBall.mp hp.2).trans (le_max_left Rv 0)
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero]
    exact max_le (hp1.trans (le_max_left _ _)) (hp2.trans (le_max_right _ _))
  have hsub_T : Metric.closedBall (0 : Space d) RxT ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
      Metric.closedBall (0 : PhaseSpace d) R_all := fun p hp ↦ by
    have hp1 : dist p.1 0 ≤ max RxT 0 := (Metric.mem_closedBall.mp hp.1).trans (le_max_left RxT 0)
    have hp2 : dist p.2 0 ≤ max Rv 0 := (Metric.mem_closedBall.mp hp.2).trans (le_max_left Rv 0)
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero]
    exact max_le (hp1.trans (le_max_left _ _)) (hp2.trans (le_max_right _ _))
  let μN₀ (n : ℕ) : ProbabilityMeasure (PhaseSpace d) :=
    TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (X₀ n i, V₀ n i))
  have hμN₀_supp (n : ℕ) : (μN₀ n : Measure (PhaseSpace d))
      (Metric.closedBall (0 : PhaseSpace d) R_all)ᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.mpr hsub_0) ?_
    dsimp only [μN₀]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.compl]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem ?_ _))
    intro hmem; apply hmem
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hX₀ n i,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hV₀ n i⟩
  have hf₀_R : (f₀ : Measure (PhaseSpace d))
      (Metric.closedBall (0 : PhaseSpace d) R_all)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsub_0) hf₀_supp
  have hW0_tend : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d))
        (μN₀ n : Measure (PhaseSpace d))).toReal) atTop (𝓝 0) := by
    have h1 := (tendsto_wassersteinEDist_toReal_zero_iff_tendsto_probabilityMeasure
      hμN₀_supp hf₀_R).mpr hinit_weak
    refine h1.congr fun n ↦ ?_
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1]
  set C_T : ℝ := meanFieldLimitConst d (K 0) L_K γ T Rx Rv M₀
  have hrhs_tend : Tendsto (fun n ↦ C_T * max
      (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d))
        (μN₀ n : Measure (PhaseSpace d))).toReal
      (Real.sqrt (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d))
        (μN₀ n : Measure (PhaseSpace d))).toReal)) atTop (𝓝 0) := by
    have hmax_tend : Tendsto (fun n ↦ max
        (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d))
          (μN₀ n : Measure (PhaseSpace d))).toReal
        (Real.sqrt (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d))
          (μN₀ n : Measure (PhaseSpace d))).toReal)) atTop (𝓝 (max (0 : ℝ) (Real.sqrt 0))) :=
      hW0_tend.max (Real.continuous_sqrt.tendsto 0 |>.comp hW0_tend)
    simp only [Real.sqrt_zero, max_self] at hmax_tend
    simpa only [mul_zero] using tendsto_const_nhds.mul hmax_tend
  intro t ht
  let μNt (n : ℕ) : ProbabilityMeasure (PhaseSpace d) :=
    TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (XN n t i, VN n t i))
  have hWt_tend : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist 1 (f t : Measure (PhaseSpace d))
        (μNt n : Measure (PhaseSpace d))).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ meanFieldLimit_wasserstein_le hK hT hf₀_dens hf₀_supp hf_sol hf_cont hf_dens hf_supp
        (hX₀ n) (hV₀ n) (hsub n) (hagent n) (hXN0 n) (hVN0 n) t ht) hrhs_tend
  refine ⟨hWt_tend, ?_⟩
  have hμNt_supp (n : ℕ) : (μNt n : Measure (PhaseSpace d))
      (Metric.closedBall (0 : PhaseSpace d) R_all)ᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.mpr hsub_T) ?_
    dsimp only [μNt]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.compl]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem ?_ _))
    intro hmem; apply hmem
    have hX0_n : ∀ j, ‖XN n 0 j‖ ≤ Rx := fun j ↦ by rw [hXN0 n]; exact hX₀ n j
    have hV0_n : ∀ j, ‖VN n 0 j‖ ≤ Rv := fun j ↦ by rw [hVN0 n]; exact hV₀ n j
    have hx : ‖XN n t i‖ ≤ RxT :=
      (norm_agentPos_le_of_isAgentTrajectory hK (hagent n) (hsub n) hX0_n hV0_n ht i).trans
        (by dsimp only [RxT]; nlinarith [ht.2, hRv_nn])
    have hv := norm_agentVel_le_of_isAgentTrajectory hK (hagent n) (hsub n) hV0_n ht i
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hx,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hv⟩
  have hft_supp : (f t : Measure (PhaseSpace d))
      (Metric.closedBall (0 : PhaseSpace d) R_all)ᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.mpr hsub_T) ?_
    exact measure_mono_null (compl_subset_compl.mpr (prod_mono
      (Metric.closedBall_subset_closedBall (by dsimp only [RxT]; nlinarith [ht.2, hRv_nn]))
      subset_rfl)) (hsharp t ht).2
  refine (tendsto_wassersteinEDist_toReal_zero_iff_tendsto_probabilityMeasure
    hμNt_supp hft_supp).mp ?_
  refine hWt_tend.congr fun n ↦ ?_
  rw [TauCeti.wassersteinEDist_comm measurable_edist 1]

end MainMeanFieldTheorem

end Papers.arxiv_2110_08099
end
