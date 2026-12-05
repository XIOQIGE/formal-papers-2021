module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.PredictiveCoupling
public import Papers.arxiv_2103_11407.MixedPoissonIBP
public import Papers.arxiv_2103_11407.MarkSpecializations
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.LogarithmicSeries.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Hierarchical Poisson Indian Buffet Processes (Sections 3.6 and 3.6.1)

Formalizes the Poisson-marked hierarchical Indian Buffet process specializations of
`arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`), Sections 3.6 and 3.6.1, under standard
Lean axioms:

- **Total and incremental Poisson rates (``)**:
  `ibpRate_poisson_pushRealToNNReal`, `ibpRate_poisson_pushRealToNNReal_eq_psiRate`,
  `ibpRateStep_poisson_pushRealToNNReal`.
- **Corollary 3.4 (``, ``) and Corollary 3.5
  (``, ``)**:
  `hibpGroupKernel_poisson_eq_pi_poisson_sum_mtp`,
  `hibpGroupKernel_poisson_real_eq_pi_poisson_sum_mtp`,
  `map_sum_hibpGroupKernel_poisson_eq_pi_poisson_sum_mtp`,
  `cond_mtpMeasureNNReal_poisson_eq_multinomial`,
  `map_sum_hibpGroupKernel_fixedAtomMeasure_poisson_eq`,
  `hibpLaw_poisson_eq_poisson_sum_mtp_subclusters`,
  `map_sum_hibpLaw_poisson_eq_poisson_sum_mtp`,
  `map_sum_hibpLaw_poisson_eq_poisson_sum_mtp_univariate`.
- **Jump posteriors `(3.27)`--`(3.28)` and Corollary 3.6 (`(3.29)`--`(3.30)`)**:
  `groupJumpPosteriorKernel_poisson_pushRealToNNReal`,
  `mtpMeasureNNReal_poisson_pushRealToNNReal_singleton`,
  `pi_bind_poissonMarkKernel_sum_nnreal`, `pi_bind_poissonMarkKernel_sum`,
  `posteriorGroupPredictiveLaw_poisson_eq`,
  `posteriorGroupPredictiveLaw_poisson_natCast_eq`,
  `hatZPredictiveLaw_poisson_eq`, `posteriorUnseenPredictiveLaw_poisson_eq`.
- **Generalized Gamma--Poisson HIBP (Section 3.6.1, Corollary 3.7 ``)**:
  `ibpRate_ggLevyMeasureNNReal_poissonMarkKernel`,
  `mtpMeasureNNReal_sum_gg_poisson_singleton`,
  `map_sum_hibpGroupKernel_fixedAtomMeasure_poisson_gg_zero_eq`,
  `mtpMeasureNNReal_sum_gg_zero_poisson_singleton`,
  `marginalSlabHIBP_gg_poisson_eq_ecpf_delta`,
  `posteriorGroupJumpSum_gg_poisson_eq`,
  `posteriorGroupObservedCount_gg_poisson_eq_nb`, `gg_poisson_nb_failure_prob_eq`,
  `univariateTruncMarkMeasure_gg_poisson_singleton`.

## Source correspondence

Formalizes Sections 3.6 (``, Corollary 3.4, Corollary 3.5, `(3.27)`--`(3.28)`,
Corollary 3.6 `(3.29)`--`(3.30)`) and 3.6.1 (``, Corollary 3.7, and GG--NB
predictive laws) of `arXiv:2103.11407v1` under standard Lean axioms.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `MarginalECPF` regarding the repaired
`(κ + ζ)^{r α}` factor in Corollary 3.7 and `MarkSpecializations` regarding conditioning on
subcluster counts.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_11407

variable {X : Type*} [MeasurableSpace X]

private lemma integrableOn_of_pos_integral {f : ℝ → ℝ} {s : Set ℝ}
    (hpos : 0 < ∫ x in s, f x) : IntegrableOn f s := by
  by_contra h
  rw [integral_undef h] at hpos
  exact lt_irrefl 0 hpos

private lemma measurable_smul_dirac_ph {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {c : Ω → ℝ≥0∞} {y : Ω → Y} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma measurable_sum_range_fun_ph {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [AddCommMonoid G] [MeasurableAdd₂ G] {N : Ω → ℕ} (hN : Measurable N)
    {g : ℕ → Ω → G} (hg : ∀ k, Measurable (g k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (N ω), g k ω :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ k ∈ Finset.range p.1, g k p.2) fun n ↦ by
    dsimp only; exact Finset.measurable_sum (Finset.range n) fun k _ ↦ hg k).comp
    (hN.prodMk measurable_id)

private lemma lintegral_pushRealToNNReal {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_zero : ∀ x ≤ 0, τ x = 0) {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F s ∂((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (τ x) * F x.toNNReal := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (τ x)
  have hIic0 : μ (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hτ_zero x hx]
  have hae : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) := by
    rw [ae_iff]; convert hIic0 using 2; ext x; simp
  rw [show (volume.withDensity fun x ↦ ENNReal.ofReal (τ x)) = μ from rfl,
    lintegral_map hF measurable_real_toNNReal]
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact setLIntegral_withDensity_eq_setLIntegral_mul _ hτ_m.ennreal_ofReal
    (hF.comp measurable_real_toNNReal) measurableSet_Ioi

private lemma baseJumpMoment_pushRealToNNReal {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_zero : ∀ x ≤ 0, τ x = 0) (hτ_nn : ∀ x > 0, 0 ≤ τ x) (κ : ℝ≥0) (m : ℕ)
    (hint : IntegrableOn (fun v ↦ v ^ m * Real.exp (-v * (κ : ℝ)) * τ v) (Ioi 0)) :
    baseJumpMoment ((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) κ m =
      ENNReal.ofReal (∫ v in Ioi (0 : ℝ), v ^ m * Real.exp (-v * (κ : ℝ)) * τ v) := by
  have hm : Measurable fun t : ℝ≥0 ↦
      (t : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞) :=
    (measurable_coe_nnreal_ennreal.pow_const m).mul
      (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_coe_nnreal_ennreal)))
  rw [baseJumpMoment_def, lintegral_pushRealToNNReal hτ_m hτ_zero hm]
  have hcongr : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (τ v) *
        ((v.toNNReal : ℝ≥0∞) ^ m *
          (ENNReal.expNeg ((κ : ℝ≥0∞) * (v.toNNReal : ℝ≥0∞)) : ℝ≥0∞)) =
      ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ m * Real.exp (-v * (κ : ℝ)) * τ v) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 ≤ v := hv.out.le
    rw [show ((v.toNNReal : ℝ≥0∞) ^ m) = ENNReal.ofReal (v ^ m) by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal v hv0, ← ENNReal.ofReal_pow hv0],
      show (ENNReal.expNeg ((κ : ℝ≥0∞) * (v.toNNReal : ℝ≥0∞)) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (-v * (κ : ℝ))) by
        rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul,
          Real.coe_toNNReal v hv0]; congr 2; ring,
      ← ENNReal.ofReal_mul (pow_nonneg hv0 m), ← ENNReal.ofReal_mul (hτ_nn v hv), mul_comm]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun v hv ↦
      mul_nonneg (mul_nonneg (pow_nonneg hv.out.le m) (Real.exp_nonneg _)) (hτ_nn v hv)))]

private lemma gammaMeasure_ae_pos {a r : ℝ} : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬0 < x} = Iic 0 by ext; simp,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic (0 : ℝ) ∩ Ioi 0 = ∅ from by ext x; simp [not_lt],
    Measure.restrict_empty]
  simp

/-! ## Section 1: Poisson HIBP Total and Step Rates (``) -/

/-- **Equation ``**: for a real Lévy density `ρ` supported on `(0, ∞)`, the
Poisson HIBP active-feature rate equals
`ENNReal.ofReal (∫₀^∞ (1 - exp (-s * M * r)) * ρ s ds)`. -/
theorem ibpRate_poisson_pushRealToNNReal {ρ : ℝ → ℝ} (hρ_m : Measurable ρ)
    (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x) (r : ℝ≥0) (M : ℕ)
    (hint : IntegrableOn
      (fun s ↦ (1 - Real.exp (-s * ((M : ℝ) * (r : ℝ)))) * ρ s) (Ioi 0)) :
    ibpRate ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)
        (poissonMarkKernel r) M =
      ENNReal.ofReal
        (∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s * ((M : ℝ) * (r : ℝ)))) * ρ s) := by
  have hMr : (((M : ℝ≥0) * r : ℝ≥0) : ℝ) = (M : ℝ) * (r : ℝ) := by push_cast; rfl
  rw [ibpRate_poissonMarkKernel, mtpTotalRate_pushRealToNNReal hρ_m hρ_zero hρ_nn
    ((M : ℝ≥0) * r) (by simpa only [hMr] using hint)]
  simp only [hMr]

/-- **Equation `` (`psiRate` form)**: `ibpRate` for `poissonMarkKernel r` and
real Lévy density `ρ` agrees with `ENNReal.ofReal (psiRate (fun s ↦ 1 - exp (-r * s)) ρ M)`. -/
theorem ibpRate_poisson_pushRealToNNReal_eq_psiRate {ρ : ℝ → ℝ} (hρ_m : Measurable ρ)
    (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x) (r : ℝ≥0) (M : ℕ)
    (hint : IntegrableOn
      (fun s ↦ (1 - Real.exp (-s * ((M : ℝ) * (r : ℝ)))) * ρ s) (Ioi 0)) :
    ibpRate ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)
        (poissonMarkKernel r) M =
      ENNReal.ofReal (psiRate (fun s ↦ 1 - Real.exp (-(r : ℝ) * s)) ρ M) := by
  rw [ibpRate_poisson_pushRealToNNReal hρ_m hρ_zero hρ_nn r M hint, psiRate_poisson]

/-- **Incremental Poisson HIBP rate** (`\psi_j(M + 1) - \psi_j(M)` in Section 3.6): for real
Lévy density `ρ`, `ibpRateStep` under `poissonMarkKernel r` equals
`ENNReal.ofReal (∫₀^∞ (1 - exp (-s * r)) * exp (-s * M * r) * ρ s ds)`. -/
theorem ibpRateStep_poisson_pushRealToNNReal {ρ : ℝ → ℝ} (hρ_m : Measurable ρ)
    (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x) (r : ℝ≥0) (M : ℕ)
    (hint : IntegrableOn (fun s ↦
      (1 - Real.exp (-s * (r : ℝ))) * (Real.exp (-s * ((M : ℝ) * (r : ℝ))) * ρ s)) (Ioi 0)) :
    ibpRateStep ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)
        (poissonMarkKernel r) M =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ),
        (1 - Real.exp (-s * (r : ℝ))) * (Real.exp (-s * ((M : ℝ) * (r : ℝ))) * ρ s)) := by
  let τ : ℝ → ℝ := fun s ↦ Real.exp (-s * ((M : ℝ) * (r : ℝ))) * ρ s
  have hτ_m : Measurable τ := (by fun_prop : Measurable fun s ↦ Real.exp (-s * _)).mul hρ_m
  have hτ_zero : ∀ x ≤ 0, τ x = 0 := fun x hx ↦ by simp [τ, hρ_zero x hx]
  have hτ_nn : ∀ x > 0, 0 ≤ τ x := fun x hx ↦ mul_nonneg (Real.exp_nonneg _) (hρ_nn x hx)
  rw [ibpRateStep_poissonMarkKernel,
    tiltedLevyMeasure_pushRealToNNReal hρ_m hρ_zero hρ_nn ((M : ℝ≥0) * r)]
  simp_rw [NNReal.coe_mul, NNReal.coe_natCast]
  exact mtpTotalRate_pushRealToNNReal hτ_m hτ_zero hτ_nn r hint

/-! ## Section 2: Poisson-HIBP Conditional and Unconditional Laws (Corollaries 3.4--3.5) -/

/-- Normalizing a constant positive weight vector `fun _ : Fin M ↦ r` yields `uniformSimplex M`. -/
theorem normalizedSimplex_const {M : ℕ} [NeZero M] {r : ℝ≥0} (hr : 0 < r)
    (hsum : ∑ _ : Fin M, r ≠ 0) :
    normalizedSimplex (fun _ : Fin M ↦ r) hsum = uniformSimplex M := by
  ext i
  rw [normalizedSimplex_weights_apply, uniformSimplex_weights_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (M : ℝ≥0) r,
    div_mul_cancel_left₀ hr.ne']

/-- Summing coordinates of `mtpMeasureNNReal ν (fun _ : Fin M ↦ r)` recovers the univariate
single-coordinate distribution `mtpMeasureNNReal ν (fun _ : Fin 1 ↦ M * r)`. -/
theorem map_sum_mtpMeasureNNReal_poisson (ν : Measure ℝ≥0) (r : ℝ≥0) (M : ℕ) :
    (mtpMeasureNNReal ν (fun _ : Fin M ↦ r)).map (fun k ↦ ∑ i, k i) =
      (mtpMeasureNNReal ν (fun _ : Fin 1 ↦ (M : ℝ≥0) * r)).map (fun k ↦ k 0) := by
  let S : Set ℕ := {m : ℕ | 0 < m}
  have hS : MeasurableSet S := .of_discrete
  have hmSum : Measurable fun k : Fin M → ℕ ↦ ∑ i, k i := .of_discrete
  have hm0 : Measurable fun k : Fin 1 → ℕ ↦ k 0 := .of_discrete
  have hpreM : (fun k : Fin M → ℕ ↦ ∑ i, k i) ⁻¹' S = {k : Fin M → ℕ | 0 < ∑ i, k i} := rfl
  have hpre1 : (fun k : Fin 1 → ℕ ↦ k 0) ⁻¹' S = {k : Fin 1 → ℕ | 0 < ∑ i, k i} := by
    ext k; simp [S]
  have hmPoisM : Measurable fun lam : ℝ≥0 ↦ Measure.pi fun _ : Fin M ↦ poissonMeasure (r * lam) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun _ ↦ measurable_const.mul measurable_id)
  have hmPois1 : Measurable fun lam : ℝ≥0 ↦
      Measure.pi fun _ : Fin 1 ↦ poissonMeasure (((M : ℝ≥0) * r) * lam) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun _ ↦ measurable_const.mul measurable_id)
  rw [mtpMeasureNNReal_def, mtpMeasureNNReal_def,
    show (∑ _ : Fin M, r) = (M : ℝ≥0) * r by simp [nsmul_eq_mul],
    show (∑ _ : Fin 1, (M : ℝ≥0) * r) = (M : ℝ≥0) * r by simp,
    Measure.map_smul _ hmSum.aemeasurable, Measure.map_smul _ hm0.aemeasurable,
    ← hpreM, ← hpre1, ← Measure.restrict_map hmSum hS, ← Measure.restrict_map hm0 hS,
    Measure.map_bind hmPoisM.aemeasurable hmSum.aemeasurable,
    Measure.map_bind hmPois1.aemeasurable hm0.aemeasurable]
  congr 2; refine Measure.bind_congr_right (ae_of_all _ fun lam ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.map_sum_pi_poissonMeasure,
    show (fun k : Fin 1 → ℕ ↦ k 0) = fun k ↦ ∑ i : Fin 1, k i from
      funext fun k ↦ (Fin.sum_univ_one k).symm,
    TauCeti.Probability.map_sum_pi_poissonMeasure]
  simp [nsmul_eq_mul, mul_assoc]

/-- **Corollary 3.4 (``, ``, conditional Poisson--`MtP`
representation)**: given finite nonzero `B₀`, `hibpGroupKernel` with Poisson marks
`poissonMarkKernel (r j)` factors into `J` independent Poisson-sum processes with `MtP` mark
vectors `mtpMeasureNNReal (ν j) (fun _ : Fin (M j) ↦ r j)`. -/
theorem hibpGroupKernel_poisson_eq_pi_poisson_sum_mtp {J : ℕ}
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (hψ : ∀ j, 0 < mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) ∧
      mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) < ∞) :
    hibpGroupKernel ν (fun j ↦ poissonMarkKernel (r j)) M B₀ = Measure.pi fun j : Fin J ↦
      ((poissonMeasure
          (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) * B₀ Set.univ).toNNReal).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal (ν j) (fun _ : Fin (M j) ↦ r j)).map
              (fun k i ↦ (k i : ℝ≥0))))).map
        (fun q i ↦ ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ i : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)) := by
  have hψ' : ∀ j, 0 < ibpRate (ν j) (poissonMarkKernel (r j)) (M j) ∧
      ibpRate (ν j) (poissonMarkKernel (r j)) (M j) < ∞ := by
    simpa only [ibpRate_poissonMarkKernel] using hψ
  rw [hibpGroupKernel_eq_pi_poisson_sum_jointTruncMarkMeasure B₀ hB₀ ν
    (fun j ↦ poissonMarkKernel (r j)) M hψ']
  simp_rw [ibpRate_poissonMarkKernel, jointTruncMarkMeasure_poissonMarkKernel]

/-- **Corollary 3.4 (real-density `mtpMultivariateMeasure` variant)**: when each group Lévy measure
has real density `ρ j` on `(0, ∞)`, the mark distribution in `hibpGroupKernel` equals
`(mtpMultivariateMeasure (ρ j) (fun _ ↦ r j) (uniformSimplex (M j))).map (fun k i ↦ (k i : ℝ≥0))`.
-/
theorem hibpGroupKernel_poisson_real_eq_pi_poisson_sum_mtp {J : ℕ}
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0)
    {ρ : Fin J → ℝ → ℝ} (hρ_m : ∀ j, Measurable (ρ j))
    (hρ_zero : ∀ j, ∀ x ≤ 0, ρ j x = 0) (hρ_nn : ∀ j, ∀ x > 0, 0 ≤ ρ j x)
    (r : Fin J → ℝ≥0) (hr : ∀ j, 0 < r j) (M : Fin J → ℕ) [∀ j, NeZero (M j)]
    [∀ j, SigmaFinite ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ j x)).map Real.toNNReal)]
    (hpos : ∀ j, 0 < ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * ((M j : ℝ) * (r j : ℝ)))) * ρ j x) :
    let ν : Fin J → Measure ℝ≥0 :=
      fun j ↦ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ j x)).map Real.toNNReal
    hibpGroupKernel ν (fun j ↦ poissonMarkKernel (r j)) M B₀ = Measure.pi fun j : Fin J ↦
      ((poissonMeasure
          (ENNReal.ofReal (∫ x in Ioi (0 : ℝ),
            (1 - Real.exp (-x * ((M j : ℝ) * (r j : ℝ)))) * ρ j x) *
            B₀ Set.univ).toNNReal).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMultivariateMeasure (ρ j) (fun _ ↦ r j) (uniformSimplex (M j))).map
              (fun k i ↦ (k i : ℝ≥0))))).map
        (fun q i ↦ ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ i : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)) := by
  intro ν
  have hint (j : Fin J) : IntegrableOn
      (fun x ↦ (1 - Real.exp (-x * ((M j : ℝ) * (r j : ℝ)))) * ρ j x) (Ioi 0) :=
    integrableOn_of_pos_integral (hpos j)
  have hsum_w (j : Fin J) : ∑ _ : Fin (M j), r j ≠ 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ne_zero_iff]
    exact ⟨Nat.cast_ne_zero.mpr (NeZero.ne (M j)), (hr j).ne'⟩
  have hsum_wR (j : Fin J) : (∑ _ : Fin (M j), (r j : ℝ)) = (M j : ℝ) * (r j : ℝ) := by
    simp [nsmul_eq_mul]
  have hrate (j : Fin J) : mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) =
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ),
        (1 - Real.exp (-x * ((M j : ℝ) * (r j : ℝ)))) * ρ j x) := by
    simpa only [← ibpRate_poissonMarkKernel] using
      ibpRate_poisson_pushRealToNNReal (hρ_m j) (hρ_zero j) (hρ_nn j) (r j) (M j) (hint j)
  have hψ : ∀ j, 0 < mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) ∧
      mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) < ∞ := fun j ↦ by
    rw [hrate j]; exact ⟨ENNReal.ofReal_pos.mpr (hpos j), ENNReal.ofReal_lt_top⟩
  rw [hibpGroupKernel_poisson_eq_pi_poisson_sum_mtp B₀ hB₀ ν r M hψ]
  congr 1; funext j
  have hmtp : mtpMeasureNNReal (ν j) (fun _ : Fin (M j) ↦ r j) =
      mtpMultivariateMeasure (ρ j) (fun _ ↦ r j) (uniformSimplex (M j)) := by
    rw [mtpMeasureNNReal_pushRealToNNReal (hρ_m j) (hρ_zero j) (hρ_nn j) (hsum_w j)
        (by simpa only [hsum_wR j] using hint j) (by simpa only [hsum_wR j] using hpos j),
      normalizedSimplex_const (hr j) (hsum_w j)]
  rw [hrate j, hmtp]

/-- **Corollary 3.4 (sum-process pushforward)**: summing customer random measures within each
group `j` under `hibpGroupKernel ν (fun j ↦ poissonMarkKernel (r j)) M B₀` yields `J` independent
single-coordinate Poisson--`MtP` sum processes with `mtpMeasureNNReal (ν j) (fun _ ↦ M j * r j)`.
-/
theorem map_sum_hibpGroupKernel_poisson_eq_pi_poisson_sum_mtp {J : ℕ}
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (hψ : ∀ j, 0 < mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) ∧
      mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) < ∞) :
    (hibpGroupKernel ν (fun j ↦ poissonMarkKernel (r j)) M B₀).map (fun Z j ↦ ∑ i, Z j i) =
      Measure.pi fun j : Fin J ↦
        ((poissonMeasure
            (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) * B₀ Set.univ).toNNReal).prod
          ((Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
            (Measure.infinitePi fun _ : ℕ ↦
              (mtpMeasureNNReal (ν j) (fun _ : Fin 1 ↦ (M j : ℝ≥0) * r j)).map
                (fun k ↦ k 0)))).map
          (fun q ↦ ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)) := by
  have hmSum (j : Fin J) : Measurable fun Z : Fin (M j) → Measure X ↦ ∑ i, Z i :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  rw [hibpGroupKernel_apply_of_isFiniteMeasure,
    Measure.pi_map_pi (fun j ↦ (hmSum j).aemeasurable)]
  congr 1; funext j
  have hrate : ibpRate (ν j) (poissonMarkKernel ((M j : ℝ≥0) * r j)) 1 =
      mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) := by
    rw [ibpRate_poissonMarkKernel, Nat.cast_one, one_mul]
  let _ : IsProbabilityMeasure ((B₀ Set.univ)⁻¹ • B₀) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hB₀ (measure_ne_top B₀ Set.univ)]⟩
  let S₁ : Measure (Fin 1 → ℕ) := mtpMeasureNNReal (ν j) (fun _ : Fin 1 ↦ (M j : ℝ≥0) * r j)
  have h1 : mtpTotalRate (ν j) (∑ _ : Fin 1, (M j : ℝ≥0) * r j) ≠ 0 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul] using (hψ j).1.ne'
  have h2 : mtpTotalRate (ν j) (∑ _ : Fin 1, (M j : ℝ≥0) * r j) < ∞ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul] using (hψ j).2
  let _ : IsProbabilityMeasure S₁ := isProbabilityMeasure_mtpMeasureNNReal h1 h2
  have hm0 : Measurable fun k : Fin 1 → ℕ ↦ k 0 := .of_discrete
  have hmcast : Measurable fun (k : Fin 1 → ℕ) (i : Fin 1) ↦ (k i : ℝ≥0) := .of_discrete
  have hm_tail0 : Measurable fun A : ℕ → Fin 1 → ℕ ↦ fun ℓ ↦ A ℓ 0 :=
    measurable_pi_iff.mpr fun ℓ ↦ hm0.comp (measurable_pi_apply ℓ)
  have hm_tailC : Measurable fun A : ℕ → Fin 1 → ℕ ↦ fun ℓ i ↦ (A ℓ i : ℝ≥0) :=
    measurable_pi_iff.mpr fun ℓ ↦ hmcast.comp (measurable_pi_apply ℓ)
  have hm_Φ₁ : Measurable fun q : ℕ × ((ℕ → X) × (ℕ → Fin 1 → ℝ≥0)) ↦
      (fun (i : Fin 1) ↦ ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ i : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_sum_range_fun_ph measurable_fst fun ℓ ↦
      measurable_smul_dirac_ph (measurable_coe_nnreal_ennreal.comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply ℓ).comp
          (measurable_snd.comp measurable_snd))))
        ((measurable_pi_apply ℓ).comp (measurable_fst.comp measurable_snd))
  have hm_Φ₀ : Measurable fun q : ℕ × ((ℕ → X) × (ℕ → ℕ)) ↦
      ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ) :=
    measurable_sum_range_fun_ph measurable_fst fun ℓ ↦
      measurable_smul_dirac_ph (measurable_coe_nnreal_ennreal.comp
        (Measurable.of_discrete.comp ((measurable_pi_apply ℓ).comp
          (measurable_snd.comp measurable_snd))))
        ((measurable_pi_apply ℓ).comp (measurable_fst.comp measurable_snd))
  have hm_idX : Measurable (id : (ℕ → X) → (ℕ → X)) := measurable_id
  have hm_idN : Measurable (id : ℕ → ℕ) := measurable_id
  have hm_id_tail0 := hm_idX.prodMap hm_tail0
  have hm_id_tailC := hm_idX.prodMap hm_tailC
  rw [map_sum_ibpLaw_poisson B₀ (ν j) (r j) (M j),
    ibpLaw_eq_poisson_sum_jointTruncMarkMeasure B₀ hB₀ (hrate ▸ (hψ j).1).ne' (hrate ▸ (hψ j).2),
    hrate, jointTruncMarkMeasure_poissonMarkKernel,
    Measure.map_map (measurable_pi_apply (0 : Fin 1)) hm_Φ₁,
    ← Measure.infinitePi_map_pi (fun _ : ℕ ↦ S₁) (fun _ ↦ hm0),
    ← Measure.infinitePi_map_pi (fun _ : ℕ ↦ S₁) (fun _ ↦ hmcast),
    ← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀),
    Measure.map_prod_map _ _ hm_idX hm_tail0,
    Measure.map_prod_map _ _ hm_idX hm_tailC,
    ← Measure.map_id (μ := poissonMeasure
      (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) * B₀ Set.univ).toNNReal),
    Measure.map_prod_map _ _ hm_idN hm_id_tail0,
    Measure.map_prod_map _ _ hm_idN hm_id_tailC,
    Measure.map_map ((measurable_pi_apply (0 : Fin 1)).comp hm_Φ₁) (hm_idN.prodMap hm_id_tailC),
    Measure.map_map hm_Φ₀ (hm_idN.prodMap hm_id_tail0)]
  rfl

/-- **Multinomial allocation given subcluster total** (Section 3.6): conditioning
`mtpMeasureNNReal ν (fun _ : Fin M ↦ r)` on `{k | ∑ i, k i = a}` (`1 ≤ a`, real Lévy density
`ρ`) yields `multinomialMeasure a (uniformSimplex M)`. -/
theorem cond_mtpMeasureNNReal_poisson_eq_multinomial {M : ℕ} [NeZero M] {ρ : ℝ → ℝ}
    (hρ_m : Measurable ρ) (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    {r : ℝ≥0} (hr : 0 < r) {a : ℕ} (ha : 1 ≤ a)
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ((M : ℝ) * (r : ℝ)))) * ρ x)
    (hpos_mom : 0 < ∫ x in Ioi (0 : ℝ), x ^ a * Real.exp (-x * ((M : ℝ) * (r : ℝ))) * ρ x) :
    cond (mtpMeasureNNReal
        ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)
        (fun _ : Fin M ↦ r)) {k | ∑ i, k i = a} =
      multinomialMeasure a (uniformSimplex M) := by
  have hsum_w : ∑ _ : Fin M, r ≠ 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ne_zero_iff]
    exact ⟨Nat.cast_ne_zero.mpr (NeZero.ne M), hr.ne'⟩
  have hsum_wR : (∑ _ : Fin M, (r : ℝ)) = (M : ℝ) * (r : ℝ) := by simp [nsmul_eq_mul]
  have hint := integrableOn_of_pos_integral hpos
  have hint_mom := integrableOn_of_pos_integral hpos_mom
  have hMr_pos : 0 < (M : ℝ) * (r : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))) (by exact_mod_cast hr)
  rw [mtpMeasureNNReal_pushRealToNNReal hρ_m hρ_zero hρ_nn hsum_w
      (by simpa only [hsum_wR] using hint) (by simpa only [hsum_wR] using hpos),
    normalizedSimplex_const hr hsum_w]
  have hsing : mtpUnivariateMeasure ρ (∑ _ : Fin M, (r : ℝ)) {a} =
      ENNReal.ofReal (mtpUnivariatePMF ρ ((M : ℝ) * (r : ℝ)) a) := by
    rw [hsum_wR]
    exact mtpUnivariateMeasure_singleton hMr_pos ha hρ_m hρ_nn hint_mom hpos
  have hpmf_pos : 0 < mtpUnivariatePMF ρ ((M : ℝ) * (r : ℝ)) a := by
    rw [mtpUnivariatePMF_of_ne_zero ρ ((M : ℝ) * (r : ℝ)) (Nat.pos_of_ne_zero (by omega)).ne']
    exact div_pos (mul_pos (pow_pos hMr_pos a) hpos_mom) (mul_pos (by positivity) hpos)
  exact cond_mtpMultivariateMeasure_eq_multinomialMeasure ρ (fun _ ↦ r) (uniformSimplex M) a
    (hsing ▸ ENNReal.ofReal_ne_zero_iff.mpr hpmf_pos) (hsing ▸ ENNReal.ofReal_ne_top)

/-- **Atomic sum-process bridge (Corollary 3.4 / Section 2.5)**: for finite atomic base
`B₀ = fixedAtomMeasure Y τ`, summing each group's `M j` Poisson-marked processes produces `J`
independent fixed-atom mixed-Poisson processes of rates `M j * r j * σ_k`. -/
theorem map_sum_hibpGroupKernel_fixedAtomMeasure_poisson_eq {ι : Type*} [Countable ι] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (hν : ∀ j, ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν j < ∞)
    (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (Y : ι → X) (τ : ι → ℝ≥0) [IsFiniteMeasure (fixedAtomMeasure Y τ)] :
    (hibpGroupKernel ν (fun j ↦ poissonMarkKernel (r j)) M (fixedAtomMeasure Y τ)).map
        (fun Z j ↦ ∑ i, Z j i) =
      Measure.pi fun j : Fin J ↦ fixedAtomLawENNReal Y (fun k ↦
        (mixedPoissonMeasure ((subordinatorLawNNReal (ν j) (τ k)).map
          (fun σ ↦ (M j : ℝ≥0) * r j * σ))).map (Nat.cast : ℕ → ℝ≥0∞)) := by
  rw [hibpGroupKernel_apply_of_isFiniteMeasure,
    Measure.pi_map_pi (fun _ : Fin J ↦
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).aemeasurable)]
  congr 1; funext j
  exact map_sum_ibpLaw_fixedAtomMeasure_poisson_eq (ν j) (hν j) (r j) (M j) Y τ

/-- **Corollary 3.5 (unconditional Poisson--`MtP` subcluster representation)**:
`hibpLaw G₀ τ₀ ν (fun j ↦ poissonMarkKernel (r j)) M` written explicitly in terms of
`mtpTotalRate` and `mtpMeasureNNReal`. -/
theorem hibpLaw_poisson_eq_poisson_sum_mtp_subclusters {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0) (τ₀ : Measure ℝ≥0)
    [SigmaFinite τ₀] (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (hψ : ∀ j, mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) ≠ 0 ∧
      mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ (∑ j, ψ j)).toNNReal
    let Gbar₀ : Measure X := (G₀ Set.univ)⁻¹ • G₀
    hibpLaw G₀ τ₀ ν (fun j ↦ poissonMarkKernel (r j)) M =
      ((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ Gbar₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ).prod
          (Measure.pi (α := fun j : Fin J ↦ ℕ → ℕ → Fin (M j) → ℝ≥0)
            fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦
              (mtpMeasureNNReal (ν j) (fun _ : Fin (M j) ↦ r j)).map
                (fun k i ↦ (k i : ℝ≥0)))))).map
        (fun q j (i : Fin (M j)) ↦ ∑ k ∈ Finset.range q.1,
          (∑ l ∈ Finset.range (q.2.2.1 k j), (q.2.2.2 j k l i : ℝ≥0∞)) •
            Measure.dirac (q.2.1 k)) := by
  have hψ' : ∀ j, ibpRate (ν j) (poissonMarkKernel (r j)) (M j) ≠ 0 ∧
      ibpRate (ν j) (poissonMarkKernel (r j)) (M j) < ∞ := by
    simpa only [ibpRate_poissonMarkKernel] using hψ
  have hmtp0' : mtpTotalRate τ₀
      (∑ j, (ibpRate (ν j) (poissonMarkKernel (r j)) (M j)).toNNReal) ≠ 0 := by
    simpa only [ibpRate_poissonMarkKernel] using hmtp0
  have hmtptop' : mtpTotalRate τ₀
      (∑ j, (ibpRate (ν j) (poissonMarkKernel (r j)) (M j)).toNNReal) < ∞ := by
    simpa only [ibpRate_poissonMarkKernel] using hmtptop
  simpa only [ibpRate_poissonMarkKernel, jointTruncMarkMeasure_poissonMarkKernel] using
    hibpLaw_eq_poisson_sum_mtp_subclusters G₀ hG₀ τ₀ hτ₀ ν (fun j ↦ poissonMarkKernel (r j))
      M hψ' hmtp0' hmtptop'

/-- **Corollary 3.5 (sum-process pushforward, subcluster-total `MtP` form)**: pushing
`hibpLaw G₀ τ₀ ν (fun j ↦ poissonMarkKernel (r j)) M` forward by summing within each group yields
the Poisson-`MtP` process with subcluster totals
`(mtpMeasureNNReal (ν j) (fun _ : Fin (M j) ↦ r j)).map (fun x ↦ ∑ i, x i)`. -/
theorem map_sum_hibpLaw_poisson_eq_poisson_sum_mtp {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0) (τ₀ : Measure ℝ≥0)
    [SigmaFinite τ₀] (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (hψ : ∀ j, mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) ≠ 0 ∧
      mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ (∑ j, ψ j)).toNNReal
    let Gbar₀ : Measure X := (G₀ Set.univ)⁻¹ • G₀
    (hibpLaw G₀ τ₀ ν (fun j ↦ poissonMarkKernel (r j)) M).map
        (fun Z j ↦ ∑ i : Fin (M j), Z j i) =
      ((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ Gbar₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ).prod
          (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦
            Measure.infinitePi fun _ : ℕ ↦
              (mtpMeasureNNReal (ν j) (fun _ : Fin (M j) ↦ r j)).map
                (fun x ↦ ∑ i, x i))))).map
        (fun q j ↦ ∑ k ∈ Finset.range q.1,
          (∑ l ∈ Finset.range (q.2.2.1 k j), (q.2.2.2 j k l : ℝ≥0∞)) •
            Measure.dirac (q.2.1 k)) := by
  intro ψ φ Gbar₀
  have hψ' : ∀ j, ibpRate (ν j) (poissonMarkKernel (r j)) (M j) ≠ 0 ∧
      ibpRate (ν j) (poissonMarkKernel (r j)) (M j) < ∞ := by
    simpa only [ibpRate_poissonMarkKernel] using hψ
  have hmtp0' : mtpTotalRate τ₀
      (∑ j, (ibpRate (ν j) (poissonMarkKernel (r j)) (M j)).toNNReal) ≠ 0 := by
    simpa only [ibpRate_poissonMarkKernel] using hmtp0
  have hmtptop' : mtpTotalRate τ₀
      (∑ j, (ibpRate (ν j) (poissonMarkKernel (r j)) (M j)).toNNReal) < ∞ := by
    simpa only [ibpRate_poissonMarkKernel] using hmtptop
  rw [map_sum_hibpLaw_eq_poisson_sum_mtp G₀ hG₀ τ₀ hτ₀ ν (fun j ↦ poissonMarkKernel (r j))
    M hψ' hmtp0' hmtptop']
  simp_rw [ibpRate_poissonMarkKernel, jointTruncMarkMeasure_poissonMarkKernel]
  let _ : IsProbabilityMeasure Gbar₀ :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  let _ : IsProbabilityMeasure (mtpMeasureNNReal τ₀ ψ) :=
    isProbabilityMeasure_mtpMeasureNNReal hmtp0 hmtptop
  let S (j : Fin J) : Measure (Fin (M j) → ℕ) :=
    mtpMeasureNNReal (ν j) (fun _ : Fin (M j) ↦ r j)
  let _ (j : Fin J) : IsProbabilityMeasure (S j) := by
    refine isProbabilityMeasure_mtpMeasureNNReal ?_ ?_
    · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (hψ j).1
    · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (hψ j).2
  have hm_cast j : Measurable fun (k : Fin (M j) → ℕ) (i : Fin (M j)) ↦ (k i : ℝ≥0) := .of_discrete
  have hm_sum j : Measurable fun k : Fin (M j) → ℕ ↦ ∑ i, k i := .of_discrete
  have hm_lC j : Measurable fun (A : ℕ → Fin (M j) → ℕ) ↦ fun l i ↦ (A l i : ℝ≥0) :=
    measurable_pi_iff.mpr fun l ↦ (hm_cast j).comp (measurable_pi_apply l)
  have hm_lS j : Measurable fun (A : ℕ → Fin (M j) → ℕ) ↦ fun l ↦ ∑ i, A l i :=
    measurable_pi_iff.mpr fun l ↦ (hm_sum j).comp (measurable_pi_apply l)
  have hm_klC j : Measurable fun (A : ℕ → ℕ → Fin (M j) → ℕ) ↦ fun k l i ↦ (A k l i : ℝ≥0) :=
    measurable_pi_iff.mpr fun k ↦ (hm_lC j).comp (measurable_pi_apply k)
  have hm_klS j : Measurable fun (A : ℕ → ℕ → Fin (M j) → ℕ) ↦ fun k l ↦ ∑ i, A k l i :=
    measurable_pi_iff.mpr fun k ↦ (hm_lS j).comp (measurable_pi_apply k)
  have hm_jklC : Measurable fun (A : ∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℕ) ↦
      fun j k l i ↦ (A j k l i : ℝ≥0) :=
    measurable_pi_iff.mpr fun j ↦ (hm_klC j).comp (measurable_pi_apply j)
  have hm_jklS : Measurable fun (A : ∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℕ) ↦
      fun j k l ↦ ∑ i, A j k l i :=
    measurable_pi_iff.mpr fun j ↦ (hm_klS j).comp (measurable_pi_apply j)
  have hpiC : (Measure.pi (α := fun j : Fin J ↦ ℕ → ℕ → Fin (M j) → ℝ≥0)
      fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦
        Measure.infinitePi fun _ : ℕ ↦ (S j).map (fun k i ↦ (k i : ℝ≥0))) =
      (Measure.pi (α := fun j : Fin J ↦ ℕ → ℕ → Fin (M j) → ℕ)
        fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦
          Measure.infinitePi fun _ : ℕ ↦ S j).map (fun A j k l i ↦ (A j k l i : ℝ≥0)) := by
    rw [Measure.pi_map_pi (fun j ↦ (hm_klC j).aemeasurable)]
    congr 1; funext j
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ hm_lC j)]
    congr 1; funext k
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ hm_cast j)]
  have hpiS : (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦
      Measure.infinitePi fun _ : ℕ ↦ (S j).map (fun x ↦ ∑ i, x i)) =
      (Measure.pi (α := fun j : Fin J ↦ ℕ → ℕ → Fin (M j) → ℕ)
        fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦
          Measure.infinitePi fun _ : ℕ ↦ S j).map (fun A j k l ↦ ∑ i, A j k l i) := by
    rw [Measure.pi_map_pi (fun j ↦ (hm_klS j).aemeasurable)]
    congr 1; funext j
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ hm_lS j)]
    congr 1; funext k
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ hm_sum j)]
  have hm_outC : Measurable fun (q : ℕ × ((ℕ → X) × ((ℕ → Fin J → ℕ) ×
      (∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℝ≥0)))) (j : Fin J) ↦
      ∑ k ∈ Finset.range q.1,
        (∑ l ∈ Finset.range (q.2.2.1 k j), ∑ i : Fin (M j), (q.2.2.2 j k l i : ℝ≥0∞)) •
          Measure.dirac (q.2.1 k) := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_sum_range_fun_ph measurable_fst fun k ↦ ?_
    refine measurable_smul_dirac_ph ?_ ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd))
    exact measurable_sum_range_fun_ph
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      fun l ↦ Finset.measurable_sum Finset.univ fun i _ ↦ measurable_coe_nnreal_ennreal.comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp
          ((measurable_pi_apply j).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have hm_outS : Measurable fun (q : ℕ × ((ℕ → X) × ((ℕ → Fin J → ℕ) ×
      (∀ j : Fin J, ℕ → ℕ → ℕ)))) (j : Fin J) ↦
      ∑ k ∈ Finset.range q.1,
        (∑ l ∈ Finset.range (q.2.2.1 k j), (q.2.2.2 j k l : ℝ≥0∞)) •
          Measure.dirac (q.2.1 k) := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_sum_range_fun_ph measurable_fst fun k ↦ ?_
    refine measurable_smul_dirac_ph ?_ ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd))
    exact measurable_sum_range_fun_ph
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      fun l ↦ Measurable.of_discrete.comp ((measurable_pi_apply l).comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hm_id1 : Measurable (id : (ℕ → Fin J → ℕ) → (ℕ → Fin J → ℕ)) := measurable_id
  have hm_id2 : Measurable (id : (ℕ → X) → (ℕ → X)) := measurable_id
  have hm_id3 : Measurable (id : ℕ → ℕ) := measurable_id
  rw [hpiC, hpiS, ← Measure.map_id (μ := poissonMeasure φ),
    ← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ ↦ Gbar₀),
    ← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ),
    Measure.map_prod_map _ _ hm_id1 hm_jklC,
    Measure.map_prod_map _ _ hm_id1 hm_jklS,
    Measure.map_prod_map _ _ hm_id2 (hm_id1.prodMap hm_jklC),
    Measure.map_prod_map _ _ hm_id2 (hm_id1.prodMap hm_jklS),
    Measure.map_prod_map _ _ hm_id3 (hm_id2.prodMap (hm_id1.prodMap hm_jklC)),
    Measure.map_prod_map _ _ hm_id3 (hm_id2.prodMap (hm_id1.prodMap hm_jklS)),
    Measure.map_map hm_outC (hm_id3.prodMap (hm_id2.prodMap (hm_id1.prodMap hm_jklC))),
    Measure.map_map hm_outS (hm_id3.prodMap (hm_id2.prodMap (hm_id1.prodMap hm_jklS)))]
  congr 1; funext q j; dsimp only [Function.comp_def, Prod.map, id_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine congrArg (· • Measure.dirac (q.2.1 k)) (Finset.sum_congr rfl fun l _ ↦ ?_)
  simp only [ENNReal.coe_natCast, Nat.cast_sum]

/-- **Corollary 3.5 (univariate `MtP` mark form)**: rewriting subcluster totals via
`map_sum_mtpMeasureNNReal_poisson` identifies them with
`(mtpMeasureNNReal (ν j) (fun _ : Fin 1 ↦ M j * r j)).map (fun x ↦ x 0)`. -/
theorem map_sum_hibpLaw_poisson_eq_poisson_sum_mtp_univariate {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0) (τ₀ : Measure ℝ≥0)
    [SigmaFinite τ₀] (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (hψ : ∀ j, mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) ≠ 0 ∧
      mtpTotalRate (ν j) ((M j : ℝ≥0) * r j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (mtpTotalRate (ν j) ((M j : ℝ≥0) * r j)).toNNReal
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ (∑ j, ψ j)).toNNReal
    let Gbar₀ : Measure X := (G₀ Set.univ)⁻¹ • G₀
    (hibpLaw G₀ τ₀ ν (fun j ↦ poissonMarkKernel (r j)) M).map
        (fun Z j ↦ ∑ i : Fin (M j), Z j i) =
      ((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ Gbar₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ).prod
          (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦
            Measure.infinitePi fun _ : ℕ ↦
              (mtpMeasureNNReal (ν j) (fun _ : Fin 1 ↦ (M j : ℝ≥0) * r j)).map
                (fun x ↦ x 0))))).map
        (fun q j ↦ ∑ k ∈ Finset.range q.1,
          (∑ l ∈ Finset.range (q.2.2.1 k j), (q.2.2.2 j k l : ℝ≥0∞)) •
            Measure.dirac (q.2.1 k)) := by
  rw [map_sum_hibpLaw_poisson_eq_poisson_sum_mtp G₀ hG₀ τ₀ hτ₀ ν r M hψ hmtp0 hmtptop]
  simp_rw [map_sum_mtpMeasureNNReal_poisson]

/-! ## Section 3: Jump Posteriors `(3.27)`--`(3.28)` and Corollary 3.6 `(3.29)`--`(3.30)` -/

/-- **Equation `(3.27)` (``)**: for a real Lévy density `ρ` supported on
`(0, ∞)` and Poisson marks `poissonMarkKernel r`, the group jump posterior equals
`(jumpPosteriorMeasure ρ (M * r) (∑ i, a i)).map Real.toNNReal`. -/
theorem groupJumpPosteriorKernel_poisson_pushRealToNNReal {ρ : ℝ → ℝ} (hρ_m : Measurable ρ)
    (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    [SigmaFinite ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)]
    {r : ℝ≥0} (hr : 0 < r) {M : ℕ}
    (hint_rate : IntegrableOn
      (fun s ↦ (1 - Real.exp (-s * ((M : ℝ) * (r : ℝ)))) * ρ s) (Ioi 0))
    {a : Fin M → ℕ} (ha : 0 < ∑ i, a i)
    (hpos_mom : 0 < ∫ v in Ioi (0 : ℝ),
      v ^ (∑ i, a i) * Real.exp (-v * ((M : ℝ) * (r : ℝ))) * ρ v) :
    groupJumpPosteriorKernel
        ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)
        (poissonMarkKernel r) M (fun i ↦ (a i : ℝ≥0)) =
      (jumpPosteriorMeasure ρ ((M : ℝ) * (r : ℝ)) (∑ i, a i)).map Real.toNNReal := by
  let ν := (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal
  have hMr : (((M : ℝ≥0) * r : ℝ≥0) : ℝ) = (M : ℝ) * (r : ℝ) := by push_cast; rfl
  have hint_mom : IntegrableOn
      (fun v ↦ v ^ (∑ i, a i) * Real.exp (-v * ((M : ℝ) * (r : ℝ))) * ρ v) (Ioi 0) :=
    integrableOn_of_pos_integral hpos_mom
  have htop : ibpRate ν (poissonMarkKernel r) M < ∞ := by
    rw [ibpRate_poisson_pushRealToNNReal hρ_m hρ_zero hρ_nn r M hint_rate]
    exact ENNReal.ofReal_lt_top
  have hmom : 0 < baseJumpMoment ν ((M : ℝ≥0) * r) (∑ i, a i) := by
    rw [baseJumpMoment_pushRealToNNReal hρ_m hρ_zero hρ_nn ((M : ℝ≥0) * r) (∑ i, a i)
      (by simpa only [hMr] using hint_mom), hMr, ENNReal.ofReal_pos]
    exact hpos_mom
  rw [groupJumpPosteriorKernel_poissonMarkKernel ν hr htop ha hmom,
    baseJumpPosteriorMeasure_pushRealToNNReal hρ_m hρ_zero hρ_nn ((M : ℝ≥0) * r) (∑ i, a i)
      (by simpa only [hMr] using hint_mom) (by simpa only [hMr] using hpos_mom), hMr]

/-- **Equation `(3.28)` (``)**: explicit joint `Fin M → ℕ` probability mass
function of `mtpMeasureNNReal` for a real Lévy density `ρ`, linked to
`jointTruncMarkMeasure_poissonMarkKernel_singleton`. -/
theorem mtpMeasureNNReal_poisson_pushRealToNNReal_singleton {M : ℕ} [NeZero M] {ρ : ℝ → ℝ}
    (hρ_m : Measurable ρ) (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    (r : ℝ≥0) {a : Fin M → ℕ} (ha : 0 < ∑ i, a i)
    (hint_mom : IntegrableOn
      (fun x ↦ x ^ (∑ i, a i) * Real.exp (-x * ((M : ℝ) * (r : ℝ))) * ρ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ((M : ℝ) * (r : ℝ)))) * ρ x) :
    mtpMeasureNNReal
        ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)
        (fun _ : Fin M ↦ r) {a} =
      ENNReal.ofReal
        ((((∑ i, a i).factorial : ℝ) / ∏ i : Fin M, ((a i).factorial : ℝ)) *
          (1 / (M : ℝ)) ^ (∑ i, a i) *
          mtpUnivariatePMF ρ ((M : ℝ) * (r : ℝ)) (∑ i, a i)) := by
  let ν := (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal
  have hinj : Function.Injective (fun (k : Fin M → ℕ) (i : Fin M) ↦ (k i : ℝ≥0)) :=
    fun k₁ k₂ h ↦ funext fun i ↦ Nat.cast_injective (congr_fun h i)
  have hpre : (fun (k : Fin M → ℕ) (i : Fin M) ↦ (k i : ℝ≥0)) ⁻¹' {fun i ↦ (a i : ℝ≥0)} = {a} := by
    ext k; exact hinj.eq_iff
  rw [← hpre, ← Measure.map_apply .of_discrete (measurableSet_singleton _),
    ← jointTruncMarkMeasure_poissonMarkKernel ν r M]
  exact jointTruncMarkMeasure_poissonMarkKernel_singleton hρ_m hρ_zero hρ_nn r ha hint_mom hpos

/-- Summing `m` independent draws from `S_law l` followed by `poissonMarkKernel r₀` equals
drawing a single Poisson variable with rate `r₀ * ∑ l, S_l` where `S ~ Measure.pi S_law`. -/
theorem pi_bind_poissonMarkKernel_sum_nnreal {m : ℕ} (S_law : Fin m → Measure ℝ≥0)
    [∀ l, IsProbabilityMeasure (S_law l)] (r₀ : ℝ≥0) :
    (Measure.pi fun l : Fin m ↦ (S_law l).bind (poissonMarkKernel r₀)).map (fun q ↦ ∑ l, q l) =
      (((Measure.pi S_law).map (fun s ↦ ∑ l, s l)).bind
        (fun S_k ↦ poissonMeasure (r₀ * S_k))).map (Nat.cast : ℕ → ℝ≥0) := by
  have hmPois : Measurable fun s : ℝ≥0 ↦ poissonMeasure (r₀ * s) :=
    TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul measurable_id)
  have hbind (l : Fin m) : (S_law l).bind (poissonMarkKernel r₀) =
      ((S_law l).bind fun s ↦ poissonMeasure (r₀ * s)).map (Nat.cast : ℕ → ℝ≥0) := by
    have hp : ⇑(poissonMarkKernel r₀) =
        fun s ↦ (poissonMeasure (r₀ * s)).map (Nat.cast : ℕ → ℝ≥0) :=
      funext fun s ↦ poissonMarkKernel_apply r₀ s
    rw [hp]
    exact (Measure.map_bind hmPois.aemeasurable Measurable.of_discrete.aemeasurable).symm
  have _ (l : Fin m) : IsProbabilityMeasure ((S_law l).bind fun s ↦ poissonMeasure (r₀ * s)) :=
    isProbabilityMeasure_bind hmPois.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  have hmPi : Measurable fun s : Fin m → ℝ≥0 ↦ Measure.pi fun l ↦ poissonMeasure (r₀ * s l) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (measurable_pi_iff.mpr fun l ↦ measurable_const.mul (measurable_pi_apply l))
  have hpi : (Measure.pi fun l : Fin m ↦ (S_law l).bind fun s ↦ poissonMeasure (r₀ * s)) =
      (Measure.pi S_law).bind (fun s ↦ Measure.pi fun l ↦ poissonMeasure (r₀ * s l)) := by
    apply Measure.ext_of_singleton; intro k
    rw [Measure.pi_singleton, Measure.bind_apply (measurableSet_singleton k) hmPi.aemeasurable]
    simp_rw [Measure.bind_apply (measurableSet_singleton _) hmPois.aemeasurable,
      Measure.pi_singleton]
    symm
    exact TauCeti.lintegral_fintype_prod_eq_prod S_law
      (f := fun l s ↦ poissonMeasure (r₀ * s) {k l})
      fun l ↦ (Measure.measurable_coe (measurableSet_singleton _)).comp hmPois
  have hmCast : Measurable (Nat.cast : ℕ → ℝ≥0) := .of_discrete
  have hmCastPi : Measurable fun (k : Fin m → ℕ) (l : Fin m) ↦ (k l : ℝ≥0) := .of_discrete
  have hmSumN : Measurable fun k : Fin m → ℕ ↦ ∑ l, k l := .of_discrete
  have hmSumR : Measurable fun s : Fin m → ℝ≥0 ↦ ∑ l, s l :=
    Finset.measurable_sum Finset.univ fun l _ ↦ measurable_pi_apply l
  simp_rw [hbind]
  have hlhs : (Measure.pi fun l : Fin m ↦
      ((S_law l).bind fun s ↦ poissonMeasure (r₀ * s)).map (Nat.cast : ℕ → ℝ≥0)).map
        (fun q ↦ ∑ l, q l) =
      ((Measure.pi fun l : Fin m ↦ (S_law l).bind fun s ↦ poissonMeasure (r₀ * s)).map
        (fun k ↦ ∑ l, k l)).map (Nat.cast : ℕ → ℝ≥0) := by
    rw [← Measure.pi_map_pi (fun _ ↦ hmCast.aemeasurable), Measure.map_map hmSumR hmCastPi,
      Measure.map_map hmCast hmSumN]
    congr 1; ext k; simp
  rw [hlhs, hpi, Measure.map_bind hmPi.aemeasurable hmSumN.aemeasurable]
  simp_rw [TauCeti.Probability.map_sum_pi_poissonMeasure, ← Finset.mul_sum]
  rw [Measure.bind_map hmSumR.aemeasurable hmPois.aemeasurable]

/-- `ℝ≥0∞`-sum version of `pi_bind_poissonMarkKernel_sum_nnreal` for `posteriorGroupPredictiveLaw`.
-/
theorem pi_bind_poissonMarkKernel_sum {m : ℕ} (S_law : Fin m → Measure ℝ≥0)
    [∀ l, IsProbabilityMeasure (S_law l)] (r₀ : ℝ≥0) :
    (Measure.pi fun l : Fin m ↦ (S_law l).bind (poissonMarkKernel r₀)).map
        (fun q ↦ ∑ l, (q l : ℝ≥0∞)) =
      (((Measure.pi S_law).map (fun s ↦ ∑ l, s l)).bind
        (fun S_k ↦ poissonMeasure (r₀ * S_k))).map (Nat.cast : ℕ → ℝ≥0∞) := by
  have hmSumR : Measurable fun q : Fin m → ℝ≥0 ↦ ∑ l, q l :=
    Finset.measurable_sum Finset.univ fun l _ ↦ measurable_pi_apply l
  have h := congrArg (Measure.map ((↑) : ℝ≥0 → ℝ≥0∞))
    (pi_bind_poissonMarkKernel_sum_nnreal S_law r₀)
  rw [Measure.map_map measurable_coe_nnreal_ennreal hmSumR,
    Measure.map_map measurable_coe_nnreal_ennreal .of_discrete] at h
  have hcastL : (((↑) : ℝ≥0 → ℝ≥0∞) ∘ fun q : Fin m → ℝ≥0 ↦ ∑ l, q l) =
      fun q ↦ ∑ l, (q l : ℝ≥0∞) := funext fun q ↦ by simp
  have hcastR : (((↑) : ℝ≥0 → ℝ≥0∞) ∘ (Nat.cast : ℕ → ℝ≥0)) = (Nat.cast : ℕ → ℝ≥0∞) :=
    funext fun n ↦ ENNReal.coe_natCast n
  rwa [hcastL, hcastR] at h

/-- **Corollary 3.6 (Equation `(3.29)` ``)**: under Poisson marks
`G j₀ = poissonMarkKernel r₀`, the observed-cluster term in `posteriorGroupPredictiveLaw`
collapses to a single Poisson draw with rate `r₀ * ∑ l, S_{j₀,k,l}` at each observed atom
`Y k`. -/
theorem posteriorGroupPredictiveLaw_poisson_eq {J r_cl : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (r₀ : ℝ≥0) (hGj₀ : G j₀ = poissonMarkKernel r₀)
    (n : Fin J → Fin r_cl → ℕ) (Y : Fin r_cl → X)
    (a : ∀ j : Fin J, ∀ k : Fin r_cl, Fin (n j k) → Fin (M j) → ℝ≥0) :
    let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
    let counts : Fin r_cl → ℕ := fun k ↦ ∑ l : Fin J, n l k
    posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n Y a =
      ((hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (poissonMarkKernel r₀) (M j₀) counts Y).prod
        (Measure.pi fun k : Fin r_cl ↦
          ((Measure.pi fun l : Fin (n j₀ k) ↦
            groupJumpPosteriorKernel (ν j₀) (poissonMarkKernel r₀) (M j₀) (a j₀ k l)).map
            (fun s ↦ ∑ l, s l)).bind (fun S_k ↦ poissonMeasure (r₀ * S_k)))).map
        (fun q ↦ q.1 + ∑ k : Fin r_cl, (q.2 k : ℝ≥0∞) • Measure.dirac (Y k)) := by
  intro κ counts
  let S_law (k : Fin r_cl) (l : Fin (n j₀ k)) : Measure ℝ≥0 :=
    groupJumpPosteriorKernel (ν j₀) (poissonMarkKernel r₀) (M j₀) (a j₀ k l)
  have _ k l : IsProbabilityMeasure (S_law k l) :=
    (isMarkovKernel_groupJumpPosteriorKernel (ν j₀) (poissonMarkKernel r₀)
      (M j₀)).isProbabilityMeasure _
  have hm_sum (k : Fin r_cl) : Measurable fun q : Fin (n j₀ k) → ℝ≥0 ↦ ∑ l, (q l : ℝ≥0∞) :=
    Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_coe_nnreal_ennreal.comp (measurable_pi_apply l)
  have hm_pi : Measurable fun (q2 : ∀ k : Fin r_cl, Fin (n j₀ k) → ℝ≥0) (k : Fin r_cl) ↦
      ∑ l, (q2 k l : ℝ≥0∞) :=
    measurable_pi_iff.mpr fun k ↦ (hm_sum k).comp (measurable_pi_apply k)
  have hm_castE : Measurable fun (q2 : Fin r_cl → ℕ) (k : Fin r_cl) ↦ (q2 k : ℝ≥0∞) := .of_discrete
  have hm_outE : Measurable fun p : Measure X × (Fin r_cl → ℝ≥0∞) ↦
      p.1 + ∑ k : Fin r_cl, p.2 k • Measure.dirac (Y k) :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac_ph ((measurable_pi_apply k).comp measurable_snd) measurable_const)
  let _ : ∀ k : Fin r_cl, IsProbabilityMeasure
      (((Measure.pi (S_law k)).map (fun s ↦ ∑ l, s l)).bind
        (fun S_k ↦ poissonMeasure (r₀ * S_k))) := fun k ↦ by
    have hmPois : Measurable fun S_k : ℝ≥0 ↦ poissonMeasure (r₀ * S_k) :=
      TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul measurable_id)
    exact isProbabilityMeasure_bind hmPois.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  rw [posteriorGroupPredictiveLaw_def]
  have hrew : (Measure.pi fun k : Fin r_cl ↦ Measure.pi fun l : Fin (n j₀ k) ↦
        (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (a j₀ k l)).bind (G j₀)).map
        (fun q2 k ↦ ∑ l, (q2 k l : ℝ≥0∞)) =
      (Measure.pi fun k : Fin r_cl ↦
        ((Measure.pi (S_law k)).map (fun s ↦ ∑ l, s l)).bind
          (fun S_k ↦ poissonMeasure (r₀ * S_k))).map (fun q2 k ↦ (q2 k : ℝ≥0∞)) := by
    rw [Measure.pi_map_pi (fun k ↦ (hm_sum k).aemeasurable),
      Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
    congr 1; funext k
    simp_rw [hGj₀]
    exact pi_bind_poissonMarkKernel_sum (S_law k) r₀
  have h_hatZ : ∀ (K : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel K], K = poissonMarkKernel r₀ →
      hatZPredictiveLaw G₀ τ₀ κ (ν j₀) K (M j₀) counts Y =
        hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (poissonMarkKernel r₀) (M j₀) counts Y := by
    rintro K hK rfl; rfl
  let Z₁ := hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (G j₀) (M j₀) counts Y
  let Z₂ := hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (poissonMarkKernel r₀) (M j₀) counts Y
  let P₁ : Measure (∀ k : Fin r_cl, Fin (n j₀ k) → ℝ≥0) :=
    Measure.pi fun k : Fin r_cl ↦ Measure.pi fun l : Fin (n j₀ k) ↦
      (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (a j₀ k l)).bind (G j₀)
  let P₂ : Measure (Fin r_cl → ℕ) :=
    Measure.pi fun k : Fin r_cl ↦
      ((Measure.pi (S_law k)).map (fun s ↦ ∑ l, s l)).bind
        (fun S_k ↦ poissonMeasure (r₀ * S_k))
  have _ : IsProbabilityMeasure P₁ := by
    dsimp only [P₁]
    have _ k l : IsProbabilityMeasure
        ((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (a j₀ k l)).bind (G j₀)) :=
      isProbabilityMeasure_bind (G j₀).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ inferInstance)
    infer_instance
  have hL : Z₁.prod (P₁.map fun q2 k ↦ ∑ l, (q2 k l : ℝ≥0∞)) =
      (Z₁.prod P₁).map (Prod.map id fun q2 k ↦ ∑ l, (q2 k l : ℝ≥0∞)) := by
    conv_lhs => rw [← Measure.map_id (μ := Z₁)]
    exact Measure.map_prod_map Z₁ P₁ measurable_id hm_pi
  have hR : Z₂.prod (P₂.map fun q2 k ↦ (q2 k : ℝ≥0∞)) =
      (Z₂.prod P₂).map (Prod.map id fun q2 k ↦ (q2 k : ℝ≥0∞)) := by
    conv_lhs => rw [← Measure.map_id (μ := Z₂)]
    exact Measure.map_prod_map Z₂ P₂ measurable_id hm_castE
  have hprod : (Z₁.prod P₁).map (Prod.map id fun q2 k ↦ ∑ l, (q2 k l : ℝ≥0∞)) =
      (Z₂.prod P₂).map (Prod.map id fun q2 k ↦ (q2 k : ℝ≥0∞)) := by
    rw [← hL, ← hR]
    dsimp only [Z₁, Z₂]
    rw [hrew, h_hatZ (G j₀) hGj₀]
  have hcomp := congrArg
    (Measure.map fun p : Measure X × (Fin r_cl → ℝ≥0∞) ↦
      p.1 + ∑ k : Fin r_cl, p.2 k • Measure.dirac (Y k)) hprod
  rw [Measure.map_map hm_outE (measurable_id.prodMap hm_pi),
    Measure.map_map hm_outE (measurable_id.prodMap hm_castE)] at hcomp
  exact hcomp

/-- **Corollary 3.6 (`(3.29)` with `baseJumpPosteriorMeasure`)**: when marks `a j₀ k l` are
natural-number counts with positive sum and positive jump moment, `groupJumpPosteriorKernel`
reduces to `baseJumpPosteriorMeasure (ν j₀) (M j₀ * r₀) (∑ i, a j₀ k l i)`. -/
theorem posteriorGroupPredictiveLaw_poisson_natCast_eq {J r_cl : ℕ} (G₀ : Measure X)
    [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) {r₀ : ℝ≥0} (hr₀ : 0 < r₀) (hGj₀ : G j₀ = poissonMarkKernel r₀)
    (htop : ibpRate (ν j₀) (poissonMarkKernel r₀) (M j₀) < ∞)
    (n : Fin J → Fin r_cl → ℕ) (Y : Fin r_cl → X)
    (a_nat : ∀ j : Fin J, ∀ k : Fin r_cl, Fin (n j k) → Fin (M j) → ℕ)
    (ha : ∀ k l, 0 < ∑ i, a_nat j₀ k l i)
    (hmom : ∀ k l, 0 < baseJumpMoment (ν j₀) ((M j₀ : ℝ≥0) * r₀) (∑ i, a_nat j₀ k l i)) :
    let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
    let counts : Fin r_cl → ℕ := fun k ↦ ∑ l : Fin J, n l k
    posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n Y (fun j k l i ↦ (a_nat j k l i : ℝ≥0)) =
      ((hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (poissonMarkKernel r₀) (M j₀) counts Y).prod
        (Measure.pi fun k : Fin r_cl ↦
          ((Measure.pi fun l : Fin (n j₀ k) ↦
            baseJumpPosteriorMeasure (ν j₀) ((M j₀ : ℝ≥0) * r₀) (∑ i, a_nat j₀ k l i)).map
            (fun s ↦ ∑ l, s l)).bind (fun S_k ↦ poissonMeasure (r₀ * S_k)))).map
        (fun q ↦ q.1 + ∑ k : Fin r_cl, (q.2 k : ℝ≥0∞) • Measure.dirac (Y k)) := by
  rw [posteriorGroupPredictiveLaw_poisson_eq G₀ τ₀ ν G M j₀ r₀ hGj₀ n Y]
  simp_rw [groupJumpPosteriorKernel_poissonMarkKernel (ν j₀) hr₀ htop (ha _ _) (hmom _ _)]

/-- **Corollary 3.6 (`(3.30)` `hatZPredictiveLaw` specialization)**: specializing
`hatZPredictiveLaw_eq_poisson_sum_mtp_add_obs` to `poissonMarkKernel r_j`. -/
theorem hatZPredictiveLaw_poisson_eq {r_cl : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (κ : ℝ≥0) (ν_j : Measure ℝ≥0) [SigmaFinite ν_j] (r_j : ℝ≥0) (M_j : ℕ)
    (hstep0 : mtpTotalRate (tiltedLevyMeasure ν_j ((M_j : ℝ≥0) * r_j)) r_j ≠ 0)
    (hsteptop : mtpTotalRate (tiltedLevyMeasure ν_j ((M_j : ℝ≥0) * r_j)) r_j < ∞)
    (hmtp_post0 : mtpTotalRate (tiltedLevyMeasure τ₀ κ)
      (mtpTotalRate (tiltedLevyMeasure ν_j ((M_j : ℝ≥0) * r_j)) r_j).toNNReal ≠ 0)
    (counts : Fin r_cl → ℕ) (Y : Fin r_cl → X)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))] :
    let γ : ℝ≥0 := (mtpTotalRate (tiltedLevyMeasure ν_j ((M_j : ℝ≥0) * r_j)) r_j).toNNReal
    let τ_post : Measure ℝ≥0 := tiltedLevyMeasure τ₀ κ
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ_post γ).toNNReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    hatZPredictiveLaw G₀ τ₀ κ ν_j (poissonMarkKernel r_j) M_j counts Y =
      (((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))).prod
        ((Measure.pi fun k : Fin r_cl ↦
            (baseJumpPosteriorMeasure τ₀ κ (counts k)).bind
              (fun L ↦ poissonMeasure (γ * L))).prod
          (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal (tiltedLevyMeasure ν_j ((M_j : ℝ≥0) * r_j))
              (fun _ : Fin 1 ↦ r_j)).map (fun k ↦ (k 0 : ℝ≥0))))).map
        (fun q ↦
          (∑ k ∈ Finset.range q.1.1,
            (∑ l ∈ Finset.range (q.1.2.2 k), (q.2.2 (k + r_cl) l : ℝ≥0∞)) •
              Measure.dirac (q.1.2.1 k)) +
          (∑ k : Fin r_cl,
            (∑ l ∈ Finset.range (q.2.1 k), (q.2.2 k.val l : ℝ≥0∞)) • Measure.dirac (Y k))) := by
  have hs0 : ibpRateStep ν_j (poissonMarkKernel r_j) M_j ≠ 0 := by
    rwa [ibpRateStep_poissonMarkKernel]
  have hst : ibpRateStep ν_j (poissonMarkKernel r_j) M_j < ∞ := by
    rwa [ibpRateStep_poissonMarkKernel]
  have hm0 : mtpTotalRate (tiltedLevyMeasure τ₀ κ)
      (ibpRateStep ν_j (poissonMarkKernel r_j) M_j).toNNReal ≠ 0 := by
    rwa [ibpRateStep_poissonMarkKernel]
  simpa only [ibpRateStep_poissonMarkKernel, univariateTruncMarkMeasure_poissonMarkKernel] using
    hatZPredictiveLaw_eq_poisson_sum_mtp_add_obs G₀ hG₀ τ₀ hτ₀ κ ν_j
      (poissonMarkKernel r_j) M_j hs0 hst hm0 counts Y

/-- **Corollary 3.6 (`(3.30)` unseen-group predictive specialization)**: specializing
`posteriorUnseenPredictiveLaw_eq_poisson_sum_mtp_add_obs` to Poisson marks
`fun j ↦ poissonMarkKernel (r j)` and `poissonMarkKernel r_new`. -/
theorem posteriorUnseenPredictiveLaw_poisson_eq {J r_cl : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (r_new : ℝ≥0)
    (hnew0 : mtpTotalRate ν_new r_new ≠ 0) (hnewtop : mtpTotalRate ν_new r_new < ∞)
    (hmtp_post0 : mtpTotalRate
      (tiltedLevyMeasure τ₀ (∑ l : Fin J, (mtpTotalRate (ν l) ((M l : ℝ≥0) * r l)).toNNReal))
      (mtpTotalRate ν_new r_new).toNNReal ≠ 0)
    (n : Fin J → Fin r_cl → ℕ) (Y : Fin r_cl → X)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀
      (∑ l, (mtpTotalRate (ν l) ((M l : ℝ≥0) * r l)).toNNReal) (∑ l, n l k))] :
    let κ : ℝ≥0 := ∑ l : Fin J, (mtpTotalRate (ν l) ((M l : ℝ≥0) * r l)).toNNReal
    let γ : ℝ≥0 := (mtpTotalRate ν_new r_new).toNNReal
    let τ_post : Measure ℝ≥0 := tiltedLevyMeasure τ₀ κ
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ_post γ).toNNReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    posteriorUnseenPredictiveLaw G₀ τ₀ ν (fun j ↦ poissonMarkKernel (r j)) M
        ν_new (poissonMarkKernel r_new) n Y =
      (((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))).prod
        ((Measure.pi fun k : Fin r_cl ↦
            (baseJumpPosteriorMeasure τ₀ κ (∑ l, n l k)).bind
              (fun L ↦ poissonMeasure (γ * L))).prod
          (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal ν_new (fun _ : Fin 1 ↦ r_new)).map (fun k ↦ (k 0 : ℝ≥0))))).map
        (fun q ↦
          (∑ k ∈ Finset.range q.1.1,
            (∑ l ∈ Finset.range (q.1.2.2 k), (q.2.2 (k + r_cl) l : ℝ≥0∞)) •
              Measure.dirac (q.1.2.1 k)) +
          (∑ k : Fin r_cl,
            (∑ l ∈ Finset.range (q.2.1 k), (q.2.2 k.val l : ℝ≥0∞)) • Measure.dirac (Y k))) := by
  have hrate1 : ibpRate ν_new (poissonMarkKernel r_new) 1 = mtpTotalRate ν_new r_new := by
    rw [ibpRate_poissonMarkKernel, Nat.cast_one, one_mul]
  have hn0 : ibpRate ν_new (poissonMarkKernel r_new) 1 ≠ 0 := by rwa [hrate1]
  have hnt : ibpRate ν_new (poissonMarkKernel r_new) 1 < ∞ := by rwa [hrate1]
  have hpost0 : mtpTotalRate
      (tiltedLevyMeasure τ₀
        (∑ l : Fin J, (ibpRate (ν l) (poissonMarkKernel (r l)) (M l)).toNNReal))
      (ibpRate ν_new (poissonMarkKernel r_new) 1).toNNReal ≠ 0 := by
    simpa only [ibpRate_poissonMarkKernel, hrate1] using hmtp_post0
  have _ : ∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀
      (∑ l, (ibpRate (ν l) (poissonMarkKernel (r l)) (M l)).toNNReal) (∑ l, n l k)) := by
    simpa only [ibpRate_poissonMarkKernel]
  simpa only [ibpRate_poissonMarkKernel, hrate1, univariateTruncMarkMeasure_poissonMarkKernel,
    Nat.cast_zero, zero_mul, tiltedLevyMeasure_zero] using
    posteriorUnseenPredictiveLaw_eq_poisson_sum_mtp_add_obs G₀ hG₀ τ₀ hτ₀ ν
      (fun j ↦ poissonMarkKernel (r j)) M ν_new (poissonMarkKernel r_new) hn0 hnt hpost0 n Y

/-! ## Section 4: Generalized Gamma--Poisson HIBP (Section 3.6.1, Corollary 3.7) -/

/-- **Section 3.6.1 (`` rate)**: active-feature rate of a generalized Gamma
group CRM under `poissonMarkKernel r` equals `ENNReal.ofReal (θ * ggLaplaceExponent α ζ (M * r))`.
-/
theorem ibpRate_ggLevyMeasureNNReal_poissonMarkKernel {α ζ θ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hθ : 0 ≤ θ) (r : ℝ≥0) (M : ℕ) :
    ibpRate (ggLevyMeasureNNReal α ζ θ) (poissonMarkKernel r) M =
      ENNReal.ofReal (θ * ggLaplaceExponent α ζ ((M : ℝ) * (r : ℝ))) := by
  rw [ibpRate_poissonMarkKernel, mtpTotalRate_def]
  simpa only [mul_comm (((M : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) _, NNReal.coe_mul, NNReal.coe_natCast] using
    lintegral_one_sub_expNeg_ggLevyMeasureNNReal hα hζ hζ_pos hθ ((M : ℝ≥0) * r)

/-- **Section 3.6.1 subcluster total PMF**: under `ggLevyMeasureNNReal α ζ θ`, the total
subcluster mark count `∑ i, k i` has singleton mass `ENNReal.ofReal (ggMtpPMF α ζ (M * r) m)`. -/
theorem mtpMeasureNNReal_sum_gg_poisson_singleton {α ζ θ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hθ : 0 < θ) {r : ℝ≥0} (hr : 0 < r) {M : ℕ} (hM : 0 < M)
    (m : ℕ) :
    ((mtpMeasureNNReal (ggLevyMeasureNNReal α ζ θ) (fun _ : Fin M ↦ r)).map
        (fun k ↦ ∑ i, k i)) {m} =
      ENNReal.ofReal (ggMtpPMF α ζ ((M : ℝ) * (r : ℝ)) m) := by
  have hMr_pos : 0 < (M : ℝ) * (r : ℝ) :=
    mul_pos (by exact_mod_cast hM) (by exact_mod_cast hr)
  have hsum_w : ∑ _ : Fin M, r ≠ 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ne_zero_iff]
    exact ⟨Nat.cast_ne_zero.mpr hM.ne', hr.ne'⟩
  have hsum_wR : (∑ _ : Fin M, (r : ℝ)) = (M : ℝ) * (r : ℝ) := by simp [nsmul_eq_mul]
  have hint : IntegrableOn
      (fun x ↦ (1 - Real.exp (-x * ((M : ℝ) * (r : ℝ)))) * ggLevyDensity α ζ θ x) (Ioi 0) :=
    integrableOn_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos hMr_pos.le
  have hpos : 0 < ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * ((M : ℝ) * (r : ℝ)))) * ggLevyDensity α ζ θ x := by
    rw [integral_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos hMr_pos.le]
    exact mul_pos hθ (ggLaplaceExponent_pos_val hζ hζ_pos hMr_pos)
  rw [ggLevyMeasureNNReal_def, map_sum_mtpMeasureNNReal_pushRealToNNReal
    (measurable_ggLevyDensity α ζ θ) (fun _ hx ↦ ggLevyDensity_of_nonpos α ζ θ hx)
    (fun _ _ ↦ ggLevyDensity_nonneg hα hθ.le _) hsum_w
    (by simpa only [hsum_wR] using hint) (by simpa only [hsum_wR] using hpos), hsum_wR]
  exact mtpUnivariateMeasure_gg_singleton hα hMr_pos hζ hθ hζ_pos m

/-- **Section 3.6.1 Gamma specialization (`α_j = 0`)**: with finite atomic base
`B₀ = fixedAtomMeasure Y τ` and `ggLevyMeasureNNReal 0 (ζ j) (θ j)`, the summed Poisson HIBP
process reduces to `J` independent Negative Binomial fixed-atom random measures. -/
theorem map_sum_hibpGroupKernel_fixedAtomMeasure_poisson_gg_zero_eq {ι : Type*} [Countable ι]
    {J : ℕ} {θ ζ : Fin J → ℝ} (hθ : ∀ j, 0 < θ j) (hζ : ∀ j, 0 < ζ j)
    (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (Y : ι → X) (τ : ι → ℝ≥0) (hτ : ∀ k, 0 < τ k) [IsFiniteMeasure (fixedAtomMeasure Y τ)] :
    (hibpGroupKernel (fun j ↦ ggLevyMeasureNNReal 0 (ζ j) (θ j))
        (fun j ↦ poissonMarkKernel (r j)) M (fixedAtomMeasure Y τ)).map
      (fun Z j ↦ ∑ i, Z j i) =
    Measure.pi fun j : Fin J ↦ fixedAtomLawENNReal Y (fun k ↦
      (negativeBinomialMeasure (θ j * (τ k : ℝ))
        (ζ j / (ζ j + ((M j : ℝ) * (r j : ℝ))))).map (Nat.cast : ℕ → ℝ≥0∞)) := by
  simp_rw [← gammaLevyMeasureNNReal_eq_ggLevyMeasureNNReal]
  exact map_sum_hibpGroupKernel_fixedAtomMeasure_poisson_gamma_eq hθ hζ r M Y τ hτ

/-- **Section 3.6.1 Logarithmic-series specialization (`α_j = 0`)**: at `α = 0`, the subcluster
total count law reduces to the logarithmic-series distribution with parameter
`M * r / (M * r + ζ)`. -/
theorem mtpMeasureNNReal_sum_gg_zero_poisson_singleton {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ)
    {r : ℝ≥0} (hr : 0 < r) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    ((mtpMeasureNNReal (ggLevyMeasureNNReal 0 ζ θ) (fun _ : Fin M ↦ r)).map
        (fun k ↦ ∑ i, k i)) {m} =
      ENNReal.ofReal (logarithmicSeriesWeightReal
        (((M : ℝ) * (r : ℝ)) / ((M : ℝ) * (r : ℝ) + ζ)) m) := by
  have hMr_pos : 0 < (M : ℝ) * (r : ℝ) :=
    mul_pos (by exact_mod_cast hM) (by exact_mod_cast hr)
  rw [mtpMeasureNNReal_sum_gg_poisson_singleton zero_lt_one hζ.le (fun _ ↦ hζ) hθ hr hM m,
    ggMtpPMF_zero_eq_logarithmicSeries hζ hMr_pos m]

/-- Positivity of the total generalized Gamma--Poisson active-feature rate sum across `J ≥ 1`
groups. -/
theorem gg_poisson_ibpRate_sum_ne_zero {J : ℕ} [NeZero J] {α ζ θ : Fin J → ℝ}
    (hα : ∀ j, α j < 1) (hζ : ∀ j, 0 ≤ ζ j) (hζ_pos : ∀ j, α j ≤ 0 → 0 < ζ j)
    (hθ : ∀ j, 0 < θ j) {r : Fin J → ℝ≥0} (hr : ∀ j, 0 < r j) {M : Fin J → ℕ}
    (hM : ∀ j, 0 < M j) :
    ∑ j : Fin J,
      (ibpRate (ggLevyMeasureNNReal (α j) (ζ j) (θ j)) (poissonMarkKernel (r j)) (M j)).toNNReal ≠
      0 := by
  have hj0 : (0 : Fin J) ∈ Finset.univ := Finset.mem_univ 0
  have hpos0 : 0 < θ 0 * ggLaplaceExponent (α 0) (ζ 0) ((M 0 : ℝ) * (r 0 : ℝ)) :=
    mul_pos (hθ 0) (ggLaplaceExponent_pos_val (hζ 0) (hζ_pos 0)
      (mul_pos (by exact_mod_cast hM 0) (by exact_mod_cast hr 0)))
  have hne : (ibpRate (ggLevyMeasureNNReal (α 0) (ζ 0) (θ 0))
      (poissonMarkKernel (r 0)) (M 0)).toNNReal ≠ 0 := by
    rw [ibpRate_ggLevyMeasureNNReal_poissonMarkKernel (hα 0) (hζ 0) (hζ_pos 0) (hθ 0).le
      (r 0) (M 0)]
    intro h
    have h' := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h
    rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ENNReal.coe_zero,
      ENNReal.ofReal_eq_zero] at h'
    linarith
  intro hsum
  exact hne (Finset.sum_eq_zero_iff.mp hsum 0 hj0)

/-- **Corollary 3.7 (Generalized Gamma--Poisson HIBP marginal slab law)**: full closed-form ECPF
times unnormalized mark likelihood `Δ(a)` representation, incorporating the repaired
`(κ + ζ₀)^{r_cl * α₀ - N}` power. -/
theorem marginalSlabHIBP_gg_poisson_eq_ecpf_delta {J r_cl : ℕ} [NeZero J]
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    {α₀ ζ₀ θ₀ : ℝ} (hα₀ : α₀ < 1) (hζ₀ : 0 ≤ ζ₀) (hζ₀_pos : α₀ ≤ 0 → 0 < ζ₀)
    (hθ₀ : 0 < θ₀)
    {α ζ θ : Fin J → ℝ} (hα : ∀ j, α j < 1) (hζ : ∀ j, 0 ≤ ζ j)
    (hζ_pos : ∀ j, α j ≤ 0 → 0 < ζ j) (hθ : ∀ j, 0 < θ j)
    {r : Fin J → ℝ≥0} (hr : ∀ j, 0 < r j) {M : Fin J → ℕ} (hM : ∀ j, 0 < M j)
    (n : Fin J → Fin r_cl → ℕ) (hcounts : ∀ k, 1 ≤ ∑ j, n j k)
    {a : ∀ j : Fin J, ∀ k : Fin r_cl, Fin (n j k) → Fin (M j) → ℕ}
    (ha : ∀ j k l, 1 ≤ ∑ i, a j k l i) :
    let ν : Fin J → Measure ℝ≥0 := fun j ↦ ggLevyMeasureNNReal (α j) (ζ j) (θ j)
    let G : Fin J → Kernel ℝ≥0 ℝ≥0 := fun j ↦ poissonMarkKernel (r j)
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ := ∑ j, (ψ j : ℝ)
    let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (γ₀ * (θ₀ * ggLaplaceExponent α₀ ζ₀ κ)).toNNReal
    let d : Fin J → ℕ := fun j ↦ ∑ k : Fin r_cl, n j k
    let a_tot : Fin J → ℕ :=
      fun j ↦ ∑ k : Fin r_cl, ∑ l : Fin (n j k), ∑ i : Fin (M j), a j k l i
    let N : ℕ := ∑ k : Fin r_cl, ∑ j : Fin J, n j k
    (∑ σ : Equiv.Perm (Fin r_cl),
      (poissonMeasure rate {r_cl} *
        (∏ k : Fin r_cl,
          mtpMultivariateMeasure (ggLevyDensity α₀ ζ₀ θ₀) ψ
            (normalizedSimplex ψ (gg_poisson_ibpRate_sum_ne_zero hα hζ hζ_pos hθ hr hM))
            {fun j ↦ n j (σ k)}) *
        subclusterMarkLikelihood ν G M (fun j k ↦ n j (σ k))
          (fun j k l i ↦ (a j (σ k) l i : ℝ≥0))) •
        (Measure.pi fun _ : Fin r_cl ↦ G0_bar).map (fun Y k ↦ Y (σ k))) =
      ENNReal.ofReal
        ((∏ j : Fin J, ((θ j) ^ (d j) * (r j : ℝ) ^ (a_tot j) /
            (((r j : ℝ) * (M j : ℝ) + ζ j) ^ ((a_tot j : ℝ) - α j * (d j : ℝ)))) *
            ∏ k : Fin r_cl, ∏ l : Fin (n j k),
              Real.Gamma (((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) - α j) /
                (Real.Gamma (1 - α j) * ∏ i : Fin (M j), ((a j k l i).factorial : ℝ))) *
          ((Real.exp (-θ₀ * γ₀ * ggLaplaceExponent α₀ ζ₀ κ) * θ₀ ^ r_cl * γ₀ ^ r_cl *
            (κ + ζ₀) ^ ((r_cl : ℝ) * α₀ - (N : ℝ)) *
            ∏ k : Fin r_cl, Real.Gamma ((∑ j, n j k : ℕ) - α₀) / Real.Gamma (1 - α₀)) /
            ∏ j : Fin J, ∏ k : Fin r_cl, ((n j k).factorial : ℝ))) •
        Measure.pi (fun _ : Fin r_cl ↦ G0_bar) := by
  intro ν G ψ κ γ₀ G0_bar rate d a_tot N
  have hψ_sum : ∑ j, ψ j ≠ 0 := gg_poisson_ibpRate_sum_ne_zero hα hζ hζ_pos hθ hr hM
  have hψ_pos : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞ := by
    intro j
    have hval : 0 < θ j * ggLaplaceExponent (α j) (ζ j) ((M j : ℝ) * (r j : ℝ)) :=
      mul_pos (hθ j) (ggLaplaceExponent_pos_val (hζ j) (hζ_pos j)
        (mul_pos (by exact_mod_cast hM j) (by exact_mod_cast hr j)))
    rw [ibpRate_ggLevyMeasureNNReal_poissonMarkKernel (hα j) (hζ j) (hζ_pos j) (hθ j).le
      (r j) (M j)]
    exact ⟨ENNReal.ofReal_ne_zero_iff.mpr hval, ENNReal.ofReal_lt_top⟩
  have hκ_pos : 0 < κ := by dsimp [κ]; exact_mod_cast pos_iff_ne_zero.mpr hψ_sum
  have hint_mom : ∀ k, IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * κ) * ggLevyDensity α₀ ζ₀ θ₀ x) (Ioi 0) :=
    fun k ↦ integrableOn_pow_exp_mul_ggLevyDensity hα₀ (hcounts k)
      (add_pos_of_pos_of_nonneg hκ_pos hζ₀)
  have hpos_int : 0 < ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * κ)) * ggLevyDensity α₀ ζ₀ θ₀ x := by
    rw [integral_one_sub_exp_mul_ggLevyDensity hα₀ hζ₀ hζ₀_pos hκ_pos.le]
    exact mul_pos hθ₀ (ggLaplaceExponent_pos_val hζ₀ hζ₀_pos hκ_pos)
  have hrate_eq : (γ₀ * ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * κ)) * ggLevyDensity α₀ ζ₀ θ₀ x).toNNReal = rate := by
    rw [integral_one_sub_exp_mul_ggLevyDensity hα₀ hζ₀ hζ₀_pos hκ_pos.le]
  have ha_mem : ∀ j k l, (fun i ↦ (a j k l i : ℝ≥0)) ∈ activeMarkEvent (M j) := by
    intro j k l; rw [mem_activeMarkEvent_iff]
    by_contra h0; push Not at h0
    have hsum0 : ∑ i, a j k l i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.cast_eq_zero.mp (h0 i)
    have h1 := ha j k l; omega
  have hsum := marginalSlabHIBP_sum_perm_eq_ecpf G₀ hG₀ ν G M n hcounts
    (fun j k l i ↦ (a j k l i : ℝ≥0)) (measurable_ggLevyDensity α₀ ζ₀ θ₀)
    (fun _ _ ↦ ggLevyDensity_nonneg hα₀ hθ₀.le _) ψ hψ_sum hint_mom hpos_int
  have hcoeff := marginalSlabHIBP_coeff_ggLevyDensity ν G M n hcounts
    (fun j k l i ↦ (a j k l i : ℝ≥0)) ha_mem hψ_pos hψ_sum
    (α := α₀) (ζ := ζ₀) (θ₀ := θ₀) hα₀ hζ₀ hζ₀_pos γ₀
  have hrate_j : ∀ j, 0 < (r j : ℝ) * (M j : ℝ) + ζ j := fun j ↦
    add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hr j) (by exact_mod_cast hM j)) (hζ j)
  have hunk := unnormalizedMarkLikelihood_ggLevyMeasureNNReal_poissonMarkKernel
    hα (fun j ↦ (hθ j).le) r M hrate_j n ha
  have hunk_nn : 0 ≤ ∏ j : Fin J, ((θ j) ^ (d j) * (r j : ℝ) ^ (a_tot j) /
      (((r j : ℝ) * (M j : ℝ) + ζ j) ^ ((a_tot j : ℝ) - α j * (d j : ℝ)))) *
      ∏ k : Fin r_cl, ∏ l : Fin (n j k),
        Real.Gamma (((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) - α j) /
          (Real.Gamma (1 - α j) * ∏ i : Fin (M j), ((a j k l i).factorial : ℝ)) := by
    refine Finset.prod_nonneg fun j _ ↦ mul_nonneg (div_nonneg (mul_nonneg
      (pow_nonneg (hθ j).le _) (pow_nonneg (NNReal.coe_nonneg _) _))
      (Real.rpow_nonneg (hrate_j j).le _)) (Finset.prod_nonneg fun k _ ↦
        Finset.prod_nonneg fun l _ ↦ ?_)
    have hm1 : (1 : ℝ) ≤ ((∑ i, a j k l i : ℕ) : ℝ) := by exact_mod_cast ha j k l
    have := Real.Gamma_pos_of_pos (by linarith [hα j] : 0 < ((∑ i, a j k l i : ℕ) : ℝ) - α j)
    have := Real.Gamma_pos_of_pos (by linarith [hα j] : 0 < 1 - α j)
    positivity
  dsimp only at hsum
  rw [hrate_eq] at hsum
  dsimp only [ν, G, ψ, κ, γ₀, G0_bar, rate, d, a_tot, N] at hsum hcoeff hunk ⊢
  rw [hsum, hcoeff, hunk, ← ENNReal.ofReal_mul hunk_nn]

/-- **Section 3.6.1 posterior jump sum**: for `1 ≤ n_jk` and active integer mark vectors `a_jk`,
the sum of independent generalized Gamma--Poisson group jump posteriors has law
`(gammaMeasure ((∑ l, ∑ i, a_jk l i) - n_jk * α_j) (M_j * r_j + ζ_j)).map Real.toNNReal`. -/
theorem posteriorGroupJumpSum_gg_poisson_eq {α_j ζ_j θ_j : ℝ} (hα : α_j < 1) (hζ : 0 ≤ ζ_j)
    (hζ_pos : α_j ≤ 0 → 0 < ζ_j) (hθ : 0 < θ_j) {r_j : ℝ≥0} (hr : 0 < r_j) {M_j n_jk : ℕ}
    (hn : 1 ≤ n_jk) {a_jk : Fin n_jk → Fin M_j → ℕ} (ha : ∀ l, 1 ≤ ∑ i, a_jk l i) :
    (Measure.pi fun l : Fin n_jk ↦
        groupJumpPosteriorKernel (ggLevyMeasureNNReal α_j ζ_j θ_j) (poissonMarkKernel r_j) M_j
          (fun i ↦ (a_jk l i : ℝ≥0))).map (fun s ↦ ∑ l, s l) =
      (gammaMeasure (((∑ l, ∑ i, a_jk l i : ℕ) : ℝ) - (n_jk : ℝ) * α_j)
        ((M_j : ℝ) * (r_j : ℝ) + ζ_j)).map Real.toNNReal := by
  have hM_pos : 0 < M_j := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
    have h1 := ha ⟨0, hn⟩; simp at h1
  have hrate : 0 < (M_j : ℝ) * (r_j : ℝ) + ζ_j :=
    add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hM_pos) (by exact_mod_cast hr)) hζ
  have hshape (l : Fin n_jk) : 0 < ((∑ i, a_jk l i : ℕ) : ℝ) - α_j := by
    have : (1 : ℝ) ≤ ((∑ i, a_jk l i : ℕ) : ℝ) := by exact_mod_cast ha l
    linarith
  have hmSumR : Measurable fun s : Fin n_jk → ℝ≥0 ↦ ∑ l, s l :=
    Finset.measurable_sum Finset.univ fun l _ ↦ measurable_pi_apply l
  have hmSumReal : Measurable fun s : Fin n_jk → ℝ ↦ ∑ l, s l :=
    Finset.measurable_sum Finset.univ fun l _ ↦ measurable_pi_apply l
  have hm_toNN : Measurable fun s : Fin n_jk → ℝ ↦ fun l ↦ (s l).toNNReal :=
    measurable_pi_iff.mpr fun l ↦ measurable_real_toNNReal.comp (measurable_pi_apply l)
  let μ : Fin n_jk → Measure ℝ := fun l ↦
    gammaMeasure (((∑ i, a_jk l i : ℕ) : ℝ) - α_j) ((M_j : ℝ) * (r_j : ℝ) + ζ_j)
  let _ (l : Fin n_jk) : IsProbabilityMeasure (μ l) :=
    isProbabilityMeasure_gammaMeasure (hshape l) hrate
  simp_rw [groupJumpPosteriorKernel_ggLevyMeasureNNReal_poissonMarkKernel
    hα hζ hζ_pos hθ hr (ha _)]
  rw [← Measure.pi_map_pi (fun _ ↦ measurable_real_toNNReal.aemeasurable),
    Measure.map_map hmSumR hm_toNN]
  have hae_pos : ∀ᵐ s ∂Measure.pi μ, ∀ l, 0 ≤ s l := by
    rw [ae_iff]
    have hsub : {s : Fin n_jk → ℝ | ¬∀ l, 0 ≤ s l} ⊆
        ⋃ l : Fin n_jk, Function.eval l ⁻¹' (Ioi (0 : ℝ))ᶜ := by
      intro s hs; push Not at hs; obtain ⟨l, hl⟩ := hs
      exact mem_iUnion.mpr ⟨l, hl.not_gt⟩
    refine measure_mono_null hsub (measure_iUnion_null fun l ↦ ?_)
    rw [(measurePreserving_eval μ l).measure_preimage
      (MeasurableSet.compl measurableSet_Ioi).nullMeasurableSet]
    exact ae_iff.mp (gammaMeasure_ae_pos (a := ((∑ i, a_jk l i : ℕ) : ℝ) - α_j)
      (r := (M_j : ℝ) * (r_j : ℝ) + ζ_j))
  have hcongr : (fun s : Fin n_jk → ℝ ↦ ∑ l, (s l).toNNReal) =ᵐ[Measure.pi μ]
      (fun s : Fin n_jk → ℝ ↦ (∑ l, s l).toNNReal) := by
    filter_upwards [hae_pos] with s hs
    exact (Real.toNNReal_sum_of_nonneg fun l _ ↦ hs l).symm
  change Measure.map (fun s : Fin n_jk → ℝ ↦ ∑ l, (s l).toNNReal) (Measure.pi μ) = _
  rw [Measure.map_congr hcongr,
    show (fun s : Fin n_jk → ℝ ↦ (∑ l, s l).toNNReal) = Real.toNNReal ∘ fun s ↦ ∑ l, s l from
      rfl,
    ← Measure.map_map measurable_real_toNNReal hmSumReal]
  congr 1
  exact map_sum_pi_gammaMeasure hn (fun l ↦ ha l) hα hrate

/-- **Section 3.6.1 Negative Binomial observed-count law**: summing the `n_jk` observed
Poisson counts in cluster `k` of group `j` under `ggLevyMeasureNNReal α_j ζ_j θ_j` produces a
Negative Binomial distribution with shape `(∑ l, ∑ i, a_jk l i) - n_jk * α_j` and success
probability `(M_j * r_j + ζ_j) / ((M_j + 1) * r_j + ζ_j)`. -/
theorem posteriorGroupObservedCount_gg_poisson_eq_nb {α_j ζ_j θ_j : ℝ} (hα : α_j < 1)
    (hζ : 0 ≤ ζ_j) (hζ_pos : α_j ≤ 0 → 0 < ζ_j) (hθ : 0 < θ_j) {r_j : ℝ≥0} (hr : 0 < r_j)
    {M_j n_jk : ℕ} (hn : 1 ≤ n_jk) {a_jk : Fin n_jk → Fin M_j → ℕ}
    (ha : ∀ l, 1 ≤ ∑ i, a_jk l i) :
    (Measure.pi fun l : Fin n_jk ↦
        (groupJumpPosteriorKernel (ggLevyMeasureNNReal α_j ζ_j θ_j)
          (poissonMarkKernel r_j) M_j (fun i ↦ (a_jk l i : ℝ≥0))).bind
          (poissonMarkKernel r_j)).map (fun q ↦ ∑ l, q l) =
      (negativeBinomialMeasure (((∑ l, ∑ i, a_jk l i : ℕ) : ℝ) - (n_jk : ℝ) * α_j)
        (((M_j : ℝ) * (r_j : ℝ) + ζ_j) / (((M_j : ℝ) + 1) * (r_j : ℝ) + ζ_j))).map
        (Nat.cast : ℕ → ℝ≥0) := by
  let S_law (l : Fin n_jk) : Measure ℝ≥0 :=
    groupJumpPosteriorKernel (ggLevyMeasureNNReal α_j ζ_j θ_j) (poissonMarkKernel r_j) M_j
      (fun i ↦ (a_jk l i : ℝ≥0))
  have _ l : IsProbabilityMeasure (S_law l) :=
    (isMarkovKernel_groupJumpPosteriorKernel _ _ _).isProbabilityMeasure _
  have hM_pos : 0 < M_j := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
    have h1 := ha ⟨0, hn⟩; simp at h1
  have hrate : 0 < (M_j : ℝ) * (r_j : ℝ) + ζ_j :=
    add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hM_pos) (by exact_mod_cast hr)) hζ
  have hshape : 0 < ((∑ l, ∑ i, a_jk l i : ℕ) : ℝ) - (n_jk : ℝ) * α_j := by
    have hpos (l : Fin n_jk) : 0 < ((∑ i, a_jk l i : ℕ) : ℝ) - α_j := by
      have : (1 : ℝ) ≤ ((∑ i, a_jk l i : ℕ) : ℝ) := by exact_mod_cast ha l
      linarith
    have h := Finset.sum_pos (fun l _ ↦ hpos l) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    simpa [Finset.sum_sub_distrib, Nat.cast_sum] using h
  have hmPois : Measurable fun x : ℝ≥0 ↦ poissonMeasure (r_j * x) :=
    TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul measurable_id)
  rw [pi_bind_poissonMarkKernel_sum_nnreal S_law r_j,
    posteriorGroupJumpSum_gg_poisson_eq hα hζ hζ_pos hθ hr hn ha,
    Measure.bind_map measurable_real_toNNReal.aemeasurable hmPois.aemeasurable,
    bind_gammaMeasure_poissonMeasure_mul_toNNReal hshape hrate r_j]
  congr 3; ring

/-- **Section 3.6.1 Negative Binomial failure probability**:
`1 - (M_j * r_j + ζ_j) / ((M_j + 1) * r_j + ζ_j) = r_j / ((M_j + 1) * r_j + ζ_j)`. -/
theorem gg_poisson_nb_failure_prob_eq {M_j : ℕ} {r_j ζ_j : ℝ}
    (hpos : 0 < (M_j : ℝ) * r_j + ζ_j) (hr : 0 ≤ r_j) :
    1 - ((M_j : ℝ) * r_j + ζ_j) / (((M_j : ℝ) + 1) * r_j + ζ_j) =
      r_j / (((M_j : ℝ) + 1) * r_j + ζ_j) := by
  have hden : ((M_j : ℝ) + 1) * r_j + ζ_j ≠ 0 := by linarith
  rw [eq_div_iff hden, sub_mul, one_mul, div_mul_cancel₀ _ hden]; ring

/-- **Section 3.6.1 univariate zero-truncated mark PMF**: under `ggLevyMeasureNNReal α_j ζ_j θ_j`
and `poissonMarkKernel r_j`, the predictive mark distribution `univariateTruncMarkMeasure` assigns
mass `ENNReal.ofReal (ggMtpPMF α_j (ζ_j + M_j * r_j) r_j m)` to `{m}`. -/
theorem univariateTruncMarkMeasure_gg_poisson_singleton {α_j ζ_j θ_j : ℝ} (hα : α_j < 1)
    (hζ : 0 ≤ ζ_j) (hζ_pos : α_j ≤ 0 → 0 < ζ_j) (hθ : 0 < θ_j) {r_j : ℝ≥0} (hr : 0 < r_j)
    (M_j m : ℕ) :
    univariateTruncMarkMeasure (ggLevyMeasureNNReal α_j ζ_j θ_j) (poissonMarkKernel r_j) M_j
        {(m : ℝ≥0)} =
      ENNReal.ofReal (ggMtpPMF α_j (ζ_j + (M_j : ℝ) * (r_j : ℝ)) (r_j : ℝ) m) := by
  have hpre : (fun k : Fin 1 → ℕ ↦ (k 0 : ℝ≥0)) ⁻¹' {(m : ℝ≥0)} =
      (fun k : Fin 1 → ℕ ↦ k 0) ⁻¹' {m} := by ext k; simp
  rw [univariateTruncMarkMeasure_poissonMarkKernel,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (m : ℝ≥0)), hpre,
    ← Measure.map_apply (measurable_pi_apply (0 : Fin 1)) (measurableSet_singleton m)]
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
    gg_hatZ_mtp_singleton hα hζ hζ_pos hθ ((M_j : ℝ≥0) * r_j) hr m

end Papers.arxiv_2103_11407
