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
public import Papers.arxiv_2103_11407.MarkSpecializations
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Bernoulli HIBP Specializations, Section 4 `(4.2)`, and Joint Non-Vacuity

Formalizes the Bernoulli spike-and-slab HIBP specializations of `arXiv:2103.11407v1` under
standard Lean axioms:

- Section 3.7 (``, Corollary 3.8 ``):
  stable-Beta and Beta-process inclusion rates (`ibpRate_sbp_bernoulli`, `ibpRate_bp_bernoulli`,
  `ibpRate_sbp_bernoulli_pos_lt_top`), joint zero-truncated Bernoulli mark laws, sum pushforwards,
  and multivariate Hypergeometric conditioning.
- Corollary 3.9 (``): GG--sBP Bernoulli marginal ECPF measure formula with the
  repaired `(κ + ζ) ^ (r * α - N)` factor and explicit `Δ(a)`.
- Corollary 3.10 (``, `(3.32)`): simplified Poisson--IBP predictive laws for
  `hatZPredictiveLaw`, `posteriorUnseenPredictiveLaw`, the generalized Gamma predictive
  specialization, and `posteriorGroupPredictiveLaw` under stable-Beta Bernoulli marks.
- Section 4 Equation `(4.2)` (``): generalized Gamma / Beta-process Bernoulli
  marginal ECPF likelihood factorization.
- Full intended-domain joint non-vacuity witness (`intended_domain_joint_nonvacuity_witness`)
  instantiating all multi-group coupling and predictive theorems simultaneously on concrete
  non-degenerate GG--sBP--Bernoulli parameters.

## Main declarations

- `ibpRate_sbp_bernoulli`, `ibpRate_bp_bernoulli`, `ibpRate_sbp_bernoulli_pos_lt_top`
- `jointTruncMarkMeasure_sbp_bernoulli_eq`,
  `map_sum_jointTruncMarkMeasure_sbp_bernoulli_singleton`,
  `map_sum_jointTruncMarkMeasure_bp_bernoulli_singleton`,
  `cond_jointTruncMarkMeasure_sbp_bernoulli_eq_multivariateHypergeometric`
- `marginalSlabHIBP_gg_sbp_bernoulli_eq_ecpf_delta`
- `hatZPredictiveLaw_bernoulli_eq`, `posteriorUnseenPredictiveLaw_bernoulli_eq`,
  `hatZPredictiveLaw_gg_bernoulli_eq`, `posteriorGroupPredictiveLaw_sbp_bernoulli_eq`
- `section4_gg_bp_bernoulli_ecpf_eq`
- `intended_domain_joint_nonvacuity_witness`

## Source correspondence

Formalizes Section 3.7 (Corollaries 3.8, 3.9, 3.10) and Section 4 Equation `(4.2)`
(``) of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`) under standard Lean
axioms.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `JumpPosteriors` regarding the missing
`(κ + ζ) ^ (r * α)` factor in Section 3.2.1 `` (incorporated into
Corollary 3.9) and conditioning Corollary 3.10 on uncollapsed subcluster counts.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_11407

/-! ### Shared Private Helpers -/

private lemma ofReal_setIntegral_bh {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hint : IntegrableOn f s) (hnn : ∀ x ∈ s, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in s, f x) = ∫⁻ x in s, ENNReal.ofReal (f x) :=
  ofReal_integral_eq_lintegral_ofReal hint <| (ae_restrict_mem hs).mono fun _ hx ↦ hnn _ hx

private lemma toNNReal_le_one_of_mem_Ioo_bh {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : p.toNNReal ≤ 1 :=
  NNReal.coe_le_coe.mp (by rw [NNReal.coe_one, Real.coe_toNNReal p hp.1.le]; exact hp.2.le)

private lemma lintegral_pushRealToNNReal_of_vanish_bh {S : Set ℝ} (hS : MeasurableSet S)
    {ρ : ℝ → ℝ} (hρ_m : Measurable ρ) (hρ_out : ∀ x ∉ S, ρ x = 0) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x)
    {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ}
    (hg : ∀ x ∈ S, F x.toNNReal = ENNReal.ofReal (g x)) :
    ∫⁻ s, F s ∂((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) =
      ∫⁻ x in S, ENNReal.ofReal (g x * ρ x) := by
  rw [lintegral_map hF measurable_real_toNNReal,
    lintegral_withDensity_eq_lintegral_mul (g := fun a ↦ F a.toNNReal) _ hρ_m.ennreal_ofReal
      (hF.comp measurable_real_toNNReal),
    ← lintegral_add_compl _ hS, setLIntegral_eq_zero hS.compl
      (fun x hx ↦ by simp [hρ_out x hx]), add_zero]
  exact setLIntegral_congr_fun hS fun x hx ↦ by
    simp [hg x hx, ← ENNReal.ofReal_mul (hρ_nn x hx), mul_comm]

private lemma ibpRate_bernoulli_pushRealToNNReal_bh {ρ : ℝ → ℝ} (hρ_m : Measurable ρ)
    (hρ_out : ∀ p ∉ Ioo (0 : ℝ) 1, ρ p = 0) (hρ_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ p) {M : ℕ}
    (hint : IntegrableOn (fun p ↦ (1 - (1 - p) ^ M) * ρ p) (Ioo 0 1)) :
    ibpRate ((volume.withDensity fun p ↦ ENNReal.ofReal (ρ p)).map Real.toNNReal)
        bernoulliMarkKernel M =
      ENNReal.ofReal (∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p) := by
  have hm1 : Measurable fun s : ℝ≥0 ↦ 1 - (bernoulliMarkKernel s {0}) ^ M :=
    measurable_const.sub (((Measure.measurable_coe (measurableSet_singleton 0)).comp
      bernoulliMarkKernel.measurable).pow_const M)
  rw [ibpRate_def, lintegral_pushRealToNNReal_of_vanish_bh measurableSet_Ioo hρ_m hρ_out hρ_nn hm1
    (g := fun p ↦ 1 - (1 - p) ^ M) (fun p hp ↦ by
      rw [bernoulliMarkKernel_singleton_zero (toNNReal_le_one_of_mem_Ioo_bh hp),
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal p hp.1.le, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hp.1.le, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp.2.le),
        ← ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr hp.2.le) M)]),
    ← ofReal_setIntegral_bh measurableSet_Ioo hint fun p hp ↦ mul_nonneg (sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr hp.2.le) (sub_le_self 1 hp.1.le))) (hρ_nn p hp)]

private lemma measurable_smul_dirac_bh {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {c : Ω → ℝ≥0∞} {y : Ω → X} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma measurable_sum_range_fun_bh {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [AddCommMonoid G] [MeasurableAdd₂ G] {N : Ω → ℕ} (hN : Measurable N)
    {g : ℕ → Ω → G} (hg : ∀ k, Measurable (g k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (N ω), g k ω :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ k ∈ Finset.range p.1, g k p.2) fun n ↦ by
    dsimp only; exact Finset.measurable_sum (Finset.range n) fun k _ ↦ hg k).comp
    (hN.prodMk measurable_id)

private lemma measurable_sum_range_dirac_bh {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {N : Ω → ℕ} (hN : Measurable N) {M : Ω → ℕ → ℕ} (hM : ∀ k, Measurable (M · k))
    {A : Ω → ℕ → ℕ → ℝ≥0} (hA : ∀ k l, Measurable (A · k l))
    {Y : Ω → ℕ → X} (hY : ∀ k, Measurable (Y · k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (N ω),
      (∑ l ∈ Finset.range (M ω k), (A ω k l : ℝ≥0∞)) • Measure.dirac (Y ω k) :=
  measurable_sum_range_fun_bh hN fun k ↦ measurable_smul_dirac_bh
    (measurable_sum_range_fun_bh (hM k) fun l ↦ measurable_coe_nnreal_ennreal.comp (hA k l))
    (hY k)

private lemma measurable_fin_sum_range_dirac_bh {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {r : ℕ} {M : Ω → Fin r → ℕ} (hM : ∀ k, Measurable (M · k))
    {A : Ω → Fin r → ℕ → ℝ≥0} (hA : ∀ k l, Measurable (A · k l))
    {Y : Fin r → X} :
    Measurable fun ω ↦ ∑ k : Fin r,
      (∑ l ∈ Finset.range (M ω k), (A ω k l : ℝ≥0∞)) • Measure.dirac (Y k) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_smul_dirac_bh
      (measurable_sum_range_fun_bh (hM k) fun l ↦ measurable_coe_nnreal_ennreal.comp (hA k l))
      measurable_const

/-! ### Section 1: Section 3.7 Rates and Joint Zero-Truncated Bernoulli (Corollary 3.8) -/

/-- The stable-Beta Lévy measure `sbpLevyMeasureNNReal α β θ` is supported on `[0, 1]`. -/
theorem sbpLevyMeasureNNReal_Ioi_one (α β θ : ℝ) :
    sbpLevyMeasureNNReal α β θ (Ioi (1 : ℝ≥0)) = 0 := by
  rw [sbpLevyMeasureNNReal_def, Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,
    withDensity_apply _ (measurable_real_toNNReal measurableSet_Ioi)]
  refine setLIntegral_eq_zero (measurable_real_toNNReal measurableSet_Ioi) fun x hx ↦ ?_
  have hx1 : 1 < x := by
    by_contra hle
    push Not at hle
    apply not_le_of_gt hx
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Real.toNNReal_of_nonpos hx0]; exact zero_le_one
    · exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal x hx0.le]; exact hle)
  simp [sbpLevyDensity_of_notMem α β θ fun h ↦ not_lt_of_ge hx1.le h.2]

/-- **Section 3.7 (``)**: active-feature inclusion rate `ψ_j(M)` for
the stable-Beta process under `bernoulliMarkKernel`. -/
theorem ibpRate_sbp_bernoulli {α β θ : ℝ} (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 ≤ θ)
    (M : ℕ) :
    ibpRate (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M =
      ENNReal.ofReal (θ * ∑ i ∈ Finset.Icc 1 M,
        Real.Gamma (1 - α) * Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ))) := by
  rw [sbpLevyMeasureNNReal_def,
    ibpRate_bernoulli_pushRealToNNReal_bh (measurable_sbpLevyDensity α β θ)
      (fun p hp ↦ sbpLevyDensity_of_notMem α β θ hp) (fun p _ ↦ sbpLevyDensity_nonneg hθ p)
      (integrableOn_one_sub_one_sub_pow_mul_sbpLevyDensity M hα hβα),
    integral_one_sub_one_sub_pow_mul_sbpLevyDensity M hα hβα]

/-- **Section 3.7**: active-feature inclusion rate `ψ_j(M) = θ * ∑_{i=1}^M i⁻¹` for the
homogeneous Beta process (`α = 0, β = 1`) under `bernoulliMarkKernel`. -/
theorem ibpRate_bp_bernoulli {θ : ℝ} (hθ : 0 ≤ θ) (M : ℕ) :
    ibpRate (sbpLevyMeasureNNReal 0 1 θ) bernoulliMarkKernel M =
      ENNReal.ofReal (θ * ∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹) := by
  have hden : sbpLevyDensity 0 1 θ = bpLevyDensity θ := funext (sbpLevyDensity_zero_one θ)
  have hint : IntegrableOn (fun p ↦ (1 - (1 - p) ^ M) * bpLevyDensity θ p) (Ioo 0 1) := by
    simpa only [← hden] using integrableOn_one_sub_one_sub_pow_mul_sbpLevyDensity M zero_lt_one
      (by norm_num : (0 : ℝ) < 1 + 0)
  rw [sbpLevyMeasureNNReal_def]
  simp_rw [hden]
  rw [ibpRate_bernoulli_pushRealToNNReal_bh
      (by simpa only [← hden] using measurable_sbpLevyDensity 0 1 θ)
      (fun p hp ↦ by rw [← hden]; exact sbpLevyDensity_of_notMem 0 1 θ hp)
      (fun p _ ↦ by rw [← hden]; exact sbpLevyDensity_nonneg hθ p) hint,
    integral_one_sub_one_sub_pow_mul_bpLevyDensity]

/-- Non-degeneracy and finiteness of `ibpRate (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M`
for `α < 1`, `0 < β + α`, `0 < θ`, and `1 ≤ M`. -/
theorem ibpRate_sbp_bernoulli_pos_lt_top {α β θ : ℝ} (hα : α < 1) (hβα : 0 < β + α)
    (hθ : 0 < θ) {M : ℕ} (hM : 1 ≤ M) :
    ibpRate (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M ≠ 0 ∧
      ibpRate (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M < ∞ := by
  rw [ibpRate_sbp_bernoulli hα hβα hθ.le M]
  refine ⟨ENNReal.ofReal_ne_zero_iff.mpr ?_, ENNReal.ofReal_lt_top⟩
  refine mul_pos hθ (Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩)
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/-- Closed-form incremental active-feature rate `ibpRateStep` for `sbpLevyMeasureNNReal` under
`bernoulliMarkKernel`. -/
theorem ibpRateStep_sbp_bernoulli {α β θ : ℝ} (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 ≤ θ)
    (M : ℕ) :
    ibpRateStep (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M =
      ENNReal.ofReal (θ * (Real.Gamma (1 - α) * Real.Gamma (β + α + ((M + 1 : ℕ) : ℝ) - 1) /
        Real.Gamma (β + ((M + 1 : ℕ) : ℝ)))) := by
  let f : ℕ → ℝ := fun i ↦
    Real.Gamma (1 - α) * Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ))
  have hf_nn : ∀ i ∈ Finset.Icc 1 (M + 1), 0 ≤ f i := fun i hi ↦ by
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    exact div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.Gamma_pos_of_pos (by linarith)).le
  have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
  have hsum_step : θ * ∑ i ∈ Finset.Icc 1 (M + 1), f i =
      θ * ∑ i ∈ Finset.Icc 1 M, f i + θ * f (M + 1) := by
    rw [hsplit, Finset.sum_insert hnot]; ring
  have hadd := ibpRate_succ (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M
  change _ = _ at hadd
  rw [ibpRate_sbp_bernoulli hα hβα hθ (M + 1), ibpRate_sbp_bernoulli hα hβα hθ M] at hadd
  change ENNReal.ofReal (θ * ∑ i ∈ Finset.Icc 1 (M + 1), f i) =
    ENNReal.ofReal (θ * ∑ i ∈ Finset.Icc 1 M, f i) +
      ibpRateStep (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M at hadd
  rw [hsum_step, ENNReal.ofReal_add (mul_nonneg hθ (Finset.sum_nonneg fun i hi ↦ hf_nn i (by
      simp only [Finset.mem_Icc] at hi ⊢; omega)))
      (mul_nonneg hθ (hf_nn (M + 1) (by simp)))] at hadd
  exact (WithTop.add_left_cancel ENNReal.ofReal_ne_top hadd).symm

/-- Non-degeneracy and finiteness of `ibpRateStep (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel`
for all `M : ℕ` (including `M = 0`) when `α < 1`, `0 < β + α`, and `0 < θ`. -/
theorem ibpRateStep_sbp_bernoulli_pos_lt_top {α β θ : ℝ} (hα : α < 1) (hβα : 0 < β + α)
    (hθ : 0 < θ) (M : ℕ) :
    ibpRateStep (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M ≠ 0 ∧
      ibpRateStep (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M < ∞ := by
  rw [ibpRateStep_sbp_bernoulli hα hβα hθ.le M]
  refine ⟨ENNReal.ofReal_ne_zero_iff.mpr ?_, ENNReal.ofReal_lt_top⟩
  have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  exact mul_pos hθ (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))

private lemma integral_one_sub_one_sub_pow_mul_sbpLevyDensity_pos_bh {α β θ : ℝ} (hα : α < 1)
    (hβα : 0 < β + α) (hθ : 0 < θ) {M : ℕ} (hM : 1 ≤ M) :
    0 < ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * sbpLevyDensity α β θ p := by
  rw [integral_one_sub_one_sub_pow_mul_sbpLevyDensity_eq_sum_beta M hα hβα]
  refine mul_pos hθ (Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩)
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  rw [ProbabilityTheory.beta]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/-- **Corollary 3.8 (``)**: joint zero-truncated Bernoulli mark law
under `sbpLevyMeasureNNReal α β θ` equals the `ℝ≥0`-cast pushforward of
`bernoulliJointTruncMeasure (sbpLevyDensity α β θ) M`. -/
theorem jointTruncMarkMeasure_sbp_bernoulli_eq {α β θ : ℝ} (hα : α < 1) (hβα : 0 < β + α)
    (hθ : 0 < θ) {M : ℕ} (hM : 1 ≤ M) :
    jointTruncMarkMeasure (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M =
      (bernoulliJointTruncMeasure (sbpLevyDensity α β θ) M).map (fun a i ↦ (a i : ℝ≥0)) := by
  rw [sbpLevyMeasureNNReal_def]
  exact jointTruncMarkMeasure_bernoulliMarkKernel (measurable_sbpLevyDensity α β θ)
    (fun p hp ↦ sbpLevyDensity_of_notMem α β θ hp) (fun p _ ↦ sbpLevyDensity_nonneg hθ.le p)
    (fun m hm ↦ integrableOn_pow_mul_one_sub_pow_mul_sbpLevyDensity hα hβα
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2)
    (integral_one_sub_one_sub_pow_mul_sbpLevyDensity_pos_bh hα hβα hθ hM)

/-- **Corollary 3.8 (total active-customer count law, sBP case)**: pushing
`jointTruncMarkMeasure (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M` forward by `∑ i, x i`
assigns the explicit Gamma-weighted Binomial probability to `{(m : ℝ≥0)}`. -/
theorem map_sum_jointTruncMarkMeasure_sbp_bernoulli_singleton {α β θ : ℝ} (hα : α < 1)
    (hβα : 0 < β + α) (hθ : 0 < θ) {M m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    (jointTruncMarkMeasure (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M).map
        (fun x ↦ ∑ i, x i) {(m : ℝ≥0)} =
      ENNReal.ofReal ((M.choose m : ℝ) *
        ((Real.Gamma ((m : ℝ) - α) * Real.Gamma ((M : ℝ) - (m : ℝ) + β + α) /
            Real.Gamma ((M : ℝ) + β)) /
          ∑ i ∈ Finset.Icc 1 M,
            Real.Gamma (1 - α) * Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ)))) := by
  have hM : 1 ≤ M := hm.trans hmM
  have hpos : 0 < ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * sbpLevyDensity α β θ p :=
    integral_one_sub_one_sub_pow_mul_sbpLevyDensity_pos_bh hα hβα hθ hM
  have hm1 : Measurable (fun a : Fin M → ℕ ↦ fun i ↦ (a i : ℝ≥0)) := .of_discrete
  have hm2 : Measurable (fun x : Fin M → ℝ≥0 ↦ ∑ i, x i) := by fun_prop
  have hpre : (fun a : Fin M → ℕ ↦ ∑ i, (a i : ℝ≥0)) ⁻¹' {(m : ℝ≥0)} =
      (fun a : Fin M → ℕ ↦ ∑ i, a i) ⁻¹' {m} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff]
    rw [← Nat.cast_sum, Nat.cast_inj]
  rw [jointTruncMarkMeasure_sbp_bernoulli_eq hα hβα hθ hM, Measure.map_map hm2 hm1,
    Measure.map_apply (hm2.comp hm1) (measurableSet_singleton _),
    show ((fun x : Fin M → ℝ≥0 ↦ ∑ i, x i) ∘ fun a i ↦ (a i : ℝ≥0)) ⁻¹' {(m : ℝ≥0)} =
      (fun a : Fin M → ℕ ↦ ∑ i, a i) ⁻¹' {m} from hpre,
    ← Measure.map_apply .of_discrete (measurableSet_singleton m),
    map_sum_bernoulliJointTruncMeasure_singleton hm (fun p _ ↦ sbpLevyDensity_nonneg hθ.le p) hpos,
    bernoulliJointTruncWeight_sbp hα hβα hθ.ne' hm hmM]

/-- **Corollary 3.8 (total active-customer count law, Beta-process case)**: for `α = 0, β = 1`,
pushing `jointTruncMarkMeasure` forward by `∑ i, x i` assigns probability
`m⁻¹ / ∑ i ∈ Icc 1 M, i⁻¹` to `{(m : ℝ≥0)}`. -/
theorem map_sum_jointTruncMarkMeasure_bp_bernoulli_singleton {θ : ℝ} (hθ : 0 < θ) {M m : ℕ}
    (hm : 1 ≤ m) (hmM : m ≤ M) :
    (jointTruncMarkMeasure (sbpLevyMeasureNNReal 0 1 θ) bernoulliMarkKernel M).map
        (fun x ↦ ∑ i, x i) {(m : ℝ≥0)} =
      ENNReal.ofReal ((m : ℝ)⁻¹ / ∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹) := by
  have hM : 1 ≤ M := hm.trans hmM
  have hden : sbpLevyDensity 0 1 θ = bpLevyDensity θ := funext (sbpLevyDensity_zero_one θ)
  have hpos : 0 < ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * bpLevyDensity θ p := by
    rw [integral_one_sub_one_sub_pow_mul_bpLevyDensity]
    exact mul_pos hθ (Finset.sum_pos (fun i hi ↦ by
      have hi1 : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      exact inv_pos.mpr hi1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩)
  have hm1 : Measurable (fun a : Fin M → ℕ ↦ fun i ↦ (a i : ℝ≥0)) := .of_discrete
  have hm2 : Measurable (fun x : Fin M → ℝ≥0 ↦ ∑ i, x i) := by fun_prop
  have hpre : (fun a : Fin M → ℕ ↦ ∑ i, (a i : ℝ≥0)) ⁻¹' {(m : ℝ≥0)} =
      (fun a : Fin M → ℕ ↦ ∑ i, a i) ⁻¹' {m} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff]
    rw [← Nat.cast_sum, Nat.cast_inj]
  rw [jointTruncMarkMeasure_sbp_bernoulli_eq zero_lt_one (by norm_num) hθ hM,
    Measure.map_map hm2 hm1, Measure.map_apply (hm2.comp hm1) (measurableSet_singleton _),
    show ((fun x : Fin M → ℝ≥0 ↦ ∑ i, x i) ∘ fun a i ↦ (a i : ℝ≥0)) ⁻¹' {(m : ℝ≥0)} =
      (fun a : Fin M → ℕ ↦ ∑ i, a i) ⁻¹' {m} from hpre,
    ← Measure.map_apply .of_discrete (measurableSet_singleton m), hden,
    map_sum_bernoulliJointTruncMeasure_singleton hm
      (fun p _ ↦ by rw [← hden]; exact sbpLevyDensity_nonneg hθ.le p) hpos,
    choose_mul_bernoulliJointTruncWeight_bp hθ.ne' hm hmM]

/-- **Corollary 3.8 (multivariate Hypergeometric conditioning on `Fin M → ℕ`)**: conditioning
`bernoulliJointTruncMeasure (sbpLevyDensity α β θ) M` on `{a | ∑ i, a i = m}` gives
`multivariateHypergeometricMeasure (fun _ : Fin M ↦ 1) m`. -/
theorem cond_bernoulliJointTruncMeasure_sbp_eq_multivariateHypergeometric {α β θ : ℝ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 < θ) {M m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    cond (bernoulliJointTruncMeasure (sbpLevyDensity α β θ) M) {a : Fin M → ℕ | ∑ i, a i = m} =
      multivariateHypergeometricMeasure (fun _ : Fin M ↦ 1) m := by
  have hM : 1 ≤ M := hm.trans hmM
  have hpos_denom : 0 < ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * sbpLevyDensity α β θ p :=
    integral_one_sub_one_sub_pow_mul_sbpLevyDensity_pos_bh hα hβα hθ hM
  have hpos_wt : 0 < bernoulliJointTruncWeight (sbpLevyDensity α β θ) M m := by
    rw [bernoulliJointTruncWeight_sbp hα hβα hθ.ne' hm hmM]
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmMR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
    have hnum : 0 < Real.Gamma ((m : ℝ) - α) * Real.Gamma ((M : ℝ) - (m : ℝ) + β + α) /
        Real.Gamma ((M : ℝ) + β) :=
      div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
    have hden : 0 < ∑ i ∈ Finset.Icc 1 M, Real.Gamma (1 - α) *
        Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ)) := by
      refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
    exact div_pos hnum hden
  exact cond_bernoulliJointTruncMeasure_eq_multivariateHypergeometric hm hmM
    (fun p _ ↦ sbpLevyDensity_nonneg hθ.le p) hpos_denom hpos_wt

/-- **Corollary 3.8 (multivariate Hypergeometric conditioning on `Fin M → ℝ≥0`)**: conditioning
`jointTruncMarkMeasure (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M` on
`{x | ∑ i, x i = (m : ℝ≥0)}` yields the `ℝ≥0`-cast pushforward of
`multivariateHypergeometricMeasure (fun _ : Fin M ↦ 1) m`. -/
theorem cond_jointTruncMarkMeasure_sbp_bernoulli_eq_multivariateHypergeometric {α β θ : ℝ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 < θ) {M m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    cond (jointTruncMarkMeasure (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M)
        {x : Fin M → ℝ≥0 | ∑ i, x i = (m : ℝ≥0)} =
      (multivariateHypergeometricMeasure (fun _ : Fin M ↦ 1) m).map (fun a i ↦ (a i : ℝ≥0)) := by
  have hM : 1 ≤ M := hm.trans hmM
  let castVec : (Fin M → ℕ) → (Fin M → ℝ≥0) := fun a i ↦ (a i : ℝ≥0)
  let E_nat : Set (Fin M → ℕ) := {a | ∑ i, a i = m}
  let E_nn : Set (Fin M → ℝ≥0) := {x | ∑ i, x i = (m : ℝ≥0)}
  have hm_Enn : MeasurableSet E_nn :=
    (by fun_prop : Measurable fun x : Fin M → ℝ≥0 ↦ ∑ i, x i) (measurableSet_singleton (m : ℝ≥0))
  have hpre : castVec ⁻¹' E_nn = E_nat := by
    ext a
    simp only [mem_preimage, E_nn, E_nat, mem_ofPred_eq, castVec]
    rw [← Nat.cast_sum, Nat.cast_inj]
  rw [jointTruncMarkMeasure_sbp_bernoulli_eq hα hβα hθ hM,
    ← cond_bernoulliJointTruncMeasure_sbp_eq_multivariateHypergeometric hα hβα hθ hm hmM]
  ext A hA
  rw [cond_apply hm_Enn, Measure.map_apply .of_discrete hA,
    cond_apply .of_discrete, Measure.map_apply .of_discrete hm_Enn,
    Measure.map_apply .of_discrete (hm_Enn.inter hA), hpre, Set.preimage_inter, hpre]

/-! ### Section 2: Corollary 3.9 (``) -/

/-- The sum of active inclusion rates across `J ≥ 1` stable-Beta Bernoulli groups is nonzero. -/
theorem sum_ibpRate_sbp_bernoulli_ne_zero {J : ℕ} [NeZero J] {α_j β_j θ_j : Fin J → ℝ}
    (hα_j : ∀ j, α_j j < 1) (hβα_j : ∀ j, 0 < β_j j + α_j j) (hθ_j : ∀ j, 0 < θ_j j)
    {M : Fin J → ℕ} (hM : ∀ j, 1 ≤ M j) :
    ∑ j : Fin J,
      (ibpRate (sbpLevyMeasureNNReal (α_j j) (β_j j) (θ_j j))
        bernoulliMarkKernel (M j)).toNNReal ≠ 0 := by
  have h0 := ibpRate_sbp_bernoulli_pos_lt_top (hα_j 0) (hβα_j 0) (hθ_j 0) (hM 0)
  have hnn0 : 0 < (ibpRate (sbpLevyMeasureNNReal (α_j 0) (β_j 0) (θ_j 0))
      bernoulliMarkKernel (M 0)).toNNReal :=
    pos_iff_ne_zero.mpr (ENNReal.toNNReal_ne_zero.mpr ⟨h0.1, h0.2.ne⟩)
  exact (Finset.sum_pos' (fun _ _ ↦ zero_le) ⟨0, Finset.mem_univ 0, hnn0⟩).ne'

/-- **Corollary 3.9 (``)**: GG--sBP Bernoulli marginal ECPF measure identity
combining `marginalSlabHIBP_sum_perm_eq_ecpf`, `marginalSlabHIBP_coeff_ggLevyDensity` (with
repaired `(κ + ζ) ^ (r * α - N)`), and
`unnormalizedMarkLikelihood_sbpLevyMeasureNNReal_bernoulliMarkKernel`. -/
theorem marginalSlabHIBP_gg_sbp_bernoulli_eq_ecpf_delta {X : Type*} [MeasurableSpace X]
    {J r : ℕ} [NeZero J] (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    {α ζ θ₀ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ) (hζ_pos : α ≤ 0 → 0 < ζ) (hθ₀ : 0 < θ₀)
    {α_j β_j θ_j : Fin J → ℝ} (hα_j : ∀ j, α_j j < 1) (hβα_j : ∀ j, 0 < β_j j + α_j j)
    (hθ_j : ∀ j, 0 < θ_j j) (M : Fin J → ℕ) (hM : ∀ j, 1 ≤ M j) (n : Fin J → Fin r → ℕ)
    (hcounts : ∀ k, 1 ≤ ∑ j, n j k)
    {a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℕ}
    (hbin : ∀ j k l i, a j k l i ≤ 1) (ha : ∀ j k l, 1 ≤ ∑ i, a j k l i) :
    let ν : Fin J → Measure ℝ≥0 := fun j ↦ sbpLevyMeasureNNReal (α_j j) (β_j j) (θ_j j)
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) bernoulliMarkKernel (M j)).toNNReal
    let κ : ℝ := ∑ j, (ψ j : ℝ)
    let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (γ₀ * (θ₀ * ggLaplaceExponent α ζ κ)).toNNReal
    let N : ℕ := ∑ k, ∑ j, n j k
    let d : Fin J → ℕ := fun j ↦ ∑ k, n j k
    let aNN : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0 :=
      fun j k l i ↦ (a j k l i : ℝ≥0)
    (∑ σ : Equiv.Perm (Fin r),
      (poissonMeasure rate {r} *
        (∏ k : Fin r,
          mtpMultivariateMeasure (ggLevyDensity α ζ θ₀) ψ
            (normalizedSimplex ψ (sum_ibpRate_sbp_bernoulli_ne_zero hα_j hβα_j hθ_j hM))
            {fun j ↦ n j (σ k)}) *
        subclusterMarkLikelihood ν (fun _ ↦ bernoulliMarkKernel) M
          (fun j k ↦ n j (σ k)) (fun j k ↦ aNN j (σ k))) •
        (Measure.pi fun _ : Fin r ↦ G0_bar).map (fun Y k ↦ Y (σ k))) =
      ENNReal.ofReal
        ((∏ j : Fin J, (θ_j j) ^ (d j) *
          ∏ k : Fin r, ∏ l : Fin (n j k),
            Real.Gamma (((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) - α_j j) *
              Real.Gamma ((M j : ℝ) - ((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) +
                α_j j + β_j j) /
              Real.Gamma ((M j : ℝ) + β_j j)) *
          ((Real.exp (-θ₀ * γ₀ * ggLaplaceExponent α ζ κ) * θ₀ ^ r * γ₀ ^ r *
            (κ + ζ) ^ ((r : ℝ) * α - (N : ℝ)) *
            ∏ k : Fin r, Real.Gamma ((∑ j, n j k : ℕ) - α) / Real.Gamma (1 - α)) /
            ∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ))) •
        Measure.pi (fun _ : Fin r ↦ G0_bar) := by
  intro ν ψ κ γ₀ G0_bar rate N d aNN
  have hψ_ne : ∑ j, ψ j ≠ 0 := sum_ibpRate_sbp_bernoulli_ne_zero hα_j hβα_j hθ_j hM
  have hψ : ∀ j, ibpRate (ν j) bernoulliMarkKernel (M j) ≠ 0 ∧
      ibpRate (ν j) bernoulliMarkKernel (M j) < ∞ :=
    fun j ↦ ibpRate_sbp_bernoulli_pos_lt_top (hα_j j) (hβα_j j) (hθ_j j) (hM j)
  have hκ_pos : 0 < κ := by dsimp only [κ]; exact_mod_cast pos_iff_ne_zero.mpr hψ_ne
  have hint_mom : ∀ k, IntegrableOn (fun x ↦
      x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * ggLevyDensity α ζ θ₀ x) (Ioi 0) :=
    fun k ↦ integrableOn_pow_exp_mul_ggLevyDensity hα (hcounts k)
      (add_pos_of_pos_of_nonneg hκ_pos hζ)
  have hint_lap : ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * ggLevyDensity α ζ θ₀ x =
      θ₀ * ggLaplaceExponent α ζ κ :=
    integral_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos hκ_pos.le
  have hpos : 0 < ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * ggLevyDensity α ζ θ₀ x := by
    rw [hint_lap]
    exact mul_pos hθ₀ (ggLaplaceExponent_pos_val hζ hζ_pos hκ_pos)
  have ha_act : ∀ j k l, aNN j k l ∈ activeMarkEvent (M j) := fun j k l ↦ by
    obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_one (ha j k l))
    exact mem_activeMarkEvent_iff.mpr ⟨i, Nat.cast_ne_zero.mpr hi.ne'⟩
  have hsum := marginalSlabHIBP_sum_perm_eq_ecpf G₀ hG₀ ν (fun _ ↦ bernoulliMarkKernel) M n
    hcounts aNN (measurable_ggLevyDensity α ζ θ₀) (fun _ _ ↦ ggLevyDensity_nonneg hα hθ₀.le _)
    ψ hψ_ne hint_mom hpos
  dsimp only at hsum
  rw [hint_lap] at hsum
  have hcoeff := marginalSlabHIBP_coeff_ggLevyDensity ν (fun _ ↦ bernoulliMarkKernel) M n hcounts
    aNN ha_act hψ hψ_ne (θ₀ := θ₀) hα hζ hζ_pos γ₀
  dsimp only at hcoeff
  have hunk := unnormalizedMarkLikelihood_sbpLevyMeasureNNReal_bernoulliMarkKernel hα_j hβα_j
    (fun j ↦ (hθ_j j).le) M n hbin ha
  dsimp only at hunk
  dsimp only [ν, ψ, κ, γ₀, G0_bar, rate, N, d, aNN] at hsum hcoeff hunk ⊢
  rw [hsum, hcoeff, hunk, ← ENNReal.ofReal_mul]
  refine Finset.prod_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (hθ_j j).le _)
    (Finset.prod_nonneg fun k _ ↦ Finset.prod_nonneg fun l _ ↦ ?_)
  have hm1 : (1 : ℝ) ≤ ((∑ i, a j k l i : ℕ) : ℝ) := by exact_mod_cast ha j k l
  have hmM : ((∑ i, a j k l i : ℕ) : ℝ) ≤ (M j : ℝ) := by
    exact_mod_cast ((Finset.sum_le_sum fun i _ ↦ hbin j k l i).trans_eq (by simp) :
      ∑ i : Fin (M j), a j k l i ≤ M j)
  have hG1 := Real.Gamma_pos_of_pos (by linarith [hα_j j] :
    0 < ((∑ i, a j k l i : ℕ) : ℝ) - α_j j)
  have hG2 := Real.Gamma_pos_of_pos (by linarith [hβα_j j] :
    0 < (M j : ℝ) - ((∑ i, a j k l i : ℕ) : ℝ) + α_j j + β_j j)
  have hG3 := Real.Gamma_pos_of_pos (by linarith [hα_j j, hβα_j j] : 0 < (M j : ℝ) + β_j j)
  positivity

/-! ### Section 3: Corollary 3.10 (``, `(3.32)`) -/

/-- **Corollary 3.10 (``)**: for any Bernoulli Lévy measure supported on
`[0, 1]`, every univariate zero-truncated mark collapses to `Measure.dirac 1`, simplifying
`hatZPredictiveLaw` to the direct Poisson-plus-observed random measure without auxiliary mark
arrays. -/
theorem hatZPredictiveLaw_bernoulli_eq {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (κ : ℝ≥0) (ν_j : Measure ℝ≥0) [SigmaFinite ν_j] (M_j : ℕ)
    (hsupp : ν_j (Ioi (1 : ℝ≥0)) = 0)
    (hstep0 : ibpRateStep ν_j bernoulliMarkKernel M_j ≠ 0)
    (hsteptop : ibpRateStep ν_j bernoulliMarkKernel M_j < ∞)
    (hmtp_post0 : mtpTotalRate (tiltedLevyMeasure τ₀ κ)
      (ibpRateStep ν_j bernoulliMarkKernel M_j).toNNReal ≠ 0)
    (counts : Fin r → ℕ) (Y : Fin r → X)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))] :
    let γ : ℝ≥0 := (ibpRateStep ν_j bernoulliMarkKernel M_j).toNNReal
    let τ_post : Measure ℝ≥0 := tiltedLevyMeasure τ₀ κ
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ_post γ).toNNReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    hatZPredictiveLaw G₀ τ₀ κ ν_j bernoulliMarkKernel M_j counts Y =
      (((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))).prod
        (Measure.pi fun k : Fin r ↦
          (baseJumpPosteriorMeasure τ₀ κ (counts k)).bind
            (fun L ↦ poissonMeasure (γ * L)))).map
        (fun q ↦
          (∑ k ∈ Finset.range q.1.1, (q.1.2.2 k : ℝ≥0∞) • Measure.dirac (q.1.2.1 k)) +
          (∑ k : Fin r, (q.2 k : ℝ≥0∞) • Measure.dirac (Y k))) := by
  intro γ τ_post φ G0_bar
  have huniv : univariateTruncMarkMeasure ν_j bernoulliMarkKernel M_j = Measure.dirac 1 :=
    univariateTruncMarkMeasure_bernoulliMarkKernel hsupp (pos_iff_ne_zero.mpr hstep0) hsteptop
  have hm_pois : Measurable fun L : ℝ≥0 ↦ poissonMeasure (γ * L) :=
    TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul measurable_id)
  let P_new := (poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
    (Measure.infinitePi fun _ : ℕ ↦
      (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))
  let P_obs : Measure (Fin r → ℕ) := Measure.pi fun k : Fin r ↦
    (baseJumpPosteriorMeasure τ₀ κ (counts k)).bind (fun L ↦ poissonMeasure (γ * L))
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  have hmtptop : mtpTotalRate τ_post γ < ∞ := mtpTotalRate_tiltedLevyMeasure_lt_top τ₀ hτ₀ κ γ
  let _ : IsProbabilityMeasure (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)) :=
    isProbabilityMeasure_mtpMeasureNNReal (by simpa using hmtp_post0) (by simpa using hmtptop)
  let _ : IsProbabilityMeasure ((mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (· 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
      inferInstance
  let _ (k : Fin r) : IsProbabilityMeasure
      ((baseJumpPosteriorMeasure τ₀ κ (counts k)).bind (fun L ↦ poissonMeasure (γ * L))) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hm_pois.aemeasurable]; simp⟩
  let _ : IsProbabilityMeasure P_new := inferInstance
  let _ : IsProbabilityMeasure P_obs := inferInstance
  have hpi : (Measure.infinitePi fun _ : ℕ ↦
      Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν_j bernoulliMarkKernel M_j) =
      Measure.dirac (fun _ _ : ℕ ↦ (1 : ℝ≥0)) := by
    simp_rw [huniv, Measure.infinitePi_dirac]
  let g_id : ((ℕ × ((ℕ → X) × (ℕ → ℕ))) × (Fin r → ℕ)) →
      ((ℕ × ((ℕ → X) × (ℕ → ℕ))) × ((Fin r → ℕ) × (ℕ → ℕ → ℝ≥0))) :=
    fun q ↦ (q.1, (q.2, fun _ _ ↦ (1 : ℝ≥0)))
  have hm_g : Measurable g_id := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hprod_eq : P_new.prod (P_obs.prod (Measure.dirac (fun _ _ : ℕ ↦ (1 : ℝ≥0)))) =
      (P_new.prod P_obs).map g_id := by
    rw [Measure.prod_dirac]
    have h : P_new.prod (P_obs.map (fun x ↦ (x, fun _ _ : ℕ ↦ (1 : ℝ≥0)))) =
        (P_new.prod P_obs).map g_id := by
      have h' := Measure.map_prod_map P_new P_obs measurable_id
        (measurable_id.prodMk (measurable_const (a := fun _ _ : ℕ ↦ (1 : ℝ≥0))))
      rw [Measure.map_id] at h'
      exact h'
    exact h
  let Φ : ((ℕ × ((ℕ → X) × (ℕ → ℕ))) × ((Fin r → ℕ) × (ℕ → ℕ → ℝ≥0))) → Measure X := fun q ↦
    (∑ k ∈ Finset.range q.1.1,
      (∑ l ∈ Finset.range (q.1.2.2 k), (q.2.2 (k + r) l : ℝ≥0∞)) • Measure.dirac (q.1.2.1 k)) +
    (∑ k : Fin r, (∑ l ∈ Finset.range (q.2.1 k), (q.2.2 k.val l : ℝ≥0∞)) • Measure.dirac (Y k))
  have hm_Φ : Measurable Φ :=
    (measurable_sum_range_dirac_bh (measurable_fst.comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp
        measurable_fst)))
      (fun k l ↦ (measurable_pi_apply l).comp ((measurable_pi_apply (k + r)).comp
        (measurable_snd.comp measurable_snd)))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp
        measurable_fst)))).add
    (measurable_fin_sum_range_dirac_bh
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k l ↦ (measurable_pi_apply l).comp ((measurable_pi_apply k.val).comp
        (measurable_snd.comp measurable_snd))))
  rw [hatZPredictiveLaw_eq_poisson_sum_mtp_add_obs G₀ hG₀ τ₀ hτ₀ κ ν_j bernoulliMarkKernel M_j
    hstep0 hsteptop hmtp_post0 counts Y]
  change (P_new.prod (P_obs.prod (Measure.infinitePi fun _ : ℕ ↦
    Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν_j bernoulliMarkKernel M_j))).map
      Φ = _
  rw [hpi, hprod_eq, Measure.map_map hm_Φ hm_g]
  have hcomp_Φ : Φ ∘ g_id = fun q : (ℕ × ((ℕ → X) × (ℕ → ℕ))) × (Fin r → ℕ) ↦
      (∑ k ∈ Finset.range q.1.1, (q.1.2.2 k : ℝ≥0∞) • Measure.dirac (q.1.2.1 k)) +
        (∑ k : Fin r, (q.2 k : ℝ≥0∞) • Measure.dirac (Y k)) := by
    funext q
    dsimp only [Function.comp_apply, Φ, g_id]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ENNReal.coe_one]
  rw [hcomp_Φ]

/-- **Corollary 3.10 (unseen group `Z_{J+1}^{(1)}`, Bernoulli case)**: when `ν_new` is supported
on `[0, 1]`, `posteriorUnseenPredictiveLaw` reduces to the simplified Poisson--IBP predictive law
at `M = 0`. -/
theorem posteriorUnseenPredictiveLaw_bernoulli_eq {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) (M : Fin J → ℕ)
    (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (hsupp : ν_new (Ioi (1 : ℝ≥0)) = 0)
    (hnew0 : ibpRate ν_new bernoulliMarkKernel 1 ≠ 0)
    (hnewtop : ibpRate ν_new bernoulliMarkKernel 1 < ∞)
    (hmtp_post0 : mtpTotalRate
      (tiltedLevyMeasure τ₀ (∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal))
      (ibpRate ν_new bernoulliMarkKernel 1).toNNReal ≠ 0)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
    let γ : ℝ≥0 := (ibpRate ν_new bernoulliMarkKernel 1).toNNReal
    let τ_post : Measure ℝ≥0 := tiltedLevyMeasure τ₀ κ
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ_post γ).toNNReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new bernoulliMarkKernel n Y =
      (((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))).prod
        (Measure.pi fun k : Fin r ↦
          (baseJumpPosteriorMeasure τ₀ κ (∑ l, n l k)).bind
            (fun L ↦ poissonMeasure (γ * L)))).map
        (fun q ↦
          (∑ k ∈ Finset.range q.1.1, (q.1.2.2 k : ℝ≥0∞) • Measure.dirac (q.1.2.1 k)) +
          (∑ k : Fin r, (q.2 k : ℝ≥0∞) • Measure.dirac (Y k))) := by
  intro κ γ τ_post φ G0_bar
  rw [posteriorUnseenPredictiveLaw_def]
  have hstep0 : ibpRateStep ν_new bernoulliMarkKernel 0 ≠ 0 := by rwa [ibpRateStep_zero]
  have hsteptop : ibpRateStep ν_new bernoulliMarkKernel 0 < ∞ := by rwa [ibpRateStep_zero]
  have hmtp' : mtpTotalRate τ_post (ibpRateStep ν_new bernoulliMarkKernel 0).toNNReal ≠ 0 := by
    rwa [ibpRateStep_zero]
  simpa only [ibpRateStep_zero] using hatZPredictiveLaw_bernoulli_eq G₀ hG₀ τ₀ hτ₀ κ ν_new 0
    hsupp hstep0 hsteptop hmtp' (fun k ↦ ∑ l, n l k) Y

/-- **Corollary 3.10 (GG--Bernoulli `hatZPredictiveLaw`)**: specializing
`hatZPredictiveLaw_bernoulli_eq` to `B₀ ~ GG(α, ζ; θ₀ G₀)` substitutes `ggMtpPMF` via
`gg_hatZ_mtp_singleton` and `negativeBinomialMeasure` via `gg_hatZ_Ntilde_eq_negativeBinomial`. -/
theorem hatZPredictiveLaw_gg_bernoulli_eq {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    {α ζ θ₀ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ) (hζ_pos : α ≤ 0 → 0 < ζ) (hθ₀ : 0 < θ₀)
    {κ : ℝ≥0} (hκ : 0 < κ) (ν_j : Measure ℝ≥0) [SigmaFinite ν_j] (M_j : ℕ)
    (hsupp : ν_j (Ioi (1 : ℝ≥0)) = 0)
    (hstep0 : ibpRateStep ν_j bernoulliMarkKernel M_j ≠ 0)
    (hsteptop : ibpRateStep ν_j bernoulliMarkKernel M_j < ∞)
    (counts : Fin r → ℕ) (hcounts : ∀ k, 1 ≤ counts k) (Y : Fin r → X) :
    let γ : ℝ≥0 := (ibpRateStep ν_j bernoulliMarkKernel M_j).toNNReal
    let φ : ℝ≥0 := (G₀ Set.univ *
      ENNReal.ofReal (θ₀ * ggLaplaceExponent α (ζ + (κ : ℝ)) (γ : ℝ))).toNNReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    (hatZPredictiveLaw G₀ (ggLevyMeasureNNReal α ζ θ₀) κ ν_j bernoulliMarkKernel M_j counts Y =
      (((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦
            mtpUnivariateMeasure (ggLevyDensity α (ζ + (κ : ℝ)) θ₀) (γ : ℝ)))).prod
        (Measure.pi fun k : Fin r ↦
          negativeBinomialMeasure ((counts k : ℝ) - α)
            ((ζ + (κ : ℝ)) / (ζ + (κ : ℝ) + (γ : ℝ))))).map
        (fun q ↦
          (∑ k ∈ Finset.range q.1.1, (q.1.2.2 k : ℝ≥0∞) • Measure.dirac (q.1.2.1 k)) +
          (∑ k : Fin r, (q.2 k : ℝ≥0∞) • Measure.dirac (Y k)))) ∧
    (∀ m : ℕ, mtpUnivariateMeasure (ggLevyDensity α (ζ + (κ : ℝ)) θ₀) (γ : ℝ) {m} =
      ENNReal.ofReal (ggMtpPMF α (ζ + (κ : ℝ)) (γ : ℝ) m)) := by
  intro γ φ G0_bar
  have hγ : 0 < γ := pos_iff_ne_zero.mpr (ENNReal.toNNReal_ne_zero.mpr ⟨hstep0, hsteptop.ne⟩)
  have hγR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hκR : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hζκ : 0 ≤ ζ + (κ : ℝ) := add_nonneg hζ κ.coe_nonneg
  have hζκ_pos : α ≤ 0 → 0 < ζ + (κ : ℝ) := fun h ↦ add_pos_of_pos_of_nonneg (hζ_pos h) κ.coe_nonneg
  have hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞))
      ∂ggLevyMeasureNNReal α ζ θ₀ < ∞ := by
    have h1 := lintegral_one_sub_expNeg_ggLevyMeasureNNReal hα hζ hζ_pos hθ₀.le 1
    simp only [ENNReal.coe_one, mul_one] at h1
    rw [h1]; exact ENNReal.ofReal_lt_top
  have hmtp_post : mtpTotalRate (tiltedLevyMeasure (ggLevyMeasureNNReal α ζ θ₀) κ) γ =
      ENNReal.ofReal (θ₀ * ggLaplaceExponent α (ζ + (κ : ℝ)) (γ : ℝ)) :=
    gg_tildePsi0_eq hα hζ hζ_pos hθ₀.le κ γ
  have hmtp_post0 : mtpTotalRate (tiltedLevyMeasure (ggLevyMeasureNNReal α ζ θ₀) κ) γ ≠ 0 := by
    rw [hmtp_post, ENNReal.ofReal_ne_zero_iff]
    exact mul_pos hθ₀ (ggLaplaceExponent_pos_val hζκ hζκ_pos hγR)
  have hprob (k : Fin r) : IsProbabilityMeasure
      (baseJumpPosteriorMeasure (ggLevyMeasureNNReal α ζ θ₀) κ (counts k)) := by
    refine isProbabilityMeasure_baseJumpPosteriorMeasure ?_ ?_
    · rw [baseJumpMoment_ggLevyMeasureNNReal hα hθ₀.le κ (hcounts k) (by linarith),
        ENNReal.ofReal_ne_zero_iff]
      have hck : (1 : ℝ) ≤ (counts k : ℝ) := by exact_mod_cast hcounts k
      exact mul_pos (mul_pos (div_pos hθ₀ (Real.Gamma_pos_of_pos (by linarith)))
        (Real.rpow_pos_of_pos (by linarith) _)) (Real.Gamma_pos_of_pos (by linarith))
    · rw [baseJumpMoment_ggLevyMeasureNNReal hα hθ₀.le κ (hcounts k) (by linarith)]
      exact ENNReal.ofReal_lt_top
  have hbase := hatZPredictiveLaw_bernoulli_eq G₀ hG₀ (ggLevyMeasureNNReal α ζ θ₀) hτ₀ κ ν_j M_j
    hsupp hstep0 hsteptop hmtp_post0 counts Y
  dsimp only at hbase
  rw [hmtp_post, gg_hatZ_mtp_eq_mtpUnivariateMeasure hα hζ hζ_pos hθ₀ κ hγ] at hbase
  have hnb : (fun k : Fin r ↦
      (baseJumpPosteriorMeasure (ggLevyMeasureNNReal α ζ θ₀) κ (counts k)).bind
        (fun L ↦ poissonMeasure (γ * L))) =
      fun k : Fin r ↦ negativeBinomialMeasure ((counts k : ℝ) - α)
        ((ζ + (κ : ℝ)) / (ζ + (κ : ℝ) + (γ : ℝ))) :=
    funext fun k ↦ gg_hatZ_Ntilde_eq_negativeBinomial hα hκ hζ hθ₀ γ (hcounts k)
  rw [hnb] at hbase
  refine ⟨hbase, fun m ↦ ?_⟩
  rw [← gg_hatZ_mtp_eq_mtpUnivariateMeasure hα hζ hζ_pos hθ₀ κ hγ]
  exact gg_hatZ_mtp_singleton hα hζ hζ_pos hθ₀ κ hγ m

private lemma hatZ_bind_congr_sbp_bh {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (κ : ℝ≥0)
    {ν₀ ν₁ : Measure ℝ≥0} [s₀ : SigmaFinite ν₀] [s₁ : SigmaFinite ν₁] (hν : ν₀ = ν₁)
    {G₀' G₁ : Kernel ℝ≥0 ℝ≥0} [k₀ : IsMarkovKernel G₀'] [k₁ : IsMarkovKernel G₁] (hG : G₀' = G₁)
    (M₀ : ℕ) (counts m : Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ k : Fin r, Fin (m k) → Fin M₀ → ℝ≥0) :
    (hatZPredictiveLaw G₀ τ₀ κ ν₀ G₀' M₀ counts Y).prod
        (Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (m k) ↦
          (groupJumpPosteriorKernel ν₀ G₀' M₀ (a k l)).bind G₀') =
      (hatZPredictiveLaw G₀ τ₀ κ ν₁ G₁ M₀ counts Y).prod
        (Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (m k) ↦
          (groupJumpPosteriorKernel ν₁ G₁ M₀ (a k l)).bind G₁) := by
  subst hν; subst hG
  have hs : s₀ = s₁ := Subsingleton.elim _ _
  have hk : k₀ = k₁ := Subsingleton.elim _ _
  subst hs; subst hk; rfl

/-- **Corollary 3.10 (full group predictive law, sBP--Bernoulli case)**: specializing
`posteriorGroupPredictiveLaw` to `ν j₀ = sbpLevyMeasureNNReal α₀ β₀ θ₀` and
`G j₀ = bernoulliMarkKernel` substitutes `hatZPredictiveLaw_bernoulli_eq` and resolves each
observed factor via `bind_groupJumpPosteriorKernel_sbp_bernoulliMarkKernel_singletons` and
`bind_map_toNNReal_betaMeasure_bernoulliMarkKernel`. -/
theorem posteriorGroupPredictiveLaw_sbp_bernoulli_eq {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (j₀ : Fin J)
    {α₀ β₀ θ₀ : ℝ} (hα₀ : α₀ < 1) (hβα₀ : 0 < β₀ + α₀) (hθ₀ : 0 < θ₀)
    (hν0 : ν j₀ = sbpLevyMeasureNNReal α₀ β₀ θ₀) (hG0 : G j₀ = bernoulliMarkKernel)
    (hmtp_post0 : mtpTotalRate
      (tiltedLevyMeasure τ₀ (∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal))
      (ibpRateStep (sbpLevyMeasureNNReal α₀ β₀ θ₀) bernoulliMarkKernel (M j₀)).toNNReal ≠ 0)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    {a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℕ}
    (hbin : ∀ k l i, a j₀ k l i ≤ 1) (ha : ∀ k l, 1 ≤ ∑ i, a j₀ k l i)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
    let γ : ℝ≥0 :=
      (ibpRateStep (sbpLevyMeasureNNReal α₀ β₀ θ₀) bernoulliMarkKernel (M j₀)).toNNReal
    let τ_post : Measure ℝ≥0 := tiltedLevyMeasure τ₀ κ
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ_post γ).toNNReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let counts : Fin r → ℕ := fun k ↦ ∑ l : Fin J, n l k
    let aNN : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0 :=
      fun j k l i ↦ (a j k l i : ℝ≥0)
    (posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n Y aNN =
      (((((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))).prod
        (Measure.pi fun k : Fin r ↦
          (baseJumpPosteriorMeasure τ₀ κ (counts k)).bind
            (fun L ↦ poissonMeasure (γ * L)))).map
        (fun q ↦
          (∑ k ∈ Finset.range q.1.1, (q.1.2.2 k : ℝ≥0∞) • Measure.dirac (q.1.2.1 k)) +
          (∑ k : Fin r, (q.2 k : ℝ≥0∞) • Measure.dirac (Y k)))).prod
        (Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j₀ k) ↦
          ENNReal.ofReal (((M j₀ : ℝ) - ((∑ i, a j₀ k l i : ℕ) : ℝ) + α₀ + β₀) /
              ((M j₀ : ℝ) + β₀)) • Measure.dirac (0 : ℝ≥0) +
            ENNReal.ofReal ((((∑ i, a j₀ k l i : ℕ) : ℝ) - α₀) /
              ((M j₀ : ℝ) + β₀)) • Measure.dirac (1 : ℝ≥0))).map
        (fun q ↦ q.1 + ∑ k : Fin r,
          (∑ l : Fin (n j₀ k), (q.2 k l : ℝ≥0∞)) • Measure.dirac (Y k))) ∧
    (∀ k l,
      ((groupJumpPosteriorKernel (sbpLevyMeasureNNReal α₀ β₀ θ₀) bernoulliMarkKernel (M j₀)
          (aNN j₀ k l)).bind bernoulliMarkKernel) {1} =
        ENNReal.ofReal ((((∑ i, a j₀ k l i : ℕ) : ℝ) - α₀) / ((M j₀ : ℝ) + β₀)) ∧
      ((groupJumpPosteriorKernel (sbpLevyMeasureNNReal α₀ β₀ θ₀) bernoulliMarkKernel (M j₀)
          (aNN j₀ k l)).bind bernoulliMarkKernel) {0} =
        ENNReal.ofReal (((M j₀ : ℝ) - ((∑ i, a j₀ k l i : ℕ) : ℝ) + α₀ + β₀) /
          ((M j₀ : ℝ) + β₀))) := by
  intro κ γ τ_post φ G0_bar counts aNN
  have hstep := ibpRateStep_sbp_bernoulli_pos_lt_top hα₀ hβα₀ hθ₀ (M j₀)
  have hhat := hatZPredictiveLaw_bernoulli_eq G₀ hG₀ τ₀ hτ₀ κ (sbpLevyMeasureNNReal α₀ β₀ θ₀)
    (M j₀) (sbpLevyMeasureNNReal_Ioi_one α₀ β₀ θ₀) hstep.1 hstep.2 hmtp_post0 counts Y
  have hobs (k : Fin r) (l : Fin (n j₀ k)) :
      (groupJumpPosteriorKernel (sbpLevyMeasureNNReal α₀ β₀ θ₀) bernoulliMarkKernel (M j₀)
          (aNN j₀ k l)).bind bernoulliMarkKernel =
        ENNReal.ofReal (((M j₀ : ℝ) - ((∑ i, a j₀ k l i : ℕ) : ℝ) + α₀ + β₀) /
            ((M j₀ : ℝ) + β₀)) • Measure.dirac (0 : ℝ≥0) +
          ENNReal.ofReal ((((∑ i, a j₀ k l i : ℕ) : ℝ) - α₀) /
            ((M j₀ : ℝ) + β₀)) • Measure.dirac (1 : ℝ≥0) := by
    have hm1 : (1 : ℝ) ≤ ((∑ i, a j₀ k l i : ℕ) : ℝ) := by exact_mod_cast ha k l
    have hmM : ((∑ i, a j₀ k l i : ℕ) : ℝ) ≤ (M j₀ : ℝ) := by
      exact_mod_cast ((Finset.sum_le_sum fun i _ ↦ hbin k l i).trans_eq (by simp) :
        ∑ i : Fin (M j₀), a j₀ k l i ≤ M j₀)
    rw [groupJumpPosteriorKernel_sbpLevyMeasureNNReal_bernoulliMarkKernel hα₀ hβα₀ hθ₀
      (hbin k l) (ha k l), bind_map_toNNReal_betaMeasure_bernoulliMarkKernel
      (by linarith) (by linarith)]
    congr 2 <;> ring
  refine ⟨?_, fun k l ↦
    bind_groupJumpPosteriorKernel_sbp_bernoulliMarkKernel_singletons hα₀ hβα₀ hθ₀ (hbin k l)
      (ha k l)⟩
  rw [posteriorGroupPredictiveLaw_def]
  dsimp only
  rw [hatZ_bind_congr_sbp_bh G₀ τ₀ _ hν0 hG0 (M j₀) _ _ Y (aNN j₀)]
  dsimp only at hhat
  dsimp only [κ, γ, τ_post, φ, G0_bar, counts, aNN] at hhat hobs ⊢
  rw [hhat]
  simp_rw [hobs]

/-! ### Section 4: Section 4 Equation `(4.2)` (``) -/

/-- **Section 4 Equation `(4.2)` (``)**: specializing to `0 < α < 1`, `0 ≤ ζ`
(e.g. `ζ = 1`), any probability base measure `G₀` (such as `volume.restrict (Ioo (0 : ℝ) 1)`),
and homogeneous Beta-process groups `ν j = sbpLevyMeasureNNReal 0 1 θ`
(`α_j = 0, β_j = 1, θ_j = θ`), combines `marginalSlabHIBP_sum_perm_eq_ecpf`,
`berECPF_eq_factorial_mul_ecpf`, `marginalSlabHIBP_coeff_ggLevyDensity`, and
`unnormalizedMarkLikelihood_sbpLevyMeasureNNReal_bernoulliMarkKernel`. -/
theorem section4_gg_bp_bernoulli_ecpf_eq {X : Type*} [MeasurableSpace X] {J r : ℕ} [NeZero J]
    (G₀ : Measure X) [IsProbabilityMeasure G₀] {α ζ θ₀ θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hζ : 0 ≤ ζ) (hθ₀ : 0 < θ₀) (hθ : 0 < θ) (M : Fin J → ℕ) (hM : ∀ j, 1 ≤ M j)
    (n : Fin J → Fin r → ℕ) (hcounts : ∀ k, 1 ≤ ∑ j, n j k)
    {a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℕ}
    (hbin : ∀ j k l i, a j k l i ≤ 1) (ha : ∀ j k l, 1 ≤ ∑ i, a j k l i) :
    let ν : Fin J → Measure ℝ≥0 := fun _ ↦ sbpLevyMeasureNNReal 0 1 θ
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) bernoulliMarkKernel (M j)).toNNReal
    let κ : ℝ := ∑ j, (ψ j : ℝ)
    let ψ₀ : ℝ := θ₀ * ggLaplaceExponent α ζ κ
    let counts : Fin r → ℕ := fun k ↦ ∑ j, n j k
    let d : Fin J → ℕ := fun j ↦ ∑ k, n j k
    let N : ℕ := ∑ k, counts k
    let aNN : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0 :=
      fun j k l i ↦ (a j k l i : ℝ≥0)
    let hψ_ne : ∑ j, ψ j ≠ 0 :=
      sum_ibpRate_sbp_bernoulli_ne_zero (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)
        (fun _ ↦ hθ) hM
    let lhs : Measure (Fin r → X) := ∑ σ : Equiv.Perm (Fin r),
      (poissonMeasure ψ₀.toNNReal {r} *
        (∏ k : Fin r,
          mtpMultivariateMeasure (ggLevyDensity α ζ θ₀) ψ (normalizedSimplex ψ hψ_ne)
            {fun j ↦ n j (σ k)}) *
        subclusterMarkLikelihood ν (fun _ ↦ bernoulliMarkKernel) M
          (fun j k ↦ n j (σ k)) (fun j k ↦ aNN j (σ k))) •
        (Measure.pi fun _ : Fin r ↦ G₀).map (fun Y k ↦ Y (σ k))
    (lhs =
      (subclusterMarkLikelihood ν (fun _ ↦ bernoulliMarkKernel) M n aNN *
        ENNReal.ofReal
          ((ψ₀ ^ r * Real.exp (-ψ₀) *
            (∏ k : Fin r,
              κ ^ counts k * (κ + ζ) ^ (α - (counts k : ℝ)) / ((κ + ζ) ^ α - ζ ^ α) *
                (α * Real.Gamma ((counts k : ℝ) - α) / Real.Gamma (1 - α))) *
            (∏ j : Fin J, ((ψ j : ℝ) / κ) ^ d j)) /
            ∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ))) •
        Measure.pi (fun _ : Fin r ↦ G₀)) ∧
    (lhs =
      ENNReal.ofReal
        ((∏ j : Fin J, θ ^ d j *
          ∏ k : Fin r, ∏ l : Fin (n j k),
            Real.Gamma (((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) - 0) *
              Real.Gamma ((M j : ℝ) - ((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) + 0 + 1) /
              Real.Gamma ((M j : ℝ) + 1)) *
          ((Real.exp (-ψ₀) * θ₀ ^ r * (κ + ζ) ^ ((r : ℝ) * α - (N : ℝ)) *
            ∏ k : Fin r, Real.Gamma ((counts k : ℝ) - α) / Real.Gamma (1 - α)) /
            ∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ))) •
        Measure.pi (fun _ : Fin r ↦ G₀)) := by
  intro ν ψ κ ψ₀ counts d N aNN hψ_ne lhs
  have hG₀ : G₀ Set.univ ≠ 0 := by simp
  have hG0_bar : (G₀ Set.univ)⁻¹ • G₀ = G₀ := by simp
  have hγ₀ : (G₀ Set.univ).toReal = 1 := by simp
  have hζ_pos : α ≤ 0 → 0 < ζ := fun h ↦ absurd h (not_le_of_gt hα0)
  have hψ : ∀ j, ibpRate (ν j) bernoulliMarkKernel (M j) ≠ 0 ∧
      ibpRate (ν j) bernoulliMarkKernel (M j) < ∞ :=
    fun j ↦ ibpRate_sbp_bernoulli_pos_lt_top zero_lt_one (by norm_num) hθ (hM j)
  have hκ_pos : 0 < κ := by dsimp only [κ]; exact_mod_cast pos_iff_ne_zero.mpr hψ_ne
  have hint_mom : ∀ k, IntegrableOn (fun x ↦
      x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * ggLevyDensity α ζ θ₀ x) (Ioi 0) :=
    fun k ↦ integrableOn_pow_exp_mul_ggLevyDensity hα1 (hcounts k)
      (add_pos_of_pos_of_nonneg hκ_pos hζ)
  have hint_lap : ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * ggLevyDensity α ζ θ₀ x = ψ₀ :=
    integral_one_sub_exp_mul_ggLevyDensity hα1 hζ hζ_pos hκ_pos.le
  have hpos : 0 < ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * ggLevyDensity α ζ θ₀ x := by
    rw [hint_lap]
    exact mul_pos hθ₀ (ggLaplaceExponent_pos_val hζ hζ_pos hκ_pos)
  have hsum := marginalSlabHIBP_sum_perm_eq_ecpf G₀ hG₀ ν (fun _ ↦ bernoulliMarkKernel) M n
    hcounts aNN (measurable_ggLevyDensity α ζ θ₀) (fun _ _ ↦ ggLevyDensity_nonneg hα1 hθ₀.le _)
    ψ hψ_ne hint_mom hpos
  dsimp only at hsum
  rw [hγ₀, one_mul, hint_lap, hG0_bar] at hsum
  refine ⟨?_, ?_⟩
  · have hber := berECPF_eq_factorial_mul_ecpf (θ₀ := θ₀) hcounts hα0 hα1 hζ hκ_pos
      (fun j ↦ (ψ j : ℝ)) d
    dsimp only at hber
    dsimp only [lhs]
    rw [hsum]
    congr 2
    dsimp only [N, d, counts, ψ₀]
    rw [show (((∑ k, ∑ j, n j k).factorial : ℝ) *
          (∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k) /
            ∏ k : Fin r, ((n j k).factorial : ℝ)) *
          ecpf (fun k ↦ ∑ j, n j k) 1 (ggLevyDensity α ζ θ₀) κ) =
        (((∑ k, ∑ j, n j k).factorial : ℝ) * ecpf (fun k ↦ ∑ j, n j k) 1
            (ggLevyDensity α ζ θ₀) κ *
          ∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k)) /
          ∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ) by
        rw [Finset.prod_div_distrib]; ring,
      ← hber]
  · have ha_act : ∀ j k l, aNN j k l ∈ activeMarkEvent (M j) := fun j k l ↦ by
      obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_one (ha j k l))
      exact mem_activeMarkEvent_iff.mpr ⟨i, Nat.cast_ne_zero.mpr hi.ne'⟩
    have hcoeff := marginalSlabHIBP_coeff_ggLevyDensity ν (fun _ ↦ bernoulliMarkKernel) M n hcounts
      aNN ha_act hψ hψ_ne (θ₀ := θ₀) hα1 hζ hζ_pos 1
    dsimp only at hcoeff
    have hunk := unnormalizedMarkLikelihood_sbpLevyMeasureNNReal_bernoulliMarkKernel
      (α := fun _ ↦ 0) (β := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)
      (fun _ ↦ hθ.le) M n hbin ha
    dsimp only at hunk
    dsimp only [lhs, counts, d, N, ψ₀, κ, ψ]
    rw [hsum, hcoeff, hunk, ← ENNReal.ofReal_mul]
    · simp only [one_pow, mul_one, ← neg_mul]
    · refine Finset.prod_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hθ.le _)
        (Finset.prod_nonneg fun k _ ↦ Finset.prod_nonneg fun l _ ↦ ?_)
      have hm1 : (1 : ℝ) ≤ ((∑ i, a j k l i : ℕ) : ℝ) := by exact_mod_cast ha j k l
      have hmM : ((∑ i, a j k l i : ℕ) : ℝ) ≤ (M j : ℝ) := by
        exact_mod_cast ((Finset.sum_le_sum fun i _ ↦ hbin j k l i).trans_eq (by simp) :
          ∑ i : Fin (M j), a j k l i ≤ M j)
      have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < ((∑ i, a j k l i : ℕ) : ℝ) - 0)
      have hG2 := Real.Gamma_pos_of_pos (by linarith :
        0 < (M j : ℝ) - ((∑ i, a j k l i : ℕ) : ℝ) + 0 + 1)
      have hG3 := Real.Gamma_pos_of_pos (by linarith : 0 < (M j : ℝ) + 1)
      positivity

/-! ### Section 5: Full Intended-Domain Joint Non-Vacuity Witness -/

/-- `baseJumpPosteriorMeasure (ggLevyMeasureNNReal α ζ θ₀) κ m` is a probability measure for all
`α < 1`, `0 < κ`, `0 ≤ ζ`, `0 < θ₀`, and `1 ≤ m`. -/
theorem isProbabilityMeasure_baseJumpPosteriorMeasure_gg {α ζ θ₀ : ℝ} {κ : ℝ≥0} {m : ℕ}
    (hα : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hθ₀ : 0 < θ₀) (hm : 1 ≤ m) :
    IsProbabilityMeasure (baseJumpPosteriorMeasure (ggLevyMeasureNNReal α ζ θ₀) κ m) := by
  have hκR : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine isProbabilityMeasure_baseJumpPosteriorMeasure ?_ ?_
  · rw [baseJumpMoment_ggLevyMeasureNNReal hα hθ₀.le κ hm (by linarith), ENNReal.ofReal_ne_zero_iff]
    exact mul_pos (mul_pos (div_pos hθ₀ (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos (by linarith) _)) (Real.Gamma_pos_of_pos (by linarith))
  · rw [baseJumpMoment_ggLevyMeasureNNReal hα hθ₀.le κ hm (by linarith)]
    exact ENNReal.ofReal_lt_top

/-- **Full intended-domain joint non-vacuity witness**: constructs concrete non-degenerate
GG--sBP--Bernoulli parameters (`J = 2`, `r = 2`, `M = ![2, 3]`, `G₀ = volume.restrict (Ioo 0 1)`,
`τ₀ = ggLevyMeasureNNReal (1 / 2) 1 1`, `ν j = sbpLevyMeasureNNReal (1 / 4) 1 1`,
`ν_new = sbpLevyMeasureNNReal 0 1 1`, `n = ![![1, 2], ![1, 1]]`, `Y = ![1 / 4, 3 / 4]`, `j₀ = 0`,
and explicit binary mark array `a`), proves all standing invariants simultaneously, and instantiates
all 9 multi-group coupling and predictive theorems. -/
theorem intended_domain_joint_nonvacuity_witness :
    let M : Fin 2 → ℕ := ![2, 3]
    let G₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let τ₀ : Measure ℝ≥0 := ggLevyMeasureNNReal (1 / 2 : ℝ) 1 1
    let ν : Fin 2 → Measure ℝ≥0 := fun _ ↦ sbpLevyMeasureNNReal (1 / 4 : ℝ) 1 1
    let G : Fin 2 → Kernel ℝ≥0 ℝ≥0 := fun _ ↦ bernoulliMarkKernel
    let ν_new : Measure ℝ≥0 := sbpLevyMeasureNNReal 0 1 1
    let G_new : Kernel ℝ≥0 ℝ≥0 := bernoulliMarkKernel
    let n : Fin 2 → Fin 2 → ℕ := ![![1, 2], ![1, 1]]
    let aNat : ∀ j : Fin 2, ∀ k : Fin 2, Fin (n j k) → Fin (M j) → ℕ :=
      fun _ _ l i ↦ if i.val = l.val then 1 else 0
    let a : ∀ j : Fin 2, ∀ k : Fin 2, Fin (n j k) → Fin (M j) → ℝ≥0 :=
      fun j k l i ↦ (aNat j k l i : ℝ≥0)
    let Y : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let j₀ : Fin 2 := 0
    let ψ : Fin 2 → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let γ : ℝ≥0 := (ibpRate ν_new G_new 1).toNNReal
    let τ_post : Measure ℝ≥0 := tiltedLevyMeasure τ₀ κ
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ_post γ).toNNReal
    let G0_bar : Measure ℝ := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
    let ν' : Fin 3 → Measure ℝ≥0 := Fin.snoc (α := fun _ ↦ Measure ℝ≥0) ν ν_new
    let G' : Fin 3 → Kernel ℝ≥0 ℝ≥0 := Fin.snoc (α := fun _ ↦ Kernel ℝ≥0 ℝ≥0) G G_new
    let M' : Fin 3 → ℕ := Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ)
    let _ : ∀ j, SigmaFinite (ν' j) := fun j ↦ Fin.lastCases
      (by dsimp only [ν']; rw [Fin.snoc_last]; infer_instance)
      (fun i ↦ by dsimp only [ν']; rw [Fin.snoc_castSucc]; infer_instance) j
    let _ : ∀ j, IsMarkovKernel (G' j) := fun j ↦ Fin.lastCases
      (by dsimp only [G']; rw [Fin.snoc_last]; infer_instance)
      (fun i ↦ by dsimp only [G']; rw [Fin.snoc_castSucc]; infer_instance) j
    let K_unseen := ((ibpKernel (X := ℝ) ν_new G_new 1).map (fun z ↦ z 0)).comap
      (fun ω : Measure ℝ × (ℕ × ((ℕ → ℝ) × ((ℕ → (Fin 2 → ℕ) × ℝ≥0) ×
        (∀ j : Fin 2, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦
        coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))
      measurable_coupledBaseCRM_sub
    G₀ Set.univ = 1 ∧
      (∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞) ∧
      (mtpTotalRate τ₀ κ ≠ 0 ∧ mtpTotalRate τ₀ κ < ∞) ∧
      (∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))) ∧
      mtpTotalRate (tiltedLevyMeasure τ₀ κ) (ibpRate ν_new G_new 1).toNNReal ≠ 0 ∧
      ((∀ j k l i, aNat j k l i ≤ 1) ∧ (∀ j k l, 1 ≤ ∑ i, aNat j k l i) ∧
        (∀ j k l i, a j k l i = (aNat j k l i : ℝ≥0))) ∧
      ((coupledSubclusterLaw G₀ τ₀ ν G M).map
          (fun ω ↦ (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2),
            coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2)) =
        hibpJointLaw G₀ τ₀ ν G M) ∧
      (∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
        (((coupledSubclusterLaw G₀ τ₀ ν G M).restrict
            {ω | ω.2.1 = 2 ∧ ∀ k : Fin 2, (ω.2.2.2.1 k).1 = fun j ↦ n j k}).map
            (fun ω ↦ (((fun k : Fin 2 ↦ ω.2.2.1 k), ω.2.2.2.2),
              coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)))) =
          ((poissonMeasure rate {2} * ∏ k : Fin 2, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
            ((Measure.pi fun _ : Fin 2 ↦ G0_bar).prod (coupledMarkArrayLaw ν G M))) ⊗ₘ
            ((posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)).comap Prod.fst
              measurable_fst)) ∧
      (∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
        (((coupledHierarchicalLaw G₀ τ₀ ν G M).restrict
            {q | q.1.2.1 = 2 ∧ ∀ k : Fin 2, (q.1.2.2.2.1 k).1 = fun j ↦ n j k}).map
            (fun q ↦ (((fun k : Fin 2 ↦ q.1.2.2.1 k),
                (fun j (k : Fin 2) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))),
              (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
               coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
                 q.2.1 q.2.2.1 q.2.2.2)))) =
          ((poissonMeasure rate {2} * ∏ k : Fin 2, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
            ((Measure.pi fun _ : Fin 2 ↦ G0_bar).prod
              (Measure.pi fun j : Fin 2 ↦ Measure.pi fun k : Fin 2 ↦
                Measure.pi fun _ : Fin (n j k) ↦ jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
            posteriorGroupBaseCRMKernel G₀ τ₀ ν G M n) ∧
      (∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
        (((coupledHierarchicalLaw G₀ τ₀ ν G M).restrict
            {q | q.1.2.1 = 2 ∧ ∀ k : Fin 2, (q.1.2.2.2.1 k).1 = fun j ↦ n j k}).map
            (fun q ↦ (((fun k : Fin 2 ↦ q.1.2.2.1 k),
                (fun j (k : Fin 2) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))),
              coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
                q.2.1 q.2.2.1 q.2.2.2))) =
          ((poissonMeasure rate {2} * ∏ k : Fin 2, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
            ((Measure.pi fun _ : Fin 2 ↦ G0_bar).prod
              (Measure.pi fun j : Fin 2 ↦ Measure.pi fun k : Fin 2 ↦
                Measure.pi fun _ : Fin (n j k) ↦ jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
            posteriorGroupCRMKernel G₀ τ₀ ν G M n) ∧
      (((coupledSubclusterLaw G₀ τ₀ ν G M ⊗ₘ groupPredictiveCouplingKernel ν G M j₀).map
          (fun q ↦ (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
            (coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2, q.2)))) =
        (hibpJointLaw G₀ τ₀ ν G (Function.update M j₀ (M j₀ + 1))).map
          (fun q ↦ (q.1, splitCustomerZ M j₀ q.2))) ∧
      (∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
        ((((coupledSubclusterLaw G₀ τ₀ ν G M).restrict
            {ω | ω.2.1 = 2 ∧ ∀ k : Fin 2, (ω.2.2.2.1 k).1 = fun j ↦ n j k}) ⊗ₘ
            groupPredictiveCouplingKernel ν G M j₀).map
            (fun q ↦ (((fun k : Fin 2 ↦ q.1.2.2.1 k),
                (fun j (k : Fin 2) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))), q.2))) =
          ((poissonMeasure rate {2} * ∏ k : Fin 2, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
            ((Measure.pi fun _ : Fin 2 ↦ G0_bar).prod
              (Measure.pi fun j : Fin 2 ↦ Measure.pi fun k : Fin 2 ↦
                Measure.pi fun _ : Fin (n j k) ↦ jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
            posteriorGroupPredictiveKernel G₀ τ₀ ν G M j₀ n) ∧
      (((coupledSubclusterLaw G₀ τ₀ ν G M ⊗ₘ K_unseen).map
          (fun q ↦ (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
            (coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2, q.2)))) =
        (hibpJointLaw G₀ τ₀ ν' G' M').map (fun q ↦ (q.1, splitGroupZ M q.2))) ∧
      (∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
        ((((coupledSubclusterLaw G₀ τ₀ ν G M).restrict
            {ω | ω.2.1 = 2 ∧ ∀ k : Fin 2, (ω.2.2.2.1 k).1 = fun j ↦ n j k}) ⊗ₘ K_unseen).map
            (fun q ↦ (((fun k : Fin 2 ↦ q.1.2.2.1 k),
                (fun j (k : Fin 2) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))), q.2))) =
          ((poissonMeasure rate {2} * ∏ k : Fin 2, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
            ((Measure.pi fun _ : Fin 2 ↦ G0_bar).prod
              (Measure.pi fun j : Fin 2 ↦ Measure.pi fun k : Fin 2 ↦
                Measure.pi fun _ : Fin (n j k) ↦ jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
            posteriorUnseenPredictiveKernel G₀ τ₀ ν G M ν_new G_new n) ∧
      (∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
        posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new G_new n Y =
          (((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
              (Measure.infinitePi fun _ : ℕ ↦
                (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))).prod
            ((Measure.pi fun k : Fin 2 ↦
                (baseJumpPosteriorMeasure τ₀ κ (∑ l, n l k)).bind
                  (fun L ↦ poissonMeasure (γ * L))).prod
              (Measure.infinitePi fun _ : ℕ ↦
                Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν_new G_new 0))).map
            (fun q ↦
              (∑ k ∈ Finset.range q.1.1,
                (∑ l ∈ Finset.range (q.1.2.2 k), (q.2.2 (k + 2) l : ℝ≥0∞)) •
                  Measure.dirac (q.1.2.1 k)) +
              (∑ k : Fin 2,
                (∑ l ∈ Finset.range (q.2.1 k), (q.2.2 k.val l : ℝ≥0∞)) •
                  Measure.dirac (Y k)))) := by
  intro M G₀ τ₀ ν G ν_new G_new n aNat a Y j₀ ψ κ γ τ_post φ G0_bar rate ν' G' M' _ _ K_unseen
  have hG0_univ : G₀ Set.univ = 1 := by
    dsimp only [G₀]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have hG0_ne : G₀ Set.univ ≠ 0 := by rw [hG0_univ]; exact one_ne_zero
  have hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞ := by
    have h1 := lintegral_one_sub_expNeg_ggLevyMeasureNNReal (α := (1 / 2 : ℝ)) (ζ := 1) (θ := 1)
      (by norm_num) zero_le_one (fun h ↦ by norm_num at h) zero_le_one 1
    simp only [ENNReal.coe_one, mul_one] at h1
    change ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞
    rw [h1]; exact ENNReal.ofReal_lt_top
  have hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞ := fun j ↦
    ibpRate_sbp_bernoulli_pos_lt_top (by norm_num : (1 / 4 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 + 1 / 4) zero_lt_one (by fin_cases j <;> decide)
  have hκ_pos : 0 < κ := by
    have h0 := hψ 0
    have hnn0 : 0 < ψ 0 := pos_iff_ne_zero.mpr (ENNReal.toNNReal_ne_zero.mpr ⟨h0.1, h0.2.ne⟩)
    exact Finset.sum_pos' (fun _ _ ↦ zero_le) ⟨0, Finset.mem_univ 0, hnn0⟩
  have hκR : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ_pos
  have hmtp_eq : mtpTotalRate τ₀ κ = ENNReal.ofReal (1 * ggLaplaceExponent (1 / 2) 1 (κ : ℝ)) := by
    rw [mtpTotalRate_def]
    simpa only [mul_comm (κ : ℝ≥0∞)] using lintegral_one_sub_expNeg_ggLevyMeasureNNReal
      (by norm_num : (1 / 2 : ℝ) < 1) zero_le_one (fun h ↦ by norm_num at h) zero_le_one κ
  have hmtp0 : mtpTotalRate τ₀ κ ≠ 0 := by
    rw [hmtp_eq, ENNReal.ofReal_ne_zero_iff]
    exact mul_pos one_pos (ggLaplaceExponent_pos_val zero_le_one (fun h ↦ by norm_num at h) hκR)
  have hmtptop : mtpTotalRate τ₀ κ < ∞ := by rw [hmtp_eq]; exact ENNReal.ofReal_lt_top
  have hn : ∀ k : Fin 2, 0 < ∑ j, n j k := fun k ↦ by fin_cases k <;> decide
  have hprob : ∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k)) := fun k ↦
    isProbabilityMeasure_baseJumpPosteriorMeasure_gg (by norm_num) hκ_pos zero_le_one zero_lt_one
      (hn k)
  have hnew : ibpRate ν_new G_new 1 ≠ 0 ∧ ibpRate ν_new G_new 1 < ∞ :=
    ibpRate_sbp_bernoulli_pos_lt_top (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 + 0)
      zero_lt_one le_rfl
  have hγ : 0 < γ := pos_iff_ne_zero.mpr (ENNReal.toNNReal_ne_zero.mpr ⟨hnew.1, hnew.2.ne⟩)
  have hγR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hmtp_post0 : mtpTotalRate (tiltedLevyMeasure τ₀ κ) (ibpRate ν_new G_new 1).toNNReal ≠ 0 := by
    rw [gg_tildePsi0_eq (by norm_num) zero_le_one (fun h ↦ by norm_num at h) zero_le_one κ γ,
      ENNReal.ofReal_ne_zero_iff]
    exact mul_pos one_pos (ggLaplaceExponent_pos_val (by linarith) (fun h ↦ by norm_num at h) hγR)
  have ha_bin : ∀ j k l i, aNat j k l i ≤ 1 := fun _ _ _ _ ↦ by
    dsimp only [aNat]; split_ifs <;> decide
  have ha_sum : ∀ j k l, 1 ≤ ∑ i, aNat j k l i := fun j k l ↦ by
    fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  refine ⟨hG0_univ, hψ, ⟨hmtp0, hmtptop⟩, hprob, hmtp_post0, ⟨ha_bin, ha_sum, fun _ _ _ _ ↦ rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hibpJointLaw_eq_coupled_posterior_subclusters G₀ hG0_ne τ₀ hτ₀ ν G M hψ hmtp0 hmtptop
  · intro _
    exact coupledSubclusterLaw_slice_eq_compProd_posteriorBaseCRM G₀ hG0_ne τ₀ ν G M hψ n hn
      hmtp0 hmtptop
  · intro _
    exact coupledHierarchicalLaw_slice_eq_compProd G₀ hG0_ne τ₀ ν G M hψ n hn hmtp0 hmtptop
  · intro _
    exact coupledHierarchicalLaw_slice_snd_eq_compProd G₀ hG0_ne τ₀ ν G M hψ n hn hmtp0 hmtptop
  · exact hibpJointLaw_update_succ_eq_coupledSubclusterLaw_compProd G₀ hG0_ne τ₀ hτ₀ ν G M j₀
      hψ hmtp0 hmtptop
  · intro _
    exact coupledSubclusterLaw_slice_predictive_eq_compProd G₀ hG0_ne τ₀ ν G M j₀ hψ n hn
      hmtp0 hmtptop
  · exact hibpJointLaw_snoc_eq_coupledSubclusterLaw_compProd G₀ hG0_ne τ₀ hτ₀ ν G M ν_new G_new
      hψ hmtp0 hmtptop
  · intro _
    exact coupledSubclusterLaw_slice_unseen_predictive_eq_compProd G₀ hG0_ne τ₀ ν G M ν_new G_new
      hψ n hn hmtp0 hmtptop
  · intro _
    exact posteriorUnseenPredictiveLaw_eq_poisson_sum_mtp_add_obs G₀ hG0_ne τ₀ hτ₀ ν G M ν_new
      G_new hnew.1 hnew.2 hmtp_post0 n Y

end Papers.arxiv_2103_11407
