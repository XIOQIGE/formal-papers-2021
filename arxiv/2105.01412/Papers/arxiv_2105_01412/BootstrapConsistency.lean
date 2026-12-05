module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01412.Model

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.Indicator
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Residual Bootstrap Consistency (`boot`, Section 6)

Formalizes the residual bootstrap consistency theory of Hörmann, Kuenzer, and Rice
(`arXiv:2105.01412v1`, Sections 2 and 6):

* `measurable_trueCondProb`: Borel measurability of `x ↦ trueCondProb ρ νε A x`.
* `tendsto_ae_empirical_condProb` (Lemma `l:1`): almost-sure convergence of the oracle empirical
  bootstrap average `n⁻¹ ∑_{k < n} 1{ρ(X) + ε_k ∈ A}` to `condProb Y X P A X` via the ergodic
  theorem for the one-sided Bernoulli shift on `ℕ → H₂`.
* `tendsto_measure_comp_sub_of_identDistrib`, `tendsto_measure_comp_sub_of_identDistrib_norm`,
  `tendstoInMeasure_comp_sub_of_identDistrib`, `tendstoInMeasure_comp_sub_of_identDistrib_norm`
  (Lemma `e:CMTmod`): modified continuous mapping theorem for differences `g(Xₙ) - g(Yₙ) →^P 0`
  from `dist (Xₙ, Yₙ) →^P 0`, `Yₙ =^d Y`, and `P(Y ∈ D_g) = 0`.
* `tendstoInMeasure_hatPB` (Theorem `t:main1`): consistency in probability of the residual
  bootstrap estimator `hatPB` under `PredictionConsistency` and `P(Y ∈ ∂A) = 0`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

public section

section TrueCondProbMeasurability

/-- Borel measurability of `x ↦ trueCondProb ρ νε A x = (νε.map (ρ x + ·)).real A` for
measurable `ρ : H₁ → H₂` and a measurable set `A ⊆ H₂`. -/
theorem measurable_trueCondProb
    {H₁ H₂ : Type*} [MeasurableSpace H₁]
    [NormedAddCommGroup H₂] [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
    {ρ : H₁ → H₂} (hρ : Measurable ρ) (νε : Measure H₂) [IsFiniteMeasure νε]
    {A : Set H₂} (hA : MeasurableSet A) :
    Measurable (fun x : H₁ ↦ trueCondProb ρ νε A x) := by
  have hadd : Measurable (fun p : H₁ × H₂ ↦ ρ p.1 + p.2) :=
    (hρ.comp measurable_fst).add measurable_snd
  have hm : MeasurableSet ((fun p : H₁ × H₂ ↦ ρ p.1 + p.2) ⁻¹' A) := hadd hA
  have hl : (fun x : H₁ ↦ (νε.map (fun e ↦ ρ x + e)) A) =
      fun x : H₁ ↦ ∫⁻ e,
        Set.indicator ((fun p : H₁ × H₂ ↦ ρ p.1 + p.2) ⁻¹' A) (fun _ ↦ (1 : ℝ≥0∞)) (x, e)
          ∂νε := by
    ext x
    rw [Measure.map_apply (continuous_const_add (ρ x)).measurable hA,
      ← lintegral_indicator_one (hA.preimage (continuous_const_add (ρ x)).measurable)]
    rfl
  have hm_enn : Measurable (fun x : H₁ ↦ (νε.map (fun e ↦ ρ x + e)) A) := by
    rw [hl]
    exact (measurable_const.indicator hm).lintegral_prod_right'
  simpa only [trueCondProb_def, Measure.real_def] using hm_enn.ennreal_toReal

end TrueCondProbMeasurability

section EmpiricalErgodicLemma

private lemma shift_iterate_apply_zero {α : Type*} (v : ℕ → α) (k : ℕ) :
    (TauCeti.Probability.shift α)^[k] v 0 = v k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (TauCeti.Probability.shift α v),
      TauCeti.Probability.shift_apply, add_comm]

/-- **Lemma `l:1` (Ergodic convergence of the oracle empirical conditional distribution):**
for a regression model `M` and measurable `A ⊆ H₂`,
`n⁻¹ ∑_{k < n} 1{ρ(X*) + ε_k ∈ A} → P(Y* ∈ A | X*)` `P`-almost surely as `n → ∞`. -/
theorem tendsto_ae_empirical_condProb
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    {A : Set H₂} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω))
      atTop (𝓝 (condProb M.Ystar M.Xstar P A (M.Xstar ω))) := by
  let νε : Measure H₂ := P.map M.εstar
  let νX : Measure H₁ := P.map M.Xstar
  let μSeq : Measure (ℕ → H₂) := Measure.infinitePi (fun _ : ℕ ↦ νε)
  let εNat : Ω → ℕ → H₂ := fun ω k ↦ M.ε (k : ℤ) ω
  let Φ : Ω → H₁ × (ℕ → H₂) := fun ω ↦ (M.Xstar ω, εNat ω)
  have hεNat_meas : Measurable εNat :=
    measurable_pi_iff.mpr fun k ↦ M.measurable_ε (k : ℤ)
  have hΦ_meas : Measurable Φ := M.measurable_Xstar.prodMk hεNat_meas
  have hind_nat : IndepFun M.Xstar εNat P := by
    have hproj : Measurable (fun (f : ℤ → H₂) (k : ℕ) ↦ f (k : ℤ)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k : ℤ)
    exact M.indep_Xstar_ε.comp measurable_id hproj
  have hiid_nat : iIndepFun (fun (k : ℕ) ω ↦ M.ε (k : ℤ) ω) P :=
    M.iid_ε.precomp Int.ofNat_injective
  have hmap_εNat : P.map εNat = μSeq := by
    have hpi := hiid_nat.map_fun_eq_infinitePi_map (X := fun k : ℕ ↦ M.ε (k : ℤ))
      (fun k ↦ M.measurable_ε (k : ℤ))
    have hconst : (fun k : ℕ ↦ P.map (fun ω ↦ M.ε (k : ℤ) ω)) = fun _ : ℕ ↦ νε := by
      funext k
      exact (M.identDistrib_ε (k : ℤ)).map_eq
    simpa [εNat, μSeq, hconst] using hpi
  have hmap_Φ : P.map Φ = νX.prod μSeq := by
    rw [← hmap_εNat]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      M.measurable_Xstar.aemeasurable hεNat_meas.aemeasurable).mp hind_nat
  have herg : Ergodic (TauCeti.Probability.shift H₂) μSeq :=
    Measure.ergodic_shift_infinitePi_const νε
  have hfiber : ∀ x : H₁, ∀ᵐ v ∂μSeq, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ x + v k))
      atTop (𝓝 (trueCondProb M.ρ νε A x)) := by
    intro x
    let fx : (ℕ → H₂) → ℝ := fun v ↦ Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ x + v 0)
    have hfx_meas : Measurable fx :=
      (measurable_const.indicator hA).comp
        ((continuous_const_add (M.ρ x)).measurable.comp (measurable_pi_apply 0))
    have hfx_int : Integrable fx μSeq := by
      refine Integrable.of_bound hfx_meas.aestronglyMeasurable 1 (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hv : M.ρ x + v 0 ∈ A <;> simp [fx, hv]
    have hfx_mean : ∫ v, fx v ∂μSeq = trueCondProb M.ρ νε A x := by
      have heval : MeasurePreserving (fun v : ℕ → H₂ ↦ v 0) μSeq νε :=
        measurePreserving_eval_infinitePi (fun _ : ℕ ↦ νε) 0
      have hi : ∫ v, fx v ∂μSeq =
          ∫ e, Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ x + e) ∂νε := by
        rw [← heval.map_eq, integral_map (measurable_pi_apply 0).aemeasurable]
        exact (measurable_const.indicator hA).comp
          (continuous_const_add (M.ρ x)).measurable |>.aestronglyMeasurable
      rw [hi]
      have hpre : (fun e : H₂ ↦ Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ x + e)) =
          ((fun e ↦ M.ρ x + e) ⁻¹' A).indicator 1 := rfl
      rw [hpre, integral_indicator_one (hA.preimage (continuous_const_add (M.ρ x)).measurable),
        trueCondProb_eq_measureReal_preimage M.ρ νε hA x]
      rfl
    have hbir := herg.ae_tendsto_bochner_birkhoffAverage_integral hfx_int
    filter_upwards [hbir] with v hv
    rw [hfx_mean] at hv
    refine hv.congr fun n ↦ ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [fx]
    rw [shift_iterate_apply_zero]
  let S : Set (H₁ × (ℕ → H₂)) :=
    {p | Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ p.1 + p.2 k))
      atTop (𝓝 (trueCondProb M.ρ νε A p.1))}
  have hS_meas : MeasurableSet S := by
    refine MeasureTheory.measurableSet_tendsto_fun (fun n ↦ ?_) ?_
    · refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
      refine (measurable_const.indicator hA).comp ?_
      exact (M.measurable_ρ.comp measurable_fst).add
        ((measurable_pi_apply k).comp measurable_snd)
    · exact (measurable_trueCondProb M.measurable_ρ νε hA).comp measurable_fst
  have hprod_ae : ∀ᵐ p ∂(νX.prod μSeq), p ∈ S :=
    (Measure.ae_prod_iff_ae_ae hS_meas).mpr (ae_of_all _ hfiber)
  have hmap_ae : ∀ᵐ p ∂(P.map Φ), p ∈ S := by
    rwa [hmap_Φ]
  have hP_ae : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω))
      atTop (𝓝 (trueCondProb M.ρ νε A (M.Xstar ω))) :=
    ae_of_ae_map hΦ_meas.aemeasurable hmap_ae
  filter_upwards [hP_ae, condProb_model_ae_eq M A] with ω hω heq
  rwa [heq]

end EmpiricalErgodicLemma

section ModifiedContinuousMapping

/-- **Lemma `e:CMTmod` (varying-measure form):** let `(Xₙ, Yₙ)` be random elements of a
pseudometric Borel space `(𝒮, d)` defined on probability spaces `(Ωₙ, μₙ)`, and let `Y` be a
random element of `𝒮` on `(Ω', μ')`. If `dist(Xₙ, Yₙ) →^P 0`, `Yₙ =^d Y` for all `n`, and
`μ'{ω | ¬ ContinuousAt g (Y ω)} = 0` for `g : 𝒮 → ℝ`, then `|g(Xₙ) - g(Yₙ)| →^P 0`. -/
theorem tendsto_measure_comp_sub_of_identDistrib
    {𝒮 : Type*} [PseudoMetricSpace 𝒮] [MeasurableSpace 𝒮] [BorelSpace 𝒮]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X_n Y_n : ∀ n, Ω n → 𝒮} {Y : Ω' → 𝒮}
    (hid : ∀ n, IdentDistrib (Y_n n) Y (μ n) μ')
    (hdiff : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ μ n {ω | δ ≤ dist (X_n n ω) (Y_n n ω)}) atTop (𝓝 0))
    {g : 𝒮 → ℝ} (hcont : μ' {ω | ¬ ContinuousAt g (Y ω)} = 0) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ μ n {ω | ε ≤ |g (X_n n ω) - g (Y_n n ω)|}) atTop (𝓝 0) := by
  intro ε hε
  let W : ℕ → Set 𝒮 := fun m ↦
    ⋃ (u : 𝒮) (_ : ∀ z ∈ Metric.ball u (2 / (m + 1 : ℝ)), dist (g z) (g u) < ε / 2),
      Metric.ball u (1 / (m + 1 : ℝ))
  let U : ℕ → Set 𝒮 := fun N ↦ ⋃ m ≤ N, W m
  have hW_open : ∀ m, IsOpen (W m) := fun m ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hU_open : ∀ N, IsOpen (U N) := fun N ↦
    isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ hW_open m
  have hU_mono : Monotone U := by
    intro N₁ N₂ hN y hy
    simp only [U, Set.mem_iUnion, exists_prop] at hy ⊢
    rcases hy with ⟨m, hm, hyW⟩
    exact ⟨m, hm.trans hN, hyW⟩
  have hcont_sub : {y : 𝒮 | ContinuousAt g y} ⊆ ⋃ N, U N := by
    intro y hy
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hy (ε / 2) (half_pos hε)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ_pos)
    have hm2 : 2 / (m + 1 : ℝ) < δ := by
      have : 2 / (m + 1 : ℝ) = 2 * (1 / (m + 1 : ℝ)) := by ring
      linarith
    have hyW : y ∈ W m := by
      refine Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨fun z hz ↦ ?_, ?_⟩⟩
      · exact hδ ((Metric.mem_ball.mp hz).trans hm2)
      · exact Metric.mem_ball_self (by positivity)
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨le_rfl, hyW⟩⟩⟩
  have hnull_iInter : μ' (⋂ N, Y ⁻¹' (U N)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hcont
    intro hc
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (hcont_sub hc)
    exact (Set.mem_iInter.mp hω N) hN
  have hY'_meas : AEMeasurable Y μ' := (hid 0).aemeasurable_snd
  have htend_U : Tendsto (fun N ↦ μ' (Y ⁻¹' (U N)ᶜ)) atTop (𝓝 0) := by
    have hanti : Antitone (fun N ↦ Y ⁻¹' (U N)ᶜ) := fun _ _ hle ↦
      Set.preimage_mono (Set.compl_subset_compl.mpr (hU_mono hle))
    have hnull_meas : ∀ N, NullMeasurableSet (Y ⁻¹' (U N)ᶜ) μ' := fun N ↦
      hY'_meas.nullMeasurable (hU_open N).isClosed_compl.measurableSet
    have hlim := tendsto_measure_iInter_atTop hnull_meas hanti ⟨0, measure_ne_top μ' _⟩
    simpa only [Function.comp_def, hnull_iInter] using hlim
  rw [ENNReal.tendsto_atTop_zero]
  intro r hr
  let η : ℝ≥0∞ := min (r / 2) 1
  have hη_pos : 0 < η := lt_min (ENNReal.div_pos_iff.mpr ⟨hr.ne', ENNReal.ofNat_ne_top⟩) one_pos
  have hη_add : η + η ≤ r := by
    calc η + η ≤ r / 2 + r / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = r := ENNReal.add_halves r
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend_U) η hη_pos
  obtain ⟨n₀, hn₀⟩ := (ENNReal.tendsto_atTop_zero.mp (hdiff (1 / (N + 1 : ℝ)) (by positivity)))
    η hη_pos
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hid_eq : μ n (Y_n n ⁻¹' (U N)ᶜ) = μ' (Y ⁻¹' (U N)ᶜ) := by
    have hm_compl : MeasurableSet (U N)ᶜ := (hU_open N).isClosed_compl.measurableSet
    rw [← Measure.map_apply_of_aemeasurable (hid n).aemeasurable_fst hm_compl,
      (hid n).map_eq, Measure.map_apply_of_aemeasurable hY'_meas hm_compl]
  have hsub : {ω | ε ≤ |g (X_n n ω) - g (Y_n n ω)|} ⊆
      (Y_n n ⁻¹' (U N)ᶜ) ∪ {ω | 1 / (N + 1 : ℝ) ≤ dist (X_n n ω) (Y_n n ω)} := by
    intro ω hω
    by_cases hYmem : ω ∈ Y_n n ⁻¹' (U N)ᶜ
    · exact Or.inl hYmem
    refine Or.inr ?_
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    have hY_in : Y_n n ω ∈ U N := by simpa using hYmem
    rcases Set.mem_iUnion.mp hY_in with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨hmN, hmW⟩
    rcases Set.mem_iUnion.mp hmW with ⟨u, hu⟩
    rcases Set.mem_iUnion.mp hu with ⟨hu_ball, hY_ball⟩
    have hm_le : (1 : ℝ) / (N + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by gcongr
    have hm_pos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have h12 : (1 : ℝ) / (m + 1 : ℝ) < 2 / (m + 1 : ℝ) := by
      rw [show (2 : ℝ) / (m + 1 : ℝ) = 2 * (1 / (m + 1 : ℝ)) by ring]
      linarith
    have hY_ball2 : Y_n n ω ∈ Metric.ball u (2 / (m + 1 : ℝ)) := by
      rw [Metric.mem_ball] at hY_ball ⊢
      linarith
    have hX_ball2 : X_n n ω ∈ Metric.ball u (2 / (m + 1 : ℝ)) := by
      rw [Metric.mem_ball] at hY_ball ⊢
      calc dist (X_n n ω) u
          ≤ dist (X_n n ω) (Y_n n ω) + dist (Y_n n ω) u := dist_triangle _ _ _
        _ < 1 / (N + 1 : ℝ) + 1 / (m + 1 : ℝ) := add_lt_add hlt hY_ball
        _ ≤ 1 / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) := add_le_add hm_le le_rfl
        _ = 2 / (m + 1 : ℝ) := by ring
    have hgX : dist (g (X_n n ω)) (g u) < ε / 2 := hu_ball _ hX_ball2
    have hgY : dist (g (Y_n n ω)) (g u) < ε / 2 := hu_ball _ hY_ball2
    have hdist : |g (X_n n ω) - g (Y_n n ω)| < ε := by
      rw [← Real.dist_eq]
      calc dist (g (X_n n ω)) (g (Y_n n ω))
          ≤ dist (g (X_n n ω)) (g u) + dist (g u) (g (Y_n n ω)) := dist_triangle _ _ _
        _ = dist (g (X_n n ω)) (g u) + dist (g (Y_n n ω)) (g u) := by rw [dist_comm (g u)]
        _ < ε / 2 + ε / 2 := add_lt_add hgX hgY
        _ = ε := add_halves ε
    exact not_lt_of_ge hω hdist
  calc μ n {ω | ε ≤ |g (X_n n ω) - g (Y_n n ω)|}
      ≤ μ n ((Y_n n ⁻¹' (U N)ᶜ) ∪ {ω | 1 / (N + 1 : ℝ) ≤ dist (X_n n ω) (Y_n n ω)}) :=
        measure_mono hsub
    _ ≤ μ n (Y_n n ⁻¹' (U N)ᶜ) + μ n {ω | 1 / (N + 1 : ℝ) ≤ dist (X_n n ω) (Y_n n ω)} :=
        measure_union_le _ _
    _ = μ' (Y ⁻¹' (U N)ᶜ) + μ n {ω | 1 / (N + 1 : ℝ) ≤ dist (X_n n ω) (Y_n n ω)} := by
        rw [hid_eq]
    _ ≤ η + η := add_le_add (hN N le_rfl) (hn₀ n hn)
    _ ≤ r := hη_add

/-- Normed-space specialization of `tendsto_measure_comp_sub_of_identDistrib`. -/
theorem tendsto_measure_comp_sub_of_identDistrib_norm
    {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X_n Y_n : ∀ n, Ω n → H} {Y : Ω' → H}
    (hid : ∀ n, IdentDistrib (Y_n n) Y (μ n) μ')
    (hdiff : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ μ n {ω | δ ≤ ‖X_n n ω - Y_n n ω‖}) atTop (𝓝 0))
    {g : H → ℝ} (hcont : μ' {ω | ¬ ContinuousAt g (Y ω)} = 0) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ μ n {ω | ε ≤ |g (X_n n ω) - g (Y_n n ω)|}) atTop (𝓝 0) :=
  tendsto_measure_comp_sub_of_identDistrib hid (by simpa only [dist_eq_norm] using hdiff) hcont

/-- **Lemma `e:CMTmod` (fixed-space `TendstoInMeasure` form):** on a pseudometric Borel space
`𝒮`, if `dist (Xₙ, Yₙ) →^P 0`, `Yₙ =^d Y` for all `n`, and `μ'{ω | ¬ ContinuousAt g (Y ω)} = 0`,
then `g ∘ Xₙ - g ∘ Yₙ →^P 0`. -/
theorem tendstoInMeasure_comp_sub_of_identDistrib
    {𝒮 : Type*} [PseudoMetricSpace 𝒮] [MeasurableSpace 𝒮] [BorelSpace 𝒮]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X_n Y_n : ℕ → Ω → 𝒮} {Y : Ω' → 𝒮}
    (hid : ∀ n, IdentDistrib (Y_n n) Y μ μ')
    (hdiff : TendstoInMeasure μ (fun n ω ↦ dist (X_n n ω) (Y_n n ω)) atTop 0)
    {g : 𝒮 → ℝ} (hcont : μ' {ω | ¬ ContinuousAt g (Y ω)} = 0) :
    TendstoInMeasure μ (fun n ω ↦ g (X_n n ω) - g (Y_n n ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at hdiff
  rw [tendstoInMeasure_iff_norm]
  have hres := tendsto_measure_comp_sub_of_identDistrib (μ := fun _ ↦ μ) hid
    (fun δ hδ ↦ by simpa only [Pi.zero_apply, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg] using hdiff δ hδ) hcont
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using hres ε hε

/-- Normed-space specialization of `tendstoInMeasure_comp_sub_of_identDistrib`. -/
theorem tendstoInMeasure_comp_sub_of_identDistrib_norm
    {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X_n Y_n : ℕ → Ω → H} {Y : Ω' → H}
    (hid : ∀ n, IdentDistrib (Y_n n) Y μ μ')
    (hdiff : TendstoInMeasure μ (fun n ω ↦ X_n n ω - Y_n n ω) atTop 0)
    {g : H → ℝ} (hcont : μ' {ω | ¬ ContinuousAt g (Y ω)} = 0) :
    TendstoInMeasure μ (fun n ω ↦ g (X_n n ω) - g (Y_n n ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hdiff ⊢
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
    tendsto_measure_comp_sub_of_identDistrib_norm (μ := fun _ ↦ μ) hid
      (fun δ hδ ↦ by simpa only [Pi.zero_apply, sub_zero] using hdiff δ hδ) hcont

end ModifiedContinuousMapping

section BootstrapMainTheorem

private lemma tendstoInMeasure_of_sub_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {h : Ω → ℝ}
    (hfg : TendstoInMeasure μ (fun n ω ↦ f n ω - g n ω) atTop 0)
    (hgh : TendstoInMeasure μ g atTop h) :
    TendstoInMeasure μ f atTop h := by
  rw [tendstoInMeasure_iff_norm] at hfg hgh ⊢
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hfg hgh ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hfg (ε / 2) (half_pos hε)).add (hgh (ε / 2) (half_pos hε)))
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ |f n ω - h ω|} ⊆
      {ω | ε / 2 ≤ |f n ω - g n ω|} ∪ {ω | ε / 2 ≤ |g n ω - h ω|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : |f n ω - h ω| ≤ |f n ω - g n ω| + |g n ω - h ω| := by
      rw [show f n ω - h ω = (f n ω - g n ω) + (g n ω - h ω) by ring]
      exact abs_add_le _ _
    have : |f n ω - h ω| < ε := by linarith
    exact not_lt_of_ge hω this
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma integral_uniformIndexMeasure_sum (f : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∫ k, f k ∂uniformIndexMeasure n = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f k := by
  have hdirac_sum : ∀ m : ℕ,
      Integrable f (∑ k ∈ Finset.range m, Measure.dirac k) ∧
        ∫ k, f k ∂(∑ k ∈ Finset.range m, Measure.dirac k) = ∑ k ∈ Finset.range m, f k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hd : Integrable f (Measure.dirac m) := integrable_dirac (by simp : ‖f m‖ₑ < ∞)
      refine ⟨ih.1.add_measure hd, ?_⟩
      rw [integral_add_measure ih.1 hd, ih.2, integral_dirac]
  have hunif : uniformIndexMeasure n =
      (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac k := by
    simp [uniformIndexMeasure_def, hn]
  rw [hunif, integral_smul_measure, (hdirac_sum n).2, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

private lemma identDistrib_vk0
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (n : ℕ) :
    IdentDistrib (fun p : Ω × ℕ ↦ M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1) M.Ystar
      (P.prod (uniformIndexMeasure n)) P := by
  let Vk0 : Ω × ℕ → H₂ := fun p ↦ M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1
  have hVk0_meas : Measurable Vk0 :=
    measurable_from_prod_countable_left fun k ↦
      (M.measurable_ρ.comp M.measurable_Xstar).add (M.measurable_ε (k : ℤ))
  have hVk0_map : ∀ k : ℕ,
      P.map (fun ω ↦ M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω) = P.map M.Ystar := by
    intro k
    have hindk : IndepFun M.Xstar (fun ω ↦ M.ε (k : ℤ) ω) P :=
      M.indep_Xstar_ε.comp measurable_id (measurable_pi_apply (k : ℤ))
    have hpair : P.map (fun ω ↦ (M.Xstar ω, M.ε (k : ℤ) ω)) =
        P.map (fun ω ↦ (M.Xstar ω, M.εstar ω)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map M.measurable_Xstar.aemeasurable
          (M.measurable_ε (k : ℤ)).aemeasurable).mp hindk,
        (indepFun_iff_map_prod_eq_prod_map_map M.measurable_Xstar.aemeasurable
          M.measurable_εstar.aemeasurable).mp M.indep_Xstar_εstar,
        (M.identDistrib_ε (k : ℤ)).map_eq]
    have hf : Measurable (fun p : H₁ × H₂ ↦ M.ρ p.1 + p.2) :=
      (M.measurable_ρ.comp measurable_fst).add measurable_snd
    have hYstar_comp : (fun p : H₁ × H₂ ↦ M.ρ p.1 + p.2) ∘
        (fun ω ↦ (M.Xstar ω, M.εstar ω)) = M.Ystar := by
      ext ω
      exact (M.Ystar_apply ω).symm
    calc P.map (fun ω ↦ M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω)
        = (P.map (fun ω ↦ (M.Xstar ω, M.ε (k : ℤ) ω))).map (fun p : H₁ × H₂ ↦ M.ρ p.1 + p.2) :=
          (Measure.map_map hf (M.measurable_Xstar.prodMk (M.measurable_ε (k : ℤ)))).symm
      _ = (P.map (fun ω ↦ (M.Xstar ω, M.εstar ω))).map (fun p : H₁ × H₂ ↦ M.ρ p.1 + p.2) := by
          rw [hpair]
      _ = P.map M.Ystar := by
          rw [Measure.map_map hf (M.measurable_Xstar.prodMk M.measurable_εstar), hYstar_comp]
  refine ⟨hVk0_meas.aemeasurable, M.measurable_Ystar.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hVk0_meas hs, Measure.map_apply M.measurable_Ystar hs,
    Measure.prod_apply_symm (hVk0_meas hs)]
  have hfiber_eq : ∀ k : ℕ, P ((Prod.mk · k) ⁻¹' (Vk0 ⁻¹' s)) = P (M.Ystar ⁻¹' s) := by
    intro k
    calc P ((Prod.mk · k) ⁻¹' (Vk0 ⁻¹' s))
        = (P.map (fun ω ↦ M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω)) s :=
          (Measure.map_apply ((M.measurable_ρ.comp M.measurable_Xstar).add
            (M.measurable_ε (k : ℤ))) hs).symm
      _ = (P.map M.Ystar) s := by rw [hVk0_map k]
      _ = P (M.Ystar ⁻¹' s) := Measure.map_apply M.measurable_Ystar hs
  simp_rw [hfiber_eq, lintegral_const, measure_univ, mul_one]

private lemma tendsto_prob_vkn_sub_vk0
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P.prod (uniformIndexMeasure n))
      {p : Ω × ℕ | δ ≤ ‖(E.ρHat n p.1 (M.Xstar p.1) + hatEps E.ρHat M.X M.Y n p.2 p.1) -
        (M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1)‖}) atTop (𝓝 0) := by
  intro δ hδ
  have h_out : Tendsto (fun n ↦
      P {ω | δ / 2 ≤ ‖E.ρHat n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖}) atTop (𝓝 0) :=
    (outOfSampleConsistent_iff P M.ρ E.ρHat M.Xstar).mp hcons.outOfSample (δ / 2) (half_pos hδ)
  have h_in_enn : Tendsto (fun n ↦ (P.prod (uniformIndexMeasure n))
      {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.X (p.2 : ℤ) p.1) - M.ρ (M.X (p.2 : ℤ) p.1)‖})
      atTop (𝓝 0) := by
    have h_in_real := (inSampleConsistent_iff P M.ρ E.ρHat M.X).mp hcons.inSample (δ / 2)
      (half_pos hδ)
    simp_rw [Measure.real_def] at h_in_real
    exact (ENNReal.tendsto_toReal_zero_iff
      (fun n ↦ measure_ne_top (P.prod (uniformIndexMeasure n)) _)).mp h_in_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h_out.add h_in_enn) (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {p : Ω × ℕ | δ ≤ ‖(E.ρHat n p.1 (M.Xstar p.1) +
        hatEps E.ρHat M.X M.Y n p.2 p.1) - (M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1)‖} ⊆
      {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.Xstar p.1) - M.ρ (M.Xstar p.1)‖} ∪
        {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.X (p.2 : ℤ) p.1) - M.ρ (M.X (p.2 : ℤ) p.1)‖} := by
    intro p hp
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have heq : (E.ρHat n p.1 (M.Xstar p.1) + hatEps E.ρHat M.X M.Y n p.2 p.1) -
          (M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1) =
        (E.ρHat n p.1 (M.Xstar p.1) - M.ρ (M.Xstar p.1)) -
          (E.ρHat n p.1 (M.X (p.2 : ℤ) p.1) - M.ρ (M.X (p.2 : ℤ) p.1)) := by
      simp only [hatEps_apply, RegressionModel.Y_apply]
      abel
    have hle : ‖(E.ρHat n p.1 (M.Xstar p.1) + hatEps E.ρHat M.X M.Y n p.2 p.1) -
          (M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1)‖ ≤
        ‖E.ρHat n p.1 (M.Xstar p.1) - M.ρ (M.Xstar p.1)‖ +
          ‖E.ρHat n p.1 (M.X (p.2 : ℤ) p.1) - M.ρ (M.X (p.2 : ℤ) p.1)‖ := by
      rw [heq]
      exact norm_sub_le _ _
    have : ‖(E.ρHat n p.1 (M.Xstar p.1) + hatEps E.ρHat M.X M.Y n p.2 p.1) -
        (M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1)‖ < δ := by linarith
    exact not_lt_of_ge hp this
  have hfst : (P.prod (uniformIndexMeasure n))
        {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.Xstar p.1) - M.ρ (M.Xstar p.1)‖} =
      P {ω | δ / 2 ≤ ‖E.ρHat n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖} := by
    have hset : {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.Xstar p.1) - M.ρ (M.Xstar p.1)‖} =
        {ω | δ / 2 ≤ ‖E.ρHat n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖} ×ˢ Set.univ := by
      ext p; simp
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
  calc (P.prod (uniformIndexMeasure n)) {p : Ω × ℕ | δ ≤ ‖(E.ρHat n p.1 (M.Xstar p.1) +
        hatEps E.ρHat M.X M.Y n p.2 p.1) - (M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1)‖}
      ≤ (P.prod (uniformIndexMeasure n))
          ({p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.Xstar p.1) - M.ρ (M.Xstar p.1)‖} ∪
            {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.X (p.2 : ℤ) p.1) - M.ρ (M.X (p.2 : ℤ) p.1)‖}) :=
        measure_mono hsub
    _ ≤ (P.prod (uniformIndexMeasure n))
          {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.Xstar p.1) - M.ρ (M.Xstar p.1)‖} +
          (P.prod (uniformIndexMeasure n))
            {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.X (p.2 : ℤ) p.1) - M.ρ (M.X (p.2 : ℤ) p.1)‖} :=
        measure_union_le _ _
    _ = P {ω | δ / 2 ≤ ‖E.ρHat n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖} +
          (P.prod (uniformIndexMeasure n))
            {p : Ω × ℕ | δ / 2 ≤ ‖E.ρHat n p.1 (M.X (p.2 : ℤ) p.1) - M.ρ (M.X (p.2 : ℤ) p.1)‖} := by
        rw [hfst]

private lemma integrable_abs_hatPB_sub_oracle
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M)
    {A : Set H₂} (hA : MeasurableSet A)
    (hρHat_X : ∀ n k : ℕ, Measurable (fun ω ↦ E.ρHat n ω (M.X (k : ℤ) ω)))
    (n : ℕ) :
    Integrable (fun ω ↦ |hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) -
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω)|) P := by
  have hhatPB_meas : Measurable (fun ω ↦ hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω)) := by
    simp only [hatPB_def, hatEps_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
    refine (measurable_const.indicator hA).comp ?_
    exact (E.measurable_ρHat_Xstar n).add ((M.measurable_Y (k : ℤ)).sub (hρHat_X n k))
  have horacle_meas : Measurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω)) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator hA).comp
        ((M.measurable_ρ.comp M.measurable_Xstar).add (M.measurable_ε (k : ℤ))))
  refine Integrable.of_bound
    (continuous_abs.measurable.comp (hhatPB_meas.sub horacle_meas)).aestronglyMeasurable 2
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
  have h1 := hatPB_nonneg E.ρHat M.X M.Y n ω A (M.Xstar ω)
  have h2 := hatPB_le_one E.ρHat M.X M.Y n ω A (M.Xstar ω)
  have h3 : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h4 : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω) ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hs : ∑ k ∈ Finset.range n,
        Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω) ≤ n := by
      calc ∑ k ∈ Finset.range n,
            Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω)
          ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦
              Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
        _ = (n : ℝ) := by simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω)
        ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_integral_abs_bounded_of_tendsto_prob
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {D : ∀ n, Ω n → ℝ}
    (hD_meas : ∀ n, Measurable (D n))
    (hD_bound : ∀ n x, 0 ≤ D n x ∧ D n x ≤ 1)
    (hD_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ n {x | ε ≤ D n x}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, D n x ∂μ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hprob_real : Tendsto (fun n ↦ (μ n).real {x | ε / 2 ≤ D n x}) atTop (𝓝 0) := by
    simp_rw [Measure.real_def]
    exact (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (μ n) _)).mpr
      (hD_prob (ε / 2) (half_pos hε))
  filter_upwards [(Metric.tendsto_nhds.mp hprob_real) (ε / 2) (half_pos hε)] with n hn
  have hD_int : Integrable (D n) (μ n) :=
    Integrable.of_bound (hD_meas n).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD_bound n x).1]
      exact (hD_bound n x).2)
  have hset_meas : MeasurableSet {x : Ω n | ε / 2 ≤ D n x} := (hD_meas n) measurableSet_Ici
  have hbound_pt : ∀ x, D n x ≤ ε / 2 + Set.indicator {x | ε / 2 ≤ D n x} (fun _ ↦ (1 : ℝ)) x :=
    fun x ↦ by
      by_cases hx : ε / 2 ≤ D n x
      · have hx' : x ∈ {x | ε / 2 ≤ D n x} := hx
        rw [Set.indicator_of_mem hx']
        linarith [(hD_bound n x).2]
      · have hx' : x ∉ {x | ε / 2 ≤ D n x} := hx
        rw [Set.indicator_of_notMem hx', add_zero]
        exact le_of_lt (not_le.mp hx)
  have hint_rhs : Integrable
      (fun x ↦ ε / 2 + Set.indicator {x | ε / 2 ≤ D n x} (fun _ ↦ (1 : ℝ)) x) (μ n) :=
    (integrable_const _).add (Integrable.indicator (integrable_const _) hset_meas)
  have hmono : ∫ x, D n x ∂μ n ≤ ε / 2 + (μ n).real {x | ε / 2 ≤ D n x} := by
    calc ∫ x, D n x ∂μ n
        ≤ ∫ x, (ε / 2 + Set.indicator {x | ε / 2 ≤ D n x} (fun _ ↦ (1 : ℝ)) x) ∂μ n :=
          integral_mono hD_int hint_rhs hbound_pt
      _ = (∫ _x, ε / 2 ∂μ n) +
            ∫ x, Set.indicator {x | ε / 2 ≤ D n x} (fun _ ↦ (1 : ℝ)) x ∂μ n :=
          integral_add (integrable_const _) (Integrable.indicator (integrable_const _) hset_meas)
      _ = ε / 2 + (μ n).real {x | ε / 2 ≤ D n x} := by
          rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
            one_mul]
          congr 1
          exact integral_indicator_one hset_meas
  have hnn : 0 ≤ ∫ x, D n x ∂μ n := integral_nonneg fun x ↦ (hD_bound n x).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  linarith

/-- **Theorem `t:main1` (Consistency of the residual bootstrap `boot`):**
under `PredictionConsistency` (`a:consist`) and `P(Y* ∈ ∂A) = 0`, the residual bootstrap
estimator `hatPB` converges in `P`-probability to `condProb M.Ystar M.Xstar P A (M.Xstar ·)`. -/
theorem tendstoInMeasure_hatPB
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar)
    {A : Set H₂} (hA : MeasurableSet A) (hfront : P {ω | M.Ystar ω ∈ frontier A} = 0) :
    TendstoInMeasure P (fun n ω ↦ hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω)) atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) := by
  let empOracle : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      Set.indicator A (fun _ ↦ (1 : ℝ)) (M.ρ (M.Xstar ω) + M.ε (k : ℤ) ω)
  have h_empOracle_meas : ∀ n, Measurable (empOracle n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator hA).comp
        ((M.measurable_ρ.comp M.measurable_Xstar).add (M.measurable_ε (k : ℤ))))
  have h_oracle : TendstoInMeasure P empOracle atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (h_empOracle_meas n).aestronglyMeasurable)
      (tendsto_ae_empirical_condProb M hA)
  refine tendstoInMeasure_of_sub_tendstoInMeasure ?_ h_oracle
  have hρHat_X : ∀ n k : ℕ, Measurable (fun ω ↦ E.ρHat n ω (M.X (k : ℤ) ω)) := by
    intro n k
    have hm1 : Measurable (Function.uncurry (E.ρHat n)) :=
      (E.measurable_ρHat_uncurry n).mono
        (MeasurableSpace.prod_mono (E.sampleSigma_le n) le_rfl) le_rfl
    exact hm1.comp (measurable_id.prodMk (M.measurable_X (k : ℤ)))
  let Q : ℕ → Measure (Ω × ℕ) := fun n ↦ P.prod (uniformIndexMeasure n)
  let Vkn : ∀ _n : ℕ, Ω × ℕ → H₂ := fun n p ↦
    E.ρHat n p.1 (M.Xstar p.1) + hatEps E.ρHat M.X M.Y n p.2 p.1
  let Vk0 : Ω × ℕ → H₂ := fun p ↦ M.ρ (M.Xstar p.1) + M.ε (p.2 : ℤ) p.1
  have hVkn_meas : ∀ n, Measurable (Vkn n) := fun n ↦
    measurable_from_prod_countable_left fun k ↦ by
      dsimp only [Vkn]
      simp only [hatEps_apply]
      exact (E.measurable_ρHat_Xstar n).add ((M.measurable_Y (k : ℤ)).sub (hρHat_X n k))
  have hVk0_meas : Measurable Vk0 :=
    measurable_from_prod_countable_left fun k ↦
      (M.measurable_ρ.comp M.measurable_Xstar).add (M.measurable_ε (k : ℤ))
  let g : H₂ → ℝ := Set.indicator A (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hA
  have hcont_g : P {ω | ¬ ContinuousAt g (M.Ystar ω)} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hfront
    by_contra hy
    exact hω (continuousOn_const.continuousAt_indicator hy)
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ Q n {p | ε ≤ |g (Vkn n p) - g (Vk0 p)|}) atTop (𝓝 0) :=
    tendsto_measure_comp_sub_of_identDistrib_norm (fun n ↦ identDistrib_vk0 M n)
      (tendsto_prob_vkn_sub_vk0 M E hcons) hcont_g
  let D : ∀ _n : ℕ, Ω × ℕ → ℝ := fun n p ↦ |g (Vkn n p) - g (Vk0 p)|
  have hD_meas : ∀ n, Measurable (D n) := fun n ↦
    continuous_abs.measurable.comp ((hg_meas.comp (hVkn_meas n)).sub (hg_meas.comp hVk0_meas))
  have hD_bound : ∀ n p, 0 ≤ D n p ∧ D n p ≤ 1 := by
    intro n p
    have hv1 : 0 ≤ g (Vkn n p) ∧ g (Vkn n p) ≤ 1 := by
      by_cases hv : Vkn n p ∈ A <;> simp [g, hv]
    have hv0 : 0 ≤ g (Vk0 p) ∧ g (Vk0 p) ≤ 1 := by
      by_cases hv : Vk0 p ∈ A <;> simp [g, hv]
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hED_tend : Tendsto (fun n ↦ ∫ p, D n p ∂Q n) atTop (𝓝 0) :=
    tendsto_integral_abs_bounded_of_tendsto_prob hD_meas hD_bound hD_prob
  have h_diff_int_tend : Tendsto
      (fun n ↦ ∫ ω, |hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) - empOracle n ω| ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hED_tend
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hD_int : Integrable (D n) (Q n) :=
      Integrable.of_bound (hD_meas n).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD_bound n p).1]
        exact (hD_bound n p).2)
    have hprod_eq : ∫ p, D n p ∂Q n = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, D n (ω, k) ∂P := by
      rw [integral_prod_symm _ hD_int, integral_uniformIndexMeasure_sum _ n hn]
    have hD_k_int : ∀ k : ℕ, Integrable (fun ω ↦ D n (ω, k)) P := by
      intro k
      refine Integrable.of_bound ((hD_meas n).comp measurable_prodMk_right).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hD_bound n (ω, k)).1]
      exact (hD_bound n (ω, k)).2
    have hP_int := integrable_abs_hatPB_sub_oracle M E hA hρHat_X n
    have hpt_le : ∀ ω, |hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) - empOracle n ω| ≤
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D n (ω, k) := by
      intro ω
      have hsub_eq : hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) - empOracle n ω =
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g (Vkn n (ω, k)) - g (Vk0 (ω, k))) := by
        simp only [hatPB_def, empOracle, g, Vkn, Vk0, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hrhs_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D n (ω, k)) P :=
      (integrable_finsetSum _ fun k _ ↦ hD_k_int k).const_mul _
    calc ∫ ω, |hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) - empOracle n ω| ∂P
        ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D n (ω, k) ∂P :=
          integral_mono hP_int hrhs_int hpt_le
      _ = (n : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range n, D n (ω, k) ∂P := integral_const_mul _ _
      _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, D n (ω, k) ∂P := by
          rw [integral_finsetSum _ fun k _ ↦ hD_k_int k]
      _ = ∫ p, D n p ∂Q n := hprod_eq.symm
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h_diff_int_tend.const_mul ε⁻¹) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hP_int := integrable_abs_hatPB_sub_oracle M E hA hρHat_X n
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hP_int ε
  rw [← mul_le_mul_iff_right₀ hε]
  calc ε * P.real {ω | ε ≤ ‖hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) - empOracle n ω - 0‖}
      = ε * P.real {ω | ε ≤ |hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) - empOracle n ω|} := by
        simp only [sub_zero, Real.norm_eq_abs]
    _ ≤ ∫ ω, |hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) - empOracle n ω| ∂P := hmarkov
    _ = ε * (ε⁻¹ * ∫ ω, |hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω) - empOracle n ω| ∂P) := by
        field_simp

end BootstrapMainTheorem

end

end Papers.arxiv_2105_01412
