module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_05136.MultivaluedOperators
public import Papers.arxiv_2106_05136.NonconvexSumFunctional
public import Papers.arxiv_2106_05136.ParabolicGraphSpace

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Time-Dependent Superpotential and Local Lipschitz Continuity (Proposition 5.1 (1))

This module formalizes the time-dependent nonconvex sum superpotential
$\mathsf{J}(\phi) = \sum_{\mathsf{v} \in \mathsf{V}} \mu(\mathsf{v})
\int_0^{\mathsf{T}} \mathsf{j}(t, \phi(t, \mathsf{v}))\,dt$
on $\mathcal{V} = L^2(0, \mathsf{T}; \ell^2(\mathsf{V}, \mu))$ and its local Lipschitz
continuity (Proposition 5.1 (1), ``) from Section 5 of Nouhayla Ait Oussaid,
Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav,
*Hemivariational Inequalities on Graphs* (`arXiv:2106.05136v1`, `main.tex`, lines 610–627).

## Main declarations

- `Papers.arxiv_2106_05136.HasTimeSublinearClarkeGrowth`: time-dependent hypothesis
  $\mathsf{H}(\mathsf{j})$ on $(0, \mathsf{T})$.
- `Papers.arxiv_2106_05136.timeSumFunctional`: the time-dependent superpotential $\mathsf{J}$
  on `TimeVertexL2 G T`.
- `Papers.arxiv_2106_05136.abs_timeSumFunctional_sub_le`,
  `Papers.arxiv_2106_05136.locallyLipschitz_timeSumFunctional`: quantitative and local Lipschitz
  continuity of $\mathsf{J}$ on $\mathcal{V}$ (Proposition 5.1 (1)).

## Source correspondence

- Section 5 (`main.tex`, lines 610–624): `HasTimeSublinearClarkeGrowth`, `timeSumFunctional`.
- Proposition 5.1 (1) (`main.tex`, lines 626–627, ``):
  `abs_timeSumFunctional_sub_le`, `locallyLipschitz_timeSumFunctional`.

## Formalization Notes

Formalization notes:

- In hypothesis $\mathsf{H}(\mathsf{j})$ (`main.tex`, lines 612–619), `HasTimeSublinearClarkeGrowth`
  includes `IntegrableOn (fun t ↦ j t 0) (Set.Ioo 0 T)` so that $t \mapsto \mathsf{j}(t, 0)$ is
  Lebesgue integrable on $(0, \mathsf{T})$ and `timeSumFunctional G T j φ` is finite throughout
  $\mathcal{V}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

universe u

namespace Papers.arxiv_2106_05136

section TimeSumFunctional

variable {V : Type u}

/-- Time-dependent sublinear Clarke growth hypothesis `H(j)` on `(0, T)` (lines 612–619). -/
def HasTimeSublinearClarkeGrowth (T : ℝ) (j : ℝ → ℝ → ℝ) (α_j : ℝ) : Prop :=
  0 < α_j ∧
  (∀ r : ℝ, Measurable (fun t ↦ j t r)) ∧
  IntegrableOn (fun t ↦ j t 0) (Set.Ioo 0 T) ∧
  (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
    LocallyLipschitz (j t) ∧
    ∀ r : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff (j t) r, |ζ 1| ≤ α_j * (1 + |r|))

/-- Definitional unfolding of `HasTimeSublinearClarkeGrowth`. -/
theorem hasTimeSublinearClarkeGrowth_def (T : ℝ) (j : ℝ → ℝ → ℝ) (α_j : ℝ) :
    HasTimeSublinearClarkeGrowth T j α_j ↔
      0 < α_j ∧
      (∀ r : ℝ, Measurable (fun t ↦ j t r)) ∧
      IntegrableOn (fun t ↦ j t 0) (Set.Ioo 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        LocallyLipschitz (j t) ∧
        ∀ r : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff (j t) r, |ζ 1| ≤ α_j * (1 + |r|)) :=
  Iff.rfl

/-- Positivity of the Clarke growth constant `α_j` under `HasTimeSublinearClarkeGrowth`. -/
theorem HasTimeSublinearClarkeGrowth.pos {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) : 0 < α_j :=
  ((hasTimeSublinearClarkeGrowth_def T j α_j).mp hj).1

/-- Time-measurability of `t ↦ j t r` under `HasTimeSublinearClarkeGrowth`. -/
theorem HasTimeSublinearClarkeGrowth.measurable {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (r : ℝ) : Measurable (fun t ↦ j t r) :=
  ((hasTimeSublinearClarkeGrowth_def T j α_j).mp hj).2.1 r

/-- Integrability of `t ↦ j t 0` on `(0, T)` under `HasTimeSublinearClarkeGrowth`. -/
theorem HasTimeSublinearClarkeGrowth.integrableOn_zero {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) :
    IntegrableOn (fun t ↦ j t 0) (Set.Ioo 0 T) :=
  ((hasTimeSublinearClarkeGrowth_def T j α_j).mp hj).2.2.1

/-- Pointwise a.e. local Lipschitz and Clarke growth under `HasTimeSublinearClarkeGrowth`. -/
theorem HasTimeSublinearClarkeGrowth.ae {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      LocallyLipschitz (j t) ∧
      ∀ r : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff (j t) r, |ζ 1| ≤ α_j * (1 + |r|) :=
  ((hasTimeSublinearClarkeGrowth_def T j α_j).mp hj).2.2.2

/-- Time-dependent nonconvex sum superpotential
`J(φ) = ∑' v, μ(v) * ∫ t in 0..T, j t (φ t v)` on `TimeVertexL2 G T` (line 623). -/
def timeSumFunctional (G : WeightedDigraph V) (T : ℝ) (j : ℝ → ℝ → ℝ)
    (φ : TimeVertexL2 G T) : ℝ :=
  ∑' v : V, G.μ v * ∫ t in (0 : ℝ)..T, j t (φ t v)

/-- Definitional formula for `timeSumFunctional`. -/
theorem timeSumFunctional_def (G : WeightedDigraph V) (T : ℝ) (j : ℝ → ℝ → ℝ)
    (φ : TimeVertexL2 G T) :
    timeSumFunctional G T j φ = ∑' v : V, G.μ v * ∫ t in (0 : ℝ)..T, j t (φ t v) := by
  unfold timeSumFunctional; rfl

/-- Pointwise almost-everywhere spatial sublinear Clarke growth from
`HasTimeSublinearClarkeGrowth`. -/
theorem ae_hasSublinearClarkeGrowth {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), HasSublinearClarkeGrowth (j t) α_j := by
  filter_upwards [hj.2.2.2] with t ht
  exact ⟨hj.1, ht.1, ht.2⟩

/-- Countability of the vertex set under `HasFiniteVertexMeasure`. -/
theorem countable_of_hasFiniteVertexMeasure {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) : Countable V := by
  have hsupp : Function.support G.μ = Set.univ := by
    ext v
    simp [(G.μ_pos v).ne']
  exact countable_univ_iff.mp (hsupp ▸ hμ.countable_support)

/-- Countable supremum of `AEStronglyMeasurable` real-valued functions is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_iSup {ι : Type*} [Countable ι] {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i : ι, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun t ↦ ⨆ i : ι, f i t) μ := by
  refine (Measurable.iSup fun i ↦ (hf i).aemeasurable.measurable_mk).aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ (hf i).aemeasurable.ae_eq_mk] with t ht
  exact iSup_congr fun i ↦ (ht i).symm

/-- Countable infimum of `AEStronglyMeasurable` real-valued functions is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_iInf {ι : Type*} [Countable ι] {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i : ι, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun t ↦ ⨅ i : ι, f i t) μ := by
  refine (Measurable.iInf fun i ↦ (hf i).aemeasurable.measurable_mk).aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ (hf i).aemeasurable.ae_eq_mk] with t ht
  exact iInf_congr fun i ↦ (ht i).symm

/-- Carathéodory measurability: `t ↦ j t (x t)` is `AEStronglyMeasurable` when `j · r` is
measurable and `j t ·` is a.e. continuous. -/
theorem aestronglyMeasurable_caratheodory {μ : Measure ℝ} {j : ℝ → ℝ → ℝ}
    (hj_meas : ∀ r : ℝ, Measurable (fun t ↦ j t r))
    (hj_cont : ∀ᵐ t ∂μ, Continuous (j t))
    {x : ℝ → ℝ} (hx : AEStronglyMeasurable x μ) :
    AEStronglyMeasurable (fun t ↦ j t (x t)) μ := by
  let g : ℝ → ℝ := hx.aemeasurable.mk x
  have hg_meas : Measurable g := hx.aemeasurable.measurable_mk
  have hg_ae : x =ᵐ[μ] g := hx.aemeasurable.ae_eq_mk
  let approx : ℕ → ℝ → ℝ := fun n t ↦
    j t ((⌊g t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)
  have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
    intro n s hs
    let k : ℝ → ℤ := fun t ↦ ⌊g t * (2 : ℝ) ^ n⌋
    have hk_meas : Measurable k := Int.floor_mono.measurable.comp (hg_meas.mul_const _)
    have hpre : approx n ⁻¹' s =
        ⋃ m : ℤ, (k ⁻¹' {m}) ∩ ((fun t ↦ j t ((m : ℝ) / (2 : ℝ) ^ n)) ⁻¹' s) := by
      ext t
      simp [approx, k]
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      (hk_meas (measurableSet_singleton m)).inter ((hj_meas _) hs)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ approx n t) atTop (𝓝 (j t (g t))) := by
    filter_upwards [hj_cont] with t ht
    refine (ht.tendsto (g t)).comp ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hpow ε hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl1 : (⌊g t * (2 : ℝ) ^ n⌋ : ℝ) ≤ g t * (2 : ℝ) ^ n := Int.floor_le _
    have hfl2 : g t * (2 : ℝ) ^ n - 1 < (⌊g t * (2 : ℝ) ^ n⌋ : ℝ) := Int.sub_one_lt_floor _
    have hpow_mul : ((1 / 2 : ℝ)) ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have hdist : |((⌊g t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) - g t| ≤ ((1 / 2 : ℝ)) ^ n := by
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ h2pos, add_mul, neg_mul, hpow_mul]
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ h2pos, add_mul, hpow_mul]
        linarith
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    rw [Real.dist_eq]
    exact hdist.trans_lt hN'
  refine (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (happrox_meas n).aestronglyMeasurable) hlim).congr ?_
  filter_upwards [hg_ae] with t ht
  rw [ht]

/-- Vertex evaluation `t ↦ φ t v` is `AEStronglyMeasurable` for `φ : TimeVertexL2 G T`. -/
theorem aestronglyMeasurable_eval_timeVertexL2 {G : WeightedDigraph V} {T : ℝ}
    (φ : TimeVertexL2 G T) (v : V) :
    AEStronglyMeasurable (fun t ↦ φ t v) (volume.restrict (Set.Ioo 0 T)) :=
  ((weightedLpEvalCLM G.μ_pos 2 v).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable φ)).congr
    (ae_of_all _ fun t ↦ weightedLpEvalCLM_apply G.μ_pos 2 v (φ t))

/-- Vertex evaluation `t ↦ φ t v` belongs to `MemLp · 2` on `(0, T)`. -/
theorem memLp_eval_timeVertexL2 {G : WeightedDigraph V} {T : ℝ}
    (φ : TimeVertexL2 G T) (v : V) :
    MemLp (fun t ↦ φ t v) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have h := (weightedLpEvalCLM G.μ_pos 2 v).comp_memLp φ
  simpa only [Function.comp_def, weightedLpEvalCLM_apply] using h

/-- Squared spatial norm `t ↦ ‖φ t‖ ^ 2` is integrable on `(0, T)`. -/
theorem integrableOn_timeVertexL2_norm_sq {G : WeightedDigraph V} {T : ℝ}
    (φ : TimeVertexL2 G T) :
    IntegrableOn (fun t ↦ ‖φ t‖ ^ 2) (Set.Ioo 0 T) :=
  (Lp.memLp φ).integrable_norm_pow two_ne_zero

/-- Identity `∫ t in Ioo 0 T, ‖φ t‖ ^ 2 = ‖φ‖ ^ 2` on `TimeVertexL2 G T`. -/
theorem integral_timeVertexL2_norm_sq {G : WeightedDigraph V} {T : ℝ}
    (φ : TimeVertexL2 G T) :
    ∫ t in Set.Ioo 0 T, ‖φ t‖ ^ 2 = ‖φ‖ ^ 2 := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℝ) φ φ
  rw [real_inner_self_eq_norm_sq] at h
  exact (integral_congr_ae (ae_of_all _ fun t ↦ (real_inner_self_eq_norm_sq (φ t)).symm)).trans
    h.symm

/-- Cauchy–Schwarz time-integral bound `∫ t in Ioo 0 T, ‖φ t‖ ≤ √T * ‖φ‖`. -/
theorem integral_timeVertexL2_norm_le {G : WeightedDigraph V} {T : ℝ} (hT : 0 ≤ T)
    (φ : TimeVertexL2 G T) :
    ∫ t in Set.Ioo 0 T, ‖φ t‖ ≤ Real.sqrt T * ‖φ‖ := by
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Ioo 0 T)) := memLp_const 1
  have h2 : MemLp (fun t : ℝ ↦ ‖φ t‖) 2 (volume.restrict (Set.Ioo 0 T)) := (Lp.memLp φ).norm
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1 h2
  simp only [one_mul, one_pow] at hcs
  have hvol : ∫ _ in Set.Ioo (0 : ℝ) T, (1 : ℝ) = T := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT, smul_eq_mul, mul_one]
  rw [hvol, integral_timeVertexL2_norm_sq φ] at hcs
  have hnonneg : 0 ≤ ∫ t in Set.Ioo 0 T, ‖φ t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hsqrt : (∫ t in Set.Ioo 0 T, ‖φ t‖) ≤ Real.sqrt (T * ‖φ‖ ^ 2) :=
    (Real.sqrt_sq hnonneg).symm.trans_le (Real.sqrt_le_sqrt hcs)
  rwa [Real.sqrt_mul hT, Real.sqrt_sq (norm_nonneg φ)] at hsqrt

/-- Cauchy–Schwarz product bound `∫ t in Ioo 0 T, ‖φ t‖ * ‖ψ t‖ ≤ ‖φ‖ * ‖ψ‖`. -/
theorem integral_timeVertexL2_norm_mul_le {G : WeightedDigraph V} {T : ℝ}
    (φ ψ : TimeVertexL2 G T) :
    ∫ t in Set.Ioo 0 T, ‖φ t‖ * ‖ψ t‖ ≤ ‖φ‖ * ‖ψ‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (Lp.memLp φ).norm (Lp.memLp ψ).norm
  rw [integral_timeVertexL2_norm_sq φ, integral_timeVertexL2_norm_sq ψ, ← mul_pow] at hcs
  exact (abs_le_of_sq_le_sq' hcs (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ))).2

/-- Lebesgue integrability of `t ↦ j t (φ t v)` on `(0, T)` under `HasTimeSublinearClarkeGrowth`. -/
theorem integrableOn_j_eval {G : WeightedDigraph V} {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ : TimeVertexL2 G T) (v : V) :
    IntegrableOn (fun t ↦ j t (φ t v)) (Set.Ioo 0 T) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ j t (φ t v)) (volume.restrict (Set.Ioo 0 T)) :=
    aestronglyMeasurable_caratheodory hj.2.1
      (hj.2.2.2.mono fun _ ht ↦ ht.1.continuous)
      (aestronglyMeasurable_eval_timeVertexL2 φ v)
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have hsq : IntegrableOn (fun t ↦ (φ t v) ^ 2) (Set.Ioo 0 T) :=
    (memLp_eval_timeVertexL2 φ v).integrable_sq
  have hdom : IntegrableOn (fun t ↦ |j t 0| + α_j * (1 + 2 * (φ t v) ^ 2)) (Set.Ioo 0 T) :=
    hj.2.2.1.norm.add ((integrable_const (1 : ℝ)).add (hsq.const_mul 2) |>.const_mul α_j)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_hasSublinearClarkeGrowth hj] with t ht
  rw [Real.norm_eq_abs]
  have h1 := abs_apply_le_of_hasSublinearClarkeGrowth ht (φ t v)
  have hα := hj.1.le
  have hquad : (1 + |φ t v|) * |φ t v| ≤ 1 + 2 * (φ t v) ^ 2 := by
    nlinarith [sq_nonneg (|φ t v| - 1), sq_abs (φ t v)]
  calc |j t (φ t v)| ≤ |j t 0| + α_j * ((1 + |φ t v|) * |φ t v|) := by linarith
    _ ≤ |j t 0| + α_j * (1 + 2 * (φ t v) ^ 2) := by gcongr

/-- Summability of the vertexwise integral terms defining `timeSumFunctional`. -/
theorem summable_timeSumFunctional {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ : TimeVertexL2 G T) :
    Summable (fun v : V ↦ G.μ v * ∫ t in (0 : ℝ)..T, j t (φ t v)) := by
  have : Countable V := countable_of_hasFiniteVertexMeasure hμ
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  let C₀ : ℝ := (∫ t in Set.Ioo 0 T, |j t 0|) + α_j * T
  have hC₀ : 0 ≤ C₀ := by
    have : 0 ≤ ∫ t in Set.Ioo 0 T, |j t 0| := integral_nonneg fun _ ↦ abs_nonneg _
    have := hj.1.le
    positivity
  have hdom : Summable (fun v : V ↦
      C₀ * G.μ v + 2 * α_j * ∫ t in Set.Ioo 0 T, G.μ v * (φ t v) ^ 2) := by
    refine (hμ.mul_left C₀).add ?_
    have hsum_int : Summable (fun v : V ↦ ∫ t in Set.Ioo 0 T, G.μ v * (φ t v) ^ 2) := by
      have hnonneg : ∀ v : V, ∀ t : ℝ, 0 ≤ G.μ v * (φ t v) ^ 2 := fun v t ↦
        mul_nonneg (G.μ_pos v).le (sq_nonneg _)
      have hmeas : ∀ v : V, AEStronglyMeasurable (fun t ↦ G.μ v * (φ t v) ^ 2)
          (volume.restrict (Set.Ioo 0 T)) := fun v ↦
        ((memLp_eval_timeVertexL2 φ v).integrable_sq.const_mul (G.μ v)).aestronglyMeasurable
      have hint_tsum : IntegrableOn (fun t ↦ ∑' v : V, G.μ v * (φ t v) ^ 2) (Set.Ioo 0 T) :=
        (integrableOn_timeVertexL2_norm_sq φ).congr_fun
          (fun t _ ↦ weightedL2_norm_sq_eq (φ t)) measurableSet_Ioo
      have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
        (fun v t ↦ G.μ v * (φ t v) ^ 2) hmeas
        (fun v ↦ ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg v t)])
        (ae_of_all _ fun t ↦ weightedL2_summable_sq (φ t)) hint_tsum
        (ae_of_all _ fun t ↦ (weightedL2_summable_sq (φ t)).hasSum)
      exact hhas.summable
    exact hsum_int.mul_left (2 * α_j)
  refine Summable.of_norm_bounded hdom fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos v),
    intervalIntegral.integral_of_le hT, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hsq : IntegrableOn (fun t ↦ (φ t v) ^ 2) (Set.Ioo 0 T) :=
    (memLp_eval_timeVertexL2 φ v).integrable_sq
  have hdom_v : IntegrableOn (fun t ↦ |j t 0| + α_j * (1 + 2 * (φ t v) ^ 2)) (Set.Ioo 0 T) :=
    hj.2.2.1.norm.add ((integrable_const (1 : ℝ)).add (hsq.const_mul 2) |>.const_mul α_j)
  have hle_int : |∫ t in Set.Ioo 0 T, j t (φ t v)| ≤
      ∫ t in Set.Ioo 0 T, (|j t 0| + α_j * (1 + 2 * (φ t v) ^ 2)) := by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (integrableOn_j_eval hj φ v).norm hdom_v ?_)
    filter_upwards [ae_hasSublinearClarkeGrowth hj] with t ht
    rw [Real.norm_eq_abs]
    have h1 := abs_apply_le_of_hasSublinearClarkeGrowth ht (φ t v)
    have hα := hj.1.le
    have hquad : (1 + |φ t v|) * |φ t v| ≤ 1 + 2 * (φ t v) ^ 2 := by
      nlinarith [sq_nonneg (|φ t v| - 1), sq_abs (φ t v)]
    calc |j t (φ t v)| ≤ |j t 0| + α_j * ((1 + |φ t v|) * |φ t v|) := by linarith
      _ ≤ |j t 0| + α_j * (1 + 2 * (φ t v) ^ 2) := by gcongr
  have hvol : ∫ _ in Set.Ioo (0 : ℝ) T, (1 : ℝ) = T := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT, smul_eq_mul, mul_one]
  have heval_dom : (∫ t in Set.Ioo 0 T, (|j t 0| + α_j * (1 + 2 * (φ t v) ^ 2))) =
      C₀ + 2 * α_j * ∫ t in Set.Ioo 0 T, (φ t v) ^ 2 := by
    rw [MeasureTheory.integral_add (f := fun t ↦ |j t 0|)
          (g := fun t ↦ α_j * (1 + 2 * (φ t v) ^ 2)) hj.2.2.1.norm
          (((integrable_const (1 : ℝ)).add (hsq.const_mul 2)).const_mul α_j),
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ 2 * (φ t v) ^ 2)
        (integrable_const (1 : ℝ)) (hsq.const_mul 2),
      hvol, MeasureTheory.integral_const_mul]
    dsimp [C₀]; ring
  calc G.μ v * |∫ t in Set.Ioo 0 T, j t (φ t v)|
      ≤ G.μ v * (C₀ + 2 * α_j * ∫ t in Set.Ioo 0 T, (φ t v) ^ 2) := by
        rw [← heval_dom]
        exact mul_le_mul_of_nonneg_left hle_int (G.μ_pos v).le
    _ = C₀ * G.μ v + 2 * α_j * ∫ t in Set.Ioo 0 T, G.μ v * (φ t v) ^ 2 := by
        rw [MeasureTheory.integral_const_mul]; ring

/-- Quantitative Lipschitz estimate for `timeSumFunctional G T j` on `TimeVertexL2 G T`. -/
theorem abs_timeSumFunctional_sub_le {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ₁ φ₂ : TimeVertexL2 G T) :
    |timeSumFunctional G T j φ₁ - timeSumFunctional G T j φ₂| ≤
      α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ₁‖ + ‖φ₂‖) * ‖φ₁ - φ₂‖ := by
  have : Countable V := countable_of_hasFiniteVertexMeasure hμ
  have hs1 := summable_timeSumFunctional hμ hT hj φ₁
  have hs2 := summable_timeSumFunctional hμ hT hj φ₂
  let d : TimeVertexL2 G T := φ₁ - φ₂
  let B : V → ℝ → ℝ := fun v t ↦
    α_j * (G.μ v * |d t v| + G.μ v * |φ₁ t v| * |d t v| + G.μ v * |φ₂ t v| * |d t v|)
  have hB_nonneg : ∀ v t, 0 ≤ B v t := fun v t ↦ by
    dsimp [B]
    have := hj.1.le; have := (G.μ_pos v).le
    have := abs_nonneg (d t v); have := abs_nonneg (φ₁ t v); have := abs_nonneg (φ₂ t v)
    positivity
  have hB_meas : ∀ v : V, AEStronglyMeasurable (B v) (volume.restrict (Set.Ioo 0 T)) := by
    intro v
    have hm0 := (aestronglyMeasurable_eval_timeVertexL2 d v).norm
    have hm1 := (aestronglyMeasurable_eval_timeVertexL2 φ₁ v).norm
    have hm2 := (aestronglyMeasurable_eval_timeVertexL2 φ₂ v).norm
    exact (((hm0.const_mul (G.μ v)).add ((hm1.const_mul (G.μ v)).mul hm0)).add
      ((hm2.const_mul (G.μ v)).mul hm0)).const_mul α_j
  have hB_summable_t : ∀ t : ℝ, Summable (fun v : V ↦ B v t) := fun t ↦
    (((summable_weightedL2_abs_of_finiteMeasure G hμ (d t)).add
      (summable_weightedL2_mul_abs G (φ₁ t) (d t))).add
      (summable_weightedL2_mul_abs G (φ₂ t) (d t))).mul_left α_j
  have hB_tsum_le : ∀ t : ℝ, (∑' v : V, B v t) ≤
      α_j * (Real.sqrt (∑' v : V, G.μ v) * ‖d t‖ +
        ‖φ₁ t‖ * ‖d t‖ + ‖φ₂ t‖ * ‖d t‖) := by
    intro t
    dsimp [B]
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ hj.1.le
    have hs01 := (summable_weightedL2_abs_of_finiteMeasure G hμ (d t)).add
      (summable_weightedL2_mul_abs G (φ₁ t) (d t))
    rw [Summable.tsum_add
        (f := fun v ↦ G.μ v * |d t v| + G.μ v * |φ₁ t v| * |d t v|)
        (g := fun v ↦ G.μ v * |φ₂ t v| * |d t v|)
        hs01 (summable_weightedL2_mul_abs G (φ₂ t) (d t)),
      Summable.tsum_add
        (f := fun v ↦ G.μ v * |d t v|)
        (g := fun v ↦ G.μ v * |φ₁ t v| * |d t v|)
        (summable_weightedL2_abs_of_finiteMeasure G hμ (d t))
        (summable_weightedL2_mul_abs G (φ₁ t) (d t))]
    have hb0 := tsum_weightedL2_abs_le G hμ (d t)
    have hb1 := tsum_weightedL2_mul_abs_le G (φ₁ t) (d t)
    have hb2 := tsum_weightedL2_mul_abs_le G (φ₂ t) (d t)
    linarith
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  let G_dom : ℝ → ℝ := fun t ↦
    α_j * (Real.sqrt (∑' v : V, G.μ v) * ‖d t‖ + ‖φ₁ t‖ * ‖d t‖ + ‖φ₂ t‖ * ‖d t‖)
  have hG_int : IntegrableOn G_dom (Set.Ioo 0 T) := by
    have hn0 : IntegrableOn (fun t ↦ ‖d t‖) (Set.Ioo 0 T) :=
      ((Lp.memLp d).integrable one_le_two).norm
    have hn1 : IntegrableOn (fun t ↦ ‖φ₁ t‖ * ‖d t‖) (Set.Ioo 0 T) :=
      (Lp.memLp φ₁).norm.integrable_mul (Lp.memLp d).norm
    have hn2 : IntegrableOn (fun t ↦ ‖φ₂ t‖ * ‖d t‖) (Set.Ioo 0 T) :=
      (Lp.memLp φ₂).norm.integrable_mul (Lp.memLp d).norm
    exact (((hn0.const_mul (Real.sqrt (∑' v : V, G.μ v))).add hn1).add hn2).const_mul α_j
  have hB_tsum_int : IntegrableOn (fun t ↦ ∑' v : V, B v t) (Set.Ioo 0 T) := by
    refine hG_int.mono' (AEStronglyMeasurable.tsum hB_meas) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun v ↦ hB_nonneg v t)]
    exact hB_tsum_le t
  have hB_hasSum := MeasureTheory.hasSum_integral_of_dominated_convergence B hB_meas
    (fun v ↦ ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hB_nonneg v t)])
    (ae_of_all _ hB_summable_t) hB_tsum_int (ae_of_all _ fun t ↦ (hB_summable_t t).hasSum)
  have hterm_le : ∀ v : V,
      |G.μ v * (∫ t in (0 : ℝ)..T, j t (φ₁ t v)) - G.μ v * (∫ t in (0 : ℝ)..T, j t (φ₂ t v))| ≤
        ∫ t in Set.Ioo 0 T, B v t := by
    intro v
    have hB_v : IntegrableOn (B v) (Set.Ioo 0 T) :=
      hB_tsum_int.mono' (hB_meas v) (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB_nonneg v t)]
        exact (hB_summable_t t).le_tsum v (fun w _ ↦ hB_nonneg w t))
    rw [← mul_sub, abs_mul, abs_of_pos (G.μ_pos v),
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_sub (integrableOn_j_eval hj φ₁ v) (integrableOn_j_eval hj φ₂ v)]
    calc G.μ v * |∫ t in Set.Ioo 0 T, (j t (φ₁ t v) - j t (φ₂ t v))|
        ≤ G.μ v * ∫ t in Set.Ioo 0 T, |j t (φ₁ t v) - j t (φ₂ t v)| := by
          refine mul_le_mul_of_nonneg_left ?_ (G.μ_pos v).le
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t ↦ j t (φ₁ t v) - j t (φ₂ t v))
      _ = ∫ t in Set.Ioo 0 T, G.μ v * |j t (φ₁ t v) - j t (φ₂ t v)| :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ t in Set.Ioo 0 T, B v t := by
          refine integral_mono_ae
            (((integrableOn_j_eval hj φ₁ v).sub (integrableOn_j_eval hj φ₂ v)).norm.const_mul
              (G.μ v)) hB_v ?_
          filter_upwards [ae_hasSublinearClarkeGrowth hj, Lp.coeFn_sub φ₁ φ₂] with t ht hsub
          have h1 := abs_sub_le_of_hasSublinearClarkeGrowth ht (φ₁ t v) (φ₂ t v)
          have hsub_t : d t = φ₁ t - φ₂ t := hsub
          have h2 : d t v = φ₁ t v - φ₂ t v := by
            rw [hsub_t, WeightedLp.sub_apply]
          dsimp [B]
          have := (G.μ_pos v).le; have := hj.1.le
          calc G.μ v * |j t (φ₁ t v) - j t (φ₂ t v)|
              ≤ G.μ v * (α_j * (1 + |φ₁ t v| + |φ₂ t v|) * |φ₁ t v - φ₂ t v|) :=
                mul_le_mul_of_nonneg_left h1 (G.μ_pos v).le
            _ = α_j * (G.μ v * |d t v| + G.μ v * |φ₁ t v| * |d t v| +
                  G.μ v * |φ₂ t v| * |d t v|) := by rw [h2]; ring
  have hdiff_le : |timeSumFunctional G T j φ₁ - timeSumFunctional G T j φ₂| ≤
      ∫ t in Set.Ioo 0 T, G_dom t := by
    rw [timeSumFunctional_def, timeSumFunctional_def, ← hs1.tsum_sub hs2, ← Real.norm_eq_abs]
    have hterm_norm : ∀ v : V,
        ‖G.μ v * (∫ t in (0 : ℝ)..T, j t (φ₁ t v)) - G.μ v * (∫ t in (0 : ℝ)..T, j t (φ₂ t v))‖ ≤
          ∫ t in Set.Ioo 0 T, B v t := fun v ↦ by
      rw [Real.norm_eq_abs]; exact hterm_le v
    have hsum_diff : Summable (fun v : V ↦
        G.μ v * (∫ t in (0 : ℝ)..T, j t (φ₁ t v)) - G.μ v * (∫ t in (0 : ℝ)..T, j t (φ₂ t v))) :=
      Summable.of_norm_bounded hB_hasSum.summable hterm_norm
    refine (norm_tsum_le_tsum_norm hsum_diff.norm).trans ?_
    refine (Summable.tsum_le_tsum hterm_norm hsum_diff.norm hB_hasSum.summable).trans ?_
    rw [hB_hasSum.tsum_eq]
    exact integral_mono_ae hB_tsum_int hG_int (ae_of_all _ hB_tsum_le)
  have hG_int_eq : (∫ t in Set.Ioo 0 T, G_dom t) =
      α_j * (Real.sqrt (∑' v : V, G.μ v) * (∫ t in Set.Ioo 0 T, ‖d t‖) +
        (∫ t in Set.Ioo 0 T, ‖φ₁ t‖ * ‖d t‖) +
        (∫ t in Set.Ioo 0 T, ‖φ₂ t‖ * ‖d t‖)) := by
    have hn0 : IntegrableOn (fun t ↦ ‖d t‖) (Set.Ioo 0 T) :=
      ((Lp.memLp d).integrable one_le_two).norm
    have hn1 : IntegrableOn (fun t ↦ ‖φ₁ t‖ * ‖d t‖) (Set.Ioo 0 T) :=
      (Lp.memLp φ₁).norm.integrable_mul (Lp.memLp d).norm
    have hn2 : IntegrableOn (fun t ↦ ‖φ₂ t‖ * ‖d t‖) (Set.Ioo 0 T) :=
      (Lp.memLp φ₂).norm.integrable_mul (Lp.memLp d).norm
    dsimp [G_dom]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_add
          (f := fun t ↦ Real.sqrt (∑' v : V, G.μ v) * ‖d t‖ + ‖φ₁ t‖ * ‖d t‖)
          (g := fun t ↦ ‖φ₂ t‖ * ‖d t‖)
          ((hn0.const_mul (Real.sqrt (∑' v : V, G.μ v))).add hn1) hn2,
      MeasureTheory.integral_add
        (f := fun t ↦ Real.sqrt (∑' v : V, G.μ v) * ‖d t‖)
        (g := fun t ↦ ‖φ₁ t‖ * ‖d t‖)
        (hn0.const_mul (Real.sqrt (∑' v : V, G.μ v))) hn1,
      MeasureTheory.integral_const_mul]
  have hb0 := integral_timeVertexL2_norm_le hT d
  have hb1 := integral_timeVertexL2_norm_mul_le φ₁ d
  have hb2 := integral_timeVertexL2_norm_mul_le φ₂ d
  have hsqrt_prod : Real.sqrt (∑' v : V, G.μ v) * Real.sqrt T =
      Real.sqrt ((∑' v : V, G.μ v) * T) :=
    (Real.sqrt_mul (tsum_nonneg fun v ↦ (G.μ_pos v).le) T).symm
  have hsum_le : Real.sqrt (∑' v : V, G.μ v) * (∫ t in Set.Ioo 0 T, ‖d t‖) +
      (∫ t in Set.Ioo 0 T, ‖φ₁ t‖ * ‖d t‖) +
      (∫ t in Set.Ioo 0 T, ‖φ₂ t‖ * ‖d t‖) ≤
      (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ₁‖ + ‖φ₂‖) * ‖d‖ := by
    have h0 : Real.sqrt (∑' v : V, G.μ v) * (∫ t in Set.Ioo 0 T, ‖d t‖) ≤
        Real.sqrt ((∑' v : V, G.μ v) * T) * ‖d‖ := by
      calc Real.sqrt (∑' v : V, G.μ v) * (∫ t in Set.Ioo 0 T, ‖d t‖)
          ≤ Real.sqrt (∑' v : V, G.μ v) * (Real.sqrt T * ‖d‖) :=
            mul_le_mul_of_nonneg_left hb0 (Real.sqrt_nonneg _)
        _ = Real.sqrt ((∑' v : V, G.μ v) * T) * ‖d‖ := by rw [← mul_assoc, hsqrt_prod]
    linarith
  calc |timeSumFunctional G T j φ₁ - timeSumFunctional G T j φ₂|
      ≤ ∫ t in Set.Ioo 0 T, G_dom t := hdiff_le
    _ = α_j * (Real.sqrt (∑' v : V, G.μ v) * (∫ t in Set.Ioo 0 T, ‖d t‖) +
          (∫ t in Set.Ioo 0 T, ‖φ₁ t‖ * ‖d t‖) +
          (∫ t in Set.Ioo 0 T, ‖φ₂ t‖ * ‖d t‖)) := hG_int_eq
    _ ≤ α_j * ((Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ₁‖ + ‖φ₂‖) * ‖d‖) :=
        mul_le_mul_of_nonneg_left hsum_le hj.1.le
    _ = α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ₁‖ + ‖φ₂‖) * ‖φ₁ - φ₂‖ := by
        dsimp [d]; ring

/-- Proposition 5.1 (1) (``, line 627): `timeSumFunctional G T j` is locally
Lipschitz on `TimeVertexL2 G T`. -/
theorem locallyLipschitz_timeSumFunctional {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) :
    LocallyLipschitz (timeSumFunctional G T j) := by
  intro φ₀
  let C : ℝ≥0 := ⟨α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + 2 * (‖φ₀‖ + 1)), by
    have := hj.1.le; positivity⟩
  refine ⟨C, Metric.ball φ₀ 1, Metric.ball_mem_nhds φ₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro φ₁ hφ₁ φ₂ hφ₂
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : ‖φ₁‖ ≤ ‖φ₀‖ + 1 := by
    have := norm_sub_norm_le φ₁ φ₀
    rw [Metric.mem_ball, dist_eq_norm] at hφ₁
    linarith
  have h2 : ‖φ₂‖ ≤ ‖φ₀‖ + 1 := by
    have := norm_sub_norm_le φ₂ φ₀
    rw [Metric.mem_ball, dist_eq_norm] at hφ₂
    linarith
  refine (abs_timeSumFunctional_sub_le hμ hT hj φ₁ φ₂).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) hj.1.le


end TimeSumFunctional

end Papers.arxiv_2106_05136
