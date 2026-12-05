module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_05136.NonconvexSumFunctional

/-!
# Filling-in-the-Gaps Superpotentials and Chang's Subdifferential Inclusion

This module formalizes the second half of Section 3 (Rauch's filling-in-the-gaps primitive
superpotentials and Chang's interval subdifferential inclusion `\eqref{eqJ}`) of Nouhayla Ait
Oussaid, Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav,
*Hemivariational Inequalities on Graphs* (`arXiv:2106.05136v1`, lines 412–447).

## Main declarations

- `Papers.arxiv_2106_05136.gapPotential`: primitive potential
  $\mathsf{j}(\mathsf{v}, t) = \int_0^t \beta(\mathsf{v}, s)\,ds$.
- `Papers.arxiv_2106_05136.sumGapFunctional`: vertex-dependent superpotential
  $\mathsf{J}(\varphi) = \sum_{\mathsf{v} \in \mathsf{V}}
  \mu(\mathsf{v})\int_0^{\varphi(\mathsf{v})} \beta(\mathsf{v}, s)\,ds$.
- `Papers.arxiv_2106_05136.essInfRadius`, `Papers.arxiv_2106_05136.essSupRadius`,
  `Papers.arxiv_2106_05136.gapLower`, `Papers.arxiv_2106_05136.gapUpper`: essential-infimum
  and essential-supremum envelopes $\underline{\beta}(\mathsf{v}, t)$ and
  $\overline{\beta}(\mathsf{v}, t)$.
- `Papers.arxiv_2106_05136.hasSublinearClarkeGrowth_integral`,
  `Papers.arxiv_2106_05136.hasSublinearClarkeGrowth_gapPotential`: sublinear Clarke gradient
  growth of integrated measurable selections.
- `Papers.arxiv_2106_05136.clarkeSubdiff_sumGapFunctional_subset`: Chang's subdifferential
  interval inclusion `\eqref{eqJ}` (lines 438–446).

## Source correspondence

- Section 3 (`main.tex`, lines 412–423): `gapPotential`, `sumGapFunctional`,
  `hasSublinearClarkeGrowth_integral`, `hasSublinearClarkeGrowth_gapPotential`.
- Section 3 (`main.tex`, lines 425–446, ``): `essInfRadius`, `essSupRadius`,
  `gapLower`, `gapUpper`, `clarkeSubdiff_sumGapFunctional_subset`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2106_05136

section FillingInTheGaps

variable {V : Type*}

/-- Primitive superpotential `j(v, t) = ∫ s in 0..t, β v s` (line 414). -/
def gapPotential (β : V → ℝ → ℝ) (v : V) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, β v s

/-- Vertex-dependent integral sum superpotential
`J(φ) = ∑' v, μ(v) * ∫ s in 0..φ(v), β v s` (line 422). -/
@[expose] def sumGapFunctional (G : WeightedDigraph V) (β : V → ℝ → ℝ) (φ : VertexL2 G) : ℝ :=
  ∑' v : V, G.μ v * gapPotential β v (φ v)

/-- Essential infimum `ess inf_{|t - s| ≤ ε} θ(s)` on the closed interval `[t - ε, t + ε]`
(line 427). -/
def essInfRadius (θ : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  sSup {c : ℝ | ∀ᵐ s ∂(volume.restrict (Metric.closedBall t ε)), c ≤ θ s}

/-- Essential supremum `ess sup_{|t - s| ≤ ε} θ(s)` on the closed interval `[t - ε, t + ε]`
(line 427). -/
def essSupRadius (θ : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  sInf {c : ℝ | ∀ᵐ s ∂(volume.restrict (Metric.closedBall t ε)), θ s ≤ c}

/-- Lower filling-in-the-gaps envelope `θ_̲(t) = lim_{ε → 0⁺} essInfRadius θ ε t` (line 431). -/
def gapLower (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ essInfRadius θ ε t)

/-- Upper filling-in-the-gaps envelope `θ̅(t) = lim_{ε → 0⁺} essSupRadius θ ε t` (line 431). -/
def gapUpper (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ essSupRadius θ ε t)

private lemma intervalIntegrable_of_sublinearBound {θ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hmeas : AEStronglyMeasurable θ volume) (hbd : ∀ᵐ s ∂volume, |θ s| ≤ α * (1 + |s|))
    (a b : ℝ) : IntervalIntegrable θ volume a b := by
  have _ := hα
  have hcont : Continuous (fun s : ℝ ↦ α * (1 + |s|)) :=
    continuous_const.mul (continuous_const.add continuous_abs)
  exact (hcont.intervalIntegrable a b).mono_fun' hmeas.restrict
    ((ae_restrict_of_ae hbd).mono fun s hs ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hs)

private lemma abs_integral_sub_le_of_sublinearBound {θ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hmeas : AEStronglyMeasurable θ volume) (hbd : ∀ᵐ s ∂volume, |θ s| ≤ α * (1 + |s|))
    (t₁ t₂ : ℝ) :
    |(∫ s in (0 : ℝ)..t₁, θ s) - (∫ s in (0 : ℝ)..t₂, θ s)| ≤
      α * (1 + max |t₁| |t₂|) * |t₁ - t₂| := by
  have hint01 := intervalIntegrable_of_sublinearBound hα hmeas hbd 0 t₁
  have hint02 := intervalIntegrable_of_sublinearBound hα hmeas hbd 0 t₂
  rw [intervalIntegral.integral_interval_sub_left hint01 hint02, ← Real.norm_eq_abs]
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc t₂ t₁ → ‖θ s‖ ≤ α * (1 + max |t₁| |t₂|) := by
    filter_upwards [hbd] with s hs_bd hs
    rw [Real.norm_eq_abs]
    refine hs_bd.trans (mul_le_mul_of_nonneg_left ?_ hα.le)
    have hs_le : |s| ≤ max |t₁| |t₂| := by
      rcases le_total t₂ t₁ with h21 | h12
      · rw [uIoc_of_le h21, Set.mem_Ioc] at hs
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have := le_max_right |t₁| |t₂|; have := neg_abs_le t₂; linarith [hs.1]
        · have := le_max_left |t₁| |t₂|; have := le_abs_self t₁; linarith [hs.2]
      · rw [uIoc_of_ge h12, Set.mem_Ioc] at hs
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have := le_max_left |t₁| |t₂|; have := neg_abs_le t₁; linarith [hs.1]
        · have := le_max_right |t₁| |t₂|; have := le_abs_self t₂; linarith [hs.2]
    linarith
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hae

private lemma locallyLipschitz_integral_of_sublinearBound {θ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hmeas : AEStronglyMeasurable θ volume) (hbd : ∀ᵐ s ∂volume, |θ s| ≤ α * (1 + |s|)) :
    LocallyLipschitz (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, θ s) := by
  intro t₀
  let C : ℝ≥0 := ⟨α * (1 + (|t₀| + 1)), by positivity⟩
  refine ⟨C, Metric.ball t₀ 1, Metric.ball_mem_nhds t₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t₁ ht₁ t₂ ht₂
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : |t₁| ≤ |t₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at ht₁; linarith [abs_sub_abs_le_abs_sub t₁ t₀]
  have h2 : |t₂| ≤ |t₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at ht₂; linarith [abs_sub_abs_le_abs_sub t₂ t₀]
  refine (abs_integral_sub_le_of_sublinearBound hα hmeas hbd t₁ t₂).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith [max_le h1 h2]) hα.le

/-- Any measurable `θ : ℝ → ℝ` with a.e. sublinear growth `|θ s| ≤ α * (1 + |s|)` integrates to a
locally Lipschitz potential `t ↦ ∫ s in 0..t, θ s` satisfying `HasSublinearClarkeGrowth` with
constant `α` (lines 414–418). -/
theorem hasSublinearClarkeGrowth_integral {θ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hmeas : AEStronglyMeasurable θ volume) (hbd : ∀ᵐ s ∂volume, |θ s| ≤ α * (1 + |s|)) :
    HasSublinearClarkeGrowth (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, θ s) α := by
  have hlip := locallyLipschitz_integral_of_sublinearBound hα hmeas hbd
  refine ⟨hα, hlip, fun s ζ hζ ↦ ?_⟩
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min 1 (ε / (2 * α + 1))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hdir := hζ (-1)
    have hle_dir : TauCeti.clarkeDirDeriv (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, θ r) s (-1) ≤
        α * (1 + |s|) + ε := by
      refine Filter.limsup_le_of_le
        (TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hlip.locallyLipschitzOn
          (mem_univ s) (-1)) ?_
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds s (half_pos hδ))
        (Ioo_mem_nhdsGT (half_pos hδ))] with p ⟨hp_ball, hp_t0, hp_t1⟩
      rw [Metric.mem_ball, Real.dist_eq] at hp_ball
      have h1 : |p.1 + p.2 * (-1)| ≤ |s| + δ := by
        have : p.1 + p.2 * (-1) = s + ((p.1 - s) + (-p.2)) := by ring
        rw [this]
        calc |s + ((p.1 - s) + -p.2)| ≤ |s| + |(p.1 - s) + -p.2| := abs_add_le _ _
          _ ≤ |s| + (|p.1 - s| + |-p.2|) := by gcongr; exact abs_add_le _ _
          _ = |s| + |p.1 - s| + p.2 := by rw [abs_neg, abs_of_pos hp_t0]; ring
          _ ≤ |s| + δ / 2 + δ / 2 := by linarith
          _ = |s| + δ := by ring
      have h2 : |p.1| ≤ |s| + δ := by
        have : p.1 = s + (p.1 - s) := by ring
        rw [this]
        calc |s + (p.1 - s)| ≤ |s| + |p.1 - s| := abs_add_le _ _
          _ ≤ |s| + δ := by linarith
      have hint := abs_integral_sub_le_of_sublinearBound hα hmeas hbd (p.1 + p.2 • (-1)) p.1
      rw [add_sub_cancel_left, smul_eq_mul, abs_mul, abs_neg, abs_one, mul_one,
        abs_of_pos hp_t0] at hint
      have hquot : ((∫ r in (0 : ℝ)..(p.1 + p.2 • (-1)), θ r) - ∫ r in (0 : ℝ)..p.1, θ r) / p.2 ≤
          α * (1 + max |p.1 + p.2 • (-1)| |p.1|) := by
        rw [div_le_iff₀ hp_t0]
        exact (le_abs_self _).trans hint
      have hmax : max |p.1 + p.2 • (-1)| |p.1| ≤ |s| + δ := by
        rw [smul_eq_mul]; exact max_le h1 h2
      have hδ_le : α * δ ≤ ε := by
        have hδ2 : δ ≤ ε / (2 * α + 1) := min_le_right _ _
        calc α * δ ≤ α * (ε / (2 * α + 1)) := mul_le_mul_of_nonneg_left hδ2 hα.le
          _ ≤ (2 * α + 1) * (ε / (2 * α + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε := by field_simp
      calc ((∫ r in (0 : ℝ)..(p.1 + p.2 • (-1)), θ r) - ∫ r in (0 : ℝ)..p.1, θ r) / p.2
          ≤ α * (1 + max |p.1 + p.2 • (-1)| |p.1|) := hquot
        _ ≤ α * (1 + (|s| + δ)) := mul_le_mul_of_nonneg_left (by linarith) hα.le
        _ = α * (1 + |s|) + α * δ := by ring
        _ ≤ α * (1 + |s|) + ε := by linarith
    have hneg1 : ζ (-1) = -(ζ 1) := by simp
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min 1 (ε / (2 * α + 1))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hdir := hζ 1
    have hle_dir : TauCeti.clarkeDirDeriv (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, θ r) s 1 ≤
        α * (1 + |s|) + ε := by
      refine Filter.limsup_le_of_le
        (TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hlip.locallyLipschitzOn
          (mem_univ s) 1) ?_
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds s (half_pos hδ))
        (Ioo_mem_nhdsGT (half_pos hδ))] with p ⟨hp_ball, hp_t0, hp_t1⟩
      rw [Metric.mem_ball, Real.dist_eq] at hp_ball
      have h1 : |p.1 + p.2 * 1| ≤ |s| + δ := by
        have : p.1 + p.2 * 1 = s + ((p.1 - s) + p.2) := by ring
        rw [this]
        calc |s + ((p.1 - s) + p.2)| ≤ |s| + |(p.1 - s) + p.2| := abs_add_le _ _
          _ ≤ |s| + (|p.1 - s| + |p.2|) := by gcongr; exact abs_add_le _ _
          _ = |s| + |p.1 - s| + p.2 := by rw [abs_of_pos hp_t0]; ring
          _ ≤ |s| + δ / 2 + δ / 2 := by linarith
          _ = |s| + δ := by ring
      have h2 : |p.1| ≤ |s| + δ := by
        have : p.1 = s + (p.1 - s) := by ring
        rw [this]
        calc |s + (p.1 - s)| ≤ |s| + |p.1 - s| := abs_add_le _ _
          _ ≤ |s| + δ := by linarith
      have hint := abs_integral_sub_le_of_sublinearBound hα hmeas hbd (p.1 + p.2 • 1) p.1
      rw [add_sub_cancel_left, smul_eq_mul, abs_mul, abs_one, mul_one, abs_of_pos hp_t0] at hint
      have hquot : ((∫ r in (0 : ℝ)..(p.1 + p.2 • 1), θ r) - ∫ r in (0 : ℝ)..p.1, θ r) / p.2 ≤
          α * (1 + max |p.1 + p.2 • 1| |p.1|) := by
        rw [div_le_iff₀ hp_t0, smul_eq_mul]
        exact (le_abs_self _).trans (by simpa only [mul_one] using hint)
      have hmax : max |p.1 + p.2 • 1| |p.1| ≤ |s| + δ := by
        rw [smul_eq_mul]; exact max_le h1 h2
      have hδ_le : α * δ ≤ ε := by
        have hδ2 : δ ≤ ε / (2 * α + 1) := min_le_right _ _
        calc α * δ ≤ α * (ε / (2 * α + 1)) := mul_le_mul_of_nonneg_left hδ2 hα.le
          _ ≤ (2 * α + 1) * (ε / (2 * α + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε := by field_simp
      calc ((∫ r in (0 : ℝ)..(p.1 + p.2 • 1), θ r) - ∫ r in (0 : ℝ)..p.1, θ r) / p.2
          ≤ α * (1 + max |p.1 + p.2 • 1| |p.1|) := hquot
        _ ≤ α * (1 + (|s| + δ)) := mul_le_mul_of_nonneg_left (by linarith) hα.le
        _ = α * (1 + |s|) + α * δ := by ring
        _ ≤ α * (1 + |s|) + ε := by linarith
    have hone1 : ζ 1 = ζ (1 : ℝ) := rfl
    linarith

/-- Filling-in-the-gaps superpotential `j(v, t) = ∫ s in 0..t, β v s` satisfies
`HasSublinearClarkeGrowth (gapPotential β v) α_β` when `β v` is measurable and a.e. linearly bounded
(lines 414–418). -/
theorem hasSublinearClarkeGrowth_gapPotential {β : V → ℝ → ℝ} {α_β : ℝ} (hα : 0 < α_β)
    (hmeas : ∀ v : V, AEStronglyMeasurable (β v) volume)
    (hbd : ∀ v : V, ∀ᵐ s ∂volume, |β v s| ≤ α_β * (1 + |s|)) (v : V) :
    HasSublinearClarkeGrowth (gapPotential β v) α_β :=
  hasSublinearClarkeGrowth_integral hα (hmeas v) (hbd v)

/-- Chang's interval inclusion `\eqref{eqJ}` (lines 438–446): for the filling-in-the-gaps
superpotential `J(φ) = ∑' v, μ(v) * ∫ s in 0..φ(v), β v s`, every subgradient `φStar ∈ ∂J(φ)` is
represented against all `ψ ∈ ℓ^2(V, μ)` by a selection `ξ : V → ℝ` satisfying
`ξ v ∈ [essInfRadius (β v) ε (φ v), essSupRadius (β v) ε (φ v)]` for every `ε > 0`. -/
theorem clarkeSubdiff_sumGapFunctional_subset {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {β : V → ℝ → ℝ} {α_β : ℝ} (hα : 0 < α_β)
    (hmeas : ∀ v : V, AEStronglyMeasurable (β v) volume)
    (hbd : ∀ v : V, ∀ᵐ s ∂volume, |β v s| ≤ α_β * (1 + |s|)) (φ : VertexL2 G)
    {φStar : StrongDual ℝ (VertexL2 G)}
    (hφStar : φStar ∈ TauCeti.clarkeSubdiff (sumGapFunctional G β) φ) :
    ∃ ξ : V → ℝ,
      (∀ v : V, ∀ ε > (0 : ℝ),
        ξ v ∈ Icc (essInfRadius (β v) ε (φ v)) (essSupRadius (β v) ε (φ v))) ∧
      ∀ ψ : VertexL2 G,
        Summable (fun v : V ↦ G.μ v * ξ v * ψ v) ∧ φStar ψ = ∑' v : V, G.μ v * ξ v * ψ v := by
  have hj : ∀ v : V, HasSublinearClarkeGrowth (gapPotential β v) α_β :=
    hasSublinearClarkeGrowth_gapPotential hα hmeas hbd
  let ξ : V → ℝ := fun v ↦ φStar (vertexBasisVec G v) / G.μ v
  have hsum_rep : ∀ ψ : VertexL2 G,
      Summable (fun v : V ↦ G.μ v * ξ v * ψ v) ∧ φStar ψ = ∑' v : V, G.μ v * ξ v * ψ v := by
    intro ψ
    have hsum_vec := (hasSum_smul_vertexBasisVec G ψ).map φStar φStar.continuous
    have hterm : (fun v : V ↦ φStar (ψ v • vertexBasisVec G v)) =
        fun v : V ↦ G.μ v * ξ v * ψ v := by
      ext v; dsimp [ξ]
      rw [φStar.map_smul, smul_eq_mul, mul_div_cancel₀ _ (G.μ_pos v).ne', mul_comm]
    change HasSum (fun v : V ↦ φStar (ψ v • vertexBasisVec G v)) (φStar ψ) at hsum_vec
    rw [hterm] at hsum_vec
    exact ⟨hsum_vec.summable, hsum_vec.tsum_eq.symm⟩
  refine ⟨ξ, fun v ε hε ↦ ?_, hsum_rep⟩
  have hlip_v := (hj v).2.1
  have hsub_v : (ξ v • ContinuousLinearMap.id ℝ ℝ) ∈
      TauCeti.clarkeSubdiff (gapPotential β v) (φ v) := by
    intro r
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    let ψ_v : VertexL2 G := (r / G.μ v) • vertexBasisVec G v
    have hpair : φStar ψ_v = r * ξ v := by
      dsimp [ψ_v, ξ]
      rw [φStar.map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_comm r, mul_div_assoc]; ring
    have hdir := hpair ▸ hφStar ψ_v
    have hquot_eq : ∀ p : VertexL2 G × ℝ,
        sumGapFunctional G β (p.1 + p.2 • ψ_v) - sumGapFunctional G β p.1 =
          G.μ v * (gapPotential β v (p.1 v + p.2 * (r / G.μ v)) - gapPotential β v (p.1 v)) := by
      intro p
      have hs1 : Summable (fun w : V ↦ G.μ w * gapPotential β w ((p.1 + p.2 • ψ_v) w)) := by
        refine Summable.of_norm_bounded
          (((weightedL2_summable_sq (p.1 + p.2 • ψ_v)).mul_left (2 * α_β)).add
            (hμ.mul_left α_β)) fun w ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos w)]
        have h0 := abs_apply_le_of_hasSublinearClarkeGrowth (hj w) ((p.1 + p.2 • ψ_v) w)
        have hgap0 : gapPotential β w 0 = 0 := by simp [gapPotential]
        rw [hgap0, abs_zero, zero_add] at h0
        have hμw := (G.μ_pos w).le; have hαw := hα.le
        have hq : (1 + |(p.1 + p.2 • ψ_v) w|) * |(p.1 + p.2 • ψ_v) w| ≤
            1 + 2 * ((p.1 + p.2 • ψ_v) w) ^ 2 := by
          nlinarith [sq_nonneg (|(p.1 + p.2 • ψ_v) w| - 1), sq_abs ((p.1 + p.2 • ψ_v) w)]
        calc G.μ w * |gapPotential β w ((p.1 + p.2 • ψ_v) w)|
            ≤ G.μ w * (α_β * ((1 + |(p.1 + p.2 • ψ_v) w|) * |(p.1 + p.2 • ψ_v) w|)) := by
              gcongr; linarith
          _ ≤ G.μ w * (α_β * (1 + 2 * ((p.1 + p.2 • ψ_v) w) ^ 2)) := by gcongr
          _ = 2 * α_β * (G.μ w * ((p.1 + p.2 • ψ_v) w) ^ 2) + α_β * G.μ w := by ring
      have hs0 : Summable (fun w : V ↦ G.μ w * gapPotential β w (p.1 w)) := by
        refine Summable.of_norm_bounded
          (((weightedL2_summable_sq p.1).mul_left (2 * α_β)).add (hμ.mul_left α_β)) fun w ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos w)]
        have h0 := abs_apply_le_of_hasSublinearClarkeGrowth (hj w) (p.1 w)
        have hgap0 : gapPotential β w 0 = 0 := by simp [gapPotential]
        rw [hgap0, abs_zero, zero_add] at h0
        have hμw := (G.μ_pos w).le; have hαw := hα.le
        have hq : (1 + |p.1 w|) * |p.1 w| ≤ 1 + 2 * (p.1 w) ^ 2 := by
          nlinarith [sq_nonneg (|p.1 w| - 1), sq_abs (p.1 w)]
        calc G.μ w * |gapPotential β w (p.1 w)|
            ≤ G.μ w * (α_β * ((1 + |p.1 w|) * |p.1 w|)) := by gcongr; linarith
          _ ≤ G.μ w * (α_β * (1 + 2 * (p.1 w) ^ 2)) := by gcongr
          _ = 2 * α_β * (G.μ w * (p.1 w) ^ 2) + α_β * G.μ w := by ring
      rw [sumGapFunctional, sumGapFunctional, ← hs1.tsum_sub hs0]
      rw [tsum_eq_single v]
      · dsimp [ψ_v]
        simp only [WeightedLp.add_apply, WeightedLp.smul_apply, vertexBasisVec_apply, ↓reduceIte,
          mul_one]
        ring
      · intro w hw
        have hψw : ψ_v w = 0 := by
          dsimp [ψ_v]; rw [WeightedLp.smul_apply, vertexBasisVec_apply]; simp [hw]
        simp [WeightedLp.add_apply, hψw]
    have hdir_le : TauCeti.clarkeDirDeriv (sumGapFunctional G β) φ ψ_v ≤
        TauCeti.clarkeDirDeriv (gapPotential β v) (φ v) r := by
      have hsmul : r = G.μ v • (r / G.μ v) := by
        rw [smul_eq_mul, mul_div_cancel₀ _ (G.μ_pos v).ne']
      rw [hsmul, clarkeDirDeriv_smul_pos_of_locallyLipschitz hlip_v (φ v) (r / G.μ v) (G.μ_pos v)]
      have hmap : Tendsto (fun p : VertexL2 G × ℝ ↦ (p.1 v, p.2))
          (𝓝 φ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (φ v) ×ˢ 𝓝[>] (0 : ℝ)) :=
        (((continuous_vertexL2_eval G v).tendsto φ).comp tendsto_fst).prodMk tendsto_snd
      have hfun_eq : (fun p : VertexL2 G × ℝ ↦
          (sumGapFunctional G β (p.1 + p.2 • ψ_v) - sumGapFunctional G β p.1) / p.2) =
          (fun q : ℝ × ℝ ↦
            G.μ v * ((gapPotential β v (q.1 + q.2 • (r / G.μ v)) - gapPotential β v q.1) / q.2)) ∘
            (fun p : VertexL2 G × ℝ ↦ (p.1 v, p.2)) := by
        ext p; simp [Function.comp_apply, hquot_eq p, mul_div_assoc]
      rw [TauCeti.clarkeDirDeriv_def, hfun_eq]
      obtain ⟨M_lo, hM_lo⟩ := TauCeti.isBoundedUnder_ge_clarkeDirDeriv isOpen_univ
        hlip_v.locallyLipschitzOn (mem_univ (φ v)) (r / G.μ v)
      have hb_lo : (𝓝 φ ×ˢ 𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) ((fun q : ℝ × ℝ ↦
          G.μ v * ((gapPotential β v (q.1 + q.2 • (r / G.μ v)) - gapPotential β v q.1) / q.2)) ∘
          fun p : VertexL2 G × ℝ ↦ (p.1 v, p.2)) :=
        ⟨G.μ v * M_lo, (hmap.eventually hM_lo).mono fun _ hq ↦
          mul_le_mul_of_nonneg_left hq (G.μ_pos v).le⟩
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      refine Filter.limsup_le_of_le hb_lo.isCoboundedUnder_le ?_
      have hlt : Filter.limsup (fun q : ℝ × ℝ ↦
          (gapPotential β v (q.1 + q.2 • (r / G.μ v)) - gapPotential β v q.1) / q.2)
          (𝓝 (φ v) ×ˢ 𝓝[>] (0 : ℝ)) <
          TauCeti.clarkeDirDeriv (gapPotential β v) (φ v) (r / G.μ v) + δ / G.μ v := by
        rw [← TauCeti.clarkeDirDeriv_def]
        exact lt_add_of_pos_right _ (div_pos hδ (G.μ_pos v))
      have hev := Filter.eventually_lt_of_limsup_lt hlt
        (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hlip_v.locallyLipschitzOn
          (mem_univ (φ v)) (r / G.μ v))
      refine (hmap.eventually hev).mono fun p hq ↦ ?_
      dsimp only [Function.comp_apply]
      calc G.μ v * ((gapPotential β v (p.1 v + p.2 • (r / G.μ v)) - gapPotential β v (p.1 v)) / p.2)
          ≤ G.μ v * (TauCeti.clarkeDirDeriv (gapPotential β v) (φ v) (r / G.μ v) +
              δ / G.μ v) := mul_le_mul_of_nonneg_left hq.le (G.μ_pos v).le
        _ = G.μ v * TauCeti.clarkeDirDeriv (gapPotential β v) (φ v) (r / G.μ v) + δ := by
            rw [mul_add, mul_div_cancel₀ _ (G.μ_pos v).ne']
    linarith
  have hbound_c : ∀ c : ℝ,
      (∀ᵐ s ∂(volume.restrict (Metric.closedBall (φ v) ε)), β v s ≤ c) → ξ v ≤ c := by
    intro c hc
    have hdir := hsub_v 1
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hdir
    have hdir_le_c : TauCeti.clarkeDirDeriv (gapPotential β v) (φ v) 1 ≤ c := by
      refine Filter.limsup_le_of_le
        (TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hlip_v.locallyLipschitzOn
          (mem_univ (φ v)) 1) ?_
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (φ v) (half_pos hε))
        (Ioo_mem_nhdsGT (half_pos hε))] with p ⟨hp_ball, hp_t0, hp_t1⟩
      rw [Metric.mem_ball, Real.dist_eq] at hp_ball
      have hint01 := intervalIntegrable_of_sublinearBound hα (hmeas v) (hbd v) 0 (p.1 + p.2 • 1)
      have hint00 := intervalIntegrable_of_sublinearBound hα (hmeas v) (hbd v) 0 p.1
      rw [gapPotential, gapPotential,
        intervalIntegral.integral_interval_sub_left hint01 hint00, smul_eq_mul, mul_one,
        div_le_iff₀ hp_t0]
      have hle_p : p.1 ≤ p.1 + p.2 := by linarith
      have hint_p := intervalIntegrable_of_sublinearBound hα (hmeas v) (hbd v) p.1 (p.1 + p.2)
      have hsub_ball : Ioc p.1 (p.1 + p.2) ⊆ Metric.closedBall (φ v) ε := by
        intro s hs
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        have := (abs_le.mp hp_ball.le).1
        have := (abs_le.mp hp_ball.le).2
        constructor <;> linarith [hs.1, hs.2]
      have hae_ioc : ∀ᵐ s ∂(volume.restrict (Ioc p.1 (p.1 + p.2))), β v s ≤ c :=
        ae_restrict_of_ae_restrict_of_subset hsub_ball hc
      have h_int_le : (∫ s in p.1..(p.1 + p.2), β v s) ≤ ∫ _ in p.1..(p.1 + p.2), c := by
        rw [intervalIntegral.integral_of_le hle_p, intervalIntegral.integral_of_le hle_p]
        exact integral_mono_ae hint_p.1 (integrableOn_const (by simp)) hae_ioc
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h_int_le
    exact hdir.trans hdir_le_c
  have hbound_c' : ∀ c : ℝ,
      (∀ᵐ s ∂(volume.restrict (Metric.closedBall (φ v) ε)), c ≤ β v s) → c ≤ ξ v := by
    intro c hc
    have hdir := hsub_v (-1)
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hdir
    have hdir_le_neg : TauCeti.clarkeDirDeriv (gapPotential β v) (φ v) (-1) ≤ -c := by
      refine Filter.limsup_le_of_le
        (TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hlip_v.locallyLipschitzOn
          (mem_univ (φ v)) (-1)) ?_
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (φ v) (half_pos hε))
        (Ioo_mem_nhdsGT (half_pos hε))] with p ⟨hp_ball, hp_t0, hp_t1⟩
      rw [Metric.mem_ball, Real.dist_eq] at hp_ball
      have hint01 := intervalIntegrable_of_sublinearBound hα (hmeas v) (hbd v) 0 (p.1 + p.2 • (-1))
      have hint00 := intervalIntegrable_of_sublinearBound hα (hmeas v) (hbd v) 0 p.1
      rw [gapPotential, gapPotential,
        intervalIntegral.integral_interval_sub_left hint01 hint00, smul_eq_mul,
        div_le_iff₀ hp_t0]
      have hle_p : p.1 + p.2 * (-1) ≤ p.1 := by linarith
      rw [intervalIntegral.integral_symm (p.1 + p.2 * (-1)) p.1]
      have hint_p :=
        intervalIntegrable_of_sublinearBound hα (hmeas v) (hbd v) (p.1 + p.2 * (-1)) p.1
      have hsub_ball : Ioc (p.1 + p.2 * (-1)) p.1 ⊆ Metric.closedBall (φ v) ε := by
        intro s hs
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        have := (abs_le.mp hp_ball.le).1
        have := (abs_le.mp hp_ball.le).2
        constructor <;> linarith [hs.1, hs.2]
      have hae_ioc : ∀ᵐ s ∂(volume.restrict (Ioc (p.1 + p.2 * (-1)) p.1)), c ≤ β v s :=
        ae_restrict_of_ae_restrict_of_subset hsub_ball hc
      have h_int_ge :
          (∫ _ in (p.1 + p.2 * (-1))..p.1, c) ≤ ∫ s in (p.1 + p.2 * (-1))..p.1, β v s := by
        rw [intervalIntegral.integral_of_le hle_p, intervalIntegral.integral_of_le hle_p]
        exact integral_mono_ae (integrableOn_const (by simp)) hint_p.1 hae_ioc
      have hconst_val : (∫ _ in (p.1 + p.2 * (-1))..p.1, c) = c * p.2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      linarith
    linarith
  have hnonempty_sup :
      {c : ℝ | ∀ᵐ s ∂(volume.restrict (Metric.closedBall (φ v) ε)), β v s ≤ c}.Nonempty := by
    refine ⟨α_β * (1 + |φ v| + ε), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (hbd v)] with
      s hs hs_bd
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    have hs_abs : |s| ≤ |φ v| + ε := by
      have : s = φ v + (s - φ v) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    exact (le_abs_self _).trans (hs_bd.trans (mul_le_mul_of_nonneg_left (by linarith) hα.le))
  have hnonempty_inf :
      {c : ℝ | ∀ᵐ s ∂(volume.restrict (Metric.closedBall (φ v) ε)), c ≤ β v s}.Nonempty := by
    refine ⟨-(α_β * (1 + |φ v| + ε)), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (hbd v)] with
      s hs hs_bd
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    have hs_abs : |s| ≤ |φ v| + ε := by
      have : s = φ v + (s - φ v) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have h1 := (abs_le.mp (hs_bd.trans
      (mul_le_mul_of_nonneg_left (by linarith : 1 + |s| ≤ 1 + |φ v| + ε) hα.le))).1
    linarith
  exact ⟨csSup_le hnonempty_inf hbound_c', le_csInf hnonempty_sup hbound_c⟩

private lemma bdd_essInfRadius_of_sublinear {θ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hbd : ∀ᵐ s ∂volume, |θ s| ≤ α * (1 + |s|)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    {c : ℝ | ∀ᵐ s ∂(volume.restrict (Metric.closedBall t ε)), c ≤ θ s}.Nonempty ∧
      BddAbove {c : ℝ | ∀ᵐ s ∂(volume.restrict (Metric.closedBall t ε)), c ≤ θ s} := by
  have hvol_pos : volume (Metric.closedBall t ε) ≠ 0 := by
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hnebot : (ae (volume.restrict (Metric.closedBall t ε))).NeBot := by
    refine ae_neBot.mpr fun h0 ↦ hvol_pos ?_
    simpa only [Measure.restrict_apply measurableSet_closedBall, Set.inter_self,
      FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun m : Measure ℝ ↦ m (Metric.closedBall t ε)) h0
  constructor
  · refine ⟨-(α * (1 + |t| + ε)), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hbd] with
      s hs hs_bd
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    have hs_abs : |s| ≤ |t| + ε := by
      have : s = t + (s - t) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have h1 := (abs_le.mp (hs_bd.trans
      (mul_le_mul_of_nonneg_left (by linarith : 1 + |s| ≤ 1 + |t| + ε) hα.le))).1
    linarith
  · refine ⟨α * (1 + |t| + ε), fun c hc ↦ ?_⟩
    have hae : ∀ᵐ s ∂(volume.restrict (Metric.closedBall t ε)), θ s ≤ α * (1 + |t| + ε) := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hbd] with
        s hs hs_bd
      rw [Metric.mem_closedBall, Real.dist_eq] at hs
      have hs_abs : |s| ≤ |t| + ε := by
        have : s = t + (s - t) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by linarith)
      exact (le_abs_self _).trans (hs_bd.trans (mul_le_mul_of_nonneg_left (by linarith) hα.le))
    have ⟨s, hs1, hs2⟩ := @Filter.Eventually.exists _ _ _ hnebot (hc.and hae)
    linarith

private lemma bdd_essSupRadius_of_sublinear {θ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hbd : ∀ᵐ s ∂volume, |θ s| ≤ α * (1 + |s|)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    {c : ℝ | ∀ᵐ s ∂(volume.restrict (Metric.closedBall t ε)), θ s ≤ c}.Nonempty ∧
      BddBelow {c : ℝ | ∀ᵐ s ∂(volume.restrict (Metric.closedBall t ε)), θ s ≤ c} := by
  have hvol_pos : volume (Metric.closedBall t ε) ≠ 0 := by
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hnebot : (ae (volume.restrict (Metric.closedBall t ε))).NeBot := by
    refine ae_neBot.mpr fun h0 ↦ hvol_pos ?_
    simpa only [Measure.restrict_apply measurableSet_closedBall, Set.inter_self,
      FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun m : Measure ℝ ↦ m (Metric.closedBall t ε)) h0
  constructor
  · refine ⟨α * (1 + |t| + ε), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hbd] with
      s hs hs_bd
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    have hs_abs : |s| ≤ |t| + ε := by
      have : s = t + (s - t) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    exact (le_abs_self _).trans (hs_bd.trans (mul_le_mul_of_nonneg_left (by linarith) hα.le))
  · refine ⟨-(α * (1 + |t| + ε)), fun c hc ↦ ?_⟩
    have hae : ∀ᵐ s ∂(volume.restrict (Metric.closedBall t ε)), -(α * (1 + |t| + ε)) ≤ θ s := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hbd] with
        s hs hs_bd
      rw [Metric.mem_closedBall, Real.dist_eq] at hs
      have hs_abs : |s| ≤ |t| + ε := by
        have : s = t + (s - t) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by linarith)
      have h1 := (abs_le.mp (hs_bd.trans
        (mul_le_mul_of_nonneg_left (by linarith : 1 + |s| ≤ 1 + |t| + ε) hα.le))).1
      linarith
    have ⟨s, hs1, hs2⟩ := @Filter.Eventually.exists _ _ _ hnebot (hc.and hae)
    linarith

private lemma essInfRadius_antitone {θ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hbd : ∀ᵐ s ∂volume, |θ s| ≤ α * (1 + |s|)) (t : ℝ) {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) :
    essInfRadius θ ε₂ t ≤ essInfRadius θ ε₁ t := by
  have hb1 := bdd_essInfRadius_of_sublinear hα hbd t h1
  have hb2 := bdd_essInfRadius_of_sublinear hα hbd t (h1.trans_le h12)
  refine csSup_le hb2.1 fun c hc ↦ le_csSup hb1.2 ?_
  exact ae_restrict_of_ae_restrict_of_subset (Metric.closedBall_subset_closedBall h12) hc

private lemma essSupRadius_monotone {θ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hbd : ∀ᵐ s ∂volume, |θ s| ≤ α * (1 + |s|)) (t : ℝ) {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) :
    essSupRadius θ ε₁ t ≤ essSupRadius θ ε₂ t := by
  have hb1 := bdd_essSupRadius_of_sublinear hα hbd t h1
  have hb2 := bdd_essSupRadius_of_sublinear hα hbd t (h1.trans_le h12)
  refine le_csInf hb2.1 fun c hc ↦ csInf_le hb1.2 ?_
  exact ae_restrict_of_ae_restrict_of_subset (Metric.closedBall_subset_closedBall h12) hc

/-- Convergence and envelope bounds for Chang's interval inclusion `\eqref{eqJ}` (lines 429–446):
every subgradient `φStar ∈ ∂J(φ)` is represented against all `ψ ∈ ℓ^2(V, μ)` by a selection
`ξ : V → ℝ` satisfying `ξ v ∈ [gapLower (β v) (φ v), gapUpper (β v) (φ v)]` at every vertex. -/
theorem clarkeSubdiff_sumGapFunctional_subset_gapEnvelope {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {β : V → ℝ → ℝ} {α_β : ℝ} (hα : 0 < α_β)
    (hmeas : ∀ v : V, AEStronglyMeasurable (β v) volume)
    (hbd : ∀ v : V, ∀ᵐ s ∂volume, |β v s| ≤ α_β * (1 + |s|)) (φ : VertexL2 G)
    {φStar : StrongDual ℝ (VertexL2 G)}
    (hφStar : φStar ∈ TauCeti.clarkeSubdiff (sumGapFunctional G β) φ) :
    ∃ ξ : V → ℝ,
      (∀ v : V, ξ v ∈ Icc (gapLower (β v) (φ v)) (gapUpper (β v) (φ v))) ∧
      ∀ ψ : VertexL2 G,
        Summable (fun v : V ↦ G.μ v * ξ v * ψ v) ∧ φStar ψ = ∑' v : V, G.μ v * ξ v * ψ v := by
  obtain ⟨ξ, hξ_rad, hξ_rep⟩ :=
    clarkeSubdiff_sumGapFunctional_subset hμ hα hmeas hbd φ hφStar
  refine ⟨ξ, fun v ↦ ?_, hξ_rep⟩
  have hIoo_ne : (Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  have hanti_inf : AntitoneOn (fun ε ↦ essInfRadius (β v) ε (φ v)) (Ioo 0 1) := by
    intro ε₁ h1 ε₂ h2 h12
    exact essInfRadius_antitone hα (hbd v) (φ v) h1.1 h12
  have hbdd_inf : BddAbove ((fun ε ↦ essInfRadius (β v) ε (φ v)) '' Ioo 0 1) := by
    refine ⟨ξ v, ?_⟩
    rintro _ ⟨ε, hε, rfl⟩
    exact (hξ_rad v ε hε.1).1
  have hlim_inf : Tendsto (fun ε ↦ essInfRadius (β v) ε (φ v)) (𝓝[>] (0 : ℝ))
      (𝓝 (sSup ((fun ε ↦ essInfRadius (β v) ε (φ v)) '' Ioo 0 1))) :=
    hanti_inf.tendsto_nhdsWithin_Ioo_right hIoo_ne hbdd_inf
  have hmono_sup : MonotoneOn (fun ε ↦ essSupRadius (β v) ε (φ v)) (Ioo 0 1) := by
    intro ε₁ h1 ε₂ h2 h12
    exact essSupRadius_monotone hα (hbd v) (φ v) h1.1 h12
  have hbdd_sup : BddBelow ((fun ε ↦ essSupRadius (β v) ε (φ v)) '' Ioo 0 1) := by
    refine ⟨ξ v, ?_⟩
    rintro _ ⟨ε, hε, rfl⟩
    exact (hξ_rad v ε hε.1).2
  have hlim_sup : Tendsto (fun ε ↦ essSupRadius (β v) ε (φ v)) (𝓝[>] (0 : ℝ))
      (𝓝 (sInf ((fun ε ↦ essSupRadius (β v) ε (φ v)) '' Ioo 0 1))) :=
    hmono_sup.tendsto_nhdsWithin_Ioo_right hIoo_ne hbdd_sup
  refine ⟨?_, ?_⟩
  · rw [gapLower, hlim_inf.limUnder_eq]
    refine le_of_tendsto hlim_inf ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact (hξ_rad v ε hε).1
  · rw [gapUpper, hlim_sup.limUnder_eq]
    refine ge_of_tendsto hlim_sup ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact (hξ_rad v ε hε).2

end FillingInTheGaps

end Papers.arxiv_2106_05136
