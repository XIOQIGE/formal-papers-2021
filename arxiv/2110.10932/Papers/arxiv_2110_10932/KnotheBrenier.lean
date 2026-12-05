module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10932.KnotheMap
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Papers.arxiv_2110_10932.KnotheBrenierAux
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import PaperLib.MeasureTheory.OptimalTransport.OneDimUniqueness

/-!
# Convergence of Degenerated Quadratic Optimal Transport to Knothe–Rosenblatt

Formalizes Theorem `\label{th_KnotheToBrenier}` (`neurips_2021.tex:203-211`,
Carlier–Galichon–Santambrogio 2010; Santambrogio 2015 Theorem 2.23): optimal plans for
`c_t(x, y) = ∑ i, λ_i(t) (x_i - y_i)^2` converge weakly to `knotheCoupling d μ ν`, and Monge maps
converge in `L^2(μ)` to `knotheMap d μ ν`.

## Main declarations

* `Papers.arxiv_2110_10932.degeneratedQuadCost`
* `Papers.arxiv_2110_10932.knotheToBrenier_tendsto_probabilityMeasure`
* `Papers.arxiv_2110_10932.knotheToBrenier_tendsto`
* `Papers.arxiv_2110_10932.knotheToBrenier_L2_tendsto`

## Source correspondence

* `neurips_2021.tex:203-211`.
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

/-! ### Degenerated quadratic cost -/

/-- Weighted quadratic transport cost `∑ i : Fin d, w i * (x i - y i) ^ 2`
(`neurips_2021.tex:205`). -/
def degeneratedQuadCost {d : ℕ} (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, w i * (x i - y i) ^ 2

lemma degeneratedQuadCost_def {d : ℕ} (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    degeneratedQuadCost w x y = ∑ i : Fin d, w i * (x i - y i) ^ 2 := by rfl

@[simp]
lemma degeneratedQuadCost_apply {d : ℕ} (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    degeneratedQuadCost w x y = ∑ i : Fin d, w i * (x i - y i) ^ 2 := by rfl

lemma degeneratedQuadCost_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ degeneratedQuadCost w x y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

theorem continuous_degeneratedQuadCost {d : ℕ} (w : Fin d → ℝ) :
    Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      degeneratedQuadCost w z.1 z.2 := by
  simp only [degeneratedQuadCost_def]
  induction Finset.univ (α := Fin d) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (continuous_const.mul ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      continuous_fst).sub ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      continuous_snd)).pow 2)).add ih

/-! ### Bounded-support and inductive-step helpers -/

private lemma integral_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ρ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) ρ ∧
      ∫ z, (∑ i ∈ s, f i z) ∂ρ = ∑ i ∈ s, ∫ z, f i z ∂ρ := by classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]; exact ⟨integrable_zero _ _ _, trivial⟩
  | insert i s hi ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i s); simp only [Finset.sum_insert hi]
    exact ⟨hi_int.add hs_int, by rw [integral_add hi_int hs_int, hs_eq]⟩

private lemma exists_closedBall_superset_of_isCompact {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_cpt : ∃ Kμ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kμ ∧ μ Kμᶜ = 0)
    (hν_cpt : ∃ Kν : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kν ∧ ν Kνᶜ = 0) :
    ∃ R : ℝ, 0 ≤ R ∧ μ (Metric.closedBall 0 R)ᶜ = 0 ∧ ν (Metric.closedBall 0 R)ᶜ = 0 := by
  rcases hμ_cpt with ⟨Kμ, hKμ, hμ0⟩; rcases hν_cpt with ⟨Kν, hKν, hν0⟩
  obtain ⟨R, hR⟩ := (hKμ.union hKν).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      Metric.closedBall 0 (max R 0) := Metric.closedBall_subset_closedBall (le_max_left R 0)
  exact ⟨max R 0, le_max_right R 0,
    measure_mono_null (compl_subset_compl.mpr ((subset_union_left.trans hR).trans hB)) hμ0,
    measure_mono_null (compl_subset_compl.mpr ((subset_union_right.trans hR).trans hB)) hν0⟩

private lemma coord_sub_sq_le_of_norm_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (i : Fin d) : (x i - y i) ^ 2 ≤ (2 * R) ^ 2 := by
  have hx' : |x i| ≤ R := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
  have hy' : |y i| ≤ R := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y i).trans hy
  have hdiff : |x i - y i| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
  simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) hdiff

private lemma integrable_degeneratedQuadCost_of_isCoupling {d : ℕ} (w : Fin d → ℝ)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π μ ν) {R : ℝ}
    (hμR : μ (Metric.closedBall 0 R)ᶜ = 0) (hνR : ν (Metric.closedBall 0 R)ᶜ = 0) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      degeneratedQuadCost w z.1 z.2) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine Integrable.of_bound (continuous_degeneratedQuadCost w).aestronglyMeasurable
    ((∑ i : Fin d, |w i|) * (2 * R) ^ 2) ?_
  filter_upwards [ae_norm_le_of_isCoupling hπ hμR hνR] with z ⟨hz1, hz2⟩
  rw [Real.norm_eq_abs, degeneratedQuadCost_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (z.1 i - z.2 i))]
  exact mul_le_mul_of_nonneg_left (coord_sub_sq_le_of_norm_le hz1 hz2 i) (abs_nonneg _)

private lemma integral_degeneratedQuadCost_le_of_isOptimalCoupling {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {π₀ π₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hopt : IsOptimalCoupling (fun z ↦ ENNReal.ofReal (degeneratedQuadCost w z.1 z.2)) π₀ μ ν)
    (hπ₁ : IsCoupling π₁ μ ν) {R : ℝ}
    (hμR : μ (Metric.closedBall 0 R)ᶜ = 0) (hνR : ν (Metric.closedBall 0 R)ᶜ = 0) :
    ∫ z, degeneratedQuadCost w z.1 z.2 ∂π₀ ≤ ∫ z, degeneratedQuadCost w z.1 z.2 ∂π₁ := by
  have : IsProbabilityMeasure π₀ := hopt.toIsCoupling.isProbabilityMeasure
  have : IsProbabilityMeasure π₁ := hπ₁.isProbabilityMeasure
  have hnn : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ degeneratedQuadCost w z.1 z.2 := fun z ↦ degeneratedQuadCost_nonneg hw z.1 z.2
  have hle := hopt.lintegral_le hπ₁
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_degeneratedQuadCost_of_isCoupling w hopt.toIsCoupling hμR hνR) (.of_forall hnn),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_degeneratedQuadCost_of_isCoupling w hπ₁ hμR hνR) (.of_forall hnn),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn)] at hle; exact hle

private lemma prefix_cost_ineq_of_tendsto {d k : ℕ} (hk1 : k + 1 ≤ d)
    {ι : Type*} (l : Filter ι) [l.NeBot] (w : Fin d → ι → ℝ) (hw_pos : ∀ i t, 0 < w i t)
    (hw_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d,
      Tendsto (fun t ↦ w ⟨i.1 + 1, hi⟩ t / w i t) l (𝓝 0))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) (hμR : μ (Metric.closedBall 0 R)ᶜ = 0)
    (hνR : ν (Metric.closedBall 0 R)ᶜ = 0)
    (γ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hγ : ∀ t, IsOptimalCoupling
      (fun z ↦ ENNReal.ofReal (degeneratedQuadCost (fun i ↦ w i t) z.1 z.2))
      (γ t : Measure _) μ ν)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hP_c : IsCoupling (P : Measure _) μ ν) (hP_lim : Tendsto γ l (𝓝 P))
    (ηs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)))
    (hηs_opt : ∀ t, IsOptimalCoupling
      (fun p ↦ ENNReal.ofReal (degeneratedQuadCost
        (fun j ↦ w (Fin.castLE (Nat.le_of_succ_le hk1) j) t) p.1 p.2))
      (ηs t : Measure _) (μ.map (prefixProj k (Nat.le_of_succ_le hk1)))
      (ν.map (prefixProj k (Nat.le_of_succ_le hk1))))
    (η₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)))
    (hη₀_c : IsCoupling (η₀ : Measure _) (μ.map (prefixProj k (Nat.le_of_succ_le hk1)))
      (ν.map (prefixProj k (Nat.le_of_succ_le hk1))))
    (hηs_lim : Tendsto ηs l (𝓝 η₀)) :
    ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2 ∂(P : Measure _) ≤
      ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        (wassersteinEDist 2
          (condDistrib Prod.snd Prod.fst ((μ.map (prefixProj (k + 1) hk1)).map
            (splitLastEquiv k)) p.1)
          (condDistrib Prod.snd Prod.fst ((ν.map (prefixProj (k + 1) hk1)).map
            (splitLastEquiv k)) p.2) ^ (2 : ℝ)).toReal ∂(η₀ : Measure _) := by
  let hk : k ≤ d := Nat.le_of_succ_le hk1
  let Ed := EuclideanSpace ℝ (Fin d); let Ek := EuclideanSpace ℝ (Fin k)
  let μk := μ.map (prefixProj k hk); let νk := ν.map (prefixProj k hk)
  let μk1 := μ.map (prefixProj (k + 1) hk1); let νk1 := ν.map (prefixProj (k + 1) hk1)
  let κμ := condDistrib Prod.snd Prod.fst (μk1.map (splitLastEquiv k))
  let κν := condDistrib Prod.snd Prod.fst (νk1.map (splitLastEquiv k))
  have hκμR : ∀ᵐ x ∂μk, κμ x (Icc (-R) R)ᶜ = 0 := by
    dsimp only [μk]; rw [← map_initProj_prefixProj hk1 μ]
    exact ae_condDistrib_lastProj_Icc (map_prefixProj_closedBall_null hk1 hμR)
  have hκνR : ∀ᵐ y ∂νk, κν y (Icc (-R) R)ᶜ = 0 := by
    dsimp only [νk]; rw [← map_initProj_prefixProj hk1 ν]
    exact ae_condDistrib_lastProj_Icc (map_prefixProj_closedBall_null hk1 hνR)
  have hpoint_le : ∀ t : ι,
      ∫ z : Ed × Ed, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2 ∂(γ t : Measure _) ≤
        (∫ p : Ek × Ek, (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal
          ∂(ηs t : Measure _)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1),
            (w i t / w ⟨k, hk1⟩ t) * (2 * R) ^ 2 := by
    intro t
    obtain ⟨γt, hγt_c, hγt_pref, hγt_k⟩ :=
      exists_competitor_coupling hk1 hμR hνR (hηs_opt t).toIsCoupling
    have : IsProbabilityMeasure γt := hγt_c.isProbabilityMeasure
    have hopt_l := integral_degeneratedQuadCost_le_of_isOptimalCoupling
      (fun i ↦ (hw_pos i t).le) (hγ t) hγt_c hμR hνR
    have hexpand : ∀ {π : Measure (Ed × Ed)}, IsCoupling π μ ν →
        ∫ z : Ed × Ed, degeneratedQuadCost (fun i ↦ w i t) z.1 z.2 ∂π =
          (∑ j : Fin k, w (Fin.castLE hk j) t *
              ∫ z : Ed × Ed, (z.1 (Fin.castLE hk j) - z.2 (Fin.castLE hk j)) ^ 2 ∂π) +
            w ⟨k, hk1⟩ t * ∫ z : Ed × Ed, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2 ∂π +
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1),
              w i t * ∫ z : Ed × Ed, (z.1 i - z.2 i) ^ 2 ∂π := fun {π} hπ ↦ by
      simp_rw [degeneratedQuadCost_def]
      rw [(integral_finset_sum_eq Finset.univ fun i _ ↦
        (integrable_coord_sub_sq_of_isCoupling i hπ hμR hνR).const_mul _).2]
      simp_rw [integral_const_mul]; exact finset_sum_split hk1 _
    have hpref_eq : ∀ {π : Measure (Ed × Ed)}, IsCoupling π μ ν →
        (∑ j : Fin k, w (Fin.castLE hk j) t *
            ∫ z : Ed × Ed, (z.1 (Fin.castLE hk j) - z.2 (Fin.castLE hk j)) ^ 2 ∂π) =
          ∫ p : Ek × Ek, degeneratedQuadCost (fun j ↦ w (Fin.castLE hk j) t) p.1 p.2
            ∂(π.map (Prod.map (prefixProj k hk) (prefixProj k hk))) := fun {π} hπ ↦ by
      have hπk_c := hπ.map (prefixProj k hk).continuous.measurable
        (prefixProj k hk).continuous.measurable
      simp_rw [degeneratedQuadCost_def]
      rw [(integral_finset_sum_eq Finset.univ fun j _ ↦ (integrable_coord_sub_sq_of_isCoupling j
        hπk_c (map_prefixProj_closedBall_null hk hμR)
        (map_prefixProj_closedBall_null hk hνR)).const_mul _).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcont_j : Continuous fun p : Ek × Ek ↦ (p.1 j - p.2 j) ^ 2 :=
        (((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).comp continuous_fst).sub
          ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).comp continuous_snd)).pow 2
      rw [integral_const_mul]; congr 1
      rw [integral_map ((prefixProj k hk).continuous.measurable.prodMap
        (prefixProj k hk).continuous.measurable).aemeasurable hcont_j.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun z ↦ by
        simp [Prod.map_fst, Prod.map_snd, prefixProj_apply])
    have hpref_le : (∑ j : Fin k, w (Fin.castLE hk j) t *
          ∫ z : Ed × Ed, (z.1 (Fin.castLE hk j) - z.2 (Fin.castLE hk j)) ^ 2 ∂γt) ≤
        ∑ j : Fin k, w (Fin.castLE hk j) t * ∫ z : Ed × Ed,
          (z.1 (Fin.castLE hk j) - z.2 (Fin.castLE hk j)) ^ 2 ∂(γ t : Measure _) := by
      rw [hpref_eq hγt_c, hpref_eq (hγ t).toIsCoupling, hγt_pref]
      exact integral_degeneratedQuadCost_le_of_isOptimalCoupling (fun j ↦ (hw_pos _ t).le)
        (hηs_opt t) ((hγ t).toIsCoupling.map (prefixProj k hk).continuous.measurable
          (prefixProj k hk).continuous.measurable)
        (map_prefixProj_closedBall_null hk hμR) (map_prefixProj_closedBall_null hk hνR)
    have htail_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1),
        w i t * ∫ z : Ed × Ed, (z.1 i - z.2 i) ^ 2 ∂(γ t : Measure _) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw_pos _ t).le (integral_nonneg fun _ ↦ sq_nonneg _)
    have htail_bd : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1),
          w i t * ∫ z : Ed × Ed, (z.1 i - z.2 i) ^ 2 ∂γt ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1), w i t * (2 * R) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((integral_mono_ae
        (integrable_coord_sub_sq_of_isCoupling i hγt_c hμR hνR) (integrable_const _)
        ((ae_norm_le_of_isCoupling hγt_c hμR hνR).mono fun z ⟨hz1, hz2⟩ ↦
          coord_sub_sq_le_of_norm_le hz1 hz2 i)).trans_eq (by simp)) (hw_pos i t).le
    rw [hexpand (hγ t).toIsCoupling, hexpand hγt_c, hγt_k] at hopt_l
    have hmul_le : w ⟨k, hk1⟩ t * ∫ z : Ed × Ed, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2
          ∂(γ t : Measure _) ≤ w ⟨k, hk1⟩ t * (∫ p : Ek × Ek, (wassersteinEDist 2
            (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal ∂(ηs t : Measure _)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1), w i t * (2 * R) ^ 2 := by linarith
    rw [← le_div_iff₀' (hw_pos ⟨k, hk1⟩ t), add_div,
      mul_div_cancel_left₀ _ (hw_pos ⟨k, hk1⟩ t).ne', Finset.sum_div] at hmul_le
    exact hmul_le.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦ mul_div_right_comm _ _ _))
  let Φ : BoundedContinuousFunction (Ed × Ed) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Ed × Ed ↦ min ((z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2) ((2 * R) ^ 2))
    (((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨k, hk1⟩).comp continuous_fst).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨k, hk1⟩).comp continuous_snd)).pow 2).min
      continuous_const) ((2 * R) ^ 2) fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _
  have hΦ_eq : ∀ {π : Measure (Ed × Ed)}, IsCoupling π μ ν →
      ∫ z : Ed × Ed, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2 ∂π = ∫ z : Ed × Ed, Φ z ∂π :=
    fun hπ ↦ integral_congr_ae ((ae_norm_le_of_isCoupling hπ hμR hνR).mono fun z ⟨hz1, hz2⟩ ↦
      (min_eq_left (coord_sub_sq_le_of_norm_le hz1 hz2 ⟨k, hk1⟩)).symm)
  have hlhs : Tendsto (fun t ↦ ∫ z : Ed × Ed, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2
        ∂(γ t : Measure _)) l (𝓝 (∫ z : Ed × Ed, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2
          ∂(P : Measure _))) := by
    have htend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_lim) Φ
    rw [← hΦ_eq hP_c] at htend; exact htend.congr fun t ↦ (hΦ_eq (hγ t).toIsCoupling).symm
  have hrhs2 : Tendsto (fun t ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1),
        (w i t / w ⟨k, hk1⟩ t) * (2 * R) ^ 2) l (𝓝 0) := by
    suffices h : ∀ s : Finset (Fin d), (∀ i ∈ s, k < i.1) → Tendsto
        (fun t ↦ ∑ i ∈ s, (w i t / w ⟨k, hk1⟩ t) * (2 * R) ^ 2) l (𝓝 0) from
      h _ fun i hi ↦ (Finset.mem_filter.mp hi).2
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs; simp only [Finset.sum_insert ha]
      simpa only [zero_mul, zero_add] using ((tendsto_weight_div_zero hw_pos hw_ratio hk1 a.1
        a.isLt (hs a (Finset.mem_insert_self a s))).mul_const ((2 * R) ^ 2)).add
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  exact le_of_tendsto_of_tendsto' hlhs (by simpa only [add_zero] using
    (tendsto_integral_wassersteinSq_cond κμ κν hR hκμR hκνR
      (fun t ↦ (hηs_opt t).toIsCoupling) hη₀_c hηs_lim).add hrhs2) hpoint_le

private lemma prefix_succ_eq_knotheCoupling_of_ineq {k : ℕ}
    (μk1 νk1 : Measure (EuclideanSpace ℝ (Fin (k + 1))))
    [IsProbabilityMeasure μk1] [IsProbabilityMeasure νk1]
    (hμ_ac : μk1 ≪ volume) (hν_ac : νk1 ≪ volume) {R : ℝ} (_hR : 0 ≤ R)
    (hμR : μk1 (Metric.closedBall 0 R)ᶜ = 0) (hνR : νk1 (Metric.closedBall 0 R)ᶜ = 0)
    (Pk1 : Measure (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))))
    (hPk1_c : IsCoupling Pk1 μk1 νk1)
    (hPk_eq : Pk1.map (Prod.map initProj initProj) =
      knotheCoupling k (μk1.map initProj) (νk1.map initProj))
    (hineq : ∫ p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)),
        (lastProj p.1 - lastProj p.2) ^ 2 ∂Pk1 ≤
      ∫ q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        (wassersteinEDist 2
          (condDistrib Prod.snd Prod.fst (μk1.map (splitLastEquiv k)) q.1)
          (condDistrib Prod.snd Prod.fst (νk1.map (splitLastEquiv k)) q.2) ^ (2 : ℝ)).toReal
        ∂(knotheCoupling k (μk1.map initProj) (νk1.map initProj))) :
    Pk1 = knotheCoupling (k + 1) μk1 νk1 := by
  let Ek := EuclideanSpace ℝ (Fin k); let Ek1 := EuclideanSpace ℝ (Fin (k + 1))
  let μk := μk1.map initProj; let νk := νk1.map initProj
  let Pk := Pk1.map (Prod.map initProj initProj)
  have hμk_ac : μk ≪ volume := map_initProj_absolutelyContinuous hμ_ac
  have hνk_ac : νk ≪ volume := map_initProj_absolutelyContinuous hν_ac
  have hPk_c : IsCoupling Pk μk νk := by
    rw [show Pk = knotheCoupling k μk νk from hPk_eq]; exact isCoupling_knotheCoupling μk νk hμk_ac
  have : IsProbabilityMeasure Pk := hPk_c.isProbabilityMeasure
  have : IsProbabilityMeasure Pk1 := hPk1_c.isProbabilityMeasure
  let κμ := condDistrib Prod.snd Prod.fst (μk1.map (splitLastEquiv k))
  let κν := condDistrib Prod.snd Prod.fst (νk1.map (splitLastEquiv k))
  let κμ' := condDistrib lastProj initProj μk1; let κν' := condDistrib lastProj initProj νk1
  let Tk := knotheMap k μk νk; let Sk := knotheMap k νk μk
  have hκμR : ∀ᵐ x ∂μk, κμ x (Icc (-R) R)ᶜ = 0 := ae_condDistrib_lastProj_Icc hμR
  have hκνR : ∀ᵐ y ∂νk, κν y (Icc (-R) R)ᶜ = 0 := ae_condDistrib_lastProj_Icc hνR
  let ePair : (Ek1 × Ek1) ≃L[ℝ] (Ek × Ek) × (ℝ × ℝ) :=
    ((splitLastEquiv k).prodCongr (splitLastEquiv k)).trans
      (ContinuousLinearEquiv.prodProdProdComm ℝ Ek ℝ Ek ℝ)
  have hePair_apply (p : Ek1 × Ek1) :
      ePair p = ((initProj p.1, initProj p.2), (lastProj p.1, lastProj p.2)) := by
    simp only [ePair, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.prodProdProdComm_apply, splitLastEquiv_apply]
  let S : Measure ((Ek × Ek) × (ℝ × ℝ)) := Pk1.map ePair
  have hS_fst : S.fst = Pk := by
    rw [Measure.fst, Measure.map_map measurable_fst ePair.continuous.measurable]
    exact congrArg Pk1.map (funext fun p ↦ by simp only [Function.comp_apply, hePair_apply]; rfl)
  have : IsProbabilityMeasure S := inferInstance
  let κP : Kernel (Ek × Ek) (ℝ × ℝ) := S.condKernel
  have hS_dis : Pk ⊗ₘ κP = S :=
    hS_fst ▸ (⟨rfl, rfl⟩ : IsCoupling S S.fst S.snd).compProd_condKernel
  have hmap_dis : ∀ {ρ1 : Measure Ek1} [IsFiniteMeasure ρ1], ρ1.map (splitLastEquiv k) =
      (ρ1.map initProj) ⊗ₘ condDistrib Prod.snd Prod.fst (ρ1.map (splitLastEquiv k)) := by
    intro ρ1 _
    have h1 : (ρ1.map (splitLastEquiv k)).fst = ρ1.map initProj := by
      rw [Measure.fst, Measure.map_map measurable_fst (splitLastEquiv k).continuous.measurable]
      exact congrArg ρ1.map (funext fun x ↦ by simp)
    have h2 := compProd_map_condDistrib (μ := ρ1.map (splitLastEquiv k))
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [show (fun a : Ek × ℝ ↦ (a.1, a.2)) = id from funext Prod.eta,
      Measure.map_id, ← Measure.fst, h1] at h2; exact h2.symm
  have hcond_proj : ∀ {p : ℝ × ℝ → ℝ} {q : Ek × Ek → Ek} {e1 : Ek1 × Ek1 → Ek1}
      {kmap : Ek → Ek × Ek} {ρ : Measure Ek} [IsFiniteMeasure ρ] {ρ1 : Measure Ek1}
      [IsFiniteMeasure ρ1] (κρ : Kernel Ek ℝ) [IsMarkovKernel κρ],
      Measurable p → Measurable q → Measurable e1 → Measurable kmap → (∀ x, q (kmap x) = x) →
      Pk = ρ.map kmap → Pk1.map e1 = ρ1 → ρ1.map (splitLastEquiv k) = ρ ⊗ₘ κρ →
      Pk1.map ((Prod.map id p) ∘ ePair) =
        Pk1.map ((Prod.map kmap id ∘ splitLastEquiv k) ∘ e1) →
      ∀ᵐ z ∂Pk, (κP z).map p = κρ (q z) := by
    intro p q e1 kmap ρ _ ρ1 _ κρ _ hp hq he1 hkmap hqk hPk_m he1_m hdis hcongr
    have : IsMarkovKernel (κP.map p) := Kernel.IsMarkovKernel.map κP hp
    have hL : S.map (Prod.map id p) = Pk ⊗ₘ (κP.map p) := by
      rw [← hS_dis, ← Measure.compProd_map hp]
    have hL' := Measure.map_prodMap_compProd_comap ρ (κρ.comap q hq) hkmap
    rw [show (κρ.comap q hq).comap kmap hkmap = κρ from by
      ext x' s _; simp [Kernel.comap_apply, hqk], ← hPk_m] at hL'
    have hR_eq : S.map (Prod.map id p) = Pk ⊗ₘ (κρ.comap q hq) := by
      rw [Measure.map_map (measurable_id.prodMap hp) ePair.continuous.measurable, hcongr,
        ← Measure.map_map ((hkmap.prodMap measurable_id).comp
          (splitLastEquiv k).continuous.measurable) he1, he1_m,
        ← Measure.map_map (hkmap.prodMap measurable_id) (splitLastEquiv k).continuous.measurable,
        hdis]
      exact hL'
    have hfstL : (S.map (Prod.map id p)).fst = Pk := by rw [hL, Measure.fst_compProd]
    have h1 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (κP.map p) (by rw [hfstL, hL])
    have h2 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
      (κρ.comap q hq) (by rw [hfstL, hR_eq])
    rw [hfstL] at h1 h2; filter_upwards [h1, h2] with z hz1 hz2
    rw [← Kernel.map_apply κP hp z, hz1, ← hz2, Kernel.comap_apply]
  have hae_proj : ∀ {f : Ek × Ek → Prop} {kmap : Ek → Ek × Ek} {ρ : Measure Ek},
      MeasurableSet {q : Ek × Ek | ¬ f q} → Pk = ρ.map kmap → Measurable kmap →
      (∀ x, f (kmap x)) → ∀ᵐ p ∂Pk1, f (initProj p.1, initProj p.2) := by
    intro f kmap ρ hmset hPk_m hkmap hfk; refine ae_iff.mpr ?_
    rw [show {p : Ek1 × Ek1 | ¬ f (initProj p.1, initProj p.2)} =
        Prod.map initProj initProj ⁻¹' {q : Ek × Ek | ¬ f q} from rfl,
      ← Measure.map_apply (initProj.continuous.measurable.prodMap
        initProj.continuous.measurable) hmset,
      show Pk1.map (Prod.map initProj initProj) = Pk from rfl, hPk_m,
      Measure.map_apply hkmap hmset,
      show kmap ⁻¹' {q : Ek × Ek | ¬ f q} = ∅ from by ext x; simp [hfk x], measure_empty]
  let g : Ek → Ek × Ek := fun x' ↦ (x', Tk x')
  have hg : Measurable g := measurable_id'.prodMk (measurable_knotheMap k μk νk)
  have hκP_fst : ∀ᵐ q ∂Pk, (κP q).fst = κμ q.1 := by
    have hae_Tk := hae_proj (f := fun q ↦ q.2 = Tk q.1) (kmap := g) (ρ := μk)
      (measurableSet_eq_fun measurable_snd
        ((measurable_knotheMap k μk νk).comp measurable_fst)).compl
      (hPk_eq.trans (knotheCoupling_def k μk νk)) hg fun _ ↦ rfl
    refine hcond_proj κμ measurable_fst measurable_fst measurable_fst hg (fun _ ↦ rfl)
      (hPk_eq.trans (knotheCoupling_def k μk νk)) hPk1_c.fst_eq hmap_dis
      (Measure.map_congr (hae_Tk.mono fun p (hp : initProj p.2 = Tk (initProj p.1)) ↦ by
        simp only [Function.comp_apply, Prod.map_apply, id_eq, hePair_apply,
          splitLastEquiv_apply, hp, g]))
  let h : Ek → Ek × Ek := fun y' ↦ (Sk y', y')
  have hh : Measurable h := (measurable_knotheMap k νk μk).prodMk measurable_id'
  have hPk_swap : Pk = νk.map h := by
    have hinv : Pk = (Pk.map Prod.swap).map Prod.swap := by
      rw [Measure.map_map measurable_swap measurable_swap]; simp [Measure.map_id]
    rw [hinv, show Pk.map Prod.swap = (knotheCoupling k μk νk).map Prod.swap from
      congrArg (·.map Prod.swap) hPk_eq, knotheCoupling_swap μk νk hμk_ac hνk_ac,
      knotheCoupling_def, Measure.map_map measurable_swap
        (measurable_id'.prodMk (measurable_knotheMap k νk μk))]; rfl
  have hκP_snd : ∀ᵐ q ∂Pk, (κP q).snd = κν q.2 := by
    have hae_Sk := hae_proj (f := fun q ↦ q.1 = Sk q.2) (kmap := h) (ρ := νk)
      (measurableSet_eq_fun measurable_fst
        ((measurable_knotheMap k νk μk).comp measurable_snd)).compl hPk_swap hh fun _ ↦ rfl
    refine hcond_proj κν measurable_snd measurable_snd measurable_snd hh (fun _ ↦ rfl)
      hPk_swap hPk1_c.snd_eq hmap_dis
      (Measure.map_congr (hae_Sk.mono fun p (hp : initProj p.1 = Sk (initProj p.2)) ↦ by
        simp only [Function.comp_apply, Prod.map_apply, id_eq, hePair_apply,
          splitLastEquiv_apply, hp, h]))
  have hκP_c : ∀ᵐ q ∂Pk, IsCoupling (κP q) (κμ q.1) (κν q.2) :=
    (hκP_fst.and hκP_snd).mono fun q ⟨h1, h2⟩ ↦ ⟨h1, h2⟩
  have hLHS_lin : ∫⁻ q : Ek × Ek, ∫⁻ r : ℝ × ℝ, edist r.1 r.2 ^ (2 : ℝ) ∂(κP q) ∂Pk =
      ENNReal.ofReal (∫ p : Ek1 × Ek1, (lastProj p.1 - lastProj p.2) ^ 2 ∂Pk1) := by
    have hae := ae_norm_le_of_isCoupling hPk1_c hμR hνR
    have hint : Integrable (fun p : Ek1 × Ek1 ↦ (lastProj p.1 - lastProj p.2) ^ 2) Pk1 :=
      integrable_sub_sq_of_ae_bound
        (show Measurable fun p : Ek1 × Ek1 ↦ lastProj p.1 from
          (lastProj.continuous.comp continuous_fst).measurable)
        (show Measurable fun p : Ek1 × Ek1 ↦ lastProj p.2 from
          (lastProj.continuous.comp continuous_snd).measurable)
        (hae.mono fun _ h ↦ by simpa only [Real.norm_eq_abs, lastProj_apply] using
          (PiLp.norm_apply_le _ (Fin.last k)).trans h.1)
        (hae.mono fun _ h ↦ by simpa only [Real.norm_eq_abs, lastProj_apply] using
          (PiLp.norm_apply_le _ (Fin.last k)).trans h.2)
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      ← Measure.lintegral_compProd (by fun_prop : Measurable fun z : (Ek × Ek) × (ℝ × ℝ) ↦
        edist z.2.1 z.2.2 ^ (2 : ℝ)), hS_dis,
      lintegral_map (by fun_prop) ePair.continuous.measurable]
    exact lintegral_congr fun p ↦ by
      simp only [hePair_apply, edist_dist, Real.dist_eq, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hbd_ae : ∀ᵐ q ∂Pk,
      wassersteinEDist 2 (κμ q.1) (κν q.2) ^ (2 : ℝ) ≤ ENNReal.ofReal ((2 * R) ^ 2) := by
    have h1 : ∀ᵐ q : Ek × Ek ∂Pk, κμ q.1 (Icc (-R) R)ᶜ = 0 := ae_of_ae_map
      measurable_fst.aemeasurable (by rw [hPk_c.measurePreserving_fst.map_eq]; exact hκμR)
    have h2 : ∀ᵐ q : Ek × Ek ∂Pk, κν q.2 (Icc (-R) R)ᶜ = 0 := ae_of_ae_map
      measurable_snd.aemeasurable (by rw [hPk_c.measurePreserving_snd.map_eq]; exact hκνR)
    exact (h1.and h2).mono fun q ⟨hq1, hq2⟩ ↦ wassersteinEDist_sq_le_of_Icc hq1 hq2
  have hmeas_ed : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 :=
    (continuous_fst.edist continuous_snd).measurable
  have hW2 (a b : Measure ℝ) : wassersteinEDist 2 a b ^ (2 : ℝ) =
      transportCost (fun r : ℝ × ℝ ↦ edist r.1 r.2 ^ (2 : ℝ)) a b := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
      wassersteinEDist_rpow_eq_transportCost hmeas_ed (by norm_num) ENNReal.ofNat_ne_top]
  have hRHS_lin : ∫⁻ q : Ek × Ek, wassersteinEDist 2 (κμ q.1) (κν q.2) ^ (2 : ℝ) ∂Pk =
      ENNReal.ofReal (∫ q : Ek × Ek,
        (wassersteinEDist 2 (κμ q.1) (κν q.2) ^ (2 : ℝ)).toReal ∂Pk) := by
    have hmeas_w : Measurable fun q : Ek × Ek ↦ wassersteinEDist 2 (κμ q.1) (κν q.2) ^ (2 : ℝ) := by
      rw [show (fun q : Ek × Ek ↦ wassersteinEDist 2 (κμ q.1) (κν q.2) ^ (2 : ℝ)) = fun q ↦
          ∫⁻ r : ℝ × ℝ, edist r.1 r.2 ^ (2 : ℝ) ∂(quantileCouplingKernel κμ κν q) from
        funext fun q ↦ by rw [hW2, ← (Measure.isOptimalCoupling_quantileCoupling (κμ q.1) (κν q.2)
          (p := 2) (by norm_num)).lintegral_eq, quantileCouplingKernel_apply]]
      exact Measurable.lintegral_kernel_prod_right (by fun_prop)
    have hint_w : Integrable
        (fun q : Ek × Ek ↦ (wassersteinEDist 2 (κμ q.1) (κν q.2) ^ (2 : ℝ)).toReal) Pk :=
      Integrable.of_bound (ENNReal.measurable_toReal.comp hmeas_w).aestronglyMeasurable
        ((2 * R) ^ 2) (hbd_ae.mono fun q hq ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hq)
    rw [ofReal_integral_eq_lintegral_ofReal hint_w (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hbd_ae.mono fun q hq ↦
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq)).symm)
  have hae_eq_cost := ae_eq_of_ae_le_of_lintegral_le
    (hκP_c.mono fun q hqc ↦ by simpa only [ENNReal.toReal_ofNat] using
      wassersteinEDist_rpow_le_lintegral (p := 2) hmeas_ed (by norm_num) ENNReal.ofNat_ne_top hqc)
    (by rw [hRHS_lin]; exact ENNReal.ofReal_ne_top)
    (Measurable.lintegral_kernel_prod_right (κ := κP) (by fun_prop)).aemeasurable
    (by rw [hLHS_lin, hRHS_lin]; exact ENNReal.ofReal_le_ofReal (by
      dsimp only [Pk, μk, νk]; rw [hPk_eq]; exact hineq))
  have hκP_eq_q : κP =ᵐ[Pk] quantileCouplingKernel κμ κν := by
    filter_upwards [hκP_c, hae_eq_cost, hbd_ae] with q hqc hcost hbd
    rw [quantileCouplingKernel_apply]
    exact Measure.eq_quantileCoupling_of_isOptimalCoupling_edist_rpow (by norm_num)
      (isOptimalCoupling_iff.mpr ⟨hqc, fun σ hσ ↦ by
        rw [← hcost, hW2]; exact transportCost_le_lintegral hσ _⟩)
      (hW2 (κμ q.1) (κν q.2) ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd)
  have hq_congr : quantileCouplingKernel κμ κν =ᵐ[Pk] quantileCouplingKernel κμ' κν' := by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable
      (by rw [hPk_c.measurePreserving_fst.map_eq]; exact condDistrib_lastProj_ae_eq μk1)
    have h2 := ae_of_ae_map measurable_snd.aemeasurable
      (by rw [hPk_c.measurePreserving_snd.map_eq]; exact condDistrib_lastProj_ae_eq νk1)
    filter_upwards [h1, h2] with q hq1 hq2
    rw [quantileCouplingKernel_apply, quantileCouplingKernel_apply]; exact congrArg₂ _ hq1 hq2
  have hK_map : (knotheCoupling (k + 1) μk1 νk1).map ePair =
      Pk ⊗ₘ quantileCouplingKernel κμ' κν' := by
    let H : Ek × ℝ → (Ek × Ek) × (ℝ × ℝ) := fun p ↦
      ((p.1, Tk p.1), (p.2, (κν' (Tk p.1)).quantile (cdf (κμ' p.1) p.2)))
    have hH_comp : H ∘ splitLastEquiv k =
        ePair ∘ fun x : Ek1 ↦ (x, knotheMap (k + 1) μk1 νk1 x) := funext fun x ↦ by
      dsimp only [H, Tk, μk, νk, κμ', κν']
      simp only [Function.comp_apply, hePair_apply, knotheMap_succ_apply,
        initProj_splitLastEquiv_symm, lastProj_splitLastEquiv_symm, splitLastEquiv_apply]
    have hH_meas : Measurable H := by
      rw [show H = (ePair ∘ fun x : Ek1 ↦ (x, knotheMap (k + 1) μk1 νk1 x)) ∘
          (splitLastEquiv k).symm from funext fun p ↦ by
        simpa only [Function.comp_apply, (splitLastEquiv k).apply_symm_apply] using
          congrArg (fun f : Ek1 → _ ↦ f ((splitLastEquiv k).symm p)) hH_comp]
      exact (ePair.continuous.measurable.comp (measurable_id'.prodMk
        (measurable_knotheMap (k + 1) μk1 νk1))).comp (splitLastEquiv k).symm.continuous.measurable
    have hdisμ' : μk ⊗ₘ κμ' = μk1.map (splitLastEquiv k) := by
      rw [← show (fun a ↦ (initProj a, lastProj a)) = splitLastEquiv k from
        funext fun x ↦ (splitLastEquiv_apply x).symm]
      exact compProd_map_condDistrib (μ := μk1)
        initProj.continuous.measurable.aemeasurable lastProj.continuous.measurable.aemeasurable
    ext T hT
    rw [knotheCoupling_def, Measure.map_map ePair.continuous.measurable
        (measurable_id'.prodMk (measurable_knotheMap (k + 1) μk1 νk1)),
      ← hH_comp, ← Measure.map_map hH_meas (splitLastEquiv k).continuous.measurable,
      ← hdisμ', Measure.map_apply hH_meas hT, Measure.compProd_apply (hH_meas hT),
      Measure.compProd_apply hT, show Pk = knotheCoupling k μk νk from hPk_eq,
      knotheCoupling_def, lintegral_map (Kernel.measurable_kernel_prodMk_left hT) hg]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nullSingletonClass_condDistrib_lastProj hμ_ac] with x' hx'
    have : NullSingletonClass (κμ' x') := hx'
    have hqc : (κμ' x').quantileCoupling (κν' (Tk x')) =
        (κμ' x').map (fun z : ℝ ↦ (z, (κν' (Tk x')).quantile (cdf (κμ' x') z))) := by
      rw [Measure.quantileCoupling_def, ← show (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) =
          volume.restrict (Ioo (0 : ℝ) 1) from Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
        ← Measure.cdf_map_eq_volume_restrict (κμ' x'), Measure.map_map
          ((Measure.measurable_quantile (κμ' x')).prodMk
            (Measure.measurable_quantile (κν' (Tk x')))) (monotone_cdf (κμ' x')).measurable]
      exact Measure.map_congr ((Measure.quantile_cdf_ae (κμ' x')).mono fun _ hz ↦ Prod.ext hz rfl)
    have hm_pair : Measurable fun z : ℝ ↦ (z, (κν' (Tk x')).quantile (cdf (κμ' x') z)) :=
      measurable_id.prodMk
        ((Measure.measurable_quantile (κν' (Tk x'))).comp (monotone_cdf (κμ' x')).measurable)
    rw [quantileCouplingKernel_apply, hqc, Measure.map_apply hm_pair (measurable_prodMk_left hT)]
    rfl
  have hinv (ρ : Measure (Ek1 × Ek1)) : (ρ.map ePair).map ePair.symm = ρ := by
    rw [Measure.map_map ePair.symm.continuous.measurable ePair.continuous.measurable,
      show ePair.symm ∘ ePair = id from funext ePair.symm_apply_apply, Measure.map_id]
  rw [← hinv Pk1, ← hinv (knotheCoupling (k + 1) μk1 νk1), show Pk1.map ePair = S from rfl,
    ← hS_dis, Measure.compProd_congr hκP_eq_q, Measure.compProd_congr hq_congr, hK_map]

private lemma knotheToBrenier_tendsto_filter {ι : Type*} :
    ∀ (d : ℕ) (l : Filter ι) [l.NeBot] (w : Fin d → ι → ℝ) (_hw_pos : ∀ i t, 0 < w i t)
      (_hw_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d,
        Tendsto (fun t ↦ w ⟨i.1 + 1, hi⟩ t / w i t) l (𝓝 0))
      (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (_hμ_ac : μ ≪ volume) (_hν_ac : ν ≪ volume) {R : ℝ} (_hR : 0 ≤ R)
      (_hμR : μ (Metric.closedBall 0 R)ᶜ = 0) (_hνR : ν (Metric.closedBall 0 R)ᶜ = 0)
      (γ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (_hγ : ∀ t, IsOptimalCoupling
        (fun z ↦ ENNReal.ofReal (degeneratedQuadCost (fun i ↦ w i t) z.1 z.2))
        (γ t : Measure _) μ ν) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))) (_hP_lim : Tendsto γ l (𝓝 P)),
      (P : Measure _) = knotheCoupling d μ ν := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro l _ w hw_pos hw_ratio μ ν _ _ hμ_ac hν_ac R hR hμR hνR γ hγ P hP_lim
    let Ed := EuclideanSpace ℝ (Fin d)
    have hP_c : IsCoupling (P : Measure _) μ ν := isCoupling_of_tendsto
      (.of_forall fun t ↦ (hγ t).toIsCoupling) hP_lim
      (tendsto_const_nhds (x := @Measure.toProbabilityMeasure _ _ μ inferInstance))
      (tendsto_const_nhds (x := @Measure.toProbabilityMeasure _ _ ν inferInstance))
    have hpref : ∀ (k : ℕ) (hk : k ≤ d),
        (P : Measure _).map (Prod.map (prefixProj k hk) (prefixProj k hk)) =
          knotheCoupling k (μ.map (prefixProj k hk)) (ν.map (prefixProj k hk)) := by
      intro k; induction k with
      | zero =>
        intro hk
        have : IsProbabilityMeasure
            ((P : Measure _).map (Prod.map (prefixProj 0 hk) (prefixProj 0 hk))) := inferInstance
        have : IsProbabilityMeasure (knotheCoupling 0 (μ.map (prefixProj 0 hk))
            (ν.map (prefixProj 0 hk))) := by rw [knotheCoupling_def]; infer_instance
        ext s _; rcases Set.eq_empty_or_nonempty s with rfl | ⟨z, hz⟩
        · simp
        · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦ by
            simpa [Subsingleton.elim w z] using hz
          rw [hs, measure_univ, measure_univ]
      | succ k ihk =>
        intro hk1; have hk : k ≤ d := Nat.le_of_succ_le hk1
        let Ek := EuclideanSpace ℝ (Fin k); let Ek1 := EuclideanSpace ℝ (Fin (k + 1))
        let μk := μ.map (prefixProj k hk); let νk := ν.map (prefixProj k hk)
        let μk1 := μ.map (prefixProj (k + 1) hk1); let νk1 := ν.map (prefixProj (k + 1) hk1)
        let wk : Fin k → ι → ℝ := fun j t ↦ w (Fin.castLE hk j) t
        have hex_opt : ∀ t : ι, ∃ η : Measure (Ek × Ek), IsOptimalCoupling
            (fun p ↦ ENNReal.ofReal (degeneratedQuadCost (fun j ↦ wk j t) p.1 p.2)) η μk νk :=
          fun t ↦ exists_isOptimalCoupling μk νk
            (ENNReal.continuous_ofReal.comp (continuous_degeneratedQuadCost _)).lowerSemicontinuous
        let ηs : ι → ProbabilityMeasure (Ek × Ek) := fun t ↦
          ⟨(hex_opt t).choose, (hex_opt t).choose_spec.toIsCoupling.isProbabilityMeasure⟩
        let hηs_opt (t : ι) := (hex_opt t).choose_spec
        let u : Ultrafilter ι := Ultrafilter.of l
        have hu : (↑u : Filter ι) ≤ l := Ultrafilter.of_le l
        obtain ⟨η₀, hη₀_mem, hη₀_lim⟩ := isCompact_iff_ultrafilter_le_nhds.mp
          (isCompact_setOfPred_isCoupling_of_polishSpace ⟨μk, inferInstance⟩ ⟨νk, inferInstance⟩)
          (u.map ηs) (le_principal_iff.mpr (Filter.eventually_map.mpr
            (Eventually.of_forall fun t ↦ (hηs_opt t).toIsCoupling)))
        rw [Ultrafilter.coe_map] at hη₀_lim; have hη₀_tend : Tendsto ηs (↑u) (𝓝 η₀) := hη₀_lim
        have hη₀_eq : (η₀ : Measure _) = knotheCoupling k μk νk :=
          ih k hk1 (↑u) wk (fun j t ↦ hw_pos _ t)
            (fun j hj ↦ (hw_ratio (Fin.castLE hk j) (lt_of_lt_of_le hj hk)).mono_left hu)
            μk νk (map_prefixProj_absolutelyContinuous hk hμ_ac)
            (map_prefixProj_absolutelyContinuous hk hν_ac) hR
            (map_prefixProj_closedBall_null hk hμR) (map_prefixProj_closedBall_null hk hνR)
            ηs hηs_opt η₀ hη₀_tend
        have hineq_P := prefix_cost_ineq_of_tendsto hk1 (↑u) w hw_pos
          (fun i hi ↦ (hw_ratio i hi).mono_left hu) μ ν hR hμR hνR γ hγ P hP_c
          (hP_lim.mono_left hu) ηs hηs_opt η₀ hη₀_mem hη₀_tend
        rw [hη₀_eq] at hineq_P
        let Pk1 := (P : Measure _).map (Prod.map (prefixProj (k + 1) hk1) (prefixProj (k + 1) hk1))
        have hPk1_c := hP_c.map (prefixProj (k + 1) hk1).continuous.measurable
          (prefixProj (k + 1) hk1).continuous.measurable
        have hμk1_init : μk1.map initProj = μk := map_initProj_prefixProj hk1 μ
        have hνk1_init : νk1.map initProj = νk := map_initProj_prefixProj hk1 ν
        have hPk_eq : Pk1.map (Prod.map initProj initProj) =
            knotheCoupling k (μk1.map initProj) (νk1.map initProj) := by
          rw [hμk1_init, hνk1_init, Measure.map_map
            (initProj.continuous.measurable.prodMap initProj.continuous.measurable)
            ((prefixProj (k + 1) hk1).continuous.measurable.prodMap
              (prefixProj (k + 1) hk1).continuous.measurable),
            show Prod.map initProj initProj ∘ Prod.map (prefixProj (k + 1) hk1)
              (prefixProj (k + 1) hk1) = Prod.map (prefixProj k hk) (prefixProj k hk) from by
                ext z i <;> simp [initProj_apply, prefixProj_apply]]; exact ihk hk
        have hcont : Continuous fun p : Ek1 × Ek1 ↦ (lastProj p.1 - lastProj p.2) ^ 2 :=
          ((lastProj.continuous.comp continuous_fst).sub
            (lastProj.continuous.comp continuous_snd)).pow 2
        have hLHS : ∫ p : Ek1 × Ek1, (lastProj p.1 - lastProj p.2) ^ 2 ∂Pk1 =
            ∫ z : Ed × Ed, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2 ∂(P : Measure _) := by
          dsimp only [Pk1]
          rw [integral_map ((prefixProj (k + 1) hk1).continuous.measurable.prodMap
            (prefixProj (k + 1) hk1).continuous.measurable).aemeasurable hcont.aestronglyMeasurable]
          exact integral_congr_ae (.of_forall fun z ↦ by
            simp [Prod.map_fst, Prod.map_snd, lastProj_apply, prefixProj_apply,
              show Fin.castLE hk1 (Fin.last k) = ⟨k, hk1⟩ from Fin.ext rfl])
        exact prefix_succ_eq_knotheCoupling_of_ineq μk1 νk1
          (map_prefixProj_absolutelyContinuous hk1 hμ_ac)
          (map_prefixProj_absolutelyContinuous hk1 hν_ac) hR
          (map_prefixProj_closedBall_null hk1 hμR) (map_prefixProj_closedBall_null hk1 hνR)
          Pk1 hPk1_c hPk_eq (by rw [hLHS, hμk1_init, hνk1_init]; exact hineq_P)
    simpa only [prefixProj_self, Prod.map_id, Measure.map_id] using hpref d le_rfl

/-! ### Main convergence theorems -/

/-- Weak convergence in `ProbabilityMeasure` topology of degenerated quadratic optimal transport
plans to `knotheCoupling d μ ν` (`neurips_2021.tex:209-211`). -/
theorem knotheToBrenier_tendsto_probabilityMeasure {d : ℕ} (lam : Fin d → ℝ → ℝ)
    (hpos : ∀ i (t : ℝ), 0 < t → 0 < lam i t)
    (hratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d,
      Tendsto (fun t ↦ lam ⟨i.1 + 1, hi⟩ t / lam i t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_ac : μ ≪ volume) (hν_ac : ν ≪ volume)
    (hμ_cpt : ∃ Kμ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kμ ∧ μ Kμᶜ = 0)
    (hν_cpt : ∃ Kν : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kν ∧ ν Kνᶜ = 0)
    (γ : ℝ → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hγ : ∀ t > 0, IsOptimalCoupling
      (fun z ↦ ENNReal.ofReal (degeneratedQuadCost (fun i ↦ lam i t) z.1 z.2)) (γ t) μ ν) :
    Tendsto (fun t : Ioi (0 : ℝ) ↦ @Measure.toProbabilityMeasure _ _ (γ t.1)
        (hγ t.1 (Set.mem_Ioi.mp t.2)).toIsCoupling.isProbabilityMeasure)
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (@Measure.toProbabilityMeasure _ _ (knotheCoupling d μ ν)
        (isCoupling_knotheCoupling μ ν hμ_ac).isProbabilityMeasure)) := by
  let Ed := EuclideanSpace ℝ (Fin d)
  let γP : Ioi (0 : ℝ) → ProbabilityMeasure (Ed × Ed) := fun t ↦ @Measure.toProbabilityMeasure
    _ _ (γ t.1) (hγ t.1 (Set.mem_Ioi.mp t.2)).toIsCoupling.isProbabilityMeasure
  let PK : ProbabilityMeasure (Ed × Ed) := @Measure.toProbabilityMeasure _ _
    (knotheCoupling d μ ν) (isCoupling_knotheCoupling μ ν hμ_ac).isProbabilityMeasure
  obtain ⟨R, hR, hμR, hνR⟩ := exists_closedBall_superset_of_isCompact hμ_cpt hν_cpt
  have hK_cpt : IsCompact {P : ProbabilityMeasure (Ed × Ed) | IsCoupling (P : Measure _) μ ν} :=
    isCompact_setOfPred_isCoupling_of_polishSpace ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩
  rw [Filter.tendsto_iff_ultrafilter]; intro u hu
  obtain ⟨P, -, hP_lim⟩ := isCompact_iff_ultrafilter_le_nhds.mp hK_cpt (u.map γP)
    (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall fun t ↦
      (hγ t.1 (Set.mem_Ioi.mp t.2)).toIsCoupling)))
  rw [Ultrafilter.coe_map] at hP_lim
  let l0 : Filter (Ioi (0 : ℝ)) := u; have hP_tend : Tendsto γP l0 (𝓝 P) := hP_lim
  have hP_eq : (P : Measure _) = knotheCoupling d μ ν :=
    knotheToBrenier_tendsto_filter d l0 (fun i t ↦ lam i t.1)
      (fun i t ↦ hpos i t.1 (Set.mem_Ioi.mp t.2))
      (fun i hi ↦ ((hratio i hi).comp tendsto_comap).mono_left hu) μ ν hμ_ac hν_ac hR hμR hνR
      γP (fun t ↦ hγ t.1 (Set.mem_Ioi.mp t.2)) P hP_tend
  rw [show P = PK from Subtype.ext hP_eq] at hP_tend; exact hP_tend

/-- **Carlier–Galichon–Santambrogio Theorem** (`neurips_2021.tex:209-211`): optimal transport
plans for the degenerated quadratic cost
`∑ i, λ_i(t) (x_i - y_i)^2` converge weakly as `t → 0⁺` to `knotheCoupling d μ ν`. -/
theorem knotheToBrenier_tendsto {d : ℕ} (lam : Fin d → ℝ → ℝ)
    (hpos : ∀ i (t : ℝ), 0 < t → 0 < lam i t)
    (hratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d,
      Tendsto (fun t ↦ lam ⟨i.1 + 1, hi⟩ t / lam i t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_ac : μ ≪ volume) (hν_ac : ν ≪ volume)
    (hμ_cpt : ∃ Kμ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kμ ∧ μ Kμᶜ = 0)
    (hν_cpt : ∃ Kν : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kν ∧ ν Kνᶜ = 0)
    (γ : ℝ → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hγ : ∀ t > 0, IsOptimalCoupling
      (fun z ↦ ENNReal.ofReal (degeneratedQuadCost (fun i ↦ lam i t) z.1 z.2)) (γ t) μ ν) :
    ∀ φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun t ↦ ∫ z, φ z ∂γ t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ z, φ z ∂knotheCoupling d μ ν)) := by
  intro φ; rw [tendsto_def]; intro s hs
  have hcom := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (knotheToBrenier_tendsto_probabilityMeasure lam hpos hratio μ ν hμ_ac hν_ac
      hμ_cpt hν_cpt γ hγ)) φ).eventually hs
  filter_upwards [eventually_comap.mp hcom, self_mem_nhdsWithin] with t ht hgt
  exact ht ⟨t, hgt⟩ rfl

/-- **$L^2(\mu)$ Convergence of Optimal Maps to the Knothe–Rosenblatt Map**
(`neurips_2021.tex:209-211`): if optimal plans `γ t` are induced
by measurable transport maps `T t`, then `T t → knotheMap d μ ν` in `L^2(μ)` as `t → 0⁺`. -/
theorem knotheToBrenier_L2_tendsto {d : ℕ} (lam : Fin d → ℝ → ℝ)
    (hpos : ∀ i (t : ℝ), 0 < t → 0 < lam i t)
    (hratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d,
      Tendsto (fun t ↦ lam ⟨i.1 + 1, hi⟩ t / lam i t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_ac : μ ≪ volume) (hν_ac : ν ≪ volume)
    (hμ_cpt : ∃ Kμ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kμ ∧ μ Kμᶜ = 0)
    (hν_cpt : ∃ Kν : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kν ∧ ν Kνᶜ = 0)
    (γ : ℝ → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hγ : ∀ t > 0, IsOptimalCoupling
      (fun z ↦ ENNReal.ofReal (degeneratedQuadCost (fun i ↦ lam i t) z.1 z.2)) (γ t) μ ν)
    (T : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : ∀ t > 0, Measurable (T t) ∧ γ t = μ.map (fun x ↦ (x, T t x))) :
    Tendsto (fun t ↦ ∫ x, ‖T t x - knotheMap d μ ν x‖ ^ 2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Ed := EuclideanSpace ℝ (Fin d); let TK : Ed → Ed := knotheMap d μ ν
  have hTK_m : Measurable TK := measurable_knotheMap d μ ν
  obtain ⟨R, -, _, hνR⟩ := exists_closedBall_superset_of_isCompact hμ_cpt hν_cpt
  have hbd_of_push : ∀ {F : Ed → Ed}, Measurable F → μ.map F = ν → ∀ᵐ x ∂μ, ‖F x‖ ≤ R :=
    fun {F} hFm hFp ↦ by
      rw [ae_iff, show {x : Ed | ¬ ‖F x‖ ≤ R} = F ⁻¹' (Metric.closedBall 0 R)ᶜ from by ext x; simp,
        ← Measure.map_apply hFm Metric.isClosed_closedBall.measurableSet.compl, hFp, hνR]
  have hTK_bd := hbd_of_push hTK_m (map_knotheMap_eq_of_absolutelyContinuous μ ν hμ_ac)
  have hTK_mem : MemLp TK (ENNReal.ofReal 2) μ := MemLp.of_bound hTK_m.aestronglyMeasurable R hTK_bd
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨g, hg, -⟩ :=
    hTK_mem.exists_boundedContinuous_integral_rpow_sub_le zero_lt_two (by positivity : 0 < ε / 8)
  have hg_int : ∫ x, ‖TK x - g x‖ ^ 2 ∂μ ≤ ε / 8 := by simpa only [Real.rpow_two] using hg
  let Φ : BoundedContinuousFunction (Ed × Ed) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Ed × Ed ↦ min (‖z.2 - g z.1‖ ^ 2) ((R + ‖g‖) ^ 2))
    (((continuous_snd.sub (g.continuous.comp continuous_fst)).norm.pow 2).min continuous_const)
    ((R + ‖g‖) ^ 2) fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _
  have hΦ_eq : ∀ {F : Ed → Ed}, (∀ᵐ x ∂μ, ‖F x‖ ≤ R) → ∀ᵐ x ∂μ, Φ (x, F x) = ‖F x - g x‖ ^ 2 :=
    fun {F} hF ↦ hF.mono fun x hx ↦ by
      dsimp only [Φ]; rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact min_eq_left (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact ((norm_sub_le _ _).trans (add_le_add hx (g.norm_coe_le_norm x))).trans
          (le_abs_self _)))
  have hint_sub : ∀ {F G : Ed → Ed} {CF CG : ℝ}, Measurable F → Measurable G →
      (∀ᵐ x ∂μ, ‖F x‖ ≤ CF) → (∀ᵐ x ∂μ, ‖G x‖ ≤ CG) → Integrable (fun x ↦ ‖F x - G x‖ ^ 2) μ :=
    fun {F G CF CG} hFm hGm hFb hGb ↦ Integrable.of_bound
      ((hFm.sub hGm).norm.pow_const 2).aestronglyMeasurable ((CF + CG) ^ 2)
      ((hFb.and hGb).mono fun x ⟨hx1, hx2⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _)]
          exact ((norm_sub_le _ _).trans (add_le_add hx1 hx2)).trans (le_abs_self _)))
  have hΦ_TK : ∫ z, Φ z ∂knotheCoupling d μ ν = ∫ x, ‖TK x - g x‖ ^ 2 ∂μ := by
    rw [knotheCoupling_def, integral_map (measurable_id'.prodMk hTK_m).aemeasurable
      Φ.continuous.measurable.aestronglyMeasurable]; exact integral_congr_ae (hΦ_eq hTK_bd)
  have hweak := knotheToBrenier_tendsto lam hpos hratio μ ν hμ_ac hν_ac hμ_cpt hν_cpt γ hγ Φ
  filter_upwards [Metric.tendsto_nhds.mp hweak (ε / 4) (by positivity), self_mem_nhdsWithin] with
    t ht hgt
  rcases hT t (Set.mem_Ioi.mp hgt) with ⟨hTt_m, hTt_map⟩
  have hTt_bd := hbd_of_push hTt_m (by
    rw [← (hγ t (Set.mem_Ioi.mp hgt)).toIsCoupling.snd_eq, Measure.snd, hTt_map,
      Measure.map_map measurable_snd (measurable_id'.prodMk hTt_m)]; rfl)
  have hΦ_Tt : ∫ x, ‖T t x - g x‖ ^ 2 ∂μ = ∫ z, Φ z ∂γ t := by
    rw [hTt_map, integral_map (measurable_id'.prodMk hTt_m).aemeasurable
      Φ.continuous.measurable.aestronglyMeasurable]; exact (integral_congr_ae (hΦ_eq hTt_bd)).symm
  have hint_Tt := hint_sub hTt_m g.continuous.measurable hTt_bd (.of_forall g.norm_coe_le_norm)
  have hint_TK := hint_sub hTK_m g.continuous.measurable hTK_bd (.of_forall g.norm_coe_le_norm)
  have htri : ∫ x, ‖T t x - TK x‖ ^ 2 ∂μ ≤
      2 * ∫ x, ‖T t x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖TK x - g x‖ ^ 2 ∂μ :=
    (integral_mono (hint_sub hTt_m hTK_m hTt_bd hTK_bd)
      ((hint_Tt.const_mul 2).add (hint_TK.const_mul 2)) fun x ↦ by
      simp only [Pi.add_apply]
      have h1 : ‖T t x - TK x‖ ≤ ‖T t x - g x‖ + ‖TK x - g x‖ := by
        rw [show T t x - TK x = (T t x - g x) - (TK x - g x) by abel]; exact norm_sub_le _ _
      nlinarith [mul_self_le_mul_self (norm_nonneg _) h1,
        sq_nonneg (‖T t x - g x‖ - ‖TK x - g x‖)]).trans_eq (by
      simpa only [Pi.add_apply, integral_const_mul] using
        integral_add (hint_Tt.const_mul 2) (hint_TK.const_mul 2))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [Real.dist_eq, hΦ_TK, ← hΦ_Tt] at ht; linarith [abs_lt.mp ht]

end Papers.arxiv_2110_10932
