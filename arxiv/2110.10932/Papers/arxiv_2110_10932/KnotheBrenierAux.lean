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
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Auxiliary Lemmas for Degenerated Quadratic Transport Convergence

This module provides bounded-support estimates, prefix-suffix gluing via Markov kernels,
quantile coupling kernels, conditional 1D Wasserstein bounds, weak convergence of conditional
squared Wasserstein integrals, and competitor plan construction used in
`Papers/arxiv_2110_10932/KnotheBrenier.lean`.

## Source correspondence

* `neurips_2021.tex` (Section 2.1, lines 203-211).
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

/-! ### Bounded-support estimates, integrability, and index splitting -/

lemma ae_norm_le_of_isCoupling {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π μ ν) {R : ℝ}
    (hμR : μ (Metric.closedBall 0 R)ᶜ = 0) (hνR : ν (Metric.closedBall 0 R)ᶜ = 0) :
    ∀ᵐ z ∂π, ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
  have h1 : ∀ᵐ z ∂π, z.1 ∈ Metric.closedBall 0 R := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [← Measure.fst, hπ.fst_eq]; exact ae_iff.mpr hμR)
  have h2 : ∀ᵐ z ∂π, z.2 ∈ Metric.closedBall 0 R := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [← Measure.snd, hπ.snd_eq]; exact ae_iff.mpr hνR)
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨by simpa [mem_closedBall_zero_iff] using hz1,
    by simpa [mem_closedBall_zero_iff] using hz2⟩

lemma integrable_sub_sq_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {f g : Ω → ℝ} {Cf Cg : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ᵐ x ∂ρ, |f x| ≤ Cf) (hgb : ∀ᵐ x ∂ρ, |g x| ≤ Cg) :
    Integrable (fun x ↦ (f x - g x) ^ 2) ρ := by
  refine Integrable.of_bound ((hf.sub hg).pow_const 2).aestronglyMeasurable ((Cf + Cg) ^ 2) ?_
  filter_upwards [hfb, hgb] with x hfx hgx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hd : |f x - g x| ≤ Cf + Cg := (abs_sub _ _).trans (add_le_add hfx hgx)
  simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f x - g x)]) hd

lemma integrable_coord_sub_sq_of_isCoupling {d : ℕ} (i : Fin d)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π μ ν) {R : ℝ}
    (hμR : μ (Metric.closedBall 0 R)ᶜ = 0) (hνR : ν (Metric.closedBall 0 R)ᶜ = 0) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (z.1 i - z.2 i) ^ 2) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hae := ae_norm_le_of_isCoupling hπ hμR hνR
  exact integrable_sub_sq_of_ae_bound
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp measurable_fst)
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp measurable_snd)
    (hae.mono fun _ h ↦ (PiLp.norm_apply_le _ i).trans h.1)
    (hae.mono fun _ h ↦ (PiLp.norm_apply_le _ i).trans h.2)

lemma prefixProj_self {d : ℕ} :
    (prefixProj d le_rfl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id := by
  ext x i; simp [prefixProj_apply]

lemma initProj_comp_prefixProj {d k : ℕ} (hk1 : k + 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    initProj (prefixProj (k + 1) hk1 x) = prefixProj k (Nat.le_of_succ_le hk1) x := by
  ext i; simp [initProj_apply, prefixProj_apply]

lemma map_initProj_prefixProj {d k : ℕ} (hk1 : k + 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (μ.map (prefixProj (k + 1) hk1)).map initProj =
      μ.map (prefixProj k (Nat.le_of_succ_le hk1)) := by
  rw [Measure.map_map initProj.continuous.measurable (prefixProj (k + 1) hk1).continuous.measurable]
  exact congrArg (fun f ↦ μ.map f) (funext (initProj_comp_prefixProj hk1))

lemma map_prefixProj_closedBall_null {d k : ℕ} (hk : k ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hμR : μ (Metric.closedBall 0 R)ᶜ = 0) :
    (μ.map (prefixProj k hk)) (Metric.closedBall 0 R)ᶜ = 0 := by
  rw [Measure.map_apply (prefixProj k hk).continuous.measurable
    Metric.isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hμR
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx ⊢
  refine lt_of_lt_of_le hx ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin k, ‖prefixProj k hk x i‖ ^ 2
      = ∑ i : Fin k, ‖x (Fin.castLE hk i)‖ ^ 2 := by simp
    _ = ∑ i ∈ Finset.image (Fin.castLE hk) Finset.univ, ‖x i‖ ^ 2 := by
        rw [Finset.sum_image]; intro a _ b _ hab; exact Fin.castLE_injective hk hab
    _ ≤ ∑ i : Fin d, ‖x i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

lemma finset_sum_split {d k : ℕ} (hk1 : k + 1 ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin d, f i =
      (∑ j : Fin k, f (Fin.castLE (Nat.le_of_succ_le hk1) j)) + f ⟨k, hk1⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1), f i := by
  have hk : k ≤ d := Nat.le_of_succ_le hk1
  have hsplit : ∑ i : Fin d, f i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k), f i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k < i.1), f i := by
    simpa [not_le] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin d ↦ i.1 ≤ k) f).symm
  have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k), f i =
      (∑ j : Fin k, f (Fin.castLE hk j)) + f ⟨k, hk1⟩ := by
    rw [(Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k)) (fun i : Fin d ↦ i.1 < k) f).symm]
    congr 1
    · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ by simpa [Fin.ext_iff] using hab)
        (fun j _ ↦ ⟨Fin.castLE hk j, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt.le⟩, j.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · have hsingle : (Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k)).filter
          (fun i : Fin d ↦ ¬ i.1 < k) = {⟨k, hk1⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hsingle, Finset.sum_singleton]
  rw [hsplit, hle]

lemma tendsto_weight_div_zero {d : ℕ} {ι : Type*} {l : Filter ι}
    {w : Fin d → ι → ℝ} (hw_pos : ∀ i t, 0 < w i t)
    (hw_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d,
      Tendsto (fun t ↦ w ⟨i.1 + 1, hi⟩ t / w i t) l (𝓝 0))
    {k : ℕ} (hk1 : k + 1 ≤ d) :
    ∀ m : ℕ, ∀ hm : m < d, k < m →
      Tendsto (fun t ↦ w ⟨m, hm⟩ t / w ⟨k, hk1⟩ t) l (𝓝 0)
  | 0, _, hkm => absurd hkm (Nat.not_lt_zero k)
  | m + 1, hm, hkm => by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkm) with rfl | hkm'
      · exact hw_ratio ⟨k, hk1⟩ hm
      · have hm_lt : m < d := Nat.lt_of_succ_lt hm
        have h1 := hw_ratio ⟨m, hm_lt⟩ hm
        have h2 := tendsto_weight_div_zero hw_pos hw_ratio hk1 m hm_lt hkm'
        have heq : (fun t ↦ w ⟨m + 1, hm⟩ t / w ⟨k, hk1⟩ t) =
            fun t ↦ (w ⟨m + 1, hm⟩ t / w ⟨m, hm_lt⟩ t) *
              (w ⟨m, hm_lt⟩ t / w ⟨k, hk1⟩ t) := by
          ext t; field_simp [(hw_pos ⟨m, hm_lt⟩ t).ne']
        rw [heq]; simpa using h1.mul h2

/-! ### Prefix-suffix decomposition and competitor plan gluing -/

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin d)` into its first `k`
coordinates and remaining `d - k` coordinates. -/
def splitPrefixEquiv (d k : ℕ) (hk : k ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) where
  toFun x := (prefixProj k hk x, WithLp.toLp 2 fun j : Fin (d - k) ↦ x ⟨k + j.1, by omega⟩)
  invFun p := WithLp.toLp 2 fun i : Fin d ↦
    if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩
  left_inv x := by
    ext i
    change (if hi : i.1 < k then prefixProj k hk x ⟨i.1, hi⟩
      else x ⟨k + (i.1 - k), by omega⟩) = x i
    split_ifs with hi
    · simp [prefixProj_apply]
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (by ext j; simp [j.isLt]) (by ext j; simp)
  map_add' x y := Prod.ext (by ext j; simp) (by ext j; rfl)
  map_smul' c x := Prod.ext (by ext j; simp) (by ext j; rfl)
  continuous_toFun := (prefixProj k hk).continuous.prodMk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨k + j.1, by omega⟩))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    split_ifs with hi
    · exact (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) ⟨i.1, hi⟩).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin (d - k) ↦ ℝ)
        ⟨i.1 - k, by omega⟩).comp continuous_snd

lemma glueWithKernel {E A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] [StandardBorelSpace B] [Nonempty B]
    (e : E ≃L[ℝ] A × B) {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure (A × A)}
    (hσ : IsCoupling σ (μ.map (fun x ↦ (e x).1)) (ν.map (fun y ↦ (e y).1)))
    (κ : Kernel (A × A) (B × B)) [IsMarkovKernel κ]
    (hκ_fst : ∀ p, (κ p).fst = condDistrib Prod.snd Prod.fst (μ.map e) p.1)
    (hκ_snd : ∀ p, (κ p).snd = condDistrib Prod.snd Prod.fst (ν.map e) p.2) :
    ∃ γ : Measure (E × E),
      IsCoupling γ μ ν ∧
        γ.map (Prod.map (fun x ↦ (e x).1) (fun y ↦ (e y).1)) = σ ∧
        γ.map (Prod.map (fun x ↦ (e x).2) (fun y ↦ (e y).2)) = κ ∘ₘ σ := by
  have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  let κμ : Kernel A B := condDistrib Prod.snd Prod.fst (μ.map e)
  let κν : Kernel A B := condDistrib Prod.snd Prod.fst (ν.map e)
  let swapE := (ContinuousLinearEquiv.prodProdProdComm ℝ A B A B).symm
  let γ0 : Measure ((A × B) × (A × B)) := (σ ⊗ₘ κ).map swapE
  let γ : Measure (E × E) := γ0.map (Prod.map e.symm e.symm)
  have hm_e : Measurable (e : E → A × B) := e.continuous.measurable
  have hm_esymm : Measurable (e.symm : A × B → E) := e.symm.continuous.measurable
  have hm_swap : Measurable (swapE : (A × A) × (B × B) → (A × B) × (A × B)) :=
    swapE.continuous.measurable
  have heta : (fun a : A × B ↦ (a.1, a.2)) = id := funext Prod.eta
  have hdisμ : μ.map (fun x ↦ (e x).1) ⊗ₘ κμ = μ.map e := by
    rw [show (fun x ↦ (e x).1) = Prod.fst ∘ e from rfl, ← Measure.map_map measurable_fst hm_e]
    simpa only [heta, Measure.map_id] using compProd_map_condDistrib (μ := μ.map e)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hdisν : ν.map (fun y ↦ (e y).1) ⊗ₘ κν = ν.map e := by
    rw [show (fun y ↦ (e y).1) = Prod.fst ∘ e from rfl, ← Measure.map_map measurable_fst hm_e]
    simpa only [heta, Measure.map_id] using compProd_map_condDistrib (μ := ν.map e)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hγ0_fst : γ0.fst = μ.map e := by
    ext S hS
    rw [Measure.fst_apply hS, Measure.map_apply hm_swap (measurable_fst hS),
      Measure.compProd_apply ((measurable_fst hS).preimage hm_swap)]
    have hcomp_s : ∀ p : A × A,
        κ p (Prod.mk p ⁻¹' (swapE ⁻¹' (Prod.fst ⁻¹' S))) = κμ p.1 (Prod.mk p.1 ⁻¹' S) := fun p ↦ by
      rw [show Prod.mk p ⁻¹' (swapE ⁻¹' (Prod.fst ⁻¹' S)) = Prod.fst ⁻¹' (Prod.mk p.1 ⁻¹' S) from
        by ext ⟨b1, b2⟩; simp [swapE],
        ← Measure.map_apply measurable_fst (measurable_prodMk_left hS), ← Measure.fst, hκ_fst p]
    simp_rw [hcomp_s]
    rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_fst, ← Measure.fst,
      hσ.fst_eq, ← Measure.compProd_apply hS, hdisμ]
  have hγ0_snd : γ0.snd = ν.map e := by
    ext S hS
    rw [Measure.snd_apply hS, Measure.map_apply hm_swap (measurable_snd hS),
      Measure.compProd_apply ((measurable_snd hS).preimage hm_swap)]
    have hcomp_s : ∀ p : A × A,
        κ p (Prod.mk p ⁻¹' (swapE ⁻¹' (Prod.snd ⁻¹' S))) = κν p.2 (Prod.mk p.2 ⁻¹' S) := fun p ↦ by
      rw [show Prod.mk p ⁻¹' (swapE ⁻¹' (Prod.snd ⁻¹' S)) = Prod.snd ⁻¹' (Prod.mk p.2 ⁻¹' S) from
        by ext ⟨b1, b2⟩; simp [swapE],
        ← Measure.map_apply measurable_snd (measurable_prodMk_left hS), ← Measure.snd, hκ_snd p]
    simp_rw [hcomp_s]
    rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_snd, ← Measure.snd,
      hσ.snd_eq, ← Measure.compProd_apply hS, hdisν]
  have hid : (e.symm ∘ e : E → E) = id := funext e.symm_apply_apply
  have hm_ee := hm_esymm.prodMap hm_esymm
  have hm_p1 : Measurable (Prod.map (fun x : E ↦ (e x).1) (fun y : E ↦ (e y).1)) :=
    (measurable_fst.comp hm_e).prodMap (measurable_fst.comp hm_e)
  have hm_p2 : Measurable (Prod.map (fun x : E ↦ (e x).2) (fun y : E ↦ (e y).2)) :=
    (measurable_snd.comp hm_e).prodMap (measurable_snd.comp hm_e)
  refine ⟨γ, ⟨?_, ?_⟩, ?_, ?_⟩
  · change (γ0.map (Prod.map e.symm e.symm)).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hm_ee,
      show Prod.fst ∘ Prod.map (e.symm : A × B → E) e.symm = e.symm ∘ Prod.fst from rfl,
      ← Measure.map_map hm_esymm measurable_fst, ← Measure.fst, hγ0_fst,
      Measure.map_map hm_esymm hm_e, hid, Measure.map_id]
  · change (γ0.map (Prod.map e.symm e.symm)).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hm_ee,
      show Prod.snd ∘ Prod.map (e.symm : A × B → E) e.symm = e.symm ∘ Prod.snd from rfl,
      ← Measure.map_map hm_esymm measurable_snd, ← Measure.snd, hγ0_snd,
      Measure.map_map hm_esymm hm_e, hid, Measure.map_id]
  · rw [Measure.map_map hm_p1 hm_ee, Measure.map_map (hm_p1.comp hm_ee) hm_swap,
      show ((Prod.map (fun x : E ↦ (e x).1) (fun y : E ↦ (e y).1)) ∘
        Prod.map (e.symm : A × B → E) e.symm) ∘ swapE = Prod.fst from by
          ext ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ <;> simp [swapE], ← Measure.fst, Measure.fst_compProd]
  · rw [Measure.map_map hm_p2 hm_ee, Measure.map_map (hm_p2.comp hm_ee) hm_swap,
      show ((Prod.map (fun x : E ↦ (e x).2) (fun y : E ↦ (e y).2)) ∘
        Prod.map (e.symm : A × B → E) e.symm) ∘ swapE = Prod.snd from by
          ext ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ <;> simp [swapE], ← Measure.snd, Measure.snd_compProd]

private lemma measurable_quantile_Ioo_family {α : Type*} [MeasurableSpace α] (ρ : α → Measure ℝ)
    (hρ : Measurable ρ) (hprob : ∀ a, IsProbabilityMeasure (ρ a)) :
    Measurable fun p : α × ℝ ↦ if p.2 ∈ Ioo (0 : ℝ) 1 then (ρ p.1).quantile p.2 else 0 := by
  let g : α × ℝ → α × Ioo (0 : ℝ) 1 := fun p ↦
    (p.1, ⟨if p.2 ∈ Ioo (0 : ℝ) 1 then p.2 else 1 / 2, by split_ifs with h <;> [exact h; norm_num]⟩)
  have hmid : Measurable fun p : α × ℝ ↦ if p.2 ∈ Ioo (0 : ℝ) 1 then p.2 else 1 / 2 :=
    Measurable.ite (measurable_snd measurableSet_Ioo) measurable_snd measurable_const
  have hIoo : Measurable fun p : α × ℝ ↦ (ρ p.1).quantile (g p).2 :=
    (Measure.measurable_quantile_cdf_family ρ hρ hprob).comp (measurable_fst.prodMk hmid.subtype_mk)
  have heq : (fun p : α × ℝ ↦ if p.2 ∈ Ioo (0 : ℝ) 1 then (ρ p.1).quantile p.2 else 0) =
      fun p ↦ if p.2 ∈ Ioo (0 : ℝ) 1 then (ρ p.1).quantile (g p).2 else 0 := by
    ext p; split_ifs with hp <;> [simp [g, hp]; rfl]
  rw [heq]; exact Measurable.ite (measurable_snd measurableSet_Ioo) hIoo measurable_const

/-- Measurable Markov kernel pairing `(κμ p.1)` and `(κν p.2)` via 1D quantile coupling. -/
def quantileCouplingKernel {A : Type*} [MeasurableSpace A]
    (κμ κν : Kernel A ℝ) [IsMarkovKernel κμ] [IsMarkovKernel κν] : Kernel (A × A) (ℝ × ℝ) where
  toFun p := (κμ p.1).quantileCoupling (κν p.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    let qμ : (A × A) × ℝ → ℝ := fun q ↦
      if q.2 ∈ Ioo (0 : ℝ) 1 then (κμ q.1.1).quantile q.2 else 0
    let qν : (A × A) × ℝ → ℝ := fun q ↦
      if q.2 ∈ Ioo (0 : ℝ) 1 then (κν q.1.2).quantile q.2 else 0
    have hqμ : Measurable qμ := (measurable_quantile_Ioo_family κμ κμ.measurable
      (fun _ ↦ inferInstance)).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hqν : Measurable qν := (measurable_quantile_Ioo_family κν κν.measurable
      (fun _ ↦ inferInstance)).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    let T : Set ((A × A) × ℝ) := (fun q ↦ (qμ q, qν q)) ⁻¹' S
    have heq : (fun p : A × A ↦ (κμ p.1).quantileCoupling (κν p.2) S) =
        fun p : A × A ↦ (volume.restrict (Ioo (0 : ℝ) 1)) (Prod.mk p ⁻¹' T) := by
      ext p
      rw [Measure.quantileCoupling_def, Measure.map_apply
        ((Measure.measurable_quantile (κμ p.1)).prodMk (Measure.measurable_quantile (κν p.2))) hS]
      refine measure_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp [T, qμ, qν, ht.1, ht.2]
    rw [heq]; exact measurable_measure_prodMk_left ((hqμ.prodMk hqν) hS)

@[simp]
lemma quantileCouplingKernel_apply {A : Type*} [MeasurableSpace A]
    (κμ κν : Kernel A ℝ) [IsMarkovKernel κμ] [IsMarkovKernel κν] (p : A × A) :
    quantileCouplingKernel κμ κν p = (κμ p.1).quantileCoupling (κν p.2) := by rfl

instance instIsMarkovKernel_quantileCouplingKernel {A : Type*} [MeasurableSpace A]
    (κμ κν : Kernel A ℝ) [IsMarkovKernel κμ] [IsMarkovKernel κν] :
    IsMarkovKernel (quantileCouplingKernel κμ κν) :=
  ⟨fun p ↦ by rw [quantileCouplingKernel_apply]; infer_instance⟩

/-! ### Conditional last-coordinate distributions and 1D Wasserstein bounds -/

lemma ae_condDistrib_lastProj_Icc {k : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin (k + 1)))} [IsProbabilityMeasure ρ]
    {R : ℝ} (hρR : ρ (Metric.closedBall 0 R)ᶜ = 0) :
    ∀ᵐ x' ∂(ρ.map initProj),
      condDistrib Prod.snd Prod.fst (ρ.map (splitLastEquiv k)) x' (Icc (-R) R)ᶜ = 0 := by
  let κ := condDistrib Prod.snd Prod.fst (ρ.map (splitLastEquiv k))
  have hfst : (ρ.map (splitLastEquiv k)).fst = ρ.map initProj := by
    rw [Measure.fst, Measure.map_map measurable_fst (splitLastEquiv k).continuous.measurable]
    exact congrArg (fun f ↦ ρ.map f) (funext fun x ↦ by simp)
  have heta : (fun a : EuclideanSpace ℝ (Fin k) × ℝ ↦ (a.1, a.2)) = id := funext Prod.eta
  have hcomp : (ρ.map initProj) ⊗ₘ κ = ρ.map (splitLastEquiv k) := by
    rw [← hfst, Measure.fst]
    simpa only [heta, Measure.map_id] using compProd_map_condDistrib
      (μ := ρ.map (splitLastEquiv k)) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hnull : ((ρ.map initProj) ⊗ₘ κ) (univ ×ˢ (Icc (-R) R)ᶜ) = 0 := by
    rw [hcomp, Measure.map_apply (splitLastEquiv k).continuous.measurable
      (MeasurableSet.univ.prod measurableSet_Icc.compl)]
    refine measure_mono_null (fun x hx ↦ ?_) hρR
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_compl_iff, splitLastEquiv_apply,
      mem_closedBall_zero_iff, lastProj_apply] at hx ⊢
    exact fun hle ↦ hx (abs_le.mp ((PiLp.norm_apply_le x (Fin.last k)).trans hle))
  rw [Measure.compProd_apply_prod MeasurableSet.univ measurableSet_Icc.compl, setLIntegral_univ,
    lintegral_eq_zero_iff (Kernel.measurable_coe κ measurableSet_Icc.compl)] at hnull
  exact hnull

lemma condDistrib_lastProj_ae_eq {k : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin (k + 1)))) [IsProbabilityMeasure ρ] :
    condDistrib Prod.snd Prod.fst (ρ.map (splitLastEquiv k)) =ᵐ[ρ.map initProj]
      condDistrib lastProj initProj ρ := by
  let σ := ρ.map (splitLastEquiv k)
  have hfst : σ.fst = ρ.map initProj := by
    rw [Measure.fst, Measure.map_map measurable_fst (splitLastEquiv k).continuous.measurable]
    exact congrArg (fun f ↦ ρ.map f) (funext fun x ↦ by simp)
  have heta : (fun a : EuclideanSpace ℝ (Fin k) × ℝ ↦ (a.1, a.2)) = id := funext Prod.eta
  have h1 : σ = σ.fst ⊗ₘ condDistrib Prod.snd Prod.fst σ := by
    rw [Measure.fst]
    simpa only [heta, Measure.map_id] using (compProd_map_condDistrib (μ := σ)
      measurable_fst.aemeasurable measurable_snd.aemeasurable).symm
  have h2 : σ = σ.fst ⊗ₘ condDistrib lastProj initProj ρ := by
    rw [hfst]
    have hmap : (fun a ↦ (initProj a, lastProj a)) = splitLastEquiv k :=
      funext fun x ↦ (splitLastEquiv_apply x).symm
    simpa only [hmap] using (compProd_map_condDistrib (μ := ρ)
      initProj.continuous.measurable.aemeasurable
      lastProj.continuous.measurable.aemeasurable).symm
  have hae1 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd _ h1
  have hae2 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd _ h2
  rw [hfst] at hae1 hae2
  exact Filter.EventuallyEq.trans hae1 (Filter.EventuallyEq.symm hae2)

lemma ae_mem_Icc_of_isCoupling_real {σ : Measure (ℝ × ℝ)} {μ₁ μ₂ : Measure ℝ} {R : ℝ}
    (h1 : μ₁ (Icc (-R) R)ᶜ = 0) (h2 : μ₂ (Icc (-R) R)ᶜ = 0) (hσ : IsCoupling σ μ₁ μ₂) :
    ∀ᵐ r ∂σ, |r.1| ≤ R ∧ |r.2| ≤ R := by
  have hr1 : ∀ᵐ r ∂σ, r.1 ∈ Icc (-R) R := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [← Measure.fst, hσ.fst_eq]; exact ae_iff.mpr h1)
  have hr2 : ∀ᵐ r ∂σ, r.2 ∈ Icc (-R) R := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [← Measure.snd, hσ.snd_eq]; exact ae_iff.mpr h2)
  filter_upwards [hr1, hr2] with r hr1' hr2'
  exact ⟨abs_le.mpr hr1', abs_le.mpr hr2'⟩

lemma wassersteinEDist_sq_eq_integral_quantileCoupling {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {R : ℝ}
    (h1 : μ₁ (Icc (-R) R)ᶜ = 0) (h2 : μ₂ (Icc (-R) R)ᶜ = 0) :
    wassersteinEDist 2 μ₁ μ₂ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ r : ℝ × ℝ, (r.1 - r.2) ^ 2 ∂(μ₁.quantileCoupling μ₂)) := by
  have hopt := Measure.isOptimalCoupling_quantileCoupling μ₁ μ₂ (p := 2) (by norm_num)
  have hqc := hopt.toIsCoupling
  have : IsProbabilityMeasure (μ₁.quantileCoupling μ₂) := hqc.isProbabilityMeasure
  have hae := ae_mem_Icc_of_isCoupling_real h1 h2 hqc
  have hint := integrable_sub_sq_of_ae_bound (ρ := μ₁.quantileCoupling μ₂)
    measurable_fst measurable_snd (hae.mono fun _ h ↦ h.1) (hae.mono fun _ h ↦ h.2)
  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    wassersteinEDist_rpow_eq_transportCost (continuous_fst.edist continuous_snd).measurable
      (by norm_num) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, ← hopt.lintegral_eq]
  have hlin : ∫⁻ r : ℝ × ℝ, edist r.1 r.2 ^ (2 : ℝ) ∂(μ₁.quantileCoupling μ₂) =
      ∫⁻ r : ℝ × ℝ, ENNReal.ofReal ((r.1 - r.2) ^ 2) ∂(μ₁.quantileCoupling μ₂) := by
    refine lintegral_congr fun r ↦ ?_
    rw [edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]

lemma wassersteinEDist_sq_le_of_Icc {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {R : ℝ}
    (h1 : μ₁ (Icc (-R) R)ᶜ = 0) (h2 : μ₂ (Icc (-R) R)ᶜ = 0) :
    wassersteinEDist 2 μ₁ μ₂ ^ (2 : ℝ) ≤ ENNReal.ofReal ((2 * R) ^ 2) := by
  have hqc := Measure.isCoupling_quantileCoupling μ₁ μ₂
  have : IsProbabilityMeasure (μ₁.quantileCoupling μ₂) := hqc.isProbabilityMeasure
  have hae := ae_mem_Icc_of_isCoupling_real h1 h2 hqc
  rw [wassersteinEDist_sq_eq_integral_quantileCoupling h1 h2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint := integrable_sub_sq_of_ae_bound (ρ := μ₁.quantileCoupling μ₂)
    measurable_fst measurable_snd (hae.mono fun _ h ↦ h.1) (hae.mono fun _ h ↦ h.2)
  calc ∫ r : ℝ × ℝ, (r.1 - r.2) ^ 2 ∂(μ₁.quantileCoupling μ₂)
      ≤ ∫ _ : ℝ × ℝ, (2 * R) ^ 2 ∂(μ₁.quantileCoupling μ₂) := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hae] with r ⟨hr1, hr2⟩
        have hd : |r.1 - r.2| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
        simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (r.1 - r.2)]) hd
    _ = (2 * R) ^ 2 := by simp

/-! ### Weak convergence of conditional 1D squared Wasserstein costs -/

private def condQuantile {Ek : Type*} [MeasurableSpace Ek]
    (κ : Kernel Ek ℝ) (A : Set Ek) (q : Ek × ℝ) : ℝ := by
  classical
  exact if q.1 ∈ A ∧ q.2 ∈ Ioo (0 : ℝ) 1 then (κ q.1).quantile q.2 else 0

private lemma measurable_condQuantile {Ek : Type*} [MeasurableSpace Ek]
    (κ : Kernel Ek ℝ) [IsMarkovKernel κ] (A : Set Ek) (hA : MeasurableSet A) :
    Measurable (condQuantile κ A) := by
  classical
  have hq := measurable_quantile_Ioo_family κ κ.measurable (fun _ ↦ inferInstance)
  have heq : condQuantile κ A = fun q ↦ if q ∈ A ×ˢ Ioo (0 : ℝ) 1 then
      (if q.2 ∈ Ioo (0 : ℝ) 1 then (κ q.1).quantile q.2 else 0) else 0 := by
    ext ⟨x, t⟩; simp only [condQuantile]
    by_cases hx : x ∈ A <;> by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;>
      simp only [mem_prod, hx, ht, and_self, and_true, and_false, ↓reduceIte]
  rw [heq]; exact Measurable.ite (hA.prod measurableSet_Ioo) hq measurable_const

private lemma abs_condQuantile_le {Ek : Type*} [MeasurableSpace Ek]
    (κ : Kernel Ek ℝ) [IsMarkovKernel κ] {R : ℝ} (hR : 0 ≤ R) (q : Ek × ℝ) :
    |condQuantile κ {x | κ x (Icc (-R) R)ᶜ = 0} q| ≤ R := by
  simp only [condQuantile]; split_ifs with h
  · exact abs_le.mpr (Set.ordConnected_Icc.quantile_mem (μ := κ q.1) (ae_iff.mpr h.1) h.2.1 h.2.2)
  · simpa only [abs_zero] using hR

private lemma sq_sub_sq_bound {c R u v : ℝ} (hc : 0 < c) (hu : |u| ≤ 2 * R) :
    ‖u ^ 2 - v ^ 2‖ ≤ (c / 2 + c⁻¹) * (u - v) ^ 2 + 4 * c⁻¹ * (4 * R ^ 2) := by
  have hu_sq : u ^ 2 ≤ 4 * R ^ 2 := by
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (2 * R) ^ 2 := sq_le_sq' (by linarith [abs_nonneg u]) hu
      _ = 4 * R ^ 2 := by ring
  have hcs : |u - v| * |u + v| ≤ (c / 2) * (u - v) ^ 2 + (c⁻¹ / 2) * (u + v) ^ 2 := by
    have h1 : (c * |u - v| - |u + v|) ^ 2 =
        c ^ 2 * (u - v) ^ 2 - 2 * c * (|u - v| * |u + v|) + (u + v) ^ 2 := by
      rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
    have hdiv : |u - v| * |u + v| ≤ (c ^ 2 * (u - v) ^ 2 + (u + v) ^ 2) / (2 * c) :=
      (le_div_iff₀' (by positivity : 0 < 2 * c)).mpr
        (by linarith [sq_nonneg (c * |u - v| - |u + v|)])
    have hrhs : (c ^ 2 * (u - v) ^ 2 + (u + v) ^ 2) / (2 * c) =
        (c / 2) * (u - v) ^ 2 + (c⁻¹ / 2) * (u + v) ^ 2 := by field_simp [hc.ne']
    exact hdiv.trans_eq hrhs
  have huv_add : (u + v) ^ 2 ≤ 8 * u ^ 2 + 2 * (u - v) ^ 2 := by nlinarith [sq_nonneg (3 * u - v)]
  have h1 := mul_le_mul_of_nonneg_left huv_add (by positivity : 0 ≤ c⁻¹ / 2)
  have h2 : (c⁻¹ / 2) * (8 * u ^ 2 + 2 * (u - v) ^ 2) =
      4 * c⁻¹ * u ^ 2 + c⁻¹ * (u - v) ^ 2 := by ring
  have h3 : 4 * c⁻¹ * u ^ 2 ≤ 4 * c⁻¹ * (4 * R ^ 2) :=
    mul_le_mul_of_nonneg_left hu_sq (by positivity)
  rw [Real.norm_eq_abs, show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]; linarith

lemma tendsto_integral_wassersteinSq_cond {k : ℕ}
    {μk νk : Measure (EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure μk] [IsProbabilityMeasure νk]
    (κμ κν : Kernel (EuclideanSpace ℝ (Fin k)) ℝ)
    [IsMarkovKernel κμ] [IsMarkovKernel κν]
    {R : ℝ} (hR : 0 ≤ R) (hκμ : ∀ᵐ x ∂μk, κμ x (Icc (-R) R)ᶜ = 0)
    (hκν : ∀ᵐ y ∂νk, κν y (Icc (-R) R)ᶜ = 0) {ι : Type*} {l : Filter ι}
    {ηs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    (hηs : ∀ t, IsCoupling (ηs t : Measure _) μk νk)
    {η₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    (hη₀ : IsCoupling (η₀ : Measure _) μk νk)
    (hlim : Tendsto ηs l (𝓝 η₀)) :
    Tendsto (fun t ↦ ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal ∂(ηs t : Measure _))
      l (𝓝 (∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal ∂(η₀ : Measure _))) := by
  classical
  let Ek := EuclideanSpace ℝ (Fin k)
  let Aμ : Set Ek := {x | κμ x (Icc (-R) R)ᶜ = 0}; let Aν : Set Ek := {y | κν y (Icc (-R) R)ᶜ = 0}
  have hAμ_m : MeasurableSet Aμ :=
    (Kernel.measurable_coe κμ measurableSet_Icc.compl) (measurableSet_singleton 0)
  have hAν_m : MeasurableSet Aν :=
    (Kernel.measurable_coe κν measurableSet_Icc.compl) (measurableSet_singleton 0)
  let volIoo : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hvolIoo_prob : IsProbabilityMeasure volIoo := ⟨by simp [volIoo, Real.volume_Ioo]⟩
  let fμ : Ek × ℝ → ℝ := condQuantile κμ Aμ
  let fν : Ek × ℝ → ℝ := condQuantile κν Aν
  have hfμ_m : Measurable fμ := measurable_condQuantile κμ Aμ hAμ_m
  have hfν_m : Measurable fν := measurable_condQuantile κν Aν hAν_m
  have hfμ_bd : ∀ q, |fμ q| ≤ R := abs_condQuantile_le κμ hR
  have hfν_bd : ∀ q, |fν q| ≤ R := abs_condQuantile_le κν hR
  have hint_prod : ∀ {η : Measure (Ek × Ek)}, IsCoupling η μk νk →
      ∫ p : Ek × Ek, (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal ∂η =
        ∫ q : (Ek × Ek) × ℝ, (fμ (q.1.1, q.2) - fν (q.1.2, q.2)) ^ 2 ∂(η.prod volIoo) := by
    intro η hη; have : IsProbabilityMeasure η := hη.isProbabilityMeasure
    have hp1 : ∀ᵐ p ∂η, p.1 ∈ Aμ := ae_of_ae_map measurable_fst.aemeasurable
      (by rw [← Measure.fst, hη.fst_eq]; exact hκμ)
    have hp2 : ∀ᵐ p ∂η, p.2 ∈ Aν := ae_of_ae_map measurable_snd.aemeasurable
      (by rw [← Measure.snd, hη.snd_eq]; exact hκν)
    have hintF : Integrable (fun q : (Ek × Ek) × ℝ ↦ (fμ (q.1.1, q.2) - fν (q.1.2, q.2)) ^ 2)
        (η.prod volIoo) := integrable_sub_sq_of_ae_bound (ρ := η.prod volIoo)
      (hfμ_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hfν_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (.of_forall fun _ ↦ hfμ_bd _) (.of_forall fun _ ↦ hfν_bd _)
    have hpt_eq : ∀ᵐ p ∂η, (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal =
        ∫ t : ℝ, (fμ (p.1, t) - fν (p.2, t)) ^ 2 ∂volIoo := by
      filter_upwards [hp1, hp2] with p hx hy
      rw [wassersteinEDist_sq_eq_integral_quantileCoupling hx hy,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), Measure.quantileCoupling_def,
        integral_map ((Measure.measurable_quantile (κμ p.1)).prodMk
          (Measure.measurable_quantile (κν p.2))).aemeasurable
          (by fun_prop : Continuous fun r : ℝ × ℝ ↦ (r.1 - r.2) ^ 2).aestronglyMeasurable]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      simp only [fμ, fν, condQuantile, hx, ht, and_self, ↓reduceIte, hy]
    rw [integral_congr_ae hpt_eq, integral_prod _ hintF]
  rw [Metric.tendsto_nhds]; intro ε hε
  let c : ℝ := max 1 (64 * (R ^ 2 + 1) / ε)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_err : 16 * R ^ 2 * c⁻¹ < ε / 4 := by
    have hcinv : c⁻¹ ≤ ε / (64 * (R ^ 2 + 1)) := by
      simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 64 * (R ^ 2 + 1) / ε)
        (le_max_right 1 _)
    have : 16 * R ^ 2 < 16 * (R ^ 2 + 1) := by linarith
    calc 16 * R ^ 2 * c⁻¹ ≤ 16 * R ^ 2 * (ε / (64 * (R ^ 2 + 1))) := by gcongr
      _ < 16 * (R ^ 2 + 1) * (ε / (64 * (R ^ 2 + 1))) := by gcongr
      _ = ε / 4 := by field_simp; ring
  let k_err : ℝ := c / 2 + c⁻¹
  have hk_err_pos : 0 < k_err := by positivity
  let η_err : ℝ := ε / (8 * k_err)
  have hη_err_pos : 0 < η_err := by positivity
  have hmemμ : MemLp fμ (ENNReal.ofReal 2) (μk.prod volIoo) := MemLp.of_bound
    hfμ_m.aestronglyMeasurable R (.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hfμ_bd q)
  have hmemν : MemLp fν (ENNReal.ofReal 2) (νk.prod volIoo) := MemLp.of_bound
    hfν_m.aestronglyMeasurable R (.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hfν_bd q)
  obtain ⟨gμ, hgμ, -⟩ :=
    hmemμ.exists_boundedContinuous_integral_rpow_sub_le zero_lt_two (by positivity : 0 < η_err / 4)
  obtain ⟨gν, hgν, -⟩ :=
    hmemν.exists_boundedContinuous_integral_rpow_sub_le zero_lt_two (by positivity : 0 < η_err / 4)
  have hG_bd_pt : ∀ p : Ek × Ek, ∀ t : ℝ, (gμ (p.1, t) - gν (p.2, t)) ^ 2 ≤ (‖gμ‖ + ‖gν‖) ^ 2 :=
    fun p t ↦ by
      have hd : |gμ (p.1, t) - gν (p.2, t)| ≤ ‖gμ‖ + ‖gν‖ :=
        (abs_sub _ _).trans (add_le_add (gμ.norm_coe_le_norm _) (gν.norm_coe_le_norm _))
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (gμ (p.1, t) - gν (p.2, t))]) hd
  have hG_cont : Continuous fun p : Ek × Ek ↦ ∫ t, (gμ (p.1, t) - gν (p.2, t)) ^ 2 ∂volIoo :=
    continuous_of_dominated (bound := fun _ ↦ (‖gμ‖ + ‖gν‖) ^ 2)
      (fun p ↦ ((gμ.continuous.comp (continuous_const.prodMk continuous_id)).sub
        (gν.continuous.comp (continuous_const.prodMk continuous_id))).pow 2 |>.aestronglyMeasurable)
      (fun p ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hG_bd_pt p t)
      (integrable_const _) (.of_forall fun t ↦ ((gμ.continuous.comp
        (continuous_fst.prodMk continuous_const)).sub
        (gν.continuous.comp (continuous_snd.prodMk continuous_const))).pow 2)
  let G : BoundedContinuousFunction (Ek × Ek) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : Ek × Ek ↦ ∫ t, (gμ (p.1, t) - gν (p.2, t)) ^ 2 ∂volIoo) hG_cont ((‖gμ‖ + ‖gν‖) ^ 2)
    fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (integral_mono (integrable_sub_sq_of_ae_bound (ρ := volIoo)
        (gμ.continuous.measurable.comp (measurable_const.prodMk measurable_id))
        (gν.continuous.measurable.comp (measurable_const.prodMk measurable_id))
        (.of_forall fun t ↦ gμ.norm_coe_le_norm (p.1, t))
        (.of_forall fun t ↦ gν.norm_coe_le_norm (p.2, t)))
        (integrable_const _) (hG_bd_pt p)).trans_eq (by simp)
  have happrox : ∀ {η : Measure (Ek × Ek)}, IsCoupling η μk νk →
      |∫ p, (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal ∂η - ∫ p, G p ∂η| ≤
        3 * ε / 8 := by
    intro η hη; have : IsProbabilityMeasure η := hη.isProbabilityMeasure; rw [hint_prod hη]
    have hintG : Integrable (fun q : (Ek × Ek) × ℝ ↦ (gμ (q.1.1, q.2) - gν (q.1.2, q.2)) ^ 2)
        (η.prod volIoo) := integrable_sub_sq_of_ae_bound (ρ := η.prod volIoo)
      (gμ.continuous.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (gν.continuous.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (.of_forall fun q ↦ gμ.norm_coe_le_norm _) (.of_forall fun q ↦ gν.norm_coe_le_norm _)
    have hintF : Integrable (fun q : (Ek × Ek) × ℝ ↦ (fμ (q.1.1, q.2) - fν (q.1.2, q.2)) ^ 2)
        (η.prod volIoo) := integrable_sub_sq_of_ae_bound (ρ := η.prod volIoo)
      (hfμ_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hfν_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (.of_forall fun _ ↦ hfμ_bd _) (.of_forall fun _ ↦ hfν_bd _)
    rw [show ∫ p, G p ∂η = ∫ q : (Ek × Ek) × ℝ, (gμ (q.1.1, q.2) - gν (q.1.2, q.2)) ^ 2
        ∂(η.prod volIoo) from (integral_prod _ hintG).symm, ← integral_sub hintF hintG]
    let dμ : (Ek × Ek) × ℝ → ℝ := fun q ↦ (fμ (q.1.1, q.2) - gμ (q.1.1, q.2)) ^ 2
    let dν : (Ek × Ek) × ℝ → ℝ := fun q ↦ (fν (q.1.2, q.2) - gν (q.1.2, q.2)) ^ 2
    have hmpμ := hη.measurePreserving_fst.prod (MeasurePreserving.id volIoo)
    have hmpν := hη.measurePreserving_snd.prod (MeasurePreserving.id volIoo)
    have hdμ_int : Integrable dμ (η.prod volIoo) := integrable_sub_sq_of_ae_bound
      (hfμ_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (gμ.continuous.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (.of_forall fun _ ↦ hfμ_bd _) (.of_forall fun q ↦ gμ.norm_coe_le_norm (q.1.1, q.2))
    have hdν_int : Integrable dν (η.prod volIoo) := integrable_sub_sq_of_ae_bound
      (hfν_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (gν.continuous.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (.of_forall fun _ ↦ hfν_bd _) (.of_forall fun q ↦ gν.norm_coe_le_norm (q.1.2, q.2))
    have hdμ_le : ∫ q, dμ q ∂(η.prod volIoo) ≤ η_err / 4 := by
      have hm : Measurable fun r : Ek × ℝ ↦ ‖fμ r - gμ r‖ ^ 2 :=
        (hfμ_m.sub gμ.continuous.measurable).norm.pow_const 2
      have heq : ∫ q, dμ q ∂(η.prod volIoo) = ∫ r, ‖fμ r - gμ r‖ ^ 2 ∂(μk.prod volIoo) := by
        rw [← hmpμ.map_eq, integral_map hmpμ.measurable.aemeasurable hm.aestronglyMeasurable]
        simp only [dμ, Real.norm_eq_abs, sq_abs]; rfl
      rw [heq]; simpa only [Real.rpow_two] using hgμ
    have hdν_le : ∫ q, dν q ∂(η.prod volIoo) ≤ η_err / 4 := by
      have hm : Measurable fun r : Ek × ℝ ↦ ‖fν r - gν r‖ ^ 2 :=
        (hfν_m.sub gν.continuous.measurable).norm.pow_const 2
      have heq : ∫ q, dν q ∂(η.prod volIoo) = ∫ r, ‖fν r - gν r‖ ^ 2 ∂(νk.prod volIoo) := by
        rw [← hmpν.map_eq, integral_map hmpν.measurable.aemeasurable hm.aestronglyMeasurable]
        simp only [dν, Real.norm_eq_abs, sq_abs]; rfl
      rw [heq]; simpa only [Real.rpow_two] using hgν
    let maj : (Ek × Ek) × ℝ → ℝ := fun q ↦ k_err * (2 * dμ q + 2 * dν q) + 4 * c⁻¹ * (4 * R ^ 2)
    have hmaj_int : Integrable maj (η.prod volIoo) :=
      (((hdμ_int.const_mul 2).add (hdν_int.const_mul 2)).const_mul k_err).add (integrable_const _)
    have hpt : ∀ q : (Ek × Ek) × ℝ,
        ‖(fμ (q.1.1, q.2) - fν (q.1.2, q.2)) ^ 2 - (gμ (q.1.1, q.2) - gν (q.1.2, q.2)) ^ 2‖ ≤
          maj q := fun q ↦ by
      set u := fμ (q.1.1, q.2) - fν (q.1.2, q.2); set v := gμ (q.1.1, q.2) - gν (q.1.2, q.2)
      have hu_bd : |u| ≤ 2 * R := (abs_sub _ _).trans
        (by linarith [hfμ_bd (q.1.1, q.2), hfν_bd (q.1.2, q.2)])
      have huv_sq : (u - v) ^ 2 ≤ 2 * dμ q + 2 * dν q := by
        rw [show u - v = (fμ (q.1.1, q.2) - gμ (q.1.1, q.2)) -
          (fν (q.1.2, q.2) - gν (q.1.2, q.2)) by simp only [u, v]; ring]
        nlinarith [sq_nonneg ((fμ (q.1.1, q.2) - gμ (q.1.1, q.2)) +
          (fν (q.1.2, q.2) - gν (q.1.2, q.2)))]
      exact (sq_sub_sq_bound hc_pos hu_bd).trans
        (add_le_add (mul_le_mul_of_nonneg_left huv_sq hk_err_pos.le) le_rfl)
    calc |∫ q : (Ek × Ek) × ℝ, ((fμ (q.1.1, q.2) - fν (q.1.2, q.2)) ^ 2 -
            (gμ (q.1.1, q.2) - gν (q.1.2, q.2)) ^ 2) ∂(η.prod volIoo)|
        ≤ ∫ q, ‖(fμ (q.1.1, q.2) - fν (q.1.2, q.2)) ^ 2 -
            (gμ (q.1.1, q.2) - gν (q.1.2, q.2)) ^ 2‖ ∂(η.prod volIoo) := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ q, maj q ∂(η.prod volIoo) := integral_mono (hintF.sub hintG).norm hmaj_int hpt
      _ = k_err * (2 * ∫ q, dμ q ∂(η.prod volIoo) + 2 * ∫ q, dν q ∂(η.prod volIoo)) +
            16 * R ^ 2 * c⁻¹ := by
          dsimp only [maj]
          rw [integral_add _ (integrable_const _), integral_const_mul, integral_add _ _,
            integral_const_mul, integral_const_mul, integral_const, Measure.real, measure_univ,
            ENNReal.toReal_one, one_smul]
          · ring
          · exact hdμ_int.const_mul 2
          · exact hdν_int.const_mul 2
          · exact ((hdμ_int.const_mul 2).add (hdν_int.const_mul 2)).const_mul k_err
      _ ≤ 3 * ε / 8 := by
          have hk1 : k_err * (2 * ∫ q, dμ q ∂(η.prod volIoo) + 2 * ∫ q, dν q ∂(η.prod volIoo)) ≤
              k_err * (2 * (η_err / 4) + 2 * (η_err / 4)) := by gcongr
          have hk2 : k_err * (2 * (η_err / 4) + 2 * (η_err / 4)) = ε / 8 := by
            dsimp only [η_err]; field_simp [hk_err_pos.ne']; ring
          linarith [hc_err]
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) G
  rw [Metric.tendsto_nhds] at hweak
  filter_upwards [hweak (ε / 4) (by positivity)] with t ht
  rw [Real.dist_eq] at ht ⊢
  have h1 := happrox (hηs t); have h2 := happrox hη₀
  have htri1 := abs_sub_le (∫ p : Ek × Ek, (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal
    ∂(ηs t : Measure _)) (∫ p : Ek × Ek, G p ∂(ηs t : Measure _))
    (∫ p : Ek × Ek, (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal ∂(η₀ : Measure _))
  have htri2 := abs_sub_le (∫ p : Ek × Ek, G p ∂(ηs t : Measure _))
    (∫ p : Ek × Ek, G p ∂(η₀ : Measure _))
    (∫ p : Ek × Ek, (wassersteinEDist 2 (κμ p.1) (κν p.2) ^ (2 : ℝ)).toReal ∂(η₀ : Measure _))
  rw [abs_sub_comm (∫ p : Ek × Ek, G p ∂(η₀ : Measure _))] at htri2; linarith

/-! ### Competitor coupling construction for the inductive step -/

lemma exists_competitor_coupling {d k : ℕ} (hk1 : k + 1 ≤ d)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hμR : μ (Metric.closedBall 0 R)ᶜ = 0) (hνR : ν (Metric.closedBall 0 R)ᶜ = 0)
    {η : Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    (hη : IsCoupling η (μ.map (prefixProj k (Nat.le_of_succ_le hk1)))
      (ν.map (prefixProj k (Nat.le_of_succ_le hk1)))) :
    ∃ γt : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsCoupling γt μ ν ∧
        γt.map (Prod.map (prefixProj k (Nat.le_of_succ_le hk1))
          (prefixProj k (Nat.le_of_succ_le hk1))) = η ∧
        ∫ z, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2 ∂γt =
          ∫ p, (wassersteinEDist 2
            (condDistrib Prod.snd Prod.fst ((μ.map (prefixProj (k + 1) hk1)).map
              (splitLastEquiv k)) p.1)
            (condDistrib Prod.snd Prod.fst ((ν.map (prefixProj (k + 1) hk1)).map
              (splitLastEquiv k)) p.2) ^ (2 : ℝ)).toReal ∂η := by
  let hk : k ≤ d := Nat.le_of_succ_le hk1
  let Ed := EuclideanSpace ℝ (Fin d); let Ek := EuclideanSpace ℝ (Fin k)
  let Ek1 := EuclideanSpace ℝ (Fin (k + 1)); let Erem := EuclideanSpace ℝ (Fin (d - (k + 1)))
  let μk := μ.map (prefixProj k hk); let νk := ν.map (prefixProj k hk)
  let μk1 := μ.map (prefixProj (k + 1) hk1); let νk1 := ν.map (prefixProj (k + 1) hk1)
  have hμk1_init : μk1.map initProj = μk := map_initProj_prefixProj hk1 μ
  have hνk1_init : νk1.map initProj = νk := map_initProj_prefixProj hk1 ν
  let κμ := condDistrib Prod.snd Prod.fst (μk1.map (splitLastEquiv k))
  let κν := condDistrib Prod.snd Prod.fst (νk1.map (splitLastEquiv k))
  have hκμR : ∀ᵐ x ∂μk, κμ x (Icc (-R) R)ᶜ = 0 :=
    hμk1_init ▸ ae_condDistrib_lastProj_Icc (map_prefixProj_closedBall_null hk1 hμR)
  have hκνR : ∀ᵐ y ∂νk, κν y (Icc (-R) R)ᶜ = 0 :=
    hνk1_init ▸ ae_condDistrib_lastProj_Icc (map_prefixProj_closedBall_null hk1 hνR)
  let κq := quantileCouplingKernel κμ κν
  have hsplit : (fun x : Ek1 ↦ (splitLastEquiv k x).1) = initProj := funext fun x ↦ by simp
  have hσ1_c : IsCoupling η (μk1.map (fun x ↦ (splitLastEquiv k x).1))
      (νk1.map (fun y ↦ (splitLastEquiv k y).1)) := by rw [hsplit, hμk1_init, hνk1_init]; exact hη
  obtain ⟨σ1, hσ1_c, hσ1_p1, hσ1_p2⟩ := glueWithKernel (splitLastEquiv k) hσ1_c κq
    (fun p ↦ quantileCouplingKernel_apply κμ κν p ▸
      (Measure.isCoupling_quantileCoupling (κμ p.1) (κν p.2)).fst_eq)
    (fun p ↦ quantileCouplingKernel_apply κμ κν p ▸
      (Measure.isCoupling_quantileCoupling (κμ p.1) (κν p.2)).snd_eq)
  let e2 := splitPrefixEquiv d (k + 1) hk1
  have he2_fst : (fun x : Ed ↦ (e2 x).1) = prefixProj (k + 1) hk1 := funext fun _ ↦ rfl
  let κ_rem : Kernel (Ek1 × Ek1) (Erem × Erem) :=
    ((condDistrib Prod.snd Prod.fst (μ.map e2)).comap Prod.fst measurable_fst).prod
      ((condDistrib Prod.snd Prod.fst (ν.map e2)).comap Prod.snd measurable_snd)
  obtain ⟨γt, hγt_c, hγt_p1, -⟩ := glueWithKernel e2
    (by rw [he2_fst]; exact hσ1_c : IsCoupling σ1 (μ.map fun x ↦ (e2 x).1)
      (ν.map fun y ↦ (e2 y).1)) κ_rem
    (fun p ↦ by simp only [κ_rem, Kernel.prod_apply, Kernel.comap_apply, Measure.fst_prod])
    (fun p ↦ by simp only [κ_rem, Kernel.prod_apply, Kernel.comap_apply, Measure.snd_prod])
  have hγt_k1 : γt.map (Prod.map (prefixProj (k + 1) hk1) (prefixProj (k + 1) hk1)) = σ1 :=
    he2_fst ▸ hγt_p1
  refine ⟨γt, hγt_c, ?_, ?_⟩
  · have hm1 := (initProj (d := k)).continuous.measurable.prodMap
      (initProj (d := k)).continuous.measurable
    have hm2 := (prefixProj (k + 1) hk1).continuous.measurable.prodMap
      (prefixProj (k + 1) hk1).continuous.measurable
    rw [show (Prod.map (prefixProj k hk) (prefixProj k hk) : Ed × Ed → Ek × Ek) =
        Prod.map initProj initProj ∘ Prod.map (prefixProj (k + 1) hk1) (prefixProj (k + 1) hk1)
        from by ext z i <;> simp [initProj_apply, prefixProj_apply],
      ← Measure.map_map hm1 hm2, hγt_k1, show Prod.map initProj initProj = Prod.map
        (fun x : Ek1 ↦ (splitLastEquiv k x).1) (fun y : Ek1 ↦ (splitLastEquiv k y).1)
        from by funext ⟨x, y⟩; simp]; exact hσ1_p1
  · have hidx : Fin.castLE hk1 (Fin.last k) = ⟨k, hk1⟩ := Fin.ext rfl
    simp_rw [show ∀ z : Ed × Ed, (z.1 ⟨k, hk1⟩ - z.2 ⟨k, hk1⟩) ^ 2 =
      (lastProj (prefixProj (k + 1) hk1 z.1) - lastProj (prefixProj (k + 1) hk1 z.2)) ^ 2 from
        fun z ↦ by simp [lastProj_apply, prefixProj_apply, hidx]]
    have hcont1 : Continuous fun p : Ek1 × Ek1 ↦ (lastProj p.1 - lastProj p.2) ^ 2 :=
      ((lastProj.continuous.comp continuous_fst).sub
        (lastProj.continuous.comp continuous_snd)).pow 2
    have hcont2 : Continuous fun r : ℝ × ℝ ↦ (r.1 - r.2) ^ 2 :=
      (continuous_fst.sub continuous_snd).pow 2
    have hσ1_last : σ1.map (Prod.map lastProj lastProj) = κq ∘ₘ η := by
      rw [show Prod.map lastProj lastProj = Prod.map (fun x : Ek1 ↦ (splitLastEquiv k x).2)
        (fun y : Ek1 ↦ (splitLastEquiv k y).2) from by funext ⟨x, y⟩; simp]; exact hσ1_p2
    have hγt_int_eq : ∫ z : Ed × Ed, (lastProj (prefixProj (k + 1) hk1 z.1) -
        lastProj (prefixProj (k + 1) hk1 z.2)) ^ 2 ∂γt =
        ∫ p : Ek1 × Ek1, (lastProj p.1 - lastProj p.2) ^ 2 ∂σ1 := by
      rw [← hγt_k1, integral_map ((prefixProj (k + 1) hk1).continuous.measurable.prodMap
        (prefixProj (k + 1) hk1).continuous.measurable).aemeasurable hcont1.aestronglyMeasurable]
      rfl
    have hint_eq : ∫ p : Ek1 × Ek1, (lastProj p.1 - lastProj p.2) ^ 2 ∂σ1 =
        ∫ r : ℝ × ℝ, (r.1 - r.2) ^ 2 ∂(κq ∘ₘ η) := by
      rw [← hσ1_last, integral_map (lastProj.continuous.measurable.prodMap
        lastProj.continuous.measurable).aemeasurable hcont2.aestronglyMeasurable]; rfl
    have : IsProbabilityMeasure η := hη.isProbabilityMeasure
    have : IsProbabilityMeasure σ1 := hσ1_c.isProbabilityMeasure
    have hae_r : ∀ᵐ r ∂(κq ∘ₘ η), |r.1| ≤ R ∧ |r.2| ≤ R := by
      have hlast_null : ∀ {ρ : Measure Ek1}, ρ (Metric.closedBall 0 R)ᶜ = 0 →
          (ρ.map lastProj) (Icc (-R) R)ᶜ = 0 := fun {ρ} hρR ↦ by
        rw [Measure.map_apply lastProj.continuous.measurable measurableSet_Icc.compl]
        refine measure_mono_null ?_ hρR
        intro x hx hle
        have hle' := (PiLp.norm_apply_le x (Fin.last k)).trans (mem_closedBall_zero_iff.mp hle)
        rw [Real.norm_eq_abs, ← lastProj_apply] at hle'; exact hx (mem_Icc.mpr (abs_le.mp hle'))
      exact ae_mem_Icc_of_isCoupling_real (hlast_null (map_prefixProj_closedBall_null hk1 hμR))
        (hlast_null (map_prefixProj_closedBall_null hk1 hνR))
        (hσ1_last ▸ hσ1_c.map lastProj.continuous.measurable lastProj.continuous.measurable)
    have hint_cp : Integrable (fun w : (Ek × Ek) × (ℝ × ℝ) ↦ (w.2.1 - w.2.2) ^ 2) (η ⊗ₘ κq) := by
      refine (integrable_map_measure hcont2.aestronglyMeasurable measurable_snd.aemeasurable).mp ?_
      rw [← Measure.snd, Measure.snd_compProd]
      exact integrable_sub_sq_of_ae_bound measurable_fst measurable_snd
        (hae_r.mono fun _ h ↦ h.1) (hae_r.mono fun _ h ↦ h.2)
    rw [hγt_int_eq, hint_eq, ← Measure.snd_compProd η κq, Measure.snd,
      integral_map measurable_snd.aemeasurable hcont2.aestronglyMeasurable,
      Measure.integral_compProd hint_cp]
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (by
        rw [← Measure.fst, hη.fst_eq]; exact hκμR),
      ae_of_ae_map measurable_snd.aemeasurable (by
        rw [← Measure.snd, hη.snd_eq]; exact hκνR)] with p h1 h2
    rw [quantileCouplingKernel_apply, wassersteinEDist_sq_eq_integral_quantileCoupling h1 h2,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

end Papers.arxiv_2110_10932
