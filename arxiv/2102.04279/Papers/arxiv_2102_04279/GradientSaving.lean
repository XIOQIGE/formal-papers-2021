module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyan Ding, Qin Li, "Constrained Ensemble
   Langevin Monte Carlo", arXiv:2102.04279 (v4), https://arxiv.org/abs/2102.04279, DOI:
   https://doi.org/10.3934/fods.2021034. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.LogConcaveGibbs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2102_04279.Defs
public import Papers.arxiv_2102_04279.LMCConvergence
public import Papers.arxiv_2102_04279.NeighborLimsup
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Probability.Diffusion.OverdampedLangevinInvariance
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2102_04279.CEnLMCDiscError
import Papers.arxiv_2102_04279.CEnLMCError
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Gradient-Evaluation Savings and Asymptotic Acceptance Probabilities for CEnLMC

Formalizes Section 3.3.2 (Theorem 3.4, `thm:ratioofcalculation`, eqs. (44)–(46); Corollary 2,
`cor:ratio`) and Section 5.3 (`pfthm:ratioofcalculation`) of Zhiyan Ding & Qin Li, *Constrained
Ensemble Langevin Monte Carlo* (`arXiv:2102.04279v4`), re-exporting Lemma 5.2 (`lem:largeN2`,
eq. (80)) from `NeighborLimsup` and proving the KL first-moment bound, Gaussian/energy/neighbor
tail bounds, and counterexamples and repairs.

## Main declarations

* Re-exported from `NeighborLimsup` (Lemma 5.2, `lem:largeN2`, eq. (80)):
  `lem_largeN2_literal_counterexample`, `lmcDriftLaw`, `isProbabilityMeasure_lmcDriftLaw`,
  `cEnLMC_neighbors_le_prob_bound`, `cEnLMC_excess_step_le`, `cEnLMC_neighbor_prob_tendsto_zero`,
  `cEnLMC_dist_lmc_iterated_tendsto_zero`.
* Part 2: `hasFiniteMoment_one_of_klDiv_ne_top`.
* Part 3 (Theorem 3.4, `thm:ratioofcalculation`, eqs. (44)–(46)): `gaussianTailConst`,
  `gaussianTailConst_def`, `gaussianTailConst_nonneg`, `gaussianTailConst_eq_integral`,
  `tendsto_gaussianTailConst_zero`, `cEnLMC_noise_tail_prob_le`, `cEnLMC_noise_tail_limsup_le`,
  `cEnLMC_energy_tail_literal_counterexample`, `cEnLMC_energy_tail_prob_step_repaired`,
  `cEnLMC_energy_tail_prob_repaired`, `cEnLMC_neighbors_zero_lt_prob_eq_one`,
  `cEnLMC_neighbors_small_prob_tendsto_zero`.
* Part 4 (Corollary 2, `cor:ratio`): `cEnLMC_fallback_prob_le`, `cEnLMC_fallback_prob_cor_repaired`,
  `cor_ratio_Fstar_depends_on_fStar`.

## Formalization Notes

* Theorem 3.4 (eq. (45), `boundofP2`) omits `W_1(q_0, p)` and `5 κ √(h d)`; refuted by
  `cEnLMC_energy_tail_literal_counterexample` and repaired in `cEnLMC_energy_tail_prob_repaired`.
* Theorem 3.4 (eq. (46), `boundofP3`) writes `0 ≤ m ≤ M`, whereas `N^0_i = 0 < N^*` with prob
  `1` (`cEnLMC_neighbors_zero_lt_prob_eq_one`); eq. (44) (`boundofP1`), eq. (46) (`boundofP3`),
  and Corollary 2 (`cor:ratio`) hold for `1 ≤ m ≤ M` (`cEnLMC_neighbors_small_prob_tendsto_zero`).
* Corollary 2 (`cor:ratio`) claims `F^*` depends only on `ε, d`; refuted by
  `cor_ratio_Fstar_depends_on_fStar` and repaired in `cEnLMC_fallback_prob_cor_repaired`.
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Private Algebraic, Measure-Theoretic, and Limsup Helpers -/

private lemma hasLipschitzGrad_of_diff_lip {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt,
    fun x y ↦ by have h := hf_lip.dist_le_mul x y; rwa [dist_eq_norm, dist_eq_norm] at h⟩

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
    have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hd⟩; simp [EuclideanSpace.single] at this⟩⟩

private lemma finite_sub_Icc (M : ℕ) : Finite {m : ℕ // 1 ≤ m ∧ m ≤ M} :=
  (Set.finite_Icc 1 M).to_subtype

private lemma le_R2_of_le_threshold {d : ℕ} {μ L R2 η : ℝ} (hd : 0 < d) (hμL : μ ≤ L)
    (hL : 0 < L) (hR2 : 0 ≤ R2) (hη_le : η ≤ μ * R2 / (4 * L * d)) : η ≤ R2 :=
  hη_le.trans ((div_le_iff₀ (by positivity)).mpr <| by
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hd : (1 : ℝ) ≤ d)
      (mul_nonneg hL.le hR2), mul_le_mul_of_nonneg_right hμL hR2, mul_nonneg hL.le hR2])

private lemma iSup_fin_le_of_nonneg {N : ℕ} {f : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, f i ≤ c) : (⨆ i : Fin N, f i) ≤ c := by
  rcases N with _ | _ <;> [simpa using hc; exact ciSup_le hf]

private lemma iSup_fin_nonneg {N : ℕ} {f : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i : Fin N, f i := by
  rcases N with _ | _ <;> [simp; exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (hf 0)]

private lemma le_iSup2_fin {ι : Type*} [Finite ι] {N : ℕ} (u : ι → Fin N → ℝ) (m : ι)
    (j : Fin N) : u m j ≤ ⨆ m', ⨆ k, u m' k :=
  have : Nonempty (Fin N) := ⟨j⟩
  (le_ciSup (Finite.bddAbove_range _) j).trans
    (le_ciSup (f := fun m' ↦ ⨆ k, u m' k) (Finite.bddAbove_range _) m)

private lemma ciSup2_le_of_nonneg {ι : Type*} {N : ℕ} {u : ι → Fin N → ℝ} {c : ℝ}
    (hu : ∀ m i, u m i ≤ c) (hc : 0 ≤ c) : (⨆ m, ⨆ i, u m i) ≤ c := by
  rcases isEmpty_or_nonempty ι with _ | _ <;>
    [simpa using hc; exact ciSup_le fun m ↦ iSup_fin_le_of_nonneg hc (hu m)]

private lemma iSup2_probReal_bounds {ι : Type*} [Finite ι] {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (hP : ∀ N, IsProbabilityMeasure (P N)) (S : ℝ → ∀ N, ι → Fin N → Set (Ω N))
    (η : ℝ) (N : ℕ) :
    0 ≤ (⨆ m : ι, ⨆ i : Fin N, (P N).real (S η N m i)) ∧
      (⨆ m : ι, ⨆ i : Fin N, (P N).real (S η N m i)) ≤ 1 := by
  have := hP N; refine ⟨?_, ciSup2_le_of_nonneg (fun _ _ ↦ measureReal_le_one) zero_le_one⟩
  rcases isEmpty_or_nonempty ι with _ | _ <;>
    [simp; exact le_ciSup_of_le (Finite.bddAbove_range _) (Classical.arbitrary _)
      (iSup_fin_nonneg fun _ ↦ measureReal_nonneg)]

private lemma tendsto_iSup_of_finite {α β : Type*} [Finite α] {l : Filter β}
    {f : α → β → ℝ} (hf_nn : ∀ a b, 0 ≤ f a b) (hf : ∀ a, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun b ↦ ⨆ a : α, f a b) l (𝓝 0) := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [tendsto_const_nhds]
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Set.Finite.eventually_all Set.finite_univ).mpr fun a _ ↦
      (hf a).eventually (Iio_mem_nhds (half_pos hε))] with b hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le (Finite.bddAbove_range _)
      (Classical.arbitrary α) (hf_nn _ _))]
    exact (ciSup_le fun a ↦ (hb a (Set.mem_univ a)).le).trans_lt (half_lt_self hε)

private lemma markov_measureReal_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P)
    {c : ℝ} (hc : 0 < c) : P.real {ω | c < X ω} ≤ (∫ ω, X ω ∂P) / c :=
  have hsub : {ω | c < X ω} ⊆ {ω | c ≤ X ω} := fun _ (h : c < X _) ↦ le_of_lt h
  (measureReal_mono hsub (measure_ne_top P _)).trans
    ((le_div_iff₀' hc).mpr (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hX_nn) hX_int c))

private lemma limsup_bounds {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ} {C : ℝ}
    (h0 : ∀ x, 0 ≤ u x) (hC : ∀ x, u x ≤ C) : 0 ≤ Filter.limsup u l ∧ Filter.limsup u l ≤ C :=
  ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le (.of_forall hC)) fun _ hb ↦
      let ⟨x, hx⟩ := hb.exists; (h0 x).trans hx,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le l (.of_forall h0)) (.of_forall hC)⟩

private lemma le_limsup_of_eventually_ge_bdd {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    {a C : ℝ} (ha : ∀ᶠ x in l, a ≤ u x) (hC : ∀ᶠ x in l, u x ≤ C) : a ≤ Filter.limsup u l :=
  le_limsup_of_le (isBoundedUnder_of_eventually_le hC) fun _ hb ↦
    let ⟨_, hx1, hx2⟩ := (ha.and hb).exists; hx1.trans hx2

private lemma limsup_le_const_add_add {α : Type*} {l : Filter α} [l.NeBot] {f e g : α → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (he : ∀ x, 0 ≤ e x ∧ e x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hle : ∀ x, f x ≤ c + (e x + g x)) :
    Filter.limsup f l ≤ c + (Filter.limsup e l + Filter.limsup g l) := by
  have bU (u : α → ℝ) (b : ℝ) (hb : ∀ x, u x ≤ b) : IsBoundedUnder (· ≤ ·) l u :=
    isBoundedUnder_of_eventually_le (.of_forall hb)
  have cU (u : α → ℝ) (h0 : ∀ x, 0 ≤ u x) : IsCoboundedUnder (· ≤ ·) l u :=
    isCoboundedUnder_le_of_eventually_le l (.of_forall h0)
  have hadd := limsup_add_le (isBoundedUnder_of_eventually_ge (.of_forall fun x ↦ (he x).1))
    (bU _ 1 fun x ↦ (he x).2) (cU _ fun x ↦ (hg x).1) (bU _ 1 fun x ↦ (hg x).2)
  have hconst := limsup_add_le (u := fun _ ↦ c) (v := fun x ↦ e x + g x)
    (isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ hc)) (bU _ c fun _ ↦ le_rfl)
    (cU _ fun x ↦ add_nonneg (he x).1 (hg x).1) (bU _ 2 fun x ↦ by linarith [(he x).2, (hg x).2])
  rw [limsup_const] at hconst
  exact (limsup_le_limsup (.of_forall hle) (cU _ fun x ↦ (hf x).1) (bU _ (c + 2) fun x ↦ by
    linarith [(he x).2, (hg x).2])).trans (hconst.trans (add_le_add le_rfl hadd))

private lemma limsup_double_le_add3 {F E G : ℝ → ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ η N, 0 ≤ F η N ∧ F η N ≤ 1) (hE : ∀ η N, 0 ≤ E η N ∧ E η N ≤ 1)
    (hG : ∀ η N, 0 ≤ G η N ∧ G η N ≤ 1) (hle : ∀ η N, F η N ≤ c + (E η N + G η N)) :
    Filter.limsup (fun η ↦ Filter.limsup (F η) atTop) (𝓝[>] 0) ≤
      c + Filter.limsup (fun η ↦ Filter.limsup (E η) atTop) (𝓝[>] 0) +
        Filter.limsup (fun η ↦ Filter.limsup (G η) atTop) (𝓝[>] 0) :=
  have h0 := fun {u : ℝ → ℕ → ℝ} (hu : ∀ η N, 0 ≤ u η N ∧ u η N ≤ 1) η ↦
    limsup_bounds (l := atTop) (fun N ↦ (hu η N).1) (fun N ↦ (hu η N).2)
  (limsup_le_const_add_add hc (h0 hF) (h0 hE) (h0 hG) fun η ↦
    limsup_le_const_add_add hc (hF η) (hE η) (hG η) (hle η)).trans_eq (by ring)

private lemma limsup_add_const_mul_le {α : Type*} {l : Filter α} [l.NeBot] {u v : α → ℝ}
    {A C : ℝ} (hC : 0 ≤ C) (hu_nn : ∀ᶠ a in l, 0 ≤ u a)
    (hv_bdd : IsBoundedUnder (· ≤ ·) l v) (hle : ∀ᶠ a in l, u a ≤ A + C * v a) :
    Filter.limsup u l ≤ A + C * Filter.limsup v l := by
  have huc := isCoboundedUnder_le_of_eventually_le l hu_nn
  rcases hC.eq_or_lt with rfl | hCpos
  · exact limsup_le_of_le huc (hle.mono fun a ha ↦ by simpa using ha)
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hev : ∀ᶠ a in l, u a ≤ A + C * Filter.limsup v l + δ / 2 := by
      filter_upwards [hle, eventually_lt_of_limsup_lt
        (lt_add_of_pos_right _ (div_pos (half_pos hδ) hCpos)) hv_bdd] with a ha1 ha2
      have hm := mul_le_mul_of_nonneg_left ha2.le hCpos.le
      rw [mul_add, mul_div_cancel₀ _ hCpos.ne'] at hm; linarith
    exact (limsup_le_of_le huc hev).trans_lt (by linarith)

private lemma measurable_particleStreams {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) :
    Measurable (fun ω (j : Fin N) ↦ (x0 j ω, fun k ↦ ξ k j ω)) :=
  measurable_pi_iff.mpr fun j ↦
    (hNoise.measurable_x0 j).prodMk (measurable_pi_iff.mpr fun k ↦ hNoise.measurable_xi k j)

private lemma map_particleStreams_eq_canonical {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) :
    P.map (fun ω (j : Fin N) ↦ (x0 j ω, fun k ↦ ξ k j ω)) = Measure.pi fun _ : Fin N ↦
      q0.prod (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hm : ∀ j : Fin N, Measurable (fun ω ↦ (x0 j ω, fun k ↦ ξ k j ω)) := fun j ↦
    (hNoise.measurable_x0 j).prodMk (measurable_pi_iff.mpr fun k ↦ hNoise.measurable_xi k j)
  rw [hNoise.iIndepFun_particleStreams.map_fun_eq_pi_map fun j ↦ (hm j).aemeasurable]
  congr 1; ext1 j; exact (hNoise.hasLaw_particleStream j).map_eq

private lemma map_particleStream_fn_eq {d N : ℕ} {Ω₁ Ω₂ β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β]
    {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0₁ : Fin N → Ω₁ → EuclideanSpace ℝ (Fin d)} {ξ₁ : ℕ → Fin N → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {P₁ : Measure Ω₁} (hNoise₁ : IsParticleNoise q0 x0₁ ξ₁ P₁)
    {x0₂ : Fin N → Ω₂ → EuclideanSpace ℝ (Fin d)} {ξ₂ : ℕ → Fin N → Ω₂ → EuclideanSpace ℝ (Fin d)}
    {P₂ : Measure Ω₂} (hNoise₂ : IsParticleNoise q0 x0₂ ξ₂ P₂)
    {φ : (Fin N → EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d))) → β}
    (hφ : Measurable φ) :
    P₁.map (fun ω ↦ φ (fun j ↦ (x0₁ j ω, fun k ↦ ξ₁ k j ω))) =
      P₂.map (fun ω ↦ φ (fun j ↦ (x0₂ j ω, fun k ↦ ξ₂ k j ω))) := by
  change P₁.map (φ ∘ fun ω j ↦ (x0₁ j ω, fun k ↦ ξ₁ k j ω)) =
    P₂.map (φ ∘ fun ω j ↦ (x0₂ j ω, fun k ↦ ξ₂ k j ω))
  rw [← Measure.map_map hφ (measurable_particleStreams hNoise₁),
    ← Measure.map_map hφ (measurable_particleStreams hNoise₂),
    map_particleStreams_eq_canonical hNoise₁, map_particleStreams_eq_canonical hNoise₂]

private lemma measurable_cEnLMCPos_sub_lmcPos {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f) {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) (h η R1 R2 Mf Nstar : ℝ)
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ j, Measurable (x0 j)) (hξ : ∀ k j, Measurable (ξ k j)) (m : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω)
      m i - lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) :=
  ((measurable_pi_apply i).comp (measurable_cEnLMCPos hf_diff.continuous.measurable
    hf_lip.continuous.measurable h η R1 R2 Mf Nstar hx0 hξ m)).sub
    ((measurable_pi_apply i).comp (measurable_lmcPos hf_lip.continuous.measurable h hx0 hξ m))

private lemma hasGradientAt_half_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) x x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x)

private lemma strongConvexOn_half_norm_sq {d : ℕ} :
    StrongConvexOn Set.univ (1 : ℝ) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) := by
  simpa [div_eq_inv_mul] using
    TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin d)) 1

private lemma gibbsMeasure_half_norm_sq_add_const {d : ℕ} (C : ℝ) :
    MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1
      (fun x ↦ ‖x‖ ^ 2 / 2 + C) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2 + C) = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 +
      C from funext fun _ ↦ by ring,
    MeasureTheory.gibbsMeasure_add_const, gibbsMeasure_half_norm_sq_eq_stdGaussian_of_inner]

private lemma hasLaw_eval0_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 1)} {μ : EuclideanSpace ℝ (Fin 1)}
    (hX : HasLaw X (multivariateGaussian μ 1) P) :
    HasLaw (fun ω ↦ X ω 0) (gaussianReal (μ 0) 1) P := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (multivariateGaussian μ 1) (gaussianReal (μ 0) 1) := by
    simpa using measurePreserving_eval_multivariateGaussian (μ := μ)
      (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one.posSemidef (i := 0)
  exact hmp.fun_comp_hasLaw hX

private lemma hasLaw_eval0_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 1)} (hX : HasLaw X (stdGaussian _) P) :
    HasLaw (fun ω ↦ X ω 0) (gaussianReal 0 1) P := by
  rw [← multivariateGaussian_zero_one] at hX; simpa using hasLaw_eval0_multivariateGaussian hX

private lemma probReal_eval0_Ioi_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 1)} {μ : ℝ}
    (hX : HasLaw (fun ω ↦ X ω 0) (gaussianReal μ 1) P) : P.real {ω | μ < X ω 0} = 1 / 2 := by
  rw [hX.measureReal_eq measurableSet_Ioi, show {x : ℝ | μ < x} = Set.Ioi μ from rfl,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ one_ne_zero μ,
    sub_self, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

private lemma sub_isMin_le_norm_gradient_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hμ : 0 < μ) (hf_diff : Differentiable ℝ f)
    (hf_sc : StrongConvexOn Set.univ μ f) (x : EuclideanSpace ℝ (Fin d)) :
    f x - f xStar ≤ ‖gradient f x‖ ^ 2 / (2 * μ) := by
  have htan := hf_sc.add_inner_add_half_le_of_hasFDerivAt
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt) xStar
  have hneg : ⟪gradient f x, xStar - x⟫ = -⟪gradient f x, x - xStar⟫ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
  rw [hneg, norm_sub_rev xStar x] at htan
  have hinner : ⟪gradient f x, x - xStar⟫ ≤ ‖gradient f x‖ * ‖x - xStar‖ :=
    real_inner_le_norm _ _
  have hsq : 2 * μ * (‖gradient f x‖ * ‖x - xStar‖ - μ / 2 * ‖x - xStar‖ ^ 2) ≤
      ‖gradient f x‖ ^ 2 := by nlinarith [sq_nonneg (‖gradient f x‖ - μ * ‖x - xStar‖)]
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-! ### Part 2: KL Finiteness Implies Finite First Moment -/

/-- If `f` is `μ`-strongly convex (`0 < μ`) on `EuclideanSpace ℝ (Fin d)` and `q0` is a
probability measure with `InformationTheory.klDiv q0 (gibbsMeasure volume 1 f) ≠ ⊤`, then `q0`
has finite first moment (`TauCeti.HasFiniteMoment 1 q0`). -/
theorem hasFiniteMoment_one_of_klDiv_ne_top {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ f)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q0]
    (hkl : InformationTheory.klDiv q0 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) ≠ ⊤) :
    TauCeti.HasFiniteMoment 1 q0 := by
  let p : Measure (EuclideanSpace ℝ (Fin d)) :=
    MeasureTheory.gibbsMeasure (volume : Measure _) 1 f
  have : IsProbabilityMeasure p := isProbabilityMeasure_gibbsMeasure_of_strongConvexOn hμ hf_sc
  have : q0.HaveLebesgueDecomposition p := Measure.haveLebesgueDecomposition_of_sigmaFinite q0 p
  obtain ⟨hq0_ac, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  have hkl_int := (InformationTheory.integrable_klFun_rnDeriv_iff hq0_ac).mpr hllr
  have hg_sc : StrongConvexOn Set.univ (μ / 2) (fun x ↦ f x - (μ / 4) * ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]; simpa [show (fun x ↦ (f x - μ / 4 * ‖x‖ ^ 2) -
      μ / 2 / 2 * ‖x‖ ^ 2) = fun x ↦ f x - μ / 2 * ‖x‖ ^ 2 from funext fun x ↦ by ring]
      using strongConvexOn_iff_convex.mp hf_sc
  have hexp_p_int : Integrable (fun x ↦ Real.exp ((μ / 4) * ‖x‖ ^ 2)) p := by
    rw [MeasureTheory.integrable_gibbsMeasure_iff
      (by simpa using integrable_exp_neg_of_strongConvexOn hμ hf_sc)]
    refine (integrable_exp_neg_of_strongConvexOn (half_pos hμ) hg_sc).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, ← Real.exp_add]; congr 1; ring)
  have hdom_int : Integrable (fun x ↦ (q0.rnDeriv p x).toReal * 1 + (4 / μ) *
      (InformationTheory.klFun (q0.rnDeriv p x).toReal + (Real.exp ((μ / 4) * ‖x‖ ^ 2) - 1))) p :=
    ((integrable_toReal_rnDeriv_mul_iff hq0_ac).mpr (integrable_const 1)).add
      ((hkl_int.add (hexp_p_int.sub (integrable_const 1))).const_mul (4 / μ))
  have hrn_norm_int : Integrable (fun x ↦ (q0.rnDeriv p x).toReal * ‖x‖) p := by
    refine hdom_int.mono' (((Measure.measurable_rnDeriv q0 p).ennreal_toReal.mul
        continuous_norm.measurable).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hrn_nn : 0 ≤ (q0.rnDeriv p x).toReal := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg hrn_nn (norm_nonneg x))]
    have hfy' := TauCeti.mul_sub_exp_sub_one_le_klFun hrn_nn ((μ / 4) * ‖x‖ ^ 2)
    have hnorm_le : ‖x‖ ≤ 1 + (4 / μ) * ((μ / 4) * ‖x‖ ^ 2) := by
      rw [show (4 / μ) * ((μ / 4) * ‖x‖ ^ 2) = ‖x‖ ^ 2 by field_simp [hμ.ne']]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    calc (q0.rnDeriv p x).toReal * ‖x‖
        ≤ (q0.rnDeriv p x).toReal * (1 + (4 / μ) * ((μ / 4) * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm_le hrn_nn
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hfy' (by positivity : 0 ≤ 4 / μ)]
  have hint_q0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) q0 :=
    (integrable_toReal_rnDeriv_mul_iff hq0_ac).mp hrn_norm_int
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
  exact ne_of_lt ((show (fun y : EuclideanSpace ℝ (Fin d) ↦ edist 0 y ^ (1 : ℝ≥0∞).toReal) =
    fun y ↦ ‖‖y‖‖ₑ from funext fun y ↦ by
      rw [edist_zero_left, ENNReal.toReal_one, ENNReal.rpow_one, eNorm_norm, eNorm_eq_nnNorm]) ▸
    hint_q0.2)

/-! ### Part 3: Gaussian Radial Tail, Energy Tail, and Neighbor-Count Tail Bounds -/

/-- Gaussian radial tail constant `C_d(R_1) = P(‖Z‖ > R_1 √d / √2)` for `Z ∼ N(0, I_d)`. -/
def gaussianTailConst (d : ℕ) (R1 : ℝ) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | R1 * √(d : ℝ) / √2 < ‖x‖}

theorem gaussianTailConst_def (d : ℕ) (R1 : ℝ) :
    gaussianTailConst d R1 =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | R1 * √(d : ℝ) / √2 < ‖x‖} := (rfl)

theorem gaussianTailConst_nonneg (d : ℕ) (R1 : ℝ) : 0 ≤ gaussianTailConst d R1 :=
  measureReal_nonneg

/-- Spherical-coordinate integral representation of `gaussianTailConst`, using `d * unitBallVol d`
for the surface area `S_d` of the unit `(d - 1)`-sphere. -/
theorem gaussianTailConst_eq_integral {d : ℕ} (hd : 0 < d) {R1 : ℝ} (hR1 : 0 ≤ R1) :
    gaussianTailConst d R1 = (d * unitBallVol d) / (2 * Real.pi) ^ ((d : ℝ) / 2) *
      ∫ r in Set.Ioi (R1 * √(d : ℝ) / √2), r ^ (d - 1) * Real.exp (-r ^ 2 / 2) := by
  let E := EuclideanSpace ℝ (Fin d); let c : ℝ := R1 * √(d : ℝ) / √2
  have hc_nn : 0 ≤ c := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmap : (stdGaussian E).map (fun x ↦ ‖x‖) = TauCeti.Probability.chiMeasure (d : ℝ) 1 := by
    rw [TauCeti.Probability.stdGaussian_map_norm E, show (Module.finrank ℝ E : ℝ) = d by simp [E]]
  have hwith : TauCeti.Probability.chiMeasure (d : ℝ) 1 =
      volume.withDensity (TauCeti.Probability.chiPDF (d : ℝ) 1) :=
    TauCeti.Probability.chiMeasure_eq_withDensity hd_pos
  have hint : Integrable (TauCeti.Probability.chiPDFReal (d : ℝ) 1) volume := by
    have hu := (TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d)
      zero_lt_one).measure_univ
    rw [hwith, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    refine (lintegral_ofReal_ne_top_iff_integrable (TauCeti.Probability.measurable_chiPDFReal _
      _).aestronglyMeasurable (ae_of_all _ fun _ ↦
      TauCeti.Probability.chiPDFReal_nonneg _ _ _)).mp ?_
    simpa [TauCeti.Probability.chiPDF_eq_ofReal] using (hu.trans_lt ENNReal.one_lt_top).ne
  have htail_eq : gaussianTailConst d R1 =
      ∫ r in Set.Ioi c, TauCeti.Probability.chiPDFReal (d : ℝ) 1 r := by
    rw [gaussianTailConst_def, show {x : E | c < ‖x‖} = (fun x : E ↦ ‖x‖) ⁻¹' Set.Ioi c from rfl,
      ← map_measureReal_apply continuous_norm.measurable measurableSet_Ioi, hmap, hwith,
      measureReal_def, withDensity_apply _ measurableSet_Ioi]
    simp_rw [TauCeti.Probability.chiPDF_eq_ofReal]
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ fun _ ↦
        TauCeti.Probability.chiPDFReal_nonneg (d : ℝ) 1 _), ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        TauCeti.Probability.chiPDFReal_nonneg _ _ _)]
  have hpdf_eq : Set.EqOn (TauCeti.Probability.chiPDFReal (d : ℝ) 1) (fun r ↦
      ((2 : ℝ) ^ (1 - (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
        (r ^ (d - 1) * Real.exp (-r ^ 2 / 2))) (Set.Ioi c) := fun r hr ↦ by
    have hpow : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]
    rw [TauCeti.Probability.chiPDFReal_of_pos hd_pos zero_lt_one (lt_of_le_of_lt hc_nn hr),
      div_one, div_one, hpow, Real.rpow_natCast]; ring
  have hvol : unitBallVol d = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; have hv := EuclideanSpace.volume_ball (Fin d) (0 : E) 1
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hv
    rw [unitBallVol_def, hv, ENNReal.toReal_ofReal (by
      have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1); positivity)]
  have hconst : (2 : ℝ) ^ (1 - (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) =
      ((d : ℝ) * unitBallVol d) / (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    have hsp : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
    rw [hvol, Real.Gamma_add_one (by positivity), hsp, Real.rpow_sub zero_lt_two,
      Real.rpow_one, Real.mul_rpow zero_le_two Real.pi_pos.le]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).ne', hd_pos.ne',
      (Real.rpow_pos_of_pos zero_lt_two _).ne', (Real.rpow_pos_of_pos Real.pi_pos _).ne']
  rw [htail_eq, setIntegral_congr_fun measurableSet_Ioi hpdf_eq, integral_const_mul, hconst]

/-- `gaussianTailConst d R1 → 0` as `R1 → ∞` (`hd : 0 < d`). -/
theorem tendsto_gaussianTailConst_zero {d : ℕ} (hd : 0 < d) :
    Tendsto (gaussianTailConst d) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hint : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) := by
    have hfm : TauCeti.HasFiniteMoment 1 (stdGaussian E) :=
      gibbsMeasure_half_norm_sq_eq_stdGaussian_of_inner (E := E) ▸
        hasFiniteMoment_one_gibbsMeasure_of_strongConvexOn (E := E) one_pos (by
          simpa [div_eq_inv_mul] using strongConvexOn_half_norm_sq (d := d))
    exact (hfm.memLp_id.integrable le_rfl).norm
  have hle : ∀ᶠ R1 in atTop, gaussianTailConst d R1 ≤
      (∫ x : E, ‖x‖ ∂(stdGaussian E)) / (R1 * √(d : ℝ) / √2) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun R1 hR1 ↦
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      markov_measureReal_gt_le (fun _ ↦ norm_nonneg _) hint (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa [mul_div_assoc] using tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const
      (div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) (Real.sqrt_pos.mpr zero_lt_two))))
    (.of_forall fun R1 ↦ gaussianTailConst_nonneg d R1) hle

/-- Single-step Gaussian noise tail bound: for `0 < d`, `0 < h ≤ 1 / d`, `0 ≤ R1`, and `1 ≤ m`,
`P(√(2h) ‖ξ^{m-1}_i‖ > R1) ≤ C_d(R1)`. -/
theorem cEnLMC_noise_tail_prob_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {h R1 : ℝ} (hd : 0 < d) (hh : 0 < h) (hhd : h ≤ 1 / (d : ℝ)) (hR1 : 0 ≤ R1)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) {m : ℕ} (_ : 1 ≤ m) (i : Fin N) :
    P.real {ω | R1 < √(2 * h) * ‖ξ (m - 1) i ω‖} ≤ gaussianTailConst d R1 := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hhd_mul : √h * √(d : ℝ) ≤ 1 := by
    rw [← Real.sqrt_mul hh.le, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hd_pos).mp hhd)
  have hpre : {ω | R1 < √(2 * h) * ‖ξ (m - 1) i ω‖} ⊆
      {ω | R1 * √(d : ℝ) / √2 < ‖ξ (m - 1) i ω‖} := fun ω (hω : R1 < _) ↦ by
    have h2 : √h * (R1 * √(d : ℝ)) < √h * (√2 * ‖ξ (m - 1) i ω‖) := calc
      √h * (R1 * √(d : ℝ)) = R1 * (√h * √(d : ℝ)) := by ring
      _ ≤ R1 * 1 := mul_le_mul_of_nonneg_left hhd_mul hR1
      _ < √(2 * h) * ‖ξ (m - 1) i ω‖ := by simpa only [mul_one] using hω
      _ = √h * (√2 * ‖ξ (m - 1) i ω‖) := by rw [Real.sqrt_mul zero_le_two h]; ring
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr
      (by linarith [lt_of_mul_lt_mul_left h2 (Real.sqrt_nonneg h)])
  refine (measureReal_mono hpre).trans_eq ?_
  rw [gaussianTailConst_def, (hNoise.hasLaw_xi (m - 1) i).measureReal_eq
    (measurableSet_lt measurable_const continuous_norm.measurable)]

/-- Iterated `limsup` noise tail bound over `1 ≤ m ≤ M, i : Fin N` under `0 < h ≤ 1 / d`. -/
theorem cEnLMC_noise_tail_limsup_le {d : ℕ} {h R1 : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hhd : h ≤ 1 / (d : ℝ)) (hR1 : 0 ≤ R1) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {x0 : ∀ N, Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    {ξ : ∀ N, ℕ → Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    (hNoise : ∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) (M : ℕ) :
    Filter.limsup (fun _ : ℝ ↦ Filter.limsup (fun N ↦ ⨆ m : {m : ℕ // 1 ≤ m ∧ m ≤ M},
        ⨆ i : Fin N, (P N).real {ω | R1 < √(2 * h) * ‖ξ N (m.1 - 1) i ω‖})
      atTop) (𝓝[>] 0) ≤ gaussianTailConst d R1 := by
  have := finite_sub_Icc M
  have hb := fun N ↦ iSup2_probReal_bounds P (fun k ↦ (hNoise k).isProbabilityMeasure)
    (fun _ N (m : {m : ℕ // 1 ≤ m ∧ m ≤ M}) i ↦ {ω | R1 < √(2 * h) * ‖ξ N (m.1 - 1) i ω‖}) 0 N
  have hle : ∀ N : ℕ, (⨆ m : {m : ℕ // 1 ≤ m ∧ m ≤ M}, ⨆ i : Fin N,
      (P N).real {ω | R1 < √(2 * h) * ‖ξ N (m.1 - 1) i ω‖}) ≤ gaussianTailConst d R1 := fun N ↦
    ciSup2_le_of_nonneg (fun m i ↦ cEnLMC_noise_tail_prob_le hd hh hhd hR1 (hNoise N) m.2.1 i)
      (gaussianTailConst_nonneg d R1)
  exact (limsup_bounds (l := 𝓝[>] 0) (fun _ ↦ (limsup_bounds (l := atTop) (fun N ↦ (hb N).1)
    hle).1) fun _ ↦ (limsup_bounds (l := atTop) (fun N ↦ (hb N).1) hle).2).2

/-- Counterexample refuting the literal energy tail bound omitting `W_1(q_0, p)` and `5 κ √(h d)`:
for `d = 1`, `f(x) = ‖x‖^2 / 2`, `q0 = multivariateGaussian (200 • e_0) 1`, `Mf = 100`, `h = 1/2`,
`R1 = R2 = Nstar = 1`, `P(|f(x^m_i) - f*| > 100)` exceeds `2 κ d / (Mf - f*) = 1 / 50` at
`m = 0`, `m = 1`, and in the iterated `limsup`. -/
theorem cEnLMC_energy_tail_literal_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let q0 : Measure E := multivariateGaussian (200 • EuclideanSpace.single 0 1) 1
    let p : Measure E := MeasureTheory.gibbsMeasure (volume : Measure E) 1 f
    InformationTheory.klDiv q0 p ≠ ⊤ ∧
      ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (P : ∀ N, Measure (Ω N))
        (x0 : ∀ N, Fin N → Ω N → E) (ξ : ∀ N, ℕ → Fin N → Ω N → E),
        (∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) ∧
        (∀ N, 1 ≤ N → ∀ η : ℝ, ∀ i : Fin N,
          (1 / 2 : ℝ) ≤ (P N).real {ω | 100 - 0 <
            |f (cEnLMCPos f (1 / 2) η 1 1 100 1
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 0 i) - 0|} ∧
          (1 / 4 : ℝ) ≤ (P N).real {ω | 100 - 0 <
            |f (cEnLMCPos f (1 / 2) η 1 1 100 1
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i) - 0|}) ∧
        (∀ M : ℕ, 2 * ((1 : ℝ) / 1) * (1 : ℝ) / (100 - 0) <
          Filter.limsup (fun η ↦ Filter.limsup (fun N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N,
            (P N).real {ω | 100 - 0 < |f (cEnLMCPos f (1 / 2) η 1 1 100 1
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i) - 0|}) atTop) (𝓝[>] 0)) := by
  intro E f q0 p
  have hp_eq : p = multivariateGaussian (0 : E) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simpa [p, f, multivariateGaussian_zero_one] using
      gibbsMeasure_half_norm_sq_add_const (d := 1) 0
  have hkl : InformationTheory.klDiv q0 p ≠ ⊤ := hp_eq ▸
    InformationTheory.klDiv_multivariateGaussian_ne_top Matrix.PosDef.one Matrix.PosDef.one
  choose Ω mΩ P x0 ξ hNoise using fun N : ℕ ↦ exists_isParticleNoise 1 N q0; let _ := mΩ
  have hgrad : ∀ x : E, gradient f x = x := fun x ↦ (hasGradientAt_half_norm_sq x).gradient
  have hx0_ev : ∀ N (i : Fin N), HasLaw (fun ω ↦ x0 N i ω 0) (gaussianReal 200 1) (P N) :=
    fun N i ↦ by simpa [EuclideanSpace.single] using
      hasLaw_eval0_multivariateGaussian ((hNoise N).hasLaw_x0 i)
  have hxi_ev : ∀ N (i : Fin N), HasLaw (fun ω ↦ ξ N 0 i ω 0) (gaussianReal 0 1) (P N) :=
    fun N i ↦ hasLaw_eval0_stdGaussian ((hNoise N).hasLaw_xi 0 i)
  have hp_m01 : ∀ N, 1 ≤ N → ∀ η : ℝ, ∀ i : Fin N,
      (1 / 2 : ℝ) ≤ (P N).real {ω | 100 - 0 < |f (cEnLMCPos f (1 / 2) η 1 1 100 1
        (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 0 i) - 0|} ∧
      (1 / 4 : ℝ) ≤ (P N).real {ω | 100 - 0 < |f (cEnLMCPos f (1 / 2) η 1 1 100 1
        (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i) - 0|} := fun N _ η i ↦ by
    have : IsProbabilityMeasure (P N) := (hNoise N).isProbabilityMeasure
    have hx_half := probReal_eval0_Ioi_gaussianReal (hx0_ev N i)
    have hxi_half := probReal_eval0_Ioi_gaussianReal (hxi_ev N i)
    have hsub0 : {ω | (200 : ℝ) < x0 N i ω 0} ⊆ {ω | 100 - 0 < |f (cEnLMCPos f (1 / 2) η 1 1 100 1
        (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 0 i) - 0|} := fun ω hω ↦ by
      have hsq : (200 : ℝ) ^ 2 < ‖x0 N i ω‖ ^ 2 := by
        nlinarith [(hω : (200 : ℝ) < x0 N i ω 0).trans_le
          ((le_abs_self _).trans (PiLp.norm_apply_le (x0 N i ω) 0))]
      simp only [Set.mem_ofPred_eq, cEnLMCPos_zero, sub_zero, f]
      rw [abs_of_nonneg (by positivity)]; linarith
    have hsub1 : ({ω | (200 : ℝ) < x0 N i ω 0} ∩ {ω | (0 : ℝ) < ξ N 0 i ω 0}) ⊆
        {ω | 100 - 0 < |f (cEnLMCPos f (1 / 2) η 1 1 100 1
          (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i) - 0|} := fun ω ⟨hω1, hω2⟩ ↦ by
      let x1 := cEnLMCPos f (1 / 2) η 1 1 100 1 (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) 1 i
      have hx1 : x1 = (1 / 2 : ℝ) • x0 N i ω + ξ N 0 i ω := by
        dsimp only [x1]; rw [cEnLMCPos_one]; dsimp only; rw [hgrad]; ext k; simp; ring
      have hc100 : (100 : ℝ) < x1 0 := by
        rw [hx1]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [Set.mem_ofPred_eq.mp hω1, Set.mem_ofPred_eq.mp hω2]
      have hsq : (100 : ℝ) ^ 2 < ‖x1‖ ^ 2 :=
        by nlinarith [hc100.trans_le ((le_abs_self _).trans (PiLp.norm_apply_le x1 0))]
      simp only [Set.mem_ofPred_eq, sub_zero, f]; change 100 < |‖x1‖ ^ 2 / 2|
      rw [abs_of_nonneg (by positivity)]; linarith
    have hindep : IndepFun (fun ω ↦ x0 N i ω 0) (fun ω ↦ ξ N 0 i ω 0) (P N) :=
      ((hNoise N).indepFun_of_measurable_pastSigma (measurable_x0_pastSigma _ _ 0 i)).comp
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp
          (@measurable_pi_apply (Fin N) (fun _ ↦ E) _ i))
    have hinter_eq : (P N).real ({ω | (200 : ℝ) < x0 N i ω 0} ∩ {ω | (0 : ℝ) < ξ N 0 i ω 0}) =
        (P N).real {ω | (200 : ℝ) < x0 N i ω 0} * (P N).real {ω | (0 : ℝ) < ξ N 0 i ω 0} := by
      simpa [measureReal_def, Set.preimage, ENNReal.toReal_mul] using congrArg ENNReal.toReal
        (hindep.measure_inter_preimage_eq_mul (Set.Ioi (200 : ℝ)) (Set.Ioi (0 : ℝ))
          measurableSet_Ioi measurableSet_Ioi)
    refine ⟨hx_half.symm.le.trans (measureReal_mono hsub0), ?_⟩
    have hmul_eq : (1 / 2 : ℝ) * (1 / 2) =
        (P N).real ({ω | (200 : ℝ) < x0 N i ω 0} ∩ {ω | (0 : ℝ) < ξ N 0 i ω 0}) := by
      rw [hinter_eq, hx_half, hxi_half]
    exact (by norm_num : (1 / 4 : ℝ) = 1 / 2 * (1 / 2)).trans_le
      (hmul_eq ▸ measureReal_mono hsub1)
  refine ⟨hkl, Ω, mΩ, P, x0, ξ, hNoise, hp_m01, fun M ↦ ?_⟩
  let S : ℝ → ∀ N, Fin (M + 1) → Fin N → Set (Ω N) := fun η N m i ↦ {ω | 100 - 0 <
    |f (cEnLMCPos f (1 / 2) η 1 1 100 1 (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i) - 0|}
  have h01 := fun η N ↦ iSup2_probReal_bounds P (fun k ↦ (hNoise k).isProbabilityMeasure) S η N
  have hlim_ge : (1 / 2 : ℝ) ≤ Filter.limsup (fun η ↦ Filter.limsup (fun N ↦ ⨆ m : Fin (M + 1),
      ⨆ i : Fin N, (P N).real (S η N m i)) atTop) (𝓝[>] 0) :=
    le_limsup_of_eventually_ge_bdd (.of_forall fun η ↦ le_limsup_of_eventually_ge_bdd
      (eventually_atTop.mpr ⟨1, fun N hN1 ↦ (hp_m01 N hN1 η ⟨0, hN1⟩).1.trans
        (le_iSup2_fin (fun m i ↦ (P N).real (S η N m i)) 0 ⟨0, hN1⟩)⟩)
      (.of_forall fun N ↦ (h01 η N).2)) (.of_forall fun η ↦
      (limsup_bounds (l := atTop) (fun N ↦ (h01 η N).1) (fun N ↦ (h01 η N).2)).2)
  dsimp only [S] at hlim_ge; linarith

/-- Single-step quantitative energy tail bound: expresses `P(|f(x^m_i) - f*| > Mf - f*)` in terms
of `2 κ d / (Mf - f*)` plus the coupling error between `x^m_i` and the stationary Langevin
trajectory `y^m_i` (via `hasLaw_pathwiseFlow_gibbsMeasure`). -/
theorem cEnLMC_energy_tail_prob_step_repaired {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {h η R1 R2 Mf fStar Nstar μ L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar < Mf) (hNstar : 0 < Nstar) (hμ : 0 < μ) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hxStar : IsMinOn f Set.univ xStar)
    (hfStar : f xStar = fStar) {q0 : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q0]
    (hkl : InformationTheory.klDiv q0 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) ≠ ⊤)
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    let p := MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 f
    P.real {ω | Mf - fStar < |f (cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) - fStar|} ≤
      2 * (L / μ) * (d : ℝ) / (Mf - fStar) +
        √(2 * (L / μ) * L / (Mf - fStar)) *
          (∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
              lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P +
            Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
            5 * (L / μ) * √(h * (d : ℝ))) := by
  intro p; let E := EuclideanSpace ℝ (Fin d)
  have hf_min : ∀ x, fStar ≤ f x := fun x ↦ hfStar ▸ hxStar (Set.mem_univ x)
  have hq0_mom := hasFiniteMoment_one_of_klDiv_ne_top hμ hf_sc hkl
  obtain ⟨Ω', mΩ', P', x0', y0', B', hNoise', hB', hy0_law', hyB_indep', _, hInt0', hInt0_eq',
    hlmc_eq'⟩ := exists_coupled_cEnLMC_langevin (N := N) hμ hf_sc hq0_mom hh
  let _ : MeasurableSpace Ω' := mΩ'
  have : IsProbabilityMeasure P' := hNoise'.isProbabilityMeasure
  let ξ' : ℕ → Fin N → Ω' → E :=
    fun k j ω ↦ (1 / √h) • (B' j (((k : ℝ) + 1) * h) ω - B' j ((k : ℝ) * h) ω)
  let X' := fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0' j ω) (fun k j ↦ ξ' k j ω) m i
  let Z' := fun ω ↦ lmcPos f h (fun j ↦ x0' j ω) (fun k j ↦ ξ' k j ω) m i
  let Y' := fun ω ↦ langevinFlow f (B' i) (y0' i) ((m : ℝ) * h) ω
  have hY'_law : HasLaw Y' p P' := by
    simpa only [Y', ← langevinFlow_def] using ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure
      hμ hL.le hf_diff hf_sc hf_lip (hB' i) (hy0_law' i) (hyB_indep' i) (by positivity)
  have hsm1 : ∀ j, Measurable (fun z : Fin N → E × (ℕ → E) ↦ (z j).1) :=
    fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hsm2 : ∀ k j, Measurable (fun z : Fin N → E × (ℕ → E) ↦ (z j).2 k) :=
    fun k j ↦ (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply j))
  have hm_pos : Measurable (fun z : Fin N → E × (ℕ → E) ↦
      cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ (z j).1) (fun k j ↦ (z j).2 k) m i) :=
    (measurable_pi_apply i).comp (measurable_cEnLMCPos hf_diff.continuous.measurable
      hf_lip.continuous.measurable h η R1 R2 Mf Nstar hsm1 hsm2 m)
  have hX'_meas : Measurable X' := hm_pos.comp (measurable_particleStreams hNoise')
  have hprob_eq : P.real {ω | Mf - fStar < |f (cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) - fStar|} =
      P'.real {ω | Mf - fStar < |f (X' ω) - fStar|} := by
    have hset : MeasurableSet {x : E | Mf - fStar < |f x - fStar|} :=
      measurableSet_lt measurable_const (hf_diff.continuous.sub continuous_const).abs.measurable
    have hX : Measurable (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
        (fun k j ↦ ξ k j ω) m i) := hm_pos.comp (measurable_particleStreams hNoise)
    change P.real ((fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
      (fun k j ↦ ξ k j ω) m i) ⁻¹' {x : E | Mf - fStar < |f x - fStar|}) =
      P'.real (X' ⁻¹' {x : E | Mf - fStar < |f x - fStar|})
    rw [← map_measureReal_apply hX hset, map_particleStream_fn_eq hNoise hNoise' hm_pos,
      map_measureReal_apply hX'_meas hset]
  let M0 : ℝ := Mf - fStar; have hM0 : 0 < M0 := sub_pos.mpr hMf
  have hsub_union : {ω | M0 < |f (X' ω) - fStar|} ⊆
      {ω | √(μ * M0 / 2) / L < ‖X' ω - Y' ω‖} ∪
      {ω | μ * M0 / 2 < ‖gradient f (Y' ω)‖ ^ 2} := fun ω hω ↦ by
    by_cases h1 : √(μ * M0 / 2) / L < ‖X' ω - Y' ω‖
    · exact Or.inl h1
    · refine Or.inr ?_
      have hdl := hf_lip.dist_le_mul (X' ω) (Y' ω); rw [dist_eq_norm, dist_eq_norm] at hdl
      have hsq_diff : ‖gradient f (X' ω) - gradient f (Y' ω)‖ ^ 2 ≤ μ * M0 / 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hdl.trans ((mul_le_mul_of_nonneg_left (not_lt.mp h1)
          hL.le).trans_eq (mul_div_cancel₀ _ hL.ne'))) 2).trans_eq (Real.sq_sqrt (by positivity))
      have htri : ‖gradient f (X' ω)‖ ^ 2 ≤
          2 * ‖gradient f (X' ω) - gradient f (Y' ω)‖ ^ 2 + 2 * ‖gradient f (Y' ω)‖ ^ 2 := by
        have := norm_add_le (gradient f (X' ω) - gradient f (Y' ω)) (gradient f (Y' ω))
        rw [sub_add_cancel] at this
        nlinarith [sq_nonneg (‖gradient f (X' ω) - gradient f (Y' ω)‖ - ‖gradient f (Y' ω)‖),
          norm_nonneg (gradient f (X' ω))]
      have hlt_div := (show M0 < f (X' ω) - fStar by simpa [M0, abs_of_nonneg (sub_nonneg.mpr
        (hf_min (X' ω)))] using hω).trans_le (hfStar ▸
        sub_isMin_le_norm_gradient_sq hμ hf_diff hf_sc (X' ω))
      rw [lt_div_iff₀ (by positivity)] at hlt_div; simp only [Set.mem_ofPred_eq]; linarith
  have hxz := cEnLMC_dist_lmc_stronglyConvex hd hh hhL hη hR1 hηR2 hMf.le hNstar hμ hL
    hf_diff hf_lip hf_sc hf_min hNoise' m i
  have hzy' := lmc_dist_stationary_langevin_le hμ hL hh hhL hf_diff hf_sc hf_lip (hB' i)
    (hNoise'.hasLaw_x0 i).aemeasurable (hy0_law' i) (hyB_indep' i) (hInt0' i) m
  have hZ_eq : (fun ω ↦ ‖Z' ω - Y' ω‖) = fun ω ↦
      ‖lmcSingle f h (x0' i) (B' i) m ω - langevinFlow f (B' i) (y0' i) ((m : ℝ) * h) ω‖ :=
    funext fun ω ↦ by rw [show Z' ω = lmcSingle f h (x0' i) (B' i) m ω from hlmc_eq' m i ω]
  have hzy_int : Integrable (fun ω ↦ ‖Z' ω - Y' ω‖) P' := hZ_eq ▸ hzy'.1
  have hxy_int : Integrable (fun ω ↦ ‖X' ω - Y' ω‖) P' := (hxz.1.add hzy_int).mono'
    (hX'_meas.aemeasurable.sub hY'_law.aemeasurable).norm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_le_norm_sub_add_norm_sub _ (Z' ω) _)
  have hxy_le : ∫ ω, ‖X' ω - Y' ω‖ ∂P' ≤
      ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P +
        Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
        5 * (L / μ) * √(h * (d : ℝ)) := by
    have hm_diff := (measurable_cEnLMCPos_sub_lmcPos hf_diff hL.le hf_lip h η R1 R2 Mf Nstar
      hsm1 hsm2 m i).norm
    have hxz_eq : ∫ ω, ‖X' ω - Z' ω‖ ∂P' = ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
        (fun k j ↦ ξ k j ω) m i - lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P := by
      rw [← integral_map (measurable_particleStreams hNoise').aemeasurable
          hm_diff.aestronglyMeasurable, ← integral_map (measurable_particleStreams
          hNoise).aemeasurable hm_diff.aestronglyMeasurable,
        map_particleStreams_eq_canonical hNoise', map_particleStreams_eq_canonical hNoise]
    have hmono := integral_mono hxy_int (hxz.1.add hzy_int)
      (fun ω ↦ norm_sub_le_norm_sub_add_norm_sub (X' ω) (Z' ω) (Y' ω))
    rw [Pi.add_def, integral_add hxz.1 hzy_int] at hmono
    change ∫ ω, ‖X' ω - Y' ω‖ ∂P' ≤ ∫ ω, ‖X' ω - Z' ω‖ ∂P' + ∫ ω, ‖Z' ω - Y' ω‖ ∂P' at hmono
    linarith [show ∫ ω, ‖Z' ω - Y' ω‖ ∂P' ≤ Real.exp (-μ * h * (m : ℝ) / 2) *
      (TauCeti.wassersteinEDist 1 q0 p).toReal + 5 * (L / μ) * √(h * (d : ℝ)) by
      rw [hZ_eq, ← hInt0_eq' i]; exact hzy'.2]
  have hterm1 : P'.real {ω | √(μ * M0 / 2) / L < ‖X' ω - Y' ω‖} ≤
      √(2 * (L / μ) * L / M0) * (∫ ω, ‖X' ω - Y' ω‖ ∂P') := by
    refine (markov_measureReal_gt_le (fun _ ↦ norm_nonneg _) hxy_int (by positivity)).trans_eq ?_
    have hsqrt : L / √(μ * M0 / 2) = √(2 * (L / μ) * L / M0) := calc
      L / √(μ * M0 / 2) = √(L ^ 2) / √(μ * M0 / 2) := by rw [Real.sqrt_sq hL.le]
      _ = √(L ^ 2 / (μ * M0 / 2)) := (Real.sqrt_div (sq_nonneg L) _).symm
      _ = √(2 * (L / μ) * L / M0) := by congr 1; field_simp [hμ.ne', hM0.ne']
    rw [div_div_eq_mul_div, mul_div_assoc, hsqrt, mul_comm]
  have hgradY_int : Integrable (fun ω ↦ ‖gradient f (Y' ω)‖ ^ 2) P' :=
    hY'_law.integrable_fun_comp (integrable_norm_gradient_sq_gibbsMeasure hμ hL.le hf_sc hf_lip)
  have hgradY_le : ∫ ω, ‖gradient f (Y' ω)‖ ^ 2 ∂P' ≤ L * (d : ℝ) := calc
    ∫ ω, ‖gradient f (Y' ω)‖ ^ 2 ∂P'
      = ∫ ω, ((fun x ↦ ‖gradient f x‖ ^ 2) ∘ Y') ω ∂P' := rfl
    _ = ∫ x, ‖gradient f x‖ ^ 2 ∂p :=
      hY'_law.integral_comp (hf_lip.continuous.norm.pow 2).aestronglyMeasurable
    _ ≤ L * (d : ℝ) :=
      integral_norm_gradient_sq_gibbsMeasure_le_of_nonneg hμ hL.le hf_diff hf_sc hf_lip
  have hterm2 : P'.real {ω | μ * M0 / 2 < ‖gradient f (Y' ω)‖ ^ 2} ≤
      2 * (L / μ) * (d : ℝ) / M0 := by
    refine (markov_measureReal_gt_le (fun _ ↦ sq_nonneg _) hgradY_int (by positivity)).trans ?_
    refine ((div_le_div_iff_of_pos_right (by positivity : 0 < μ * M0 / 2)).mpr hgradY_le).trans_eq
      ?_
    field_simp [hμ.ne', hM0.ne']
  have hxy_mul := mul_le_mul_of_nonneg_left hxy_le (Real.sqrt_nonneg (2 * (L / μ) * L / M0))
  rw [hprob_eq]; exact ((measureReal_mono hsub_union).trans (measureReal_union_le _ _)).trans
    (by linarith)

/-- Repaired energy tail bound: under `klDiv q0 p ≠ ⊤`, taking `N → ∞` then `η → 0⁺`
uniformly over `0 ≤ m ≤ M` yields the Gibbs energy tail bound plus the `W_1(q0, p)` and
`5 κ √(h d)` Langevin discretization error terms. -/
theorem cEnLMC_energy_tail_prob_repaired {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {h R1 R2 Mf fStar Nstar μ L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hR1 : 0 ≤ R1) (hR2 : 0 < R2)
    (hMf : fStar < Mf) (hNstar : 0 < Nstar) (hμ : 0 < μ) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hxStar : IsMinOn f Set.univ xStar)
    (hfStar : f xStar = fStar) {q0 : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q0]
    (hkl : InformationTheory.klDiv q0 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) ≠ ⊤)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {x0 : ∀ N, Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    {ξ : ∀ N, ℕ → Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    (hNoise : ∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) (M : ℕ) :
    let p := MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 f
    Filter.limsup (fun η ↦ Filter.limsup (fun N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N,
        (P N).real {ω | Mf - fStar < |f (cEnLMCPos f h η R1 R2 Mf Nstar
          (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i) - fStar|})
      atTop) (𝓝[>] 0) ≤
      2 * (L / μ) * (d : ℝ) / (Mf - fStar) +
        √(2 * (L / μ) * L / (Mf - fStar)) *
          ((TauCeti.wassersteinEDist 1 q0 p).toReal + 5 * (L / μ) * √(h * (d : ℝ))) := by
  intro p; have hf_min : ∀ x, fStar ≤ f x := fun x ↦ hfStar ▸ hxStar (Set.mem_univ x)
  have hM0 : 0 < Mf - fStar := sub_pos.mpr hMf
  have hμL : μ ≤ L :=
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
    hf_sc.le_of_hasLipschitzGrad (hasLipschitzGrad_of_diff_lip hL.le hf_diff hf_lip)
  let C : ℝ := √(2 * (L / μ) * L / (Mf - fStar))
  let A : ℝ := 2 * (L / μ) * (d : ℝ) / (Mf - fStar) +
    C * ((TauCeti.wassersteinEDist 1 q0 p).toReal + 5 * (L / μ) * √(h * (d : ℝ)))
  let S : ℝ → ∀ N, Fin (M + 1) → Fin N → Set (Ω N) := fun η N m i ↦ {ω | Mf - fStar <
    |f (cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i) - fStar|}
  let P_N := fun η N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N, (P N).real (S η N m i)
  let d_int : ℝ → ∀ N, Fin (M + 1) → Fin N → ℝ := fun η N m i ↦ ∫ ω,
    ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i -
      lmcPos f h (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i‖ ∂(P N)
  let D_N := fun η N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N, d_int η N m i
  have hP_01 := iSup2_probReal_bounds P (fun N ↦ (hNoise N).isProbabilityMeasure) S
  have hev_η : ∀ᶠ η in 𝓝[>] 0,
      Filter.limsup (P_N η) atTop ≤ A + C * Filter.limsup (D_N η) atTop := by
    filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < μ * R2 / (4 * L * d))] with η hη
    have hη_pos : 0 < η := hη.1; have hηR2 : η ≤ R2 := le_R2_of_le_threshold hd hμL hL hR2.le hη.2
    have hP_le_D : ∀ N, P_N η N ≤ A + C * D_N η N := fun N ↦ ciSup2_le_of_nonneg (fun m i ↦ by
      have hstep := cEnLMC_energy_tail_prob_step_repaired hd hh hhL hη.1 hR1 hηR2 hMf hNstar hμ
        hL hf_diff hf_lip hf_sc hxStar hfStar hkl (hNoise N) m.1 i
      have hexp_le1 : Real.exp (-μ * h * (m.1 : ℝ) / 2) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hμ.le hh.le,
          show (0 : ℝ) ≤ m.1 from Nat.cast_nonneg _]) zero_le_two)
      have h1 := mul_le_of_le_one_left (ENNReal.toReal_nonneg :
        0 ≤ (TauCeti.wassersteinEDist 1 q0 p).toReal) hexp_le1
      have h2 := mul_le_mul_of_nonneg_left (by linarith [le_iSup2_fin (d_int η N) m i] :
        d_int η N m i + Real.exp (-μ * h * (m.1 : ℝ) / 2) *
          (TauCeti.wassersteinEDist 1 q0 p).toReal + 5 * (L / μ) * √(h * (d : ℝ)) ≤
        D_N η N + (TauCeti.wassersteinEDist 1 q0 p).toReal + 5 * (L / μ) * √(h * (d : ℝ)))
        (Real.sqrt_nonneg (2 * (L / μ) * L / (Mf - fStar)))
      exact hstep.trans (by dsimp only [A, C, d_int]; linarith))
      (add_nonneg (by dsimp [A, C]; positivity) (mul_nonneg (Real.sqrt_nonneg _)
        (le_ciSup_of_le (Finite.bddAbove_range _) 0
          (iSup_fin_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _))))
    exact limsup_add_const_mul_le (Real.sqrt_nonneg _) (.of_forall fun N ↦ (hP_01 η N).1)
      (isBoundedUnder_of_eventually_le (.of_forall fun N ↦ ciSup2_le_of_nonneg (fun m i ↦
        (cEnLMC_dist_lmc_stronglyConvex hd hh hhL hη.1 hR1 hηR2 hMf.le hNstar hμ hL hf_diff hf_lip
          hf_sc hf_min (hNoise N) m.1 i).2)
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (by positivity))))
      (.of_forall hP_le_D)
  have hrhs_tend : Tendsto (fun η ↦ A + C * Filter.limsup (D_N η) atTop) (𝓝[>] 0) (𝓝 A) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
      (cEnLMC_dist_lmc_iterated_tendsto_zero hd hh hhL hR2 hR1 hMf.le hNstar hμ hL
        hf_diff hf_lip hf_sc hf_min hNoise M).2)
  have hP_cob := isCoboundedUnder_le_of_eventually_le (𝓝[>] 0) (.of_forall fun η ↦
    (limsup_bounds (l := atTop) (fun N ↦ (hP_01 η N).1) (fun N ↦ (hP_01 η N).2)).1)
  exact (limsup_le_limsup hev_η hP_cob hrhs_tend.isBoundedUnder_le).trans_eq hrhs_tend.limsup_eq

/-- At `m = 0`, `cEnLMCNeighborsAt ... 0 i = 0 < N*` with probability `1` whenever `0 < N*`. -/
theorem cEnLMC_neighbors_zero_lt_prob_eq_one {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf Nstar : ℝ} (hNstar : 0 < Nstar)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (i : Fin N) :
    P.real {ω | (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
      (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) 0 i : ℝ) < Nstar} = 1 := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  simp [cEnLMCNeighborsAt_zero, hNstar]

/-- For `1 ≤ m ≤ M`, the asymptotic small-neighbor probability vanishes as `N → ∞` for every
small `η`, and hence in the iterated limit. -/
theorem cEnLMC_neighbors_small_prob_tendsto_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h R1 R2 Mf fStar Nstar μ L : ℝ} (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L)
    (hR2 : 0 < R2) (hR1 : 0 ≤ R1) (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar)
    (hμ : 0 < μ) (hL : 0 < L) (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f)) (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure q0] {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {x0 : ∀ N, Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    {ξ : ∀ N, ℕ → Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
    (hNoise : ∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) (M : ℕ) :
    Tendsto (fun η ↦ Filter.limsup (fun N ↦ ⨆ m : {m : ℕ // 1 ≤ m ∧ m ≤ M}, ⨆ i : Fin N,
        (P N).real {ω | (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
          (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i : ℝ) < Nstar})
      atTop) (𝓝[>] 0) (𝓝 0) := by
  have := finite_sub_Icc M; obtain ⟨K, hK⟩ := exists_nat_gt Nstar
  have hev_zero : ∀ᶠ η in 𝓝[>] 0, Filter.limsup (fun N ↦ ⨆ m : {m : ℕ // 1 ≤ m ∧ m ≤ M},
      ⨆ i : Fin N, (P N).real {ω | (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i : ℝ) < Nstar}) atTop = 0 := by
    filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < μ * R2 / (4 * L * d))] with η hη
    refine (tendsto_iSup_of_finite (fun _ N ↦ iSup_fin_nonneg fun _ ↦ measureReal_nonneg)
      fun m ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((cEnLMC_neighbor_prob_tendsto_zero hd hh hhL hη.1 hR2 hη.2 hR1 hMf hNstar hμ
          hL hf_diff hf_lip hf_sc hf_min hNoise m.1).2 m.2.1 K)
        (.of_forall fun N ↦ iSup_fin_nonneg fun _ ↦ measureReal_nonneg)
        (.of_forall fun N ↦ iSup_fin_le_of_nonneg (iSup_fin_nonneg fun _ ↦ measureReal_nonneg)
          fun i ↦ ?_)).limsup_eq
    have : IsProbabilityMeasure (P N) := (hNoise N).isProbabilityMeasure
    have : Nonempty (Fin N) := ⟨i⟩
    have hsub : {ω | (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar (fun r ↦ x0 N r ω)
        (fun r s ↦ ξ N r s ω) m.1 i : ℝ) < Nstar} ⊆
        {ω | cEnLMCNeighborsAt f h η R1 R2 Mf Nstar (fun r ↦ x0 N r ω)
          (fun r s ↦ ξ N r s ω) m.1 i ≤ K} := fun ω (hω : _ < Nstar) ↦
      Nat.le_of_lt (by exact_mod_cast lt_trans hω hK)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (le_ciSup (f := fun j : Fin N ↦
        (P N).real {ω | cEnLMCNeighborsAt f h η R1 R2 Mf Nstar (fun r ↦ x0 N r ω)
          (fun r s ↦ ξ N r s ω) m.1 j ≤ K}) (Finite.bddAbove_range _) i)
  exact tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)

/-! ### Part 4: Fallback Probability Union Bound and Asymptotic Acceptance Thresholds -/

/-- Fallback probability union bound: for `m ≥ 1`, the probability of falling back to the exact
gradient `∇f(x^m_i)` is bounded by the sum of the noise, energy, and neighbor-count tails. -/
theorem cEnLMC_fallback_prob_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar : ℝ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    P.real {ω | ¬ cEnLMCAcceptAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i} ≤
      P.real {ω | R1 < √(2 * h) * ‖ξ (m - 1) i ω‖} +
        P.real {ω | Mf - fStar < |f (cEnLMCPos f h η R1 R2 Mf Nstar
          (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) - fStar|} +
        P.real {ω | (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
          (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ) < Nstar} := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [Set.mem_ofPred_eq, cEnLMCAcceptAt_succ, cEnLMCAccept_iff, not_and, not_and] at hω
  by_cases h1 : √(2 * h) * ‖ξ k i ω‖ ≤ R1
  · by_cases h2 : f (cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i) ≤ Mf
    · exact Or.inr (by
        rw [Set.mem_ofPred_eq, cEnLMCNeighborsAt_succ]; exact lt_of_not_ge (hω h1 h2))
    · exact Or.inl (Or.inr ((by linarith : Mf - fStar < f (cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i) - fStar).trans_le (le_abs_self _)))
  · exact Or.inl (Or.inl (lt_of_not_ge h1))

/-- Repaired asymptotic fallback threshold theorem: for any `ε > 0`, there exist `Rstar ≥ 0`
(depending only on `d, ε`) and `Fstar ≥ fStar` (depending on `ε, d, μ, L, fStar, h, W_1(q0, p)`)
such that for all `R1 > Rstar` and `Mf > Fstar`, the asymptotic fallback probability over
`1 ≤ m ≤ M` is at most `ε`. -/
theorem cEnLMC_fallback_prob_cor_repaired {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Rstar : ℝ, 0 ≤ Rstar ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
        {h fStar μ L : ℝ}, 0 < h → h ≤ 1 / L → h ≤ 1 / (d : ℝ) → 0 < μ →
        ∀ (hL : 0 < L), Differentiable ℝ f → LipschitzWith ⟨L, hL.le⟩ (gradient f) →
        StrongConvexOn Set.univ μ f → IsMinOn f Set.univ xStar → f xStar = fStar →
        ∀ {q0 : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q0],
        InformationTheory.klDiv q0
          (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) ≠ ⊤ →
        ∃ Fstar : ℝ, fStar ≤ Fstar ∧
          ∀ {R1 R2 Mf Nstar : ℝ}, Rstar < R1 → Fstar < Mf → 0 < R2 → 0 < Nstar →
          ∀ (M : ℕ) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
            {x0 : ∀ N, Fin N → Ω N → EuclideanSpace ℝ (Fin d)}
            {ξ : ∀ N, ℕ → Fin N → Ω N → EuclideanSpace ℝ (Fin d)},
            (∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) →
            Filter.limsup (fun η ↦ Filter.limsup (fun N ↦ ⨆ m : {m : ℕ // 1 ≤ m ∧ m ≤ M},
                ⨆ i : Fin N, (P N).real {ω | ¬ cEnLMCAcceptAt f h η R1 R2 Mf Nstar
                  (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i})
              atTop) (𝓝[>] 0) ≤ ε := by
  obtain ⟨R0, hR0⟩ := Metric.tendsto_atTop.mp (tendsto_gaussianTailConst_zero hd)
    (ε / 2) (half_pos hε)
  refine ⟨max R0 0, le_max_right _ _, ?_⟩
  intro f xStar h fStar μ L hh hhL hhd hμ hL hf_diff hf_lip hf_sc hxStar hfStar q0 _ hkl
  let p := MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 f
  let W : ℝ := (TauCeti.wassersteinEDist 1 q0 p).toReal + 5 * (L / μ) * √(h * (d : ℝ))
  let Fstar : ℝ := fStar + max (8 * (L / μ) * (d : ℝ) / ε) (32 * (L / μ) * L * W ^ 2 / ε ^ 2)
  have hF_ge : fStar ≤ Fstar := le_add_of_nonneg_right (by positivity)
  refine ⟨Fstar, hF_ge, fun {R1 R2 Mf Nstar} hR1 hMf hR2 hNstar M Ω _ P x0 ξ hNoise ↦ ?_⟩
  have hR1_nn : 0 ≤ R1 := (le_max_right R0 0).trans hR1.le
  have hMf_gt : fStar < Mf := hF_ge.trans_lt hMf
  have hC_tail : gaussianTailConst d R1 ≤ ε / 2 := by
    have hlt := hR0 R1 ((le_max_left R0 0).trans hR1.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gaussianTailConst_nonneg d R1)] at hlt
    exact hlt.le
  have hE1 : 2 * (L / μ) * (d : ℝ) / (Mf - fStar) ≤ ε / 4 := by
    rw [div_le_iff₀ (sub_pos.mpr hMf_gt)]
    have hM0 : 8 * (L / μ) * (d : ℝ) / ε ≤ Mf - fStar := by
      dsimp only [Fstar] at hMf; linarith [le_max_left (8*(L/μ)*(d:ℝ)/ε) (32*(L/μ)*L*W^2/ε^2)]
    linarith [(div_le_iff₀ hε).mp hM0]
  have hE2 : √(2 * (L / μ) * L / (Mf - fStar)) * W ≤ ε / 4 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ W), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hM0 : 32 * (L / μ) * L * W ^ 2 / ε ^ 2 ≤ Mf - fStar := by
      dsimp only [Fstar] at hMf; linarith [le_max_right (8*(L/μ)*(d:ℝ)/ε) (32*(L/μ)*L*W^2/ε^2)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hMf_gt)]
    linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp hM0]
  let S_M := {m : ℕ // 1 ≤ m ∧ m ≤ M}; have := finite_sub_Icc M
  let S_F : ℝ → ∀ N, S_M → Fin N → Set (Ω N) := fun η N m i ↦
    {ω | ¬ cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i}
  let S_E : ℝ → ∀ N, Fin (M + 1) → Fin N → Set (Ω N) := fun η N m i ↦ {ω | Mf - fStar <
    |f (cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i) - fStar|}
  let S_N : ℝ → ∀ N, S_M → Fin N → Set (Ω N) := fun η N m i ↦ {ω | (cEnLMCNeighborsAt f h η R1
    R2 Mf Nstar (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i : ℝ) < Nstar}
  let F_tot := fun η N ↦ ⨆ m : S_M, ⨆ i : Fin N, (P N).real (S_F η N m i)
  let E_tot := fun η N ↦ ⨆ m : Fin (M + 1), ⨆ i : Fin N, (P N).real (S_E η N m i)
  let N_tot := fun η N ↦ ⨆ m : S_M, ⨆ i : Fin N, (P N).real (S_N η N m i)
  have hF_01 := iSup2_probReal_bounds P (fun N ↦ (hNoise N).isProbabilityMeasure) S_F
  have hE_01 := iSup2_probReal_bounds P (fun N ↦ (hNoise N).isProbabilityMeasure) S_E
  have hN_01 := iSup2_probReal_bounds P (fun N ↦ (hNoise N).isProbabilityMeasure) S_N
  have hpt : ∀ η N, F_tot η N ≤ gaussianTailConst d R1 + (E_tot η N + N_tot η N) := fun η N ↦
    ciSup2_le_of_nonneg (fun m i ↦ by
      have : IsProbabilityMeasure (P N) := (hNoise N).isProbabilityMeasure
      exact ((cEnLMC_fallback_prob_le (P := P N) (f := f) (h := h) (η := η) (R1 := R1)
          (R2 := R2) (Mf := Mf) (fStar := fStar) (Nstar := Nstar) (x0 N) (ξ N) m.2.1 i).trans
        (add_le_add (add_le_add (cEnLMC_noise_tail_prob_le hd hh hhd hR1_nn (hNoise N) m.2.1 i)
          (le_iSup2_fin (fun m' j ↦ (P N).real (S_E η N m' j)) ⟨m.1, Nat.lt_succ_of_le m.2.2⟩ i))
          (le_iSup2_fin (fun m' j ↦ (P N).real (S_N η N m' j)) m i))).trans_eq (add_assoc _ _ _))
      (add_nonneg (gaussianTailConst_nonneg d R1) (add_nonneg (hE_01 η N).1 (hN_01 η N).1))
  have houter := limsup_double_le_add3 (gaussianTailConst_nonneg d R1) hF_01 hE_01 hN_01 hpt
  have hE_lim := cEnLMC_energy_tail_prob_repaired hd hh hhL hR1_nn hR2 hMf_gt hNstar hμ hL
    hf_diff hf_lip hf_sc hxStar hfStar hkl hNoise M
  have hN_lim : Filter.limsup (fun η ↦ Filter.limsup (N_tot η) atTop) (𝓝[>] 0) = 0 :=
    (cEnLMC_neighbors_small_prob_tendsto_zero hd hh hhL hR2 hR1_nn hMf_gt.le hNstar hμ hL
      hf_diff hf_lip hf_sc (fun x ↦ hfStar ▸ hxStar (Set.mem_univ x)) hNoise M).limsup_eq
  linarith

/-- Erratum witness showing `F^*` must depend on `f^* = min f`: shifting `f` by a constant above
`F^*` leaves `μ, L, q_0 = p` unchanged while making `f(x) > M_f` everywhere so the fallback
probability is identically `1`. -/
theorem cor_ratio_Fstar_depends_on_fStar :
    ¬ ∃ (Rstar Fstar : ℝ), ∀ {f : EuclideanSpace ℝ (Fin 1) → ℝ}
      {xStar : EuclideanSpace ℝ (Fin 1)} {fStar : ℝ},
      Differentiable ℝ f → LipschitzWith ⟨1, zero_le_one⟩ (gradient f) →
      StrongConvexOn Set.univ 1 f → IsMinOn f Set.univ xStar → f xStar = fStar →
      ∀ {q0 : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure q0],
      InformationTheory.klDiv q0 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) ≠ ⊤ →
      ∀ {R1 Mf : ℝ}, Rstar < R1 → Fstar < Mf →
      ∀ {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
        {x0 : ∀ N, Fin N → Ω N → EuclideanSpace ℝ (Fin 1)}
        {ξ : ∀ N, ℕ → Fin N → Ω N → EuclideanSpace ℝ (Fin 1)},
        (∀ N, IsParticleNoise q0 (x0 N) (ξ N) (P N)) →
        Filter.limsup (fun η ↦ Filter.limsup (fun N ↦ ⨆ m : {m : ℕ // 1 ≤ m ∧ m ≤ 1},
            ⨆ i : Fin N, (P N).real {ω | ¬ cEnLMCAcceptAt f (1 / 2) η R1 1 Mf 1
              (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i})
          atTop) (𝓝[>] 0) ≤ 1 / 2 := by
  rintro ⟨Rstar, Fstar, hcor⟩; let E := EuclideanSpace ℝ (Fin 1)
  let C : ℝ := max Fstar 0 + 2; let Mf : ℝ := max Fstar 0 + 1; let R1 : ℝ := max Rstar 0 + 1
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 + C
  have hf_grad : ∀ x : E, HasGradientAt f x x :=
    fun x ↦ (hasGradientAt_half_norm_sq x).add_const C
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_grad x).differentiableAt
  have hf_lip : LipschitzWith ⟨1, zero_le_one⟩ (gradient f) :=
    (funext fun x ↦ (hf_grad x).gradient) ▸ LipschitzWith.id
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex, show (fun x : E ↦ f x - (1 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ C from
      funext fun x ↦ by dsimp only [f]; ring]; exact convexOn_const C convex_univ
  have hxStar : IsMinOn f Set.univ (0 : E) := fun x _ ↦ by
    dsimp only [f]; rw [norm_zero, zero_pow (by decide), zero_div, zero_add]
    exact le_add_of_nonneg_left (by positivity)
  have hfStar : f 0 = C := by simp [f]
  let q0 : Measure E := stdGaussian E
  have hkl : InformationTheory.klDiv q0 (MeasureTheory.gibbsMeasure (volume : Measure E) 1 f) ≠
      ⊤ := by rw [gibbsMeasure_half_norm_sq_add_const C, InformationTheory.klDiv_self]; simp
  choose Ω mΩ P x0 ξ hNoise using fun N : ℕ ↦ exists_isParticleNoise 1 N q0
  have hbd := hcor hf_diff hf_lip hf_sc hxStar hfStar hkl
    (show Rstar < R1 by dsimp [R1]; linarith [le_max_left Rstar 0])
    (show Fstar < Mf by dsimp [Mf]; linarith [le_max_left Fstar 0]) hNoise
  have := finite_sub_Icc 1; let m1 : {m : ℕ // 1 ≤ m ∧ m ≤ 1} := ⟨1, le_rfl, le_rfl⟩
  have hev1 : ∀ η : ℝ, Filter.limsup (fun N ↦ ⨆ m : {m : ℕ // 1 ≤ m ∧ m ≤ 1}, ⨆ i : Fin N,
      (P N).real {ω | ¬ cEnLMCAcceptAt f (1 / 2) η R1 1 Mf 1
        (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i}) atTop = 1 := fun η ↦
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN1 ↦ by
      have : IsProbabilityMeasure (P N) := (hNoise N).isProbabilityMeasure
      refine Eq.symm (le_antisymm (ciSup2_le_of_nonneg (fun _ _ ↦ measureReal_le_one) zero_le_one)
        ?_)
      have huniv : {ω | ¬ cEnLMCAcceptAt f (1 / 2) η R1 1 Mf 1
          (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m1.1 ⟨0, hN1⟩} = Set.univ := by
        ext ω; simp only [m1, Set.mem_ofPred_eq, Set.mem_univ, iff_true, cEnLMCAcceptAt_succ,
          cEnLMCAccept_iff, not_and]; intro _ hf_le; dsimp only [f, Mf, C] at hf_le
        linarith [sq_nonneg ‖cEnLMCPos f (1 / 2) η R1 1 Mf 1
          (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) (0 + 1) ⟨0, hN1⟩‖]
      exact (probReal_univ (μ := P N)).symm.trans_le (congrArg ((P N).real ·) huniv ▸ le_iSup2_fin
        (fun m i ↦ (P N).real {ω | ¬ cEnLMCAcceptAt f (1 / 2) η R1 1 Mf 1
          (fun j ↦ x0 N j ω) (fun k j ↦ ξ N k j ω) m.1 i}) m1 ⟨0, hN1⟩))).limsup_eq
  simp_rw [hev1, limsup_const] at hbd; linarith

end

end Papers.arxiv_2102_04279
