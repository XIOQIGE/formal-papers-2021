module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Zhao, "Cocompact imbedding theorem for
   functions of bounded variation into Lorentz spaces", arXiv:2112.02327,
   https://arxiv.org/abs/2112.02327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02327.Prelims

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Section 3 Counterexample: Failure of Cocompactness at `q = 1`

This module formalizes Section 3 of Lin Zhao, *Cocompact imbedding theorem for functions of bounded
variation into Lorentz spaces* (`arXiv:2112.02327v1`), proving that the embedding
$\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, 1}(\mathbb{R}^N)$ (`N ≥ 2`) is **not**
cocompact with respect to the scaling-translation group $\mathcal{D}$.

## Main declarations

* `Papers.arxiv_2112_02327.annulusIndicator` and `Papers.arxiv_2112_02327.φDotBV`:
  the annular indicator $\phi = \mathbf{1}_{\{1 < \|x\| \le 2\}} \in \dot{BV}(\mathbb{R}^N)$ with
  strictly positive total variation (`memDotBV_annulusIndicator`,
  `totalVariationOn_annulusIndicator_pos`).
* `Papers.arxiv_2112_02327.dyadicAnnulusElement` and
  `Papers.arxiv_2112_02327.counterexampleSeq`: the rescaled annular elements
  $v_i = g[i, 0]\phi$ and Cesàro averages $u_n = \frac{1}{n+1}\sum_{i=1}^{n+1} v_i$.
* `Papers.arxiv_2112_02327.norm_counterexampleSeq`: exact jump-cancellation formula
  $\|u_n\|_{\dot{BV}} = \frac{(n+1)2^{N-1} - n + 1}{(n+1)(2^{N-1} + 1)}\|\phi\|_{\dot{BV}}$
  (equal to $\|\phi\|_{\dot{BV}}$ at $n = 0$ and strictly smaller for $n \ge 1$, with uniform
  upper bound `norm_counterexampleSeq_le`).
* `Papers.arxiv_2112_02327.tendsto_eLpNorm_oneStar_counterexampleSeq`:
  $\|u_n\|_{L^{1^\ast}} \to 0$ as $n \to \infty$ (and hence $\|u_n\|_{L^{1^\ast, q}} \to 0$ for
  all $1 < q \le \infty$).
* `Papers.arxiv_2112_02327.lintegral_counterexampleSeq_div_norm_ge` and
  `Papers.arxiv_2112_02327.not_tendsto_eLorentzNorm_one_counterexampleSeq`: pairing against
  $\|x\|^{-1} \in L^{N, \infty}(\mathbb{R}^N)$ bounds $\|u_n\|_{L^{1^\ast, 1}}$ away from `0`.
* `Papers.arxiv_2112_02327.isScaleShiftVanishing_counterexampleSeq` and
  `Papers.arxiv_2112_02327.not_isScaleShiftCocompact_one`: $(u_n)$ is $\mathcal{D}$-vanishing
  yet does not converge to `0` in $L^{1^\ast, 1}(\mathbb{R}^N)$, refuting cocompactness at
  `q = 1`.
-/

public noncomputable section

namespace Papers.arxiv_2112_02327

open Filter Function MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti
open BoundedVariation TestFunction
open scoped ENNReal NNReal Topology Distributions

/-! ### Annular Building Block $\phi = \mathbf{1}_{\{1 < \|x\| \le 2\}}$ -/

section AnnulusBuildingBlock

/-- Indicator function of the dyadic annulus `{x ∈ ℝ^N | 1 < ‖x‖ ∧ ‖x‖ ≤ 2}`. -/
def annulusIndicator (N : ℕ) : EuclideanSpace ℝ (Fin N) → ℝ :=
  Set.indicator {x | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} 1

/-- Definitional unfolding of `annulusIndicator`. -/
theorem annulusIndicator_def (N : ℕ) :
    annulusIndicator N = Set.indicator {x | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} 1 :=
  (rfl)

private lemma annulus_eq_sdiff (N : ℕ) :
    {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} =
      closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 \
        closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
  ext x
  simp only [mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le]
  exact and_comm

private lemma measurableSet_annulus (N : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} := by
  rw [annulus_eq_sdiff]
  exact measurableSet_closedBall.diff measurableSet_closedBall

private lemma volume_annulus_lt_top (N : ℕ) :
    volume {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} < ∞ := by
  rw [annulus_eq_sdiff]
  exact (measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top

private lemma volume_annulus_pos {N : ℕ} [NeZero N] :
    0 < volume {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  rw [annulus_eq_sdiff,
    measure_sdiff (closedBall_subset_closedBall one_le_two)
      measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
    volume.addHaar_closedBall (0 : E) zero_le_two,
    volume.addHaar_closedBall (0 : E) zero_le_one,
    finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul]
  have hωpos : 0 < (volume : Measure E) (ball (0 : E) 1) :=
    measure_ball_pos volume (0 : E) one_pos
  have hωtop : (volume : Measure E) (ball (0 : E) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have h2gt : (1 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ N) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hN
    linarith
  have hlt : (volume : Measure E) (ball (0 : E) 1) <
      ENNReal.ofReal ((2 : ℝ) ^ N) * (volume : Measure E) (ball (0 : E) 1) := by
    conv_lhs => rw [← one_mul ((volume : Measure E) (ball (0 : E) 1))]
    exact ENNReal.mul_lt_mul_left hωpos.ne' hωtop h2gt
  exact tsub_pos_of_lt hlt

private lemma totalVariationOn_sub_le' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {u v : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) :
    totalVariationOn μ Ω (u - v) ≤ totalVariationOn μ Ω u + totalVariationOn μ Ω v := by
  rw [sub_eq_add_neg]
  exact (totalVariationOn_add_le hu).trans_eq (by rw [totalVariationOn_neg])

/-- The annular indicator `annulusIndicator N` belongs to `MemDotBV volume`. -/
theorem memDotBV_annulusIndicator (N : ℕ) :
    MemDotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) (annulusIndicator N) := by
  have hint : Integrable (annulusIndicator N) volume := by
    rw [annulusIndicator_def]
    exact (integrableOn_const (hs := (volume_annulus_lt_top N).ne)).integrable_indicator
      (measurableSet_annulus N)
  have htv_closed {r : ℝ} (hr : 0 < r) :
      totalVariationOn (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤
        ((closedBall (0 : EuclideanSpace ℝ (Fin N)) r).indicator 1) < ∞ := by
    rw [← perimeter_def, perimeter_closedBall hr]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top ENNReal.ofReal_lt_top)
      measure_ball_lt_top
  have hdiff : annulusIndicator N =
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).indicator 1 -
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).indicator 1 := by
    ext x
    simp only [annulusIndicator_def, annulus_eq_sdiff, Pi.sub_apply]
    by_cases h1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
    · have h2 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 :=
        closedBall_subset_closedBall one_le_two h1
      simp [h1, h2]
    · by_cases h2 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 <;> simp [h1, h2]
  have htv : totalVariationOn (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤
      (annulusIndicator N) < ∞ := by
    rw [hdiff]
    have hloc : LocallyIntegrableOn
        ((closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).indicator (fun _ ↦ (1 : ℝ))) ⊤ volume := by
      have hint2 : Integrable
          ((closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      exact hint2.locallyIntegrable.locallyIntegrableOn _
    exact (totalVariationOn_sub_le' hloc).trans_lt
      (ENNReal.add_lt_top.2 ⟨htv_closed zero_lt_two, htv_closed zero_lt_one⟩)
  exact memDotBV_iff.2 ⟨hint.locallyIntegrable,
    VanishesAtInfinity.of_memLp (memLp_one_iff_integrable.2 hint) zero_lt_one ENNReal.one_lt_top,
    htv⟩

/-- The `DotBV` class of `annulusIndicator N` on `EuclideanSpace ℝ (Fin N)`. -/
def φDotBV (N : ℕ) : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  DotBV.ofFunction (annulusIndicator N) (memDotBV_annulusIndicator N)

/-- `φDotBV N` is nonzero for every `N ≥ 1`. -/
theorem φDotBV_ne_zero {N : ℕ} [NeZero N] : φDotBV N ≠ 0 := by
  intro h0
  have hae : annulusIndicator N =ᵐ[volume] 0 :=
    (DotBV.coeFn_ofFunction (annulusIndicator N) (memDotBV_annulusIndicator N)).symm.trans
      ((by rw [h0] : (φDotBV N : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
        (0 : DotBV volume)).trans DotBV.coeFn_zero)
  have hint0 : ∫⁻ x, ‖annulusIndicator N x‖ₑ ∂volume = 0 := by
    rw [lintegral_congr_ae (hae.mono fun x hx ↦ by rw [hx, Pi.zero_apply, eNorm_zero]),
      lintegral_zero]
  have hint_pos : 0 < ∫⁻ x, ‖annulusIndicator N x‖ₑ ∂volume := by
    have heq : (fun x ↦ ‖annulusIndicator N x‖ₑ) =
        {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖ ∧ ‖x‖ ≤ 2}.indicator 1 := by
      ext x
      by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} <;>
        simp [annulusIndicator_def, hx]
    rw [heq, lintegral_indicator_one (measurableSet_annulus N)]
    exact volume_annulus_pos
  exact hint_pos.ne' hint0

/-- The total variation of `annulusIndicator N` on `ℝ^N` is strictly positive for `N ≥ 1`. -/
theorem totalVariationOn_annulusIndicator_pos {N : ℕ} [NeZero N] :
    0 < totalVariationOn (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ (annulusIndicator N) := by
  have hnorm : 0 < ‖φDotBV N‖ := norm_pos_iff.2 φDotBV_ne_zero
  have htv : totalVariationOn (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤
      (annulusIndicator N) = ENNReal.ofReal ‖φDotBV N‖ := by
    dsimp only [φDotBV]
    rw [DotBV.ofReal_norm, DotBV.totalVariationOn_ofFunction]
  rw [htv]
  exact ENNReal.ofReal_pos.2 hnorm

end AnnulusBuildingBlock

/-! ### Dyadic Annular Sequence $v_i$ and $u_n$ -/

section Sequence

/-- The `i`-th dyadic rescaling $v_i = g[i, 0]\phi$ of the annular indicator (`BV.tex`,
Section 3). -/
def dyadicAnnulusElement (N : ℕ) [NeZero N] (i : ℕ) :
    DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  DotBV.scaleShift (i : ℤ) 0 (φDotBV N)

/-- The Cesàro average sequence $u_n = \frac{1}{n+1}\sum_{i=1}^{n+1} v_i$ in
$\dot{BV}(\mathbb{R}^N)$ (`BV.tex`, eq. `(3.3)`). -/
def counterexampleSeq (N : ℕ) [NeZero N] (n : ℕ) :
    DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  ((n + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.Icc 1 (n + 1), dyadicAnnulusElement N i

private def openAnnulus (N i : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | (2 : ℝ) ^ (-(i : ℤ)) < ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ (-((i : ℤ) - 1))}

private lemma openAnnulus_pairwise_disjoint (N : ℕ) :
    Pairwise (Disjoint on openAnnulus N) := by
  intro i j hij
  change Disjoint (openAnnulus N i) (openAnnulus N j)
  rw [disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : (2 : ℝ) ^ (-((j : ℤ) - 1)) ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hxi.1, hxj.2]
  · have hpow : (2 : ℝ) ^ (-((i : ℤ) - 1)) ≤ (2 : ℝ) ^ (-(j : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hxj.1, hxi.2]

private lemma dyadicAnnulusElement_ae_eq_openAnnulus {N : ℕ} [NeZero N] (i : ℕ) :
    (dyadicAnnulusElement N i : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      (openAnnulus N i).indicator (fun _ ↦ (2 : ℝ) ^ (((N : ℤ) - 1) * (i : ℤ))) := by
  classical
  have h1 : (dyadicAnnulusElement N i : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      dotBVScaleShiftFun N (i : ℤ) 0 (annulusIndicator N) := by
    dsimp only [dyadicAnnulusElement]
    have h := (DotBV.scaleShift_apply_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (i : ℤ) 0 (φDotBV N)).trans
      (dotBVScaleShiftFun_congr_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
        (i : ℤ) 0 (DotBV.coeFn_ofFunction (annulusIndicator N) (memDotBV_annulusIndicator N)))
    simpa [finrank_euclideanSpace_fin] using h
  let r : ℝ := (2 : ℝ) ^ (-((i : ℤ) - 1))
  have hr_pos : 0 < r := zpow_pos (two_pos (α := ℝ)) _
  have hsphere : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r \ ball 0 r := by
    have hae := volume.addHaar_closedBall_ae_eq_ball_of_ne_zero (0 : EuclideanSpace ℝ (Fin N)) r
      hr_pos.ne'
    filter_upwards [hae] with x hx hmem
    exact hmem.2 (hx.mp hmem.1)
  refine h1.trans (hsphere.mono fun x hx ↦ ?_)
  have h2i : (0 : ℝ) < (2 : ℝ) ^ (i : ℤ) := zpow_pos (two_pos (α := ℝ)) (i : ℤ)
  have hlower : 1 < (2 : ℝ) ^ (i : ℤ) * ‖x‖ ↔ (2 : ℝ) ^ (-(i : ℤ)) < ‖x‖ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := mul_lt_mul_of_pos_left h (zpow_pos (two_pos (α := ℝ)) (-(i : ℤ)))
      rwa [mul_one, ← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul] at h1
    · have h1 := mul_lt_mul_of_pos_left h h2i
      rwa [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero] at h1
  have hupper : (2 : ℝ) ^ (i : ℤ) * ‖x‖ ≤ 2 ↔ ‖x‖ ≤ r := by
    have hmul : (2 : ℝ) ^ (i : ℤ) * r = 2 := by
      dsimp only [r]
      rw [← zpow_add₀ two_ne_zero, show (i : ℤ) + -((i : ℤ) - 1) = 1 by ring, zpow_one]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left h (zpow_nonneg two_pos.le (-(i : ℤ)))
      have h2 : (2 : ℝ) ^ (-(i : ℤ)) * ((2 : ℝ) ^ (i : ℤ) * ‖x‖) = ‖x‖ := by
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
      have h3 : (2 : ℝ) ^ (-(i : ℤ)) * 2 = r := by
        conv_lhs => rhs; rw [← hmul]
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
      rwa [h2, h3] at h1
    · exact (mul_le_mul_of_nonneg_left h h2i.le).trans_eq hmul
  have hneq : ‖x‖ ≠ r := fun heq ↦
    hx ⟨mem_closedBall_zero_iff.2 heq.le, not_lt.2 heq.ge ∘ mem_ball_zero_iff.1⟩
  have hiff : (1 < (2 : ℝ) ^ (i : ℤ) * ‖x‖ ∧ (2 : ℝ) ^ (i : ℤ) * ‖x‖ ≤ 2) ↔
      x ∈ openAnnulus N i := by
    rw [hlower, hupper]
    change ((2 : ℝ) ^ (-(i : ℤ)) < ‖x‖ ∧ ‖x‖ ≤ r) ↔ ((2 : ℝ) ^ (-(i : ℤ)) < ‖x‖ ∧ ‖x‖ < r)
    exact and_congr_right fun _ ↦ ⟨fun hle ↦ lt_of_le_of_ne hle hneq, le_of_lt⟩
  simp only [dotBVScaleShiftFun_apply, sub_zero, annulusIndicator_def, indicator_apply,
    mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h2i, Pi.one_apply, mul_ite, mul_one,
    mul_zero]
  exact if_congr hiff rfl rfl

private lemma ofReal_le_perimeter_ball_open {N : ℕ} {r m δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδm : r + δ < m) :
    ENNReal.ofReal ((finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / (r + δ) *
        (volume : Measure (EuclideanSpace ℝ (Fin N))).real
          (ball (0 : EuclideanSpace ℝ (Fin N)) r)) ≤
      perimeter (volume : Measure (EuclideanSpace ℝ (Fin N)))
        ⟨ball (0 : EuclideanSpace ℝ (Fin N)) m, isOpen_ball⟩
        (ball (0 : EuclideanSpace ℝ (Fin N)) r) := by
  let E := EuclideanSpace ℝ (Fin N)
  let θ : ContDiffBump (0 : E) := ⟨r, r + δ, hr, by linarith⟩
  have hrδ : 0 < r + δ := by linarith
  have hsupp : tsupport (fun x : E ↦ ((r + δ)⁻¹ * θ x) • x) ⊆ ball (0 : E) m := by
    have h1 : tsupport (fun x : E ↦ ((r + δ)⁻¹ * θ x) • x) ⊆ closedBall (0 : E) (r + δ) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
      by_cases h0 : θ x = 0
      · simp [h0] at hx
      · exact ball_subset_closedBall (θ.support_eq ▸ h0)
    exact h1.trans (closedBall_subset_ball hrδm)
  let φ : 𝓓(⟨ball (0 : E) m, isOpen_ball⟩, E) :=
    ⟨fun x ↦ ((r + δ)⁻¹ * θ x) • x,
      (contDiff_const.mul θ.contDiff).smul contDiff_id,
      θ.hasCompactSupport.mul_left.smul_right, hsupp⟩
  have hφ (x : E) : ‖φ x‖ ≤ 1 := by
    simp only [φ, coe_mk, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hrδ.le) θ.nonneg)]
    by_cases hx : θ x = 0
    · simp [hx]
    · have hx_supp : x ∈ Function.support θ := hx
      rw [θ.support_eq, mem_ball_zero_iff] at hx_supp
      calc (r + δ)⁻¹ * θ x * ‖x‖ ≤ (r + δ)⁻¹ * 1 * (r + δ) := by gcongr; exact θ.le_one
        _ = 1 := by rw [mul_one, inv_mul_cancel₀ hrδ.ne']
  have hdiv : ∀ x ∈ ball (0 : E) r, divergenceCLM φ x = (finrank ℝ E : ℝ) / (r + δ) := by
    intro x hx
    have hloc : (φ : E → E) =ᶠ[𝓝 x] fun y ↦ (r + δ)⁻¹ • y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [φ, coe_mk]
      rw [θ.one_of_mem_closedBall (ball_subset_closedBall hy), mul_one]
    have hd : HasFDerivAt (fun y : E ↦ (r + δ)⁻¹ • y)
        ((r + δ)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul ((r + δ)⁻¹)
    rw [divergenceCLM_apply, hloc.fderiv_eq, hd.fderiv]
    simp [div_eq_inv_mul]
  calc ENNReal.ofReal ((finrank ℝ E : ℝ) / (r + δ) * (volume : Measure E).real (ball (0 : E) r))
      = ENNReal.ofReal (∫ x in ball (0 : E) r, divergenceCLM φ x ∂volume) := by
        rw [setIntegral_congr_fun measurableSet_ball hdiv, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ perimeter (volume : Measure E) ⟨ball (0 : E) m, isOpen_ball⟩ (ball (0 : E) r) := by
        rw [perimeter_eq_iSup (measurableSet_ball (x := (0 : E))).nullMeasurableSet]
        exact le_iSup₂_of_le
          (f := fun (ψ : 𝓓(⟨ball (0 : E) m, isOpen_ball⟩, E)) (_ : ∀ x : E, ‖ψ x‖ ≤ 1) ↦
            ENNReal.ofReal (∫ x in ball (0 : E) r, divergenceCLM ψ x ∂volume))
          φ hφ le_rfl

private lemma ofReal_le_perimeter_ball_compl
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {m R δ : ℝ}
    (hm : 0 < m) (hmR : m < R) (hδ : 0 < δ) :
    ENNReal.ofReal ((finrank ℝ E : ℝ) / (R + δ) * μ.real (ball (0 : E) R)) ≤
      perimeter μ ⟨(closedBall (0 : E) m)ᶜ, isClosed_closedBall.isOpen_compl⟩
        (ball (0 : E) R) := by
  let m₁ : ℝ := m + (R - m) / 3
  let m₂ : ℝ := m + 2 * (R - m) / 3
  have hmm₁ : m < m₁ := by dsimp [m₁]; linarith
  have hm₁m₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hm₂R : m₂ < R := by dsimp [m₂]; linarith
  let θ : ContDiffBump (0 : E) := ⟨R, R + δ, hm.trans hmR, by linarith⟩
  let χ : ContDiffBump (0 : E) := ⟨m₁, m₂, hm.trans hmm₁, hm₁m₂⟩
  have hRδ : 0 < R + δ := by linarith
  let v : E → E := fun x ↦ ((R + δ)⁻¹ * θ x) • x
  have hv_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v :=
    (contDiff_const.mul θ.contDiff).smul (contDiff_id (n := ((⊤ : ℕ∞) : WithTop ℕ∞)))
  have hχ_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := χ.contDiff
  have hχv_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ χ x • v x) := hχ_diff.smul hv_diff
  have hv_comp : HasCompactSupport v := θ.hasCompactSupport.mul_left.smul_right
  have hsupp_ball : tsupport (fun x : E ↦ (1 - χ x) • v x) ⊆ (ball (0 : E) m₁)ᶜ :=
    closure_minimal
      (fun x hx hmem ↦ hx (by
        dsimp only
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hmem), sub_self, zero_smul]))
      isOpen_ball.isClosed_compl
  have hsupp : tsupport (fun x : E ↦ (1 - χ x) • v x) ⊆ (closedBall (0 : E) m)ᶜ :=
    hsupp_ball.trans (compl_subset_compl.2 (closedBall_subset_ball hmm₁))
  let φ : 𝓓(⟨(closedBall (0 : E) m)ᶜ, isClosed_closedBall.isOpen_compl⟩, E) :=
    ⟨fun x ↦ (1 - χ x) • v x, (contDiff_const.sub hχ_diff).smul hv_diff,
      hv_comp.smul_left, hsupp⟩
  have hφ (x : E) : ‖φ x‖ ≤ 1 := by
    simp only [φ, coe_mk, v, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hRδ.le) θ.nonneg)]
    have h1χ : |1 - χ x| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 χ.le_one)]; linarith [χ.nonneg (x := x)]
    by_cases hx : θ x = 0
    · simp [hx]
    · have hx_supp : x ∈ Function.support θ := hx
      rw [θ.support_eq, mem_ball_zero_iff] at hx_supp
      calc |1 - χ x| * ((R + δ)⁻¹ * θ x * ‖x‖) ≤ 1 * ((R + δ)⁻¹ * 1 * (R + δ)) := by
            gcongr
            · exact mul_nonneg (mul_nonneg (inv_nonneg.2 hRδ.le) θ.nonneg) (norm_nonneg x)
            · exact θ.le_one
        _ = 1 := by rw [one_mul, mul_one, inv_mul_cancel₀ hRδ.ne']
  let ψ_tot : 𝓓(⊤, E) := ⟨v, hv_diff, hv_comp, subset_univ _⟩
  let ψ_in : 𝓓(⊤, E) :=
    ⟨fun x ↦ χ x • v x, hχv_diff, hv_comp.smul_left, subset_univ _⟩
  have hdiv_eq : ∀ x : E,
      divergenceCLM φ x = divergenceCLM ψ_tot x - divergenceCLM ψ_in x := fun x ↦ by
    have hfun : (φ : E → E) = (ψ_tot : E → E) - (ψ_in : E → E) := by
      ext y; simp [φ, ψ_tot, ψ_in, sub_smul]
    have hd1 : HasFDerivAt (ψ_tot : E → E) _ x :=
      (hv_diff.differentiable (by decide) x).hasFDerivAt
    have hd2 : HasFDerivAt (ψ_in : E → E) _ x :=
      (hχv_diff.differentiable (by decide) x).hasFDerivAt
    rw [divergenceCLM_apply, divergenceCLM_apply, divergenceCLM_apply, hfun, (hd1.sub hd2).fderiv,
      ContinuousLinearMap.toLinearMap_sub, map_sub]
    rfl
  have hint_in : ∫ x in ball (0 : E) R, divergenceCLM ψ_in x ∂μ = 0 := by
    have hts : tsupport (divergenceCLM ψ_in : E → ℝ) ⊆ ball (0 : E) R := by
      have h2 : tsupport (ψ_in : E → E) ⊆ ball (0 : E) R := by
        have h3 : tsupport (ψ_in : E → E) ⊆ tsupport χ := tsupport_smul_subset_left _ _
        rw [χ.tsupport_eq] at h3
        exact h3.trans (closedBall_subset_ball hm₂R)
      have hsub : tsupport (divergenceCLM ψ_in : E → ℝ) ⊆ tsupport (ψ_in : E → E) := by
        refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
        by_contra hnot
        have hloc : (ψ_in : E → E) =ᶠ[𝓝 x] 0 :=
          Filter.eventuallyEq_of_mem ((isOpen_compl_iff.2 (isClosed_tsupport _)).mem_nhds hnot)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        apply hx
        rw [divergenceCLM_apply, hloc.fderiv_eq]
        simp
      exact hsub.trans h2
    rw [← integral_indicator measurableSet_ball]
    have heq : (ball (0 : E) R).indicator (divergenceCLM ψ_in : E → ℝ) = divergenceCLM ψ_in := by
      ext x
      by_cases hx : x ∈ ball (0 : E) R
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hts hmem)]
    rw [heq]
    exact TestFunction.integral_divergenceCLM_eq_zero ψ_in
  have hdiv_tot : ∀ x ∈ ball (0 : E) R, divergenceCLM ψ_tot x = (finrank ℝ E : ℝ) / (R + δ) := by
    intro x hx
    have hloc : (ψ_tot : E → E) =ᶠ[𝓝 x] fun y ↦ (R + δ)⁻¹ • y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [ψ_tot, coe_mk, v]
      rw [θ.one_of_mem_closedBall (ball_subset_closedBall hy), mul_one]
    have hd : HasFDerivAt (fun y : E ↦ (R + δ)⁻¹ • y)
        ((R + δ)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul ((R + δ)⁻¹)
    rw [divergenceCLM_apply, hloc.fderiv_eq, hd.fderiv]
    simp [div_eq_inv_mul]
  have hint_tot : IntegrableOn (divergenceCLM ψ_tot : E → ℝ) (ball (0 : E) R) μ :=
    ((divergenceCLM ψ_tot).continuous.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : E) R)).mono_set ball_subset_closedBall
  have hint_in' : IntegrableOn (divergenceCLM ψ_in : E → ℝ) (ball (0 : E) R) μ :=
    ((divergenceCLM ψ_in).continuous.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : E) R)).mono_set ball_subset_closedBall
  calc ENNReal.ofReal ((finrank ℝ E : ℝ) / (R + δ) * μ.real (ball (0 : E) R))
      = ENNReal.ofReal (∫ x in ball (0 : E) R, divergenceCLM ψ_tot x ∂μ) := by
        rw [setIntegral_congr_fun measurableSet_ball hdiv_tot, setIntegral_const, smul_eq_mul,
          mul_comm]
    _ = ENNReal.ofReal (∫ x in ball (0 : E) R, divergenceCLM φ x ∂μ) := by
        congr 1
        simp_rw [hdiv_eq]
        rw [integral_sub hint_tot hint_in', hint_in, sub_zero]
    _ ≤ perimeter μ
          ⟨(closedBall (0 : E) m)ᶜ, isClosed_closedBall.isOpen_compl⟩ (ball (0 : E) R) := by
        rw [perimeter_eq_iSup (measurableSet_ball (x := (0 : E))).nullMeasurableSet]
        exact le_iSup₂_of_le
          (f := fun (ψ : 𝓓(⟨(closedBall (0 : E) m)ᶜ, isClosed_closedBall.isOpen_compl⟩, E))
            (_ : ∀ x : E, ‖ψ x‖ ≤ 1) ↦ ENNReal.ofReal (∫ x in ball (0 : E) R, divergenceCLM ψ x ∂μ))
          φ hφ le_rfl

private lemma perimeter_ball_sdiff_closedBall {N : ℕ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    perimeter (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤
        (ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 r) =
      perimeter (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤
          (ball (0 : EuclideanSpace ℝ (Fin N)) R) +
        perimeter (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) r) := by
  let E := EuclideanSpace ℝ (Fin N)
  refine le_antisymm ?_ ?_
  · have hsub : (ball (0 : E) R \ closedBall 0 r).indicator (1 : E → ℝ) =
        (ball (0 : E) R).indicator 1 - (closedBall (0 : E) r).indicator 1 := by
      ext x
      simp only [Pi.sub_apply]
      by_cases h1 : x ∈ closedBall (0 : E) r
      · have h2 : x ∈ ball (0 : E) R := closedBall_subset_ball hrR h1
        simp [h1, h2]
      · by_cases h2 : x ∈ ball (0 : E) R <;> simp [h1, h2]
    rw [perimeter_def, hsub, perimeter_def, perimeter_def]
    exact totalVariationOn_sub_le'
      (((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball).locallyIntegrable.locallyIntegrableOn _)
  · let m : ℝ := (r + R) / 2
    have hrm : r < m := by dsimp [m]; linarith
    have hmR : m < R := by dsimp [m]; linarith
    have hm_pos : 0 < m := hr.trans hrm
    let U₁ : Opens E := ⟨ball 0 m, isOpen_ball⟩
    let U₂ : Opens E := ⟨(closedBall 0 m)ᶜ, isClosed_closedBall.isOpen_compl⟩
    have hdisj : Disjoint U₁ U₂ := by
      rw [← Opens.coe_disjoint, disjoint_left]
      intro x hx₁ hx₂
      exact hx₂ (ball_subset_closedBall hx₁)
    have hmono : totalVariationOn (volume : Measure E) U₁
          ((ball (0 : E) R \ closedBall 0 r).indicator 1) +
        totalVariationOn (volume : Measure E) U₂
          ((ball (0 : E) R \ closedBall 0 r).indicator 1) ≤
        perimeter (volume : Measure E) ⊤ (ball (0 : E) R \ closedBall 0 r) := by
      rw [perimeter_def, ← totalVariationOn_sup_of_disjoint _ hdisj]
      · exact totalVariationOn_mono le_top
      · have hint_ann : Integrable
            ((ball (0 : E) R \ closedBall 0 r).indicator (1 : E → ℝ)) volume :=
          (integrableOn_const
            (hs := ((measure_mono Set.sdiff_subset).trans_lt
              measure_ball_lt_top).ne)).integrable_indicator
            (measurableSet_ball.diff measurableSet_closedBall)
        exact hint_ann.locallyIntegrable.locallyIntegrableOn _
    have hU₁ : perimeter (volume : Measure E) ⊤ (closedBall (0 : E) r) ≤
        totalVariationOn volume U₁ ((ball (0 : E) R \ closedBall 0 r).indicator 1) := by
      have hcongr : (ball (0 : E) R \ closedBall 0 r).indicator (1 : E → ℝ) =ᵐ[volume.restrict U₁]
          fun x ↦ (-(closedBall (0 : E) r).indicator 1) x + 1 := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x (hx : x ∈ ball (0 : E) m)
        have hxR : x ∈ ball (0 : E) R := ball_subset_ball hmR.le hx
        by_cases hxr : x ∈ closedBall (0 : E) r <;> simp [hxR, hxr]
      rw [perimeter_closedBall hr, totalVariationOn_congr_ae hcongr, totalVariationOn_add_const,
        totalVariationOn_neg, ← perimeter_def,
        perimeter_congr_ae (ae_restrict_of_ae (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero
          (0 : E) r hr.ne'))]
      refine le_of_tendsto (x := 𝓝[>] (0 : ℝ))
        (f := fun δ ↦ ENNReal.ofReal
          ((finrank ℝ E : ℝ) / (r + δ) * (volume : Measure E).real (ball (0 : E) r))) ?_ ?_
      · rw [← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _)),
          ← volume.finrank_div_mul_addHaar_real_ball (0 : E) hr]
        refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
        have hcont : ContinuousAt
            (fun δ : ℝ ↦ (finrank ℝ E : ℝ) / (r + δ) * (volume : Measure E).real (ball (0 : E) r))
            0 :=
          (continuousAt_const.div (continuousAt_const.add continuousAt_id)
            (by simpa using hr.ne')).mul continuousAt_const
        simpa using hcont.tendsto
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hrm)] with δ hδ
        exact ofReal_le_perimeter_ball_open hr hδ.1 (by linarith [hδ.2])
    have hU₂ : perimeter (volume : Measure E) ⊤ (ball (0 : E) R) ≤
        totalVariationOn volume U₂ ((ball (0 : E) R \ closedBall 0 r).indicator 1) := by
      have hcongr : (ball (0 : E) R \ closedBall 0 r).indicator (1 : E → ℝ) =ᵐ[volume.restrict U₂]
          (ball (0 : E) R).indicator 1 := by
        filter_upwards [ae_restrict_mem isClosed_closedBall.isOpen_compl.measurableSet] with x hx
        have hxr : x ∉ closedBall (0 : E) r :=
          fun hmem ↦ hx (closedBall_subset_closedBall hrm.le hmem)
        by_cases hxR : x ∈ ball (0 : E) R <;> simp [hxR, hxr]
      rw [totalVariationOn_congr_ae hcongr, ← perimeter_def, perimeter_ball (hm_pos.trans hmR)]
      refine le_of_tendsto (x := 𝓝[>] (0 : ℝ))
        (f := fun δ ↦ ENNReal.ofReal
          ((finrank ℝ E : ℝ) / (R + δ) * (volume : Measure E).real (ball (0 : E) R))) ?_ ?_
      · rw [← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (hm_pos.trans hmR).le _)),
          ← volume.finrank_div_mul_addHaar_real_ball (0 : E) (hm_pos.trans hmR)]
        refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
        have hcont : ContinuousAt
            (fun δ : ℝ ↦ (finrank ℝ E : ℝ) / (R + δ) * (volume : Measure E).real (ball (0 : E) R))
            0 :=
          (continuousAt_const.div (continuousAt_const.add continuousAt_id)
            (by simpa using (hm_pos.trans hmR).ne')).mul continuousAt_const
        simpa using hcont.tendsto
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact ofReal_le_perimeter_ball_compl E volume hm_pos hmR hδ
    rw [add_comm]
    exact (add_le_add hU₁ hU₂).trans hmono

private lemma iUnion_openAnnulus_ae_eq {N : ℕ} (a b : ℕ) (hab : a ≤ b) :
    (⋃ i ∈ Finset.Icc (a + 1) (b + 1), openAnnulus N i : Set (EuclideanSpace ℝ (Fin N))) =ᵐ[volume]
      ball (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (-(a : ℤ))) \
        closedBall (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (-((b + 1 : ℕ) : ℤ))) := by
  let E := EuclideanSpace ℝ (Fin N)
  induction b, hab using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc (a + 1) (a + 1) = {a + 1} := Finset.Icc_self (a + 1)
    rw [hIcc]
    refine .of_forall fun x ↦ ?_
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, openAnnulus, mem_ofPred_eq,
      Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
    have hexp : -(((a + 1 : ℕ) : ℤ) - 1) = -(a : ℤ) := by push_cast; ring
    rw [hexp]
    exact and_comm
  | succ k hak ih =>
    have hsplit : Finset.Icc (a + 1) (k + 1 + 1) =
        insert (k + 1 + 1) (Finset.Icc (a + 1) (k + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit]
    let rmid : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
    have hrmid_pos : 0 < rmid := zpow_pos (two_pos (α := ℝ)) _
    have hsphere : ∀ᵐ x ∂(volume : Measure E), x ∉ closedBall (0 : E) rmid \ ball 0 rmid := by
      have hae := volume.addHaar_closedBall_ae_eq_ball_of_ne_zero (0 : E) rmid hrmid_pos.ne'
      filter_upwards [hae] with x hx hmem
      exact hmem.2 (hx.mp hmem.1)
    filter_upwards [ih, hsphere] with x hxk hxsp
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union, openAnnulus,
      mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
      not_le] at hxk ⊢
    rw [hxk]
    have hexp1 : -(((k + 1 + 1 : ℕ) : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hle1 : (2 : ℝ) ^ (-((k + 1 + 1 : ℕ) : ℤ)) < rmid :=
      zpow_lt_zpow_right₀ one_lt_two (by push_cast; omega)
    have hle2 : rmid ≤ (2 : ℝ) ^ (-(a : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by push_cast; omega)
    have hneq : ‖x‖ ≠ rmid := fun heq ↦ hxsp (by simp [heq])
    rw [hexp1]
    change ((2 : ℝ) ^ (-((k + 1 + 1 : ℕ) : ℤ)) < ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ∨
        (‖x‖ < (2 : ℝ) ^ (-(a : ℤ)) ∧ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖x‖) ↔
      ‖x‖ < (2 : ℝ) ^ (-(a : ℤ)) ∧ (2 : ℝ) ^ (-((k + 1 + 1 : ℕ) : ℤ)) < ‖x‖
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h2.trans_le hle2, h1⟩
      · exact ⟨h1, hle1.trans h2⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · exact Or.inl ⟨h2, hlt⟩
      · exact Or.inr ⟨h1, hgt⟩

private lemma dotBV_coeFn_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {ι : Type*} (s : Finset ι) (f : ι → DotBV μ) :
    ((∑ i ∈ s, f i : DotBV μ) : E → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : E → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (DotBV.coeFn_zero (μ := μ)).trans (.of_forall fun _ ↦ by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [DotBV.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma dyadicAnnulusElement_sum_ae {N : ℕ} [NeZero N] (s : Finset ℕ) :
    ((∑ i ∈ s, dyadicAnnulusElement N i : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s,
        (openAnnulus N i).indicator (fun _ ↦ (2 : ℝ) ^ (((N : ℤ) - 1) * (i : ℤ))) x := by
  have hall : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), ∀ i ∈ s,
      (dyadicAnnulusElement N i : EuclideanSpace ℝ (Fin N) → ℝ) x =
        (openAnnulus N i).indicator (fun _ ↦ (2 : ℝ) ^ (((N : ℤ) - 1) * (i : ℤ))) x :=
    (ae_ball_iff (Finset.countable_toSet s)).2 fun i _ ↦ dyadicAnnulusElement_ae_eq_openAnnulus i
  filter_upwards [dotBV_coeFn_sum s (dyadicAnnulusElement N), hall] with x hx1 hx2
  rw [hx1]
  exact Finset.sum_congr rfl hx2

private lemma ici_c1_partition {c : ℕ → ℝ} (hc_mono : StrictMono c) (n : ℕ) :
    Ici (c 1) = (⋃ k ∈ Finset.Icc 1 n, Ico (c k) (c (k + 1))) ∪ Ici (c (n + 1)) := by
  ext t
  simp only [mem_Ici, mem_union, mem_iUnion, Finset.mem_Icc, mem_Ico, exists_prop]
  constructor
  · intro ht1
    by_cases htop : c (n + 1) ≤ t
    · exact Or.inr htop
    · push Not at htop
      refine Or.inl ?_
      induction n with
      | zero => exact (ht1.not_gt htop).elim
      | succ m ih =>
        by_cases hm1 : c (m + 1) ≤ t
        · exact ⟨m + 1, ⟨by omega, le_rfl⟩, hm1, htop⟩
        · push Not at hm1
          obtain ⟨k, ⟨hk1, hkm⟩, hkt⟩ := ih hm1
          exact ⟨k, ⟨hk1, by omega⟩, hkt⟩
  · rintro (⟨k, ⟨hk1, _⟩, hkt, _⟩ | htop)
    · exact (hc_mono.monotone hk1).trans hkt
    · exact (hc_mono.monotone (by omega : 1 ≤ n + 1)).trans htop

/-- **Exact $\dot{BV}$ norm of `counterexampleSeq N n` (`BV.tex`, Section 3).**
Because the adjacent dyadic annuli $2^{-i} < \|x\| \le 2^{-(i-1)}$ share boundary spheres
$\|x\| = 2^{-i}$ across which the jumps of $v_i$ and $v_{i+1}$ partially cancel, the exact
$\dot{BV}$ norm of the Cesàro average $u_n = \frac{1}{n+1}\sum_{i=1}^{n+1} v_i$ is
$\frac{(n+1)2^{N-1} - n + 1}{(n+1)(2^{N-1} + 1)}\|\phi\|_{\dot{BV}}$ (which equals
$\|\phi\|_{\dot{BV}}$ at $n = 0$ and is strictly smaller for $n \ge 1$). -/
theorem norm_counterexampleSeq {N : ℕ} [NeZero N] (hN : 2 ≤ N) (n : ℕ) :
    ‖counterexampleSeq N n‖ =
      (((n + 1 : ℝ) * (2 : ℝ) ^ (N - 1) - n + 1) /
        ((n + 1 : ℝ) * ((2 : ℝ) ^ (N - 1) + 1))) * ‖φDotBV N‖ := by
  let E := EuclideanSpace ℝ (Fin N)
  let ω : ℝ≥0∞ := (volume : Measure E) (ball (0 : E) 1)
  have hper_ann {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
      perimeter (volume : Measure E) ⊤ (ball (0 : E) R \ closedBall 0 r) =
        (N : ℝ≥0∞) * ENNReal.ofReal (R ^ (N - 1) + r ^ (N - 1)) * ω := by
    rw [perimeter_ball_sdiff_closedBall hr hrR, perimeter_ball (hr.trans hrR),
      perimeter_closedBall hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_add (pow_nonneg (hr.trans hrR).le _) (pow_nonneg hr.le _)]
    ring
  have hφ_tv : totalVariationOn (volume : Measure E) ⊤ (annulusIndicator N) =
      (N : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (N - 1) + 1) * ω := by
    have hae : annulusIndicator N =ᵐ[volume] (ball (0 : E) 2 \ closedBall 0 1).indicator 1 := by
      have hae_ball := volume.addHaar_closedBall_ae_eq_ball_of_ne_zero (0 : E) 2 two_ne_zero
      filter_upwards [hae_ball] with x hx
      have hx2 : x ∈ closedBall (0 : E) 2 ↔ x ∈ ball (0 : E) 2 := hx
      by_cases h1 : x ∈ closedBall (0 : E) 1 <;> by_cases h2 : x ∈ closedBall (0 : E) 2
      · simp [annulusIndicator_def, annulus_eq_sdiff, h1, h2, hx2.1 h2]
      · simp [annulusIndicator_def, annulus_eq_sdiff, h1, h2, mt hx2.2 h2]
      · simp [annulusIndicator_def, annulus_eq_sdiff, h1, h2, hx2.1 h2]
      · simp [annulusIndicator_def, annulus_eq_sdiff, h1, h2, mt hx2.2 h2]
    rw [totalVariationOn_congr_ae (ae_restrict_of_ae hae), ← perimeter_def,
      hper_ann zero_lt_one one_lt_two, one_pow]
  let c : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ (((N : ℤ) - 1) * (i : ℤ))
  have hc_eq (i : ℕ) : c i = ((2 : ℝ) ^ (i : ℤ)) ^ (N - 1) := by
    have hN1 : 1 ≤ N := by omega
    dsimp only [c]
    rw [← zpow_natCast ((2 : ℝ) ^ (i : ℤ)), ← zpow_mul, Nat.cast_sub hN1]
    congr 1; push_cast; ring
  have hc_pos (i : ℕ) : 0 < c i := zpow_pos (two_pos (α := ℝ)) _
  have hc_mono : StrictMono c := fun i j hij ↦ by
    dsimp only [c]
    exact zpow_lt_zpow_right₀ one_lt_two (mul_lt_mul_of_pos_left (by exact_mod_cast hij) (by omega))
  let S : E → ℝ := fun x ↦
    ∑ i ∈ Finset.Icc 1 (n + 1), (openAnnulus N i).indicator (fun _ ↦ c i) x
  have hS_nonneg (x : E) : 0 ≤ S x :=
    Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ (hc_pos i).le) x
  have hS_loc : LocallyIntegrable S volume := by
    have hterm (i : ℕ) : LocallyIntegrable ((openAnnulus N i).indicator (fun _ ↦ c i)) volume := by
      have hm : MeasurableSet (openAnnulus N i) :=
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).measurableSet
      have hfin : volume (openAnnulus N i) ≠ ∞ :=
        ((measure_mono fun y (hy : y ∈ openAnnulus N i) ↦ by
          simp only [Metric.mem_ball, dist_zero_right]; exact hy.2).trans_lt
          (measure_ball_lt_top (x := (0 : E)))).ne
      exact ((integrableOn_const (hs := hfin)).integrable_indicator hm).locallyIntegrable
    dsimp only [S]
    induction (Finset.Icc 1 (n + 1)) using Finset.induction_on with
    | empty => simpa using locallyIntegrable_zero
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  have hS_level {t : ℝ} (ht : 0 < t) :
      {x : E | t < S x} =
        ⋃ i ∈ (Finset.Icc 1 (n + 1)).filter (fun i ↦ t < c i), openAnnulus N i := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, exists_prop, S]
    by_cases hex : ∃ i ∈ Finset.Icc 1 (n + 1), x ∈ openAnnulus N i
    · rcases hex with ⟨i₀, hi₀, hx₀⟩
      have hsum :
          ∑ i ∈ Finset.Icc 1 (n + 1), (openAnnulus N i).indicator (fun _ ↦ c i) x = c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [hx₀]
        · intro j _ hji
          have hnot : x ∉ openAnnulus N j :=
            Set.disjoint_left.1 (openAnnulus_pairwise_disjoint N hji.symm) hx₀
          simp [hnot]
        · intro hmem; exact (hmem hi₀).elim
      rw [hsum]
      refine ⟨fun htc ↦ ⟨i₀, ⟨hi₀, htc⟩, hx₀⟩, fun ⟨i, ⟨_, htc⟩, hxi⟩ ↦ ?_⟩
      rcases eq_or_ne i i₀ with rfl | hne
      · exact htc
      · exact (Set.disjoint_left.1 (openAnnulus_pairwise_disjoint N hne) hxi hx₀).elim
    · push Not at hex
      have hsum : ∑ i ∈ Finset.Icc 1 (n + 1), (openAnnulus N i).indicator (fun _ ↦ c i) x = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hex i hi]
      rw [hsum]
      exact ⟨fun ht0 ↦ (ht.not_ge ht0.le).elim, fun ⟨i, ⟨hi, _⟩, hxi⟩ ↦ (hex i hi hxi).elim⟩
  have hIoo : ∫⁻ t in Ioo (0 : ℝ) (c 1), perimeter (volume : Measure E) ⊤ {x | t < S x} =
      (N : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (N - 1) +
        ((2 : ℝ) ^ (-((n : ℕ) : ℤ))) ^ (N - 1)) * ω := by
    have hcongr : ∀ t ∈ Ioo (0 : ℝ) (c 1),
        perimeter (volume : Measure E) ⊤ {x | t < S x} =
          (N : ℝ≥0∞) * ENNReal.ofReal (1 + ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ (N - 1)) * ω := by
      intro t ⟨ht0, htc1⟩
      have hfilt : (Finset.Icc 1 (n + 1)).filter (fun i ↦ t < c i) = Finset.Icc 1 (n + 1) :=
        Finset.filter_true_of_mem fun i hi ↦
          htc1.trans_le (hc_mono.monotone (Finset.mem_Icc.1 hi).1)
      rw [hS_level ht0, hfilt]
      have hae := iUnion_openAnnulus_ae_eq (N := N) 0 n (Nat.zero_le n)
      simp only [zero_add, Nat.cast_zero, neg_zero, zpow_zero] at hae
      rw [perimeter_congr_ae (ae_restrict_of_ae hae),
        hper_ann (zpow_pos two_pos _) (zpow_lt_one_of_neg₀ one_lt_two (by norm_cast; omega)),
        one_pow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo,
      sub_zero]
    have hc1 : c 1 = (2 : ℝ) ^ (N - 1) := by rw [hc_eq 1]; simp
    rw [hc1, mul_right_comm _ ω, mul_assoc (N : ℝ≥0∞),
      ← ENNReal.ofReal_mul (add_nonneg zero_le_one (pow_nonneg (zpow_nonneg two_pos.le _) _))]
    have hmul : (1 + ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ (N - 1)) * (2 : ℝ) ^ (N - 1) =
        (2 : ℝ) ^ (N - 1) + ((2 : ℝ) ^ (-((n : ℕ) : ℤ))) ^ (N - 1) := by
      rw [add_mul, one_mul, ← mul_pow, ← zpow_add_one₀ two_ne_zero]
      congr 3; push_cast; ring
    rw [congrArg ENNReal.ofReal hmul]
  let g : ℕ → ℝ := fun m ↦ ((2 : ℝ) ^ (-((n - m : ℕ) : ℤ))) ^ (N - 1)
  have hIco (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      ∫⁻ t in Ico (c k) (c (k + 1)), perimeter (volume : Measure E) ⊤ {x | t < S x} =
        (N : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (N - 1) - 1) + (g k - g (k - 1))) * ω := by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
    have hcongr : ∀ t ∈ Ico (c k) (c (k + 1)),
        perimeter (volume : Measure E) ⊤ {x | t < S x} =
          (N : ℝ≥0∞) * ENNReal.ofReal
            (((2 : ℝ) ^ (-(k : ℤ))) ^ (N - 1) + ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ (N - 1)) *
              ω := by
      intro t ⟨hckt, htck1⟩
      have ht0 : 0 < t := (hc_pos k).trans_le hckt
      have hfilt : (Finset.Icc 1 (n + 1)).filter (fun i ↦ t < c i) =
          Finset.Icc (k + 1) (n + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨_, hin⟩, hti⟩ ↦ ⟨?_, hin⟩, fun ⟨hki, hin⟩ ↦ ⟨⟨by omega, hin⟩, ?_⟩⟩
        · by_contra hik
          exact ((hc_mono.monotone (by omega : i ≤ k)).trans hckt).not_gt hti
        · exact htck1.trans_le (hc_mono.monotone hki)
      rw [hS_level ht0, hfilt,
        perimeter_congr_ae (ae_restrict_of_ae (iUnion_openAnnulus_ae_eq k n hkn)),
        hper_ann (zpow_pos two_pos _) (zpow_lt_zpow_right₀ one_lt_two (by push_cast; omega))]
    rw [setLIntegral_congr_fun measurableSet_Ico hcongr, setLIntegral_const, Real.volume_Ico,
      mul_right_comm _ ω, mul_assoc (N : ℝ≥0∞),
      ← ENNReal.ofReal_mul (add_nonneg (pow_nonneg (zpow_nonneg two_pos.le _) _)
        (pow_nonneg (zpow_nonneg two_pos.le _) _))]
    congr 2
    have h1 : ((2 : ℝ) ^ (-(k : ℤ))) ^ (N - 1) * (c (k + 1) - c k) = (2 : ℝ) ^ (N - 1) - 1 := by
      rw [hc_eq (k + 1), hc_eq k, mul_sub, ← mul_pow, ← mul_pow, ← zpow_add₀ two_ne_zero,
        ← zpow_add₀ two_ne_zero, show -(k : ℤ) + ((k + 1 : ℕ) : ℤ) = 1 by push_cast; ring,
        neg_add_cancel, zpow_one, zpow_zero, one_pow]
    have h2 : ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ (N - 1) * (c (k + 1) - c k) =
        g k - g (k - 1) := by
      dsimp only [g]
      rw [hc_eq (k + 1), hc_eq k, mul_sub, ← mul_pow, ← mul_pow, ← zpow_add₀ two_ne_zero,
        ← zpow_add₀ two_ne_zero]
      congr 1
      · congr 2; omega
      · congr 2; omega
    rw [add_mul, h1, h2]
  have hS_tv : totalVariationOn (volume : Measure E) ⊤ S =
      (N : ℝ≥0∞) * ENNReal.ofReal ((n + 1 : ℝ) * (2 : ℝ) ^ (N - 1) - n + 1) * ω := by
    rw [totalVariationOn_eq_lintegral_perimeter (hS_loc.locallyIntegrableOn _),
      ← lintegral_add_compl (μ := volume)
        (fun t : ℝ ↦ perimeter (volume : Measure E) ⊤ {x | t < S x})
        (measurableSet_Ioi (a := (0 : ℝ)))]
    have hnonpos : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, perimeter (volume : Measure E) ⊤ {x | t < S x} = 0 := by
      have hae : (Ioi (0 : ℝ))ᶜ =ᵐ[volume] Iio (0 : ℝ) := by
        rw [compl_Ioi]
        exact Iio_ae_eq_Iic.symm
      rw [Measure.restrict_congr_set hae,
        setLIntegral_congr_fun measurableSet_Iio fun t (ht : t < 0) ↦ ?_, lintegral_zero]
      have huniv : {x : E | t < S x} = univ :=
        eq_univ_of_forall fun x ↦ ht.trans_le (hS_nonneg x)
      rw [huniv, perimeter_univ]
    have hsplit1 : Ioi (0 : ℝ) = Ioo 0 (c 1) ∪ Ici (c 1) := by
      ext t
      simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      refine ⟨fun ht ↦ (lt_or_ge t (c 1)).imp (fun h ↦ ⟨ht, h⟩) id, ?_⟩
      rintro (⟨h, _⟩ | h)
      · exact h
      · exact (hc_pos 1).trans_le h
    have hdisj1 : Disjoint (Ioo (0 : ℝ) (c 1)) (Ici (c 1)) :=
      disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2
    have hdisj2 : Disjoint (⋃ k ∈ Finset.Icc 1 n, Ico (c k) (c (k + 1))) (Ici (c (n + 1))) := by
      rw [disjoint_left]
      intro t ht1 ht2
      rcases mem_iUnion₂.1 ht1 with ⟨k, hk, hkt⟩
      have hle : c (k + 1) ≤ c (n + 1) :=
        hc_mono.monotone (by have := (Finset.mem_Icc.1 hk).2; omega)
      exact hkt.2.not_ge (hle.trans ht2)
    have htop_zero :
        ∫⁻ t in Ici (c (n + 1)), perimeter (volume : Measure E) ⊤ {x | t < S x} = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ici fun t (ht : c (n + 1) ≤ t) ↦ ?_, lintegral_zero]
      have hfilt : (Finset.Icc 1 (n + 1)).filter (fun i ↦ t < c i) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i hi ↦
          not_lt.2 ((hc_mono.monotone (Finset.mem_Icc.1 hi).2).trans ht)
      rw [hS_level ((hc_pos (n + 1)).trans_le ht), hfilt]
      simp [perimeter_empty]
    have hpw : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint fun k : ℕ ↦ Ico (c k) (c (k + 1)) := by
      intro i _ j _ hij
      change Disjoint (Ico (c i) (c (i + 1))) (Ico (c j) (c (j + 1)))
      rw [disjoint_left]
      intro t hti htj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hti.2.not_ge ((hc_mono.monotone (by omega : i + 1 ≤ j)).trans htj.1)
      · exact htj.2.not_ge ((hc_mono.monotone (by omega : j + 1 ≤ i)).trans hti.1)
    rw [hnonpos, add_zero, hsplit1, lintegral_union measurableSet_Ici hdisj1,
      ici_c1_partition hc_mono n, lintegral_union measurableSet_Ici hdisj2, htop_zero, add_zero,
      lintegral_biUnion_finset hpw (fun _ _ ↦ measurableSet_Ico), hIoo, Finset.sum_congr rfl hIco]
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n,
        (N : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (N - 1) - 1) + (g k - g (k - 1))) * ω =
        (N : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) * ((2 : ℝ) ^ (N - 1) - 1) +
          (1 - ((2 : ℝ) ^ (-((n : ℕ) : ℤ))) ^ (N - 1))) * ω := by
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := one_le_pow₀ one_le_two
      have hg_mono : Monotone g := fun i j hij ↦ by
        dsimp only [g]
        exact pow_le_pow_left₀ (zpow_nonneg two_pos.le _)
          (zpow_le_zpow_right₀ one_le_two (by omega)) _
      have hterm_nonneg (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
          0 ≤ ((2 : ℝ) ^ (N - 1) - 1) + (g k - g (k - 1)) :=
        add_nonneg (sub_nonneg.2 h2ge) (sub_nonneg.2 (hg_mono (Nat.sub_le k 1)))
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg hterm_nonneg]
      congr 2
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      congr 1
      have himg : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, hn⟩; exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩; omega
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      have htele : ∑ m ∈ Finset.range n, (g (m + 1) - g m) = g n - g 0 :=
        Finset.sum_range_sub g n
      simpa [g] using htele
    rw [hsum_eq, ← add_mul, ← mul_add, ← ENNReal.ofReal_add (by positivity)
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := one_le_pow₀ one_le_two
          have : ((2 : ℝ) ^ (-((n : ℕ) : ℤ))) ^ (N - 1) ≤ 1 :=
            pow_le_one₀ (zpow_nonneg two_pos.le _)
              (zpow_le_one_of_nonpos₀ one_le_two (by norm_cast; omega))
          nlinarith)]
    congr 3
    ring
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by
    simpa using pow_le_pow_right₀ one_le_two (by omega : 1 ≤ N - 1)
  have hnum_pos : 0 < (n + 1 : ℝ) * (2 : ℝ) ^ (N - 1) - n + 1 := by nlinarith
  have hden1_pos : 0 < (2 : ℝ) ^ (N - 1) + 1 := by positivity
  have hden_ne : (n + 1 : ℝ) * ((2 : ℝ) ^ (N - 1) + 1) ≠ 0 := by positivity
  dsimp only [φDotBV]
  rw [counterexampleSeq, norm_smul, Real.norm_of_nonneg (by positivity), DotBV.norm_def,
    DotBV.norm_def,
    totalVariationOn_congr_ae
      (ae_restrict_of_ae (dyadicAnnulusElement_sum_ae (N := N) (Finset.Icc 1 (n + 1)))),
    hS_tv, DotBV.totalVariationOn_ofFunction, hφ_tv,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hnum_pos.le,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hden1_pos.le]
  field_simp [hden_ne]

/-- Every Cesàro average `counterexampleSeq N n` is bounded in $\dot{BV}(\mathbb{R}^N)$ by
`‖φDotBV N‖`. -/
theorem norm_counterexampleSeq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (n : ℕ) :
    ‖counterexampleSeq N n‖ ≤ ‖φDotBV N‖ := by
  rw [norm_counterexampleSeq hN n]
  have hden : 0 < (n + 1 : ℝ) * ((2 : ℝ) ^ (N - 1) + 1) := by positivity
  have hratio : ((n + 1 : ℝ) * (2 : ℝ) ^ (N - 1) - n + 1) /
      ((n + 1 : ℝ) * ((2 : ℝ) ^ (N - 1) + 1)) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hratio

/-- Every Cesàro average `counterexampleSeq N n` has strictly positive $\dot{BV}$ norm. -/
theorem norm_counterexampleSeq_pos {N : ℕ} [NeZero N] (hN : 2 ≤ N) (n : ℕ) :
    0 < ‖counterexampleSeq N n‖ := by
  rw [norm_counterexampleSeq hN n]
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by
    simpa using pow_le_pow_right₀ one_le_two (by omega : 1 ≤ N - 1)
  have hnum : 0 < (n + 1 : ℝ) * (2 : ℝ) ^ (N - 1) - n + 1 := by nlinarith
  exact mul_pos (div_pos hnum (by positivity)) (norm_pos_iff.2 φDotBV_ne_zero)

/-- **Strong convergence in $L^{1^\ast}(\mathbb{R}^N)$ (`BV.tex`, eq. `(3.5)`).**
`counterexampleSeq N n` converges to `0` in $L^{1^\ast}(\mathbb{R}^N)$ as `n → ∞`. -/
theorem tendsto_eLpNorm_oneStar_counterexampleSeq {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Tendsto
      (fun n ↦ eLpNorm (counterexampleSeq N n : EuclideanSpace ℝ (Fin N) → ℝ)
        (dotBVSobolevExp N) volume)
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  let p : ℝ≥0∞ := dotBVSobolevExp N
  have hp0 : p ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hptop : p ≠ ∞ := dotBVSobolevExp_ne_top N
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let Cφ : ℝ≥0∞ := eLpNorm (φDotBV N : E → ℝ) p volume
  have hCφ_top : Cφ ≠ ∞ := by
    have hmem := DotBV.memLp_oneStar (μ := (volume : Measure E))
      (by rw [finrank_euclideanSpace_fin]; exact hN) (φDotBV N)
    rw [finrank_euclideanSpace_fin] at hmem
    exact hmem.eLpNorm_ne_top
  have h_elem (i : ℕ) : eLpNorm (dyadicAnnulusElement N i : E → ℝ) p volume = Cφ := by
    dsimp only [Cφ, p, dyadicAnnulusElement]
    have hae :=
      (DotBV.scaleShift (i : ℤ) 0 (φDotBV N)).locallyIntegrable.aestronglyMeasurable
    have haeφ := (φDotBV N).locallyIntegrable.aestronglyMeasurable
    rw [← eLorentzNorm_same_eq_eLpNorm hae (dotBVSobolevExp N),
      (scaleShift_isometry_dotBV_and_lorentz hN (i : ℤ) 0 (dotBVSobolevExp N) (φDotBV N)).2,
      eLorentzNorm_same_eq_eLpNorm haeφ (dotBVSobolevExp N)]
  have h_sum (n : ℕ) :
      eLpNorm ((∑ i ∈ Finset.Icc 1 (n + 1), dyadicAnnulusElement N i : DotBV volume) : E → ℝ)
        p volume ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p.toReal) * Cφ := by
    have hmeas : ∀ i ∈ Finset.Icc 1 (n + 1),
        AEStronglyMeasurable (dyadicAnnulusElement N i : E → ℝ) volume := fun i _ ↦
      (dyadicAnnulusElement N i).locallyIntegrable.aestronglyMeasurable
    have h_term_rpow (i : ℕ) (hi : i ∈ Finset.Icc 1 (n + 1)) :
        eLpNorm (dyadicAnnulusElement N i : E → ℝ) p volume ^ p.toReal =
          ∫⁻ x : E, ‖(dyadicAnnulusElement N i : E → ℝ) x‖ₑ ^ p.toReal ∂volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hmeas i hi),
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hlint_sum : ∀ (s : Finset ℕ) (f : ℕ → E → ℝ≥0∞),
        (∀ i ∈ s, AEMeasurable (f i) volume) →
        ∫⁻ x, ∑ i ∈ s, f i x ∂volume = ∑ i ∈ s, ∫⁻ x, f i x ∂volume := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro f hf
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
          ih f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    have hpow_sum :
        eLpNorm ((∑ i ∈ Finset.Icc 1 (n + 1), dyadicAnnulusElement N i : DotBV volume) : E → ℝ)
          p volume ^ p.toReal =
          ∑ i ∈ Finset.Icc 1 (n + 1),
            eLpNorm (dyadicAnnulusElement N i : E → ℝ) p volume ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
          ((∑ i ∈ Finset.Icc 1 (n + 1),
            dyadicAnnulusElement N i).locallyIntegrable.aestronglyMeasurable),
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        Finset.sum_congr rfl h_term_rpow,
        ← hlint_sum _ _ fun i hi ↦ ((hmeas i hi).eNorm.pow_const p.toReal)]
      refine lintegral_congr_ae ?_
      have hall : ∀ᵐ x ∂(volume : Measure E), ∀ i ∈ Finset.Icc 1 (n + 1),
          (dyadicAnnulusElement N i : E → ℝ) x =
            (openAnnulus N i).indicator (fun _ ↦ (2 : ℝ) ^ (((N : ℤ) - 1) * (i : ℤ))) x :=
        (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ ↦
          dyadicAnnulusElement_ae_eq_openAnnulus i
      filter_upwards [dyadicAnnulusElement_sum_ae (N := N) (Finset.Icc 1 (n + 1)), hall]
        with x hxsum hxi
      rw [hxsum]
      by_cases hex : ∃ i₀ ∈ Finset.Icc 1 (n + 1), x ∈ openAnnulus N i₀
      · rcases hex with ⟨i₀, hi₀, hx₀⟩
        have h1 : ∑ i ∈ Finset.Icc 1 (n + 1),
            (openAnnulus N i).indicator (fun _ ↦ (2 : ℝ) ^ (((N : ℤ) - 1) * (i : ℤ))) x =
            (2 : ℝ) ^ (((N : ℤ) - 1) * (i₀ : ℤ)) := by
          rw [Finset.sum_eq_single i₀]
          · simp [hx₀]
          · intro j _ hji
            simp [Set.disjoint_left.1 (openAnnulus_pairwise_disjoint N hji.symm) hx₀]
          · intro hmem; exact (hmem hi₀).elim
        have h2 : ∑ i ∈ Finset.Icc 1 (n + 1), ‖(dyadicAnnulusElement N i : E → ℝ) x‖ₑ ^ p.toReal =
            ‖(2 : ℝ) ^ (((N : ℤ) - 1) * (i₀ : ℤ))‖ₑ ^ p.toReal := by
          rw [Finset.sum_eq_single i₀]
          · rw [hxi i₀ hi₀]; simp [hx₀]
          · intro j hj hji
            rw [hxi j hj]
            simp [Set.disjoint_left.1 (openAnnulus_pairwise_disjoint N hji.symm) hx₀,
              ENNReal.zero_rpow_of_pos hp_pos]
          · intro hmem; exact (hmem hi₀).elim
        rw [h1, h2]
      · push Not at hex
        have h1 : ∑ i ∈ Finset.Icc 1 (n + 1),
            (openAnnulus N i).indicator (fun _ ↦ (2 : ℝ) ^ (((N : ℤ) - 1) * (i : ℤ))) x = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hex i hi]
        have h2 :
            ∑ i ∈ Finset.Icc 1 (n + 1), ‖(dyadicAnnulusElement N i : E → ℝ) x‖ₑ ^ p.toReal = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hxi i hi]; simp [hex i hi, ENNReal.zero_rpow_of_pos hp_pos]
        rw [h1, h2, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
    simp_rw [h_elem] at hpow_sum
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hpow_sum
    have hrpow := ENNReal.rpow_le_rpow hpow_sum.le (inv_nonneg.2 hp_pos.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp_pos.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one, ← one_div] at hrpow
  have h_bound (n : ℕ) :
      eLpNorm (counterexampleSeq N n : E → ℝ) p volume ≤
        ENNReal.ofReal ((n + 1 : ℝ) ^ (-(1 / (N : ℝ)))) * Cφ := by
    dsimp only [counterexampleSeq]
    rw [eLpNorm_congr_ae (DotBV.coeFn_smul ((n + 1 : ℝ)⁻¹)
      (∑ i ∈ Finset.Icc 1 (n + 1), dyadicAnnulusElement N i)),
      eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < n + 1))]
    refine (mul_le_mul_right (h_sum n) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_natCast (n + 1), Nat.cast_add_one,
      ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity))]
    congr 2
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hexp : -1 + 1 / p.toReal = -(1 / (N : ℝ)) := by
      dsimp only [p]
      rw [toReal_dotBVSobolevExp]
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hN1 : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      field_simp [hN0, hN1]; ring
    conv_lhs => lhs; rw [← Real.rpow_neg_one ((n : ℝ) + 1)]
    rw [← Real.rpow_add hpos, hexp]
  have ht_real : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / (N : ℝ)))) atTop (𝓝 0) := by
    have hposN : 0 < 1 / (N : ℝ) := one_div_pos.2 (by positivity)
    exact (tendsto_rpow_neg_atTop hposN).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ (-(1 / (N : ℝ)))) * Cφ)
      atTop (𝓝 0) := by
    simpa [ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ht_real) (Or.inr hCφ_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_enn
    (fun _ ↦ zero_le) h_bound

/-- **Dual pairing lower bound against `‖x‖⁻¹ ∈ L^{N, ∞}(ℝ^N)` (`BV.tex`, eq. `(3.8)`).** -/
theorem lintegral_counterexampleSeq_div_norm_ge {N : ℕ} [NeZero N] (n : ℕ) :
    ENNReal.ofReal (1 / 2) *
        volume {y : EuclideanSpace ℝ (Fin N) | 1 < ‖y‖ ∧ ‖y‖ ≤ 2} ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin N),
        ENNReal.ofReal ((counterexampleSeq N n : EuclideanSpace ℝ (Fin N) → ℝ) x * ‖x‖⁻¹)
          ∂volume := by
  let E := EuclideanSpace ℝ (Fin N)
  have hsingle (i : ℕ) :
      ∫⁻ x : E, ENNReal.ofReal (dotBVScaleShiftFun N (i : ℤ) 0 (annulusIndicator N) x * ‖x‖⁻¹)
          ∂volume =
        ∫⁻ y : E, ENNReal.ofReal (annulusIndicator N y * ‖y‖⁻¹) ∂volume := by
    let r : ℝ := (2 : ℝ) ^ (i : ℤ)
    have hr : 0 < r := zpow_pos (two_pos (α := ℝ)) _
    let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
    have he_map : Measure.map e volume = ENNReal.ofReal (|r ^ N|⁻¹) • (volume : Measure E) := by
      have h := Measure.map_addHaar_smul (volume : Measure E) hr.ne'
      rw [finrank_euclideanSpace_fin, abs_inv] at h
      exact h
    have hae : (fun x : E ↦
          ENNReal.ofReal (dotBVScaleShiftFun N (i : ℤ) 0 (annulusIndicator N) x * ‖x‖⁻¹)) =ᵐ[volume]
        fun x : E ↦ ENNReal.ofReal (r ^ N) *
          ENNReal.ofReal (annulusIndicator N (e x) * ‖e x‖⁻¹) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E))] with x (hx0 : x ≠ 0)
      have hex : e x = r • x := rfl
      rw [hex, dotBVScaleShiftFun_apply, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have hnorm_inv : (r * ‖x‖)⁻¹ = r⁻¹ * ‖x‖⁻¹ := by rw [mul_inv_rev, mul_comm ‖x‖⁻¹ r⁻¹]
      have hpow : (2 : ℝ) ^ (((N : ℤ) - 1) * (i : ℤ)) = r ^ N * r⁻¹ := by
        dsimp only [r]
        rw [← zpow_natCast ((2 : ℝ) ^ (i : ℤ)), ← zpow_mul, ← zpow_neg, ← zpow_add₀ two_ne_zero]
        congr 1; ring
      rw [hnorm_inv, hpow, ← ENNReal.ofReal_mul (pow_nonneg hr.le N)]
      congr 1; ring
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_map_equiv (fun y : E ↦ ENNReal.ofReal (annulusIndicator N y * ‖y‖⁻¹)) e,
      he_map, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, abs_of_pos (pow_pos hr N),
      ← ENNReal.ofReal_mul (pow_nonneg hr.le N), mul_inv_cancel₀ (pow_ne_zero N hr.ne'),
      ENNReal.ofReal_one, one_mul]
  have hae_u : (fun x : E ↦
        ENNReal.ofReal ((counterexampleSeq N n : E → ℝ) x * ‖x‖⁻¹)) =ᵐ[volume]
      fun x : E ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹) *
        ∑ i ∈ Finset.Icc 1 (n + 1),
          ENNReal.ofReal (dotBVScaleShiftFun N (i : ℤ) 0 (annulusIndicator N) x * ‖x‖⁻¹) := by
    have h1 := DotBV.coeFn_smul (μ := (volume : Measure E)) ((n + 1 : ℝ)⁻¹)
      (∑ i ∈ Finset.Icc 1 (n + 1), dyadicAnnulusElement N i)
    have h2 : ((∑ i ∈ Finset.Icc 1 (n + 1), dyadicAnnulusElement N i : DotBV volume) : E → ℝ)
        =ᵐ[volume]
        fun x ↦ ∑ i ∈ Finset.Icc 1 (n + 1),
          dotBVScaleShiftFun N (i : ℤ) 0 (annulusIndicator N) x := by
      have hall : ∀ᵐ x ∂(volume : Measure E), ∀ i ∈ Finset.Icc 1 (n + 1),
          (dyadicAnnulusElement N i : E → ℝ) x =
            dotBVScaleShiftFun N (i : ℤ) 0 (annulusIndicator N) x := by
        refine (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ ↦ ?_
        have h := (DotBV.scaleShift_apply_ae (μ := (volume : Measure E)) (i : ℤ) 0 (φDotBV N)).trans
          (dotBVScaleShiftFun_congr_ae (μ := (volume : Measure E)) (i : ℤ) 0
            (DotBV.coeFn_ofFunction (annulusIndicator N) (memDotBV_annulusIndicator N)))
        rwa [finrank_euclideanSpace_fin] at h
      filter_upwards [dotBV_coeFn_sum (Finset.Icc 1 (n + 1)) (dyadicAnnulusElement N), hall]
        with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl hx2
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [counterexampleSeq]
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, mul_assoc,
      ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)), Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
        simp only [dotBVScaleShiftFun_apply, annulusIndicator_def]
        exact mul_nonneg (mul_nonneg (zpow_nonneg two_pos.le _)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (inv_nonneg.2 (norm_nonneg x))]
  have hmeas_i (i : ℕ) : Measurable fun x : E ↦
      ENNReal.ofReal (dotBVScaleShiftFun N (i : ℤ) 0 (annulusIndicator N) x * ‖x‖⁻¹) := by
    rw [dotBVScaleShiftFun_def]
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ measurable_norm.inv)
    exact measurable_const.mul ((measurable_const.indicator (measurableSet_annulus N)).comp
      ((measurable_const_smul ((2 : ℝ) ^ (i : ℤ))).comp (measurable_id.sub measurable_const)))
  rw [lintegral_congr_ae hae_u, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun i _ ↦ hmeas_i i]
  simp_rw [hsingle]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)),
    Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  calc ENNReal.ofReal (1 / 2) * volume {y : E | 1 < ‖y‖ ∧ ‖y‖ ≤ 2}
      = ∫⁻ y : E, {y : E | 1 < ‖y‖ ∧ ‖y‖ ≤ 2}.indicator
          (fun _ ↦ ENNReal.ofReal (1 / 2)) y ∂volume := by
        rw [lintegral_indicator (measurableSet_annulus N), setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y : E, ENNReal.ofReal (annulusIndicator N y * ‖y‖⁻¹) ∂volume := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ {y : E | 1 < ‖y‖ ∧ ‖y‖ ≤ 2}
        · rw [indicator_of_mem hy, annulusIndicator_def, indicator_of_mem hy, Pi.one_apply, one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [one_div]
          exact inv_anti₀ (zero_lt_one.trans hy.1) hy.2
        · simp [hy, annulusIndicator_def]

private lemma lintegral_enorm_mul_le_eLorentzNorm_one_mul_top {α : Type*} [MeasureSpace α]
    {f g : α → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {p p' : ℝ≥0∞} (hp0 : p ≠ 0) (hp'0 : p' ≠ 0)
    (hconj : (p⁻¹).toReal + (p'⁻¹).toReal = 1)
    (hC : eLorentzNorm g p' ∞ volume ≠ ∞) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂volume ≤ eLorentzNorm f p 1 volume * eLorentzNorm g p' ∞ volume := by
  refine (lintegral_enorm_mul_le_lintegral_decreasingRearrangement_mul hf hg).trans ?_
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 one_ne_zero ENNReal.one_ne_top volume,
    inv_one, ENNReal.toReal_one, ENNReal.rpow_one,
    ← lintegral_mul_const' _ _ hC]
  refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hs_cancel : ENNReal.ofReal s ^ (p⁻¹).toReal * ENNReal.ofReal s ^ (p'⁻¹).toReal *
      (ENNReal.ofReal s)⁻¹ = 1 := by
    rw [← ENNReal.rpow_add _ _ hs0 ENNReal.ofReal_ne_top, hconj, ENNReal.rpow_one,
      ENNReal.mul_inv_cancel hs0 ENNReal.ofReal_ne_top]
  have hrearr_eq :
      (volume : Measure α).decreasingRearrangement (‖f ·‖ₑ) s *
        (volume : Measure α).decreasingRearrangement (‖g ·‖ₑ) s =
      ((ENNReal.ofReal s ^ (p⁻¹).toReal *
        (volume : Measure α).decreasingRearrangement (‖f ·‖ₑ) s) ^ (1 : ℝ) *
        (ENNReal.ofReal s)⁻¹) *
      (ENNReal.ofReal s ^ (p'⁻¹).toReal *
        (volume : Measure α).decreasingRearrangement (‖g ·‖ₑ) s) := by
    rw [ENNReal.rpow_one]
    calc (volume : Measure α).decreasingRearrangement (‖f ·‖ₑ) s *
          (volume : Measure α).decreasingRearrangement (‖g ·‖ₑ) s
        = (ENNReal.ofReal s ^ (p⁻¹).toReal * ENNReal.ofReal s ^ (p'⁻¹).toReal *
            (ENNReal.ofReal s)⁻¹) *
          ((volume : Measure α).decreasingRearrangement (‖f ·‖ₑ) s *
            (volume : Measure α).decreasingRearrangement (‖g ·‖ₑ) s) := by
          rw [hs_cancel, one_mul]
      _ = _ := by ring
  rw [hrearr_eq]
  refine mul_le_mul_right ?_ _
  rw [eLorentzNorm_top_right g hp'0 volume]
  exact le_iSup₂_of_le s hs le_rfl

/-- **Failure of $L^{1^\ast, 1}$ convergence (`BV.tex`, Section 3).** `counterexampleSeq N n`
does not converge to `0` in $L^{1^\ast, 1}(\mathbb{R}^N)$. -/
theorem not_tendsto_eLorentzNorm_one_counterexampleSeq {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ¬ Tendsto
      (fun n ↦ eLorentzNorm (counterexampleSeq N n : EuclideanSpace ℝ (Fin N) → ℝ)
        (dotBVSobolevExp N) 1 volume)
      atTop (𝓝 0) := by
  intro hlim
  let E := EuclideanSpace ℝ (Fin N)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * volume {y : E | 1 < ‖y‖ ∧ ‖y‖ ≤ 2}
  have hc₀_pos : 0 < c₀ := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    volume_annulus_pos.ne'
  let C_inv : ℝ≥0∞ := eLorentzNorm (fun x : E ↦ ‖x‖⁻¹) (N : ℝ≥0∞) ∞ volume
  have hC_top : C_inv ≠ ∞ := by
    have hm := memLorentz_inv_norm_top (V := E) (volume : Measure E)
    rw [finrank_euclideanSpace_fin, memLorentz_iff] at hm
    exact hm.2.ne
  have hconj : ((dotBVSobolevExp N)⁻¹).toReal + (((N : ℝ≥0∞))⁻¹).toReal = 1 := by
    have h := inv_dotBVSobolevExp_add_inv_eq_one hN
    have h1 : (dotBVSobolevExp N)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (dotBVSobolevExp_ne_zero hN)
    have h2 : ((N : ℝ≥0∞))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega))
    rw [← ENNReal.toReal_add h1 h2, h, ENNReal.toReal_one]
  have h_le (n : ℕ) :
      c₀ ≤ eLorentzNorm (counterexampleSeq N n : E → ℝ) (dotBVSobolevExp N) 1 volume * C_inv := by
    refine (lintegral_counterexampleSeq_div_norm_ge n).trans ?_
    refine (lintegral_mono fun x ↦ ?_).trans
      (lintegral_enorm_mul_le_eLorentzNorm_one_mul_top
        (counterexampleSeq N n).locallyIntegrable.aestronglyMeasurable
        measurable_norm.inv.aestronglyMeasurable
        (dotBVSobolevExp_ne_zero hN) (Nat.cast_ne_zero.2 (by omega)) hconj hC_top)
    rw [← eNorm_mul, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hmul_lim : Tendsto
      (fun n ↦ eLorentzNorm (counterexampleSeq N n : E → ℝ) (dotBVSobolevExp N) 1 volume * C_inv)
      atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hC_top)
  have h0_ge : c₀ ≤ 0 := ge_of_tendsto' hmul_lim h_le
  exact (hc₀_pos.trans_le h0_ge).false

/-- **$\mathcal{D}$-vanishing of `counterexampleSeq N` (`BV.tex`, Section 3).** Because
`counterexampleSeq N n → 0` strongly in $L^{1^\ast}(\mathbb{R}^N)$ and is bounded in
$\dot{BV}(\mathbb{R}^N)$, every rescaled-translated sequence `g[j_k, y_k] u_k` converges weakly to
`0` in $\dot{BV}(\mathbb{R}^N)$. -/
theorem isScaleShiftVanishing_counterexampleSeq {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    IsScaleShiftVanishing N (counterexampleSeq N) := by
  rw [isScaleShiftVanishing_iff]
  intro j y
  let E := EuclideanSpace ℝ (Fin N)
  refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_)
    ⟨‖φDotBV N‖, .of_forall fun k ↦ by
      rw [(DotBV.scaleShift (j k) (y k)).norm_map]; exact norm_counterexampleSeq_le hN k⟩
  let p : ℝ≥0∞ := dotBVSobolevExp N
  have hp0 : p ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hptop : p ≠ ∞ := dotBVSobolevExp_ne_top N
  have hp1 : 1 ≤ p := one_le_dotBVSobolevExp hN
  have hexp_nonneg : 0 ≤ 1 - 1 / p.toReal := by
    rw [sub_nonneg, div_le_one (ENNReal.toReal_pos hp0 hptop)]
    simpa using ENNReal.toReal_mono hptop hp1
  have hpow_top : ((volume.restrict K) univ) ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp_nonneg
      (by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top.ne)
  have hlp_lim : Tendsto
      (fun k ↦ eLpNorm (DotBV.scaleShift (j k) (y k) (counterexampleSeq N k) : E → ℝ) p volume)
      atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_oneStar_counterexampleSeq hN).congr fun k ↦ ?_
    have hae1 :=
      (DotBV.scaleShift (j k) (y k) (counterexampleSeq N k)).locallyIntegrable.aestronglyMeasurable
    have hae2 := (counterexampleSeq N k).locallyIntegrable.aestronglyMeasurable
    rw [← eLorentzNorm_same_eq_eLpNorm hae1 p,
      (scaleShift_isometry_dotBV_and_lorentz hN (j k) (y k) p (counterexampleSeq N k)).2,
      eLorentzNorm_same_eq_eLpNorm hae2 p]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlp_lim (Or.inr hpow_top))
    (fun _ ↦ zero_le) fun k ↦ ?_
  let uk : E → ℝ := (DotBV.scaleShift (j k) (y k) (counterexampleSeq N k) : E → ℝ)
  have hm : AEStronglyMeasurable uk (volume.restrict K) :=
    (DotBV.scaleShift (j k) (y k)
      (counterexampleSeq N k)).locallyIntegrable.aestronglyMeasurable.restrict
  have hle1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) hp1 hm
  rw [eLpNorm_one_eq_lintegral_eNorm hm, ENNReal.toReal_one, div_one] at hle1
  have hcongr : ∫⁻ x in K,
      ‖(DotBV.scaleShift (j k) (y k) (counterexampleSeq N k) : E → ℝ) x -
        (0 : DotBV (volume : Measure E)) x‖ₑ ∂volume =
      ∫⁻ x in K, ‖(DotBV.scaleShift (j k) (y k) (counterexampleSeq N k) : E → ℝ) x‖ₑ ∂volume := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [DotBV.coeFn_zero (μ := (volume : Measure E))] with x hx0
    rw [hx0, Pi.zero_apply, sub_zero]
  rw [hcongr]
  exact hle1.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

/-- **Failure of cocompactness at `q = 1` (`BV.tex`, Section 3).** For every `N ≥ 2`, the
embedding $\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, 1}(\mathbb{R}^N)$ is not cocompact
with respect to $\mathcal{D}$. -/
theorem not_isScaleShiftCocompact_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ¬ IsScaleShiftCocompact N 1 := by
  rw [isScaleShiftCocompact_iff]
  intro hcoc
  exact not_tendsto_eLorentzNorm_one_counterexampleSeq hN
    (hcoc (counterexampleSeq N) (isScaleShiftVanishing_counterexampleSeq hN))

end Sequence

end Papers.arxiv_2112_02327
