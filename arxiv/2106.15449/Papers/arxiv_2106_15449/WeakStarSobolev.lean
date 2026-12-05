module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15449.ReshetnyakSobolev
public import Papers.arxiv_2106_15449.WeakStarCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Equality of Weak-$*$ and Reshetnyak–Sobolev Spaces Dual to Separable Banach Spaces

Proves that for any open set $\Omega \subseteq \mathbb{R}^n$, exponent $1 \le p \le \infty$, and
separable Banach space $Y$, the weak-$*$ Sobolev space $W^{1,p}_*(\Omega; Y^*)$ coincides with
both $R^{1,p}_*(\Omega; Y^*)$ and the Reshetnyak–Sobolev space $R^{1,p}(\Omega; Y^*)$ under
standard Lean axioms, with quantitative seminorm equivalences
$\|f\|_{R^{1,p}_*} \le \|f\|_{W^{1,p}_*} \le \sqrt{n}\,\|f\|_{R^{1,p}_*}$ and
$\frac{1}{\sqrt{n}}\,\|f\|_{R^{1,p}} \le \|f\|_{W^{1,p}_*} \le \sqrt{n}\,\|f\|_{R^{1,p}}$,
together with the coordinate-line identification of weak-$*$ partial derivatives with classical
weak-$*$ derivatives of coordinatewise ACL representatives.

## Main declarations

- `MemWeakStarSobolev.memLp_weakStarGradNorm`
- `MemWeakStarSobolev.isWeakStarUpperGradient_weakStarGradNorm`
- `MemWeakStarSobolev.memReshetnyakWeakStarSobolev`
- `reshetnyakWeakStarSobolevSeminorm_le_weakStarSobolevSeminorm`
- `exists_aclAlong_rep_and_weakStarPartialDeriv_of_memReshetnyakWeakStarSobolev`
- `MemReshetnyakWeakStarSobolev.memWeakStarSobolev`
- `memWeakStarSobolev_iff_memReshetnyakWeakStarSobolev`
- `weakStarSobolevSet_eq_reshetnyakWeakStarSobolevSet`
- `weakStarSobolevSeminorm_le_sqrt_mul_reshetnyakWeakStarSobolevSeminorm`
- `weakStarSobolev_eq_reshetnyakWeakStarSobolev_and_seminorm_bounds`
- `memWeakStarSobolev_iff_memReshetnyakSobolev`
- `weakStarSobolevSet_eq_reshetnyakSobolevSet`
- `weakStarSobolev_eq_reshetnyakSobolev_and_seminorm_bounds`

## Source correspondence

Corresponds to Section 1.2 (Theorem 1.4) and Section 3.2 (Proposition 3.5 and Theorem 3.6),
together with the coordinate-line identification used in Section 4.2 (Theorem 1.2), of
`main.tex` (`arXiv:2106.15449v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15449

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace Interval NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Ortho {n : ℕ} (j : Fin n) := (ℝ ∙ coordUnit j)ᗮ
private abbrev Ωset {n : ℕ} (Ω : Opens (Euc n)) : Set (Euc n) := Ω
private abbrev resVol {n : ℕ} (Ω : Opens (Euc n)) := volume.restrict (Ωset Ω)

/-! ### 1. Inclusion $W^{1,p}_*(\Omega; V^*) \subseteq R^{1,p}_*(\Omega; V^*)$ -/

section WeakStarToReshetnyak

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- For every `f ∈ W^{1,p}_*(Ω; V*)`, the Euclidean weak-$*$ gradient norm `weakStarGradNorm Ω p f`
belongs to `L^p(Ω)`. -/
theorem MemWeakStarSobolev.memLp_weakStarGradNorm
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemWeakStarSobolev Ω p f) :
    MemLp (weakStarGradNorm Ω p f) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hcoord : ∀ j : Fin n,
      MemLp (fun x ↦ ‖weakStarPartialDeriv Ω p f j x‖) p (resVol Ω) :=
    fun j ↦ (memWeakStarLp_iff.1 (hf.memWeakStarLp_and_hasWeakStarPartialDeriv j).1).2
  let G : Euc n → Euc n :=
    fun x ↦ WithLp.toLp 2 fun j : Fin n ↦ ‖weakStarPartialDeriv Ω p f j x‖
  have hG_lp : MemLp G p (resVol Ω) := (memLp_piLp_iff (p := p) (q := 2)).2 hcoord
  have heq : (fun x ↦ ‖G x‖) = weakStarGradNorm Ω p f := by
    ext x
    rw [weakStarGradNorm_def, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [G]
  exact heq ▸ hG_lp.norm

/-- For `1 ≤ p` and `f ∈ W^{1,p}_*(Ω; V*)`, `weakStarGradNorm Ω p f` is a weak-$*$ upper gradient
of `f` on `Ω`. -/
theorem MemWeakStarSobolev.isWeakStarUpperGradient_weakStarGradNorm
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemWeakStarSobolev Ω p f) :
    IsWeakStarUpperGradient Ω p f (weakStarGradNorm Ω p f) := by
  have hf_ws : MemWeakStarLp Ω p f := (memWeakStarSobolev_def Ω p f ▸ hf).1.memWeakStarLp
  refine isWeakStarUpperGradient_iff.2 ⟨hf.memLp_weakStarGradNorm, fun v ↦ ?_⟩
  have hw : ∀ j : Fin n, TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ f x v)
      (fun x ↦ weakStarPartialDeriv Ω p f j x v) (coordUnit j) := fun j ↦ by
    obtain ⟨hj_lp, hj_deriv⟩ := hf.memWeakStarLp_and_hasWeakStarPartialDeriv j
    exact (hasWeakStarPartialDeriv_iff_forall_hasWeakLineDerivOn hp hf_ws hj_lp j).1 hj_deriv v
  filter_upwards [norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn hw] with x hx
  rw [hx, weakStarGradNorm_def]
  have hsum : ∑ j : Fin n, (weakStarPartialDeriv Ω p f j x v) ^ 2 ≤
      ‖v‖ ^ 2 * ∑ j : Fin n, ‖weakStarPartialDeriv Ω p f j x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hop : |weakStarPartialDeriv Ω p f j x v| ≤
        ‖v‖ * ‖weakStarPartialDeriv Ω p f j x‖ := by
      rw [mul_comm]
      simpa only [Real.norm_eq_abs] using (weakStarPartialDeriv Ω p f j x).le_opNorm v
    calc (weakStarPartialDeriv Ω p f j x v) ^ 2
        = |weakStarPartialDeriv Ω p f j x v| ^ 2 := (sq_abs _).symm
      _ ≤ (‖v‖ * ‖weakStarPartialDeriv Ω p f j x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hop 2
      _ = ‖v‖ ^ 2 * ‖weakStarPartialDeriv Ω p f j x‖ ^ 2 := mul_pow _ _ 2
  calc Real.sqrt (∑ j : Fin n, (weakStarPartialDeriv Ω p f j x v) ^ 2)
      ≤ Real.sqrt (‖v‖ ^ 2 * ∑ j : Fin n, ‖weakStarPartialDeriv Ω p f j x‖ ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = ‖v‖ * Real.sqrt (∑ j : Fin n, ‖weakStarPartialDeriv Ω p f j x‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg v)]

/-- Every `f ∈ W^{1,p}_*(Ω; V*)` (`1 ≤ p`) belongs to `R^{1,p}_*(Ω; V*)`. -/
theorem MemWeakStarSobolev.memReshetnyakWeakStarSobolev
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemWeakStarSobolev Ω p f) :
    MemReshetnyakWeakStarSobolev Ω p f := by
  have hf_blp : MemBochnerLp Ω p f := (memWeakStarSobolev_def Ω p f ▸ hf).1
  have hf_ws : MemWeakStarLp Ω p f := hf_blp.memWeakStarLp
  rw [memReshetnyakWeakStarSobolev_def]
  refine ⟨hf_blp, fun v ↦ (memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp).2
    ⟨hf_ws.memLp_eval v, fun j ↦ ?_⟩,
    ⟨weakStarGradNorm Ω p f, hf.isWeakStarUpperGradient_weakStarGradNorm hp⟩⟩
  obtain ⟨hj_lp, hj_deriv⟩ := hf.memWeakStarLp_and_hasWeakStarPartialDeriv j
  exact ⟨fun x ↦ weakStarPartialDeriv Ω p f j x v, hj_lp.memLp_eval v,
    (hasWeakStarPartialDeriv_iff_forall_hasWeakLineDerivOn hp hf_ws hj_lp j).1 hj_deriv v⟩

/-- For `1 ≤ p` and `f ∈ W^{1,p}_*(Ω; V*)`, `‖f‖_{R^{1,p}_*} ≤ ‖f‖_{W^{1,p}_*}`. -/
theorem reshetnyakWeakStarSobolevSeminorm_le_weakStarSobolevSeminorm
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemWeakStarSobolev Ω p f) :
    reshetnyakWeakStarSobolevSeminorm Ω p f ≤ weakStarSobolevSeminorm Ω p f := by
  rw [reshetnyakWeakStarSobolevSeminorm_def, weakStarSobolevSeminorm_def]
  exact add_le_add_right (csInf_le (bddBelow_image_isWeakStarUpperGradient Ω p f)
    ⟨weakStarGradNorm Ω p f, hf.isWeakStarUpperGradient_weakStarGradNorm hp, rfl⟩) _

end WeakStarToReshetnyak

/-! ### 2. Inclusion $R^{1,p}_*(\Omega; Y^*) \subseteq W^{1,p}_*(\Omega; Y^*)$ and main theorems -/

section ReshetnyakToWeakStar

private lemma hasWeakStarDerivAt_add_zero_iff {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {γ : ℝ → StrongDual ℝ Y} {vStar : StrongDual ℝ Y} {t : ℝ} :
    HasWeakStarDerivAt (fun s ↦ γ (t + s)) vStar 0 ↔ HasWeakStarDerivAt γ vStar t := by
  simp only [hasWeakStarDerivAt_iff_tendsto_slope, zero_add, add_zero]

private lemma ae_coordLine_of_ae_restrict {n : ℕ} {Ω : Opens (Euc n)} (j : Fin n)
    {P : Euc n → Prop} (hP : ∀ᵐ x ∂resVol Ω, P x) :
    ∀ᵐ y : Ortho j ∂volume,
      ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ Ωset Ω}, P (coordLine j y t) := by
  have hnull : {x ∈ Ωset Ω | ¬ P x} =ᵐ[volume] (∅ : Set (Euc n)) := ae_eq_empty.2
    (by simpa only [ae_iff, Classical.not_imp] using
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 hP)
  filter_upwards [TauCeti.ae_lineSection_eq (coordUnit j) (norm_coordUnit j) hnull] with y hy
  rw [ae_restrict_iff' (isOpen_preimage_coordLine Ω j y).measurableSet]
  filter_upwards [hy] with t ht htU
  by_contra hneg
  have hbad : t ∈ {r : ℝ | (y : Euc n) + r • coordUnit j ∈ {x ∈ Ωset Ω | ¬ P x}} := by
    simpa only [mem_ofPred_eq, coordLine_def] using And.intro htU hneg
  exact (ht.mp hbad : t ∈ (∅ : Set ℝ))

private abbrev RatSeg (U : Set ℝ) := {q : ℚ × ℚ // q.1 < q.2 ∧ Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ U}

private lemma eq_iUnion_ratSeg_of_isOpen {U : Set ℝ} (hU : IsOpen U) :
    U = ⋃ q : RatSeg U, Ioo (q.1.1 : ℝ) (q.1.2 : ℝ) := by
  ext t
  simp only [mem_iUnion]
  refine ⟨fun ht ↦ ?_, fun ⟨q, ht⟩ ↦ q.2.2 (Ioo_subset_Icc_self ht)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU t ht
  obtain ⟨q₁, _, hq₁b⟩ := exists_rat_btwn (sub_lt_self t (half_pos hδ))
  obtain ⟨q₂, hq₂a, _⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hδ))
  refine ⟨⟨(q₁, q₂), Rat.cast_lt.1 (hq₁b.trans hq₂a), fun s hs ↦ hball ?_⟩, hq₁b, hq₂a⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma tendsto_nhdsWithin_zero_iff_rat {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn φ {h : ℝ | h ≠ 0 ∧ |h| < δ}) {c : ℝ} :
    Tendsto φ (𝓝[≠] (0 : ℝ)) (𝓝 c) ↔ Tendsto (fun q : ℚ ↦ φ q) (𝓝[≠] (0 : ℚ)) (𝓝 c) := by
  have h0 : Tendsto (fun q : ℚ ↦ (q : ℝ)) (𝓝 (0 : ℚ)) (𝓝 (0 : ℝ)) := by
    simpa only [Rat.cast_zero] using (Rat.continuous_coe_real.continuousAt (x := (0 : ℚ))).tendsto
  have hcoe : Tendsto (fun q : ℚ ↦ (q : ℝ)) (𝓝[≠] (0 : ℚ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hq ↦ Rat.cast_ne_zero.2 hq⟩
  refine ⟨fun h ↦ h.comp hcoe, fun hrat ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  obtain ⟨V, hVo, h0V, hVS⟩ := mem_nhdsWithin.1 (Metric.tendsto_nhds.1 hrat (ε / 2) (half_pos hε))
  obtain ⟨r₀, hr₀, hballQ⟩ := Metric.isOpen_iff.1 hVo 0 h0V
  let W : Set ℝ := {h : ℝ | h ≠ 0 ∧ |h| < min δ r₀}
  have hWo : IsOpen W := (isOpen_ne (x := 0)).inter (isOpen_lt continuous_abs continuous_const)
  have hmemW : W ∈ 𝓝[≠] (0 : ℝ) := mem_nhdsWithin.2 ⟨Metric.ball 0 (min δ r₀), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hδ hr₀), fun h ⟨hhb, hne⟩ ↦
      ⟨hne, by simpa [Metric.mem_ball, Real.dist_eq] using hhb⟩⟩
  filter_upwards [hmemW] with h hhW
  have hsubW : W ⊆ {h : ℝ | h ≠ 0 ∧ |h| < δ} :=
    fun y hy ↦ ⟨hy.1, hy.2.trans_le (min_le_left δ r₀)⟩
  obtain ⟨η₁, hη₁, hb₁⟩ := Metric.isOpen_iff.1 hWo h hhW
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.continuousAt_iff.1
    ((hcont.mono hsubW).continuousAt (hWo.mem_nhds hhW)) (ε / 2) (half_pos hε)
  obtain ⟨q, _, _⟩ := exists_rat_btwn (lt_add_of_pos_right h (half_pos (lt_min hη₁ hη₂)))
  have hq_dist : dist (q : ℝ) h < min η₁ η₂ := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hqW : (q : ℝ) ∈ W := hb₁ (Metric.mem_ball.2 (hq_dist.trans_le (min_le_left η₁ η₂)))
  have hq_ballQ : q ∈ Metric.ball (0 : ℚ) r₀ := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero]
    exact hqW.2.trans_le (min_le_right δ r₀)
  calc dist (φ h) c ≤ dist (φ q) (φ h) + dist (φ q) c := dist_triangle_left _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hb₂ (hq_dist.trans_le (min_le_right η₁ η₂)))
        (hVS ⟨hballQ hq_ballQ, Rat.cast_ne_zero.1 hqW.1⟩)
    _ = ε := add_halves ε

private lemma ae_differentiableAt_shift_zero_of_isACLAlong {n : ℕ} {Ω : Opens (Euc n)}
    {j : Fin n} {u : Euc n → ℝ} (hu_aesm : AEStronglyMeasurable u volume)
    (hu_acl : IsACLAlong Ω j u) :
    ∀ᵐ x ∂resVol Ω, DifferentiableAt ℝ (fun s : ℝ ↦ u (x + s • coordUnit j)) 0 := by
  obtain ⟨BadY, hBadY_sub, hBadY_meas, hBadY_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 ((isACLAlong_iff Ω j u).1 hu_acl))
  have hy_ac (y : Ortho j) (hy : y ∉ BadY) := by_contra fun hn ↦ hy (hBadY_sub hn)
  have hu_cont (y : Ortho j) (hy : y ∉ BadY) :
      ContinuousOn (fun t ↦ u (coordLine j y t)) {t : ℝ | coordLine j y t ∈ Ωset Ω} := by
    intro t ht
    obtain ⟨q, htIoo⟩ := mem_iUnion.1
      (eq_iUnion_ratSeg_of_isOpen (isOpen_preimage_coordLine Ω j y) ▸ ht)
    have hab : (q.1.1 : ℝ) ≤ (q.1.2 : ℝ) := (Rat.cast_lt.2 q.2.1).le
    exact (((hy_ac y hy _ _ hab q.2.2).continuousOn.mono (uIcc_of_le hab).ge).continuousAt
      (Icc_mem_nhds htIoo.1 htIoo.2)).continuousWithinAt
  let Φ := TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  have hΦ := TauCeti.measurePreserving_orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  have hBadCyl_meas : MeasurableSet {x : Euc n | (Φ.symm x).1 ∈ BadY} :=
    (hBadY_meas.preimage continuous_fst.measurable).preimage Φ.symm.continuous.measurable
  have hBadCyl_null : volume {x : Euc n | (Φ.symm x).1 ∈ BadY} = 0 := by
    rw [← hΦ.measure_preimage hBadCyl_meas.nullMeasurableSet,
      show Φ ⁻¹' {x | (Φ.symm x).1 ∈ BadY} = BadY ×ˢ univ by ext p; simp [Φ.symm_apply_apply],
      Measure.prod_prod, hBadY_null, zero_mul]
  let φ (q : ℚ) (x : Euc n) : ℝ := (u (x + (q : ℝ) • coordUnit j) - u x) / (q : ℝ)
  have hφ_aesm (q : ℚ) : AEStronglyMeasurable (φ q) volume :=
    (((hu_aesm.comp_measurePreserving
      (measurePreserving_add_right volume ((q : ℝ) • coordUnit j))).sub
        hu_aesm).aemeasurable.div_const (q : ℝ)).aestronglyMeasurable
  let ψ (q : ℚ) := (hφ_aesm q).mk (φ q)
  have hψ_sm (q : ℚ) : StronglyMeasurable (ψ q) := (hφ_aesm q).stronglyMeasurable_mk
  have hBad_nm : NullMeasurableSet
      {x ∈ Ωset Ω | ¬ DifferentiableAt ℝ (fun s : ℝ ↦ u (x + s • coordUnit j)) 0} volume := by
    refine (Ω.isOpen.measurableSet.diff
      (StronglyMeasurable.measurableSet_exists_tendsto
        (l := 𝓝[≠] (0 : ℚ)) hψ_sm)).nullMeasurableSet.congr ?_
    filter_upwards [compl_mem_ae_iff.2 hBadCyl_null,
      ae_all_iff.2 fun q : ℚ ↦ (hφ_aesm q).ae_eq_mk] with x hxBad hxφψ
    simp only [Set.mem_sdiff, mem_ofPred_eq]
    refine and_congr_right fun hxΩ ↦ not_congr ?_
    let y := (Φ.symm x).1
    let t := (Φ.symm x).2
    have hyt : coordLine j y t = x := coordLine_orthogonalLineEquiv_symm j x
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_preimage_coordLine Ω j y) t
      (by simpa only [mem_ofPred_eq, hyt] using hxΩ)
    have hcont : ContinuousOn (fun h : ℝ ↦ (u (x + h • coordUnit j) - u x) / h)
        {h : ℝ | h ≠ 0 ∧ |h| < δ} := by
      have hmaps : MapsTo (t + ·) {h : ℝ | h ≠ 0 ∧ |h| < δ}
          {s : ℝ | coordLine j y s ∈ Ωset Ω} :=
        fun h hh ↦ hball (by simpa [Metric.mem_ball, Real.dist_eq] using hh.2)
      refine ((((hu_cont y hxBad).comp (continuous_const_add t).continuousOn hmaps).sub
        (continuousOn_const (c := u x))).div continuous_id.continuousOn fun _ hh ↦ hh.1).congr
        fun h _ ↦ ?_
      dsimp only [Pi.div_apply, Function.comp_apply, Pi.sub_apply, id_eq]
      rw [coordLine_add, hyt]
    have hrat_eq : (ψ · x) = fun q : ℚ ↦ (u (x + (q : ℝ) • coordUnit j) - u x) / (q : ℝ) :=
      funext fun q ↦ (hxφψ q).symm
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hd ↦ ?_⟩
    · have hc_real := (tendsto_nhdsWithin_zero_iff_rat hδ hcont).2 (hrat_eq ▸ hc)
      have hderiv : HasDerivAt (fun s : ℝ ↦ u (x + s • coordUnit j)) c 0 :=
        hasDerivAt_iff_tendsto_slope_zero.2 (hc_real.congr fun h ↦ by
          simp [zero_smul, add_zero, div_eq_inv_mul])
      exact hderiv.differentiableAt
    · refine ⟨deriv (fun s : ℝ ↦ u (x + s • coordUnit j)) 0, ?_⟩
      rw [hrat_eq]
      refine (tendsto_nhdsWithin_zero_iff_rat hδ hcont).1 ?_
      exact (hasDerivAt_iff_tendsto_slope_zero.1 hd.hasDerivAt).congr fun h ↦ by
        simp [zero_smul, add_zero, div_eq_inv_mul]
  have hBad_null : volume
      {x ∈ Ωset Ω | ¬ DifferentiableAt ℝ (fun s : ℝ ↦ u (x + s • coordUnit j)) 0} = 0 := by
    rw [TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero (coordUnit j) (norm_coordUnit j)
      hBad_nm]
    filter_upwards [compl_mem_ae_iff.2 hBadY_null] with y hyBad
    have hline_diff : ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ Ωset Ω},
        DifferentiableAt ℝ (fun s : ℝ ↦ u (coordLine j y t + s • coordUnit j)) 0 := by
      rw [eq_iUnion_ratSeg_of_isOpen (isOpen_preimage_coordLine Ω j y), ae_restrict_iUnion_iff]
      intro q
      have hab : (q.1.1 : ℝ) ≤ (q.1.2 : ℝ) := (Rat.cast_lt.2 q.2.1).le
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(hy_ac y hyBad _ _ hab q.2.2).ae_differentiableAt] with t htd htI
      have htd0 : DifferentiableAt ℝ (fun s ↦ u (coordLine j y s)) (t + (0 : ℝ)) := by
        simpa only [add_zero] using htd (uIcc_of_le hab ▸ ⟨htI.1.le, htI.2.le⟩)
      have hcomp : DifferentiableAt ℝ (fun s : ℝ ↦ u (coordLine j y (t + s))) 0 :=
        DifferentiableAt.comp (g := fun s : ℝ ↦ u (coordLine j y s))
          (f := fun s : ℝ ↦ t + s) (x := (0 : ℝ)) htd0 (differentiableAt_id.const_add t)
      simpa only [coordLine_add] using hcomp
    rw [ae_restrict_iff' (isOpen_preimage_coordLine Ω j y).measurableSet] at hline_diff
    refine compl_mem_ae_iff.1 (hline_diff.mono fun t ht hmem ↦ ?_)
    simp only [mem_ofPred_eq, ← coordLine_def] at hmem
    exact hmem.2 (ht hmem.1)
  rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
  exact measure_mono_null (fun x hx ↦ by simpa only [mem_ofPred_eq, not_imp] using hx) hBad_null

private lemma exists_hasWeakStarDerivAt_zero_of_denseSeq {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [SeparableSpace Y] {γ : ℝ → StrongDual ℝ Y} {L : ℝ}
    (hL : Tendsto (fun h : ℝ ↦ ‖γ h - γ 0‖ / |h|) (𝓝[≠] 0) (𝓝 L))
    (hdiff : ∀ m : ℕ, DifferentiableAt ℝ (fun s ↦ γ s (TopologicalSpace.denseSeq Y m)) 0) :
    ∃ vStar : StrongDual ℝ Y, HasWeakStarDerivAt γ vStar 0 := by
  let d : ℕ → Y := TopologicalSpace.denseSeq Y
  let W : Submodule ℝ Y := Submodule.span ℝ (range d)
  have hW_dense : DenseRange (W.subtype : W →ₗ[ℝ] Y) := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
    exact (TopologicalSpace.denseRange_denseSeq Y).mono Submodule.subset_span
  have hW_diff : ∀ w ∈ W, DifferentiableAt ℝ (fun s ↦ γ s w) 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy => obtain ⟨m, rfl⟩ := hy; exact hdiff m
    | zero => simp
    | add _ _ _ _ ihx ihy => simpa only [map_add] using ihx.fun_add ihy
    | smul c _ _ ihx => simpa only [map_smul, smul_eq_mul] using ihx.const_mul c
  let φ₀ : W →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ deriv (fun s ↦ γ s (w : Y)) 0
      map_add' := fun w₁ w₂ ↦ by
        simp only [Submodule.coe_add, map_add]
        exact deriv_add (hW_diff w₁.1 w₁.2) (hW_diff w₂.1 w₂.2)
      map_smul' := fun c w ↦ by
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply]
        exact deriv_const_mul c (hW_diff w.1 w.2) }
  have hL_nn : 0 ≤ L :=
    ge_of_tendsto hL (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _))
  let K : ℝ := L + 1
  have hK_pos : 0 < K := by linarith
  have hslope_bdd : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖γ s - γ 0‖ / |s| ≤ K :=
    (hL.eventually (Iio_mem_nhds (lt_add_one L))).mono fun _ hs ↦ hs.le
  have hφ₀_bdd : ∀ w : W, ‖φ₀ w‖ ≤ K * ‖(w : Y)‖ := fun w ↦ by
    have hlim := hasDerivAt_iff_tendsto_slope_zero.1 (hW_diff w.1 w.2).hasDerivAt
    have hbound : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖s⁻¹ • (γ (0 + s) (w : Y) - γ 0 (w : Y))‖ ≤
        K * ‖(w : Y)‖ := by
      filter_upwards [hslope_bdd] with s hs
      rw [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, ← div_eq_inv_mul]
      calc |γ s (w : Y) - γ 0 (w : Y)| / |s|
          = |(γ s - γ 0) (w : Y)| / |s| := by simp
        _ ≤ (‖γ s - γ 0‖ * ‖(w : Y)‖) / |s| := by gcongr; exact (γ s - γ 0).le_opNorm _
        _ = (‖γ s - γ 0‖ / |s|) * ‖(w : Y)‖ := by ring
        _ ≤ K * ‖(w : Y)‖ := by gcongr
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim) hbound
  let vStar : StrongDual ℝ Y := φ₀.extendOfNorm W.subtype
  have hvStar_eq : ∀ w : W, vStar (w : Y) = φ₀ w :=
    fun w ↦ φ₀.extendOfNorm_eq hW_dense ⟨K, hφ₀_bdd⟩ w
  have hvStar_bdd : ∀ y : Y, ‖vStar y‖ ≤ K * ‖y‖ :=
    φ₀.norm_extendOfNorm_apply_le hW_dense K hφ₀_bdd
  refine ⟨vStar, hasWeakStarDerivAt_iff.2 fun y ↦ ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨w, rfl⟩, hwz⟩ := Metric.mem_closure_iff.1 (hW_dense.closure_range ▸ mem_univ y)
    (ε / (3 * K)) (by positivity)
  have hslope_w := hasDerivAt_iff_tendsto_slope_zero.1 (hW_diff w.1 w.2).hasDerivAt
  filter_upwards [hslope_bdd, Metric.tendsto_nhds.1 hslope_w (ε / 3) (by positivity)]
    with s hs_bdd hs_w
  simp only [zero_add, smul_eq_mul] at hs_w ⊢
  have hdiff_s : |s⁻¹ * (γ s y - γ 0 y) - s⁻¹ * (γ s (w : Y) - γ 0 (w : Y))| ≤
      K * ‖y - w‖ := by
    rw [← mul_sub, abs_mul, abs_inv, ← div_eq_inv_mul]
    calc |(γ s y - γ 0 y) - (γ s (w : Y) - γ 0 (w : Y))| / |s|
        = |(γ s - γ 0) (y - w)| / |s| := by congr 2; simp only [sub_apply, map_sub]
      _ ≤ (‖γ s - γ 0‖ * ‖y - w‖) / |s| := by gcongr; exact (γ s - γ 0).le_opNorm _
      _ = (‖γ s - γ 0‖ / |s|) * ‖y - w‖ := by ring
      _ ≤ K * ‖y - w‖ := by gcongr
  have hdiff_v : |vStar (w : Y) - vStar y| ≤ K * ‖y - w‖ := by
    rw [← map_sub, ← Real.norm_eq_abs]
    simpa only [norm_sub_rev] using hvStar_bdd (w - y)
  have h1 : K * ‖y - w‖ < ε / 3 := by
    have : ‖y - w‖ < ε / (3 * K) := by simpa [dist_eq_norm] using hwz
    calc K * ‖y - w‖ < K * (ε / (3 * K)) := by gcongr
      _ = ε / 3 := by field_simp
  have h2 : |s⁻¹ * (γ s (w : Y) - γ 0 (w : Y)) - vStar (w : Y)| < ε / 3 := by
    rw [← Real.dist_eq, hvStar_eq w]; exact hs_w
  have htri1 := abs_sub_le (s⁻¹ * (γ s y - γ 0 y)) (vStar (w : Y)) (vStar y)
  have htri2 := abs_sub_le (s⁻¹ * (γ s y - γ 0 y)) (s⁻¹ * (γ s (w : Y) - γ 0 (w : Y)))
    (vStar (w : Y))
  rw [Real.dist_eq]
  linarith

private lemma aestronglyMeasurable_norm_of_isWeakStarMeasurableOn {α Y : Type*}
    [MeasurableSpace α] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeparableSpace Y]
    {E : Set α} {μ : Measure α} {h : α → StrongDual ℝ Y}
    (hh : IsWeakStarMeasurableOn E μ h) :
    AEStronglyMeasurable (fun x ↦ ‖h x‖) (μ.restrict E) := by
  classical
  let d : ℕ → Y := TopologicalSpace.denseSeq Y
  let q : ℕ → α → ℝ≥0∞ := fun m x ↦ if d m = 0 then 0 else ‖h x (d m)‖ₑ / ‖d m‖ₑ
  have hsup : (fun x ↦ ‖h x‖ₑ) = fun x ↦ ⨆ m : ℕ, q m x := by
    funext x
    refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
    · by_cases htop : (⨆ m : ℕ, q m x) = ∞
      · simp [htop]
      · have hle_toReal : ∀ m : ℕ, |h x (d m)| ≤ (⨆ k : ℕ, q k x).toReal * ‖d m‖ := by
          intro m
          by_cases hm0 : d m = 0
          · simp [hm0]
          have hqm' : ‖h x (d m)‖ₑ / ‖d m‖ₑ ≤ ENNReal.ofReal (⨆ k : ℕ, q k x).toReal := by
            simpa [q, hm0, ENNReal.ofReal_toReal htop] using le_iSup (fun k ↦ q k x) m
          have hmul : ‖h x (d m)‖ₑ ≤ ENNReal.ofReal ((⨆ k : ℕ, q k x).toReal * ‖d m‖) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm]
            exact (ENNReal.div_le_iff (eNorm_ne_zero.2 hm0) eNorm_lt_top.ne).1 hqm'
          simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.toReal_le_of_le_ofReal
            (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hmul
        have hnorm_le := (WeakDual.norm_toStrongDual_le_iff_forall_denseSeq
          (xStar := StrongDual.toWeakDual (h x)) ENNReal.toReal_nonneg).2 hle_toReal
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal hnorm_le
    · by_cases hm0 : d m = 0
      · simp [q, hm0]
      · simp only [q, hm0, ↓reduceIte]
        refine (ENNReal.div_le_iff (eNorm_ne_zero.2 hm0) eNorm_lt_top.ne).2 ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((h x).le_opNorm (d m))
  have hae_enorm : AEMeasurable (fun x ↦ ‖h x‖ₑ) (μ.restrict E) := by
    rw [hsup]
    refine AEMeasurable.iSup fun m ↦ ?_
    by_cases hm0 : d m = 0
    · simp [q, hm0]
    · simp only [q, hm0, ↓reduceIte]
      exact ((isWeakStarMeasurableOn_iff_aemeasurable.1 hh) (d m)).eNorm.div_const _
  have heq : (fun x ↦ ‖h x‖) = fun x ↦ (‖h x‖ₑ).toReal := by
    ext x
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [heq]
  exact aestronglyMeasurable_iff_aemeasurable.2 hae_enorm.ennreal_toReal

/-- **Coordinate-line ACL representative and weak-$*$ partial derivative in
$R^{1,p}_*(\Omega; Y^*)$.** For a separable Banach space `Y`, `1 ≤ p`,
`f ∈ R^{1,p}_*(Ω; Y*)`, and `j : Fin n`, there exist a representative `fTil` of `f` on `Ω` that is
ACL along `coordUnit j` and an $L^p_*$ weak-$*$ partial derivative `fj` of `f` on `Ω` bounded a.e.
by every a.e.-nonnegative weak-$*$ upper gradient of `f`, such that every $L^p_*$ weak-$*$ partial
derivative `fj'` of `f` agrees with the classical weak-$*$ derivative of `fTil` along almost every
compact `j`-th coordinate segment in `Ω`. -/
theorem exists_aclAlong_rep_and_weakStarPartialDeriv_of_memReshetnyakWeakStarSobolev {n : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y}
    (hf : MemReshetnyakWeakStarSobolev Ω p f) (j : Fin n) :
    ∃ fTil fj : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y,
      fTil =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f ∧
      IsACLAlong Ω j fTil ∧
      (MemWeakStarLp Ω p fj ∧ HasWeakStarPartialDeriv Ω f j fj) ∧
      (∀ g : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakStarUpperGradient Ω p f g →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ g x) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fj x‖ ≤ g x) ∧
      (∀ fj' : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y,
        MemWeakStarLp Ω p fj' → HasWeakStarPartialDeriv Ω f j fj' →
        ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
          (∀ t ∈ Set.Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
          ∀ᵐ t ∂volume.restrict (Set.Icc a b),
            HasWeakStarDerivAt (fun s ↦ fTil (coordLine j y s)) (fj' (coordLine j y t)) t) := by
  classical
  have hf_blp : MemBochnerLp Ω p f := (memReshetnyakWeakStarSobolev_def Ω p f ▸ hf).1
  have hf_ws : MemWeakStarLp Ω p f := hf_blp.memWeakStarLp
  rcases subsingleton_or_nontrivial Y with hsubY | hntY
  · have : Subsingleton (StrongDual ℝ Y) :=
      ⟨fun α β ↦ ContinuousLinearMap.ext fun y ↦ by
        rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
    have h0_ws : MemWeakStarLp Ω p (0 : Euc n → StrongDual ℝ Y) :=
      (memBochnerLp_iff_memLp.2 MemLp.zero).memWeakStarLp
    have h0_deriv : HasWeakStarPartialDeriv Ω f j 0 := by
      refine (hasWeakStarPartialDeriv_iff_forall_hasWeakLineDerivOn hp hf_ws h0_ws j).2 fun y ↦ ?_
      have hf0 : (fun x : Euc n ↦ f x y) = 0 := funext fun x ↦ by
        rw [Subsingleton.elim (f x) 0, zero_apply, Pi.zero_apply]
      have h00 : (fun x : Euc n ↦ (0 : Euc n → StrongDual ℝ Y) x y) = 0 := rfl
      rw [hf0, h00]
      exact TauCeti.hasWeakLineDerivOn_iff_testFunction.2
        ⟨inferInstance, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ ↦ by simp⟩
    refine ⟨0, 0, Eventually.of_forall fun _ ↦ Subsingleton.elim _ _,
      (isACLAlong_iff Ω j 0).2 (Eventually.of_forall fun _ _ _ _ _ ↦
        contDiff_const.contDiffOn.absolutelyContinuousOnInterval),
      ⟨h0_ws, h0_deriv⟩, fun _ _ hnn ↦ hnn.mono fun _ hx ↦ by simpa using hx,
      fun fj' _ _ ↦ Eventually.of_forall fun y _ _ _ _ ↦ Eventually.of_forall fun t ↦
        hasWeakStarDerivAt_iff.2 fun y₀ ↦ ?_⟩
    have h1 : (fun s : ℝ ↦ (0 : Euc n → StrongDual ℝ Y) (coordLine j y s) y₀) = fun _ ↦ 0 := rfl
    have h2 : fj' (coordLine j y t) y₀ = 0 := by
      rw [Subsingleton.elim (fj' (coordLine j y t)) 0, zero_apply]
    rw [h1, h2]
    exact hasDerivAt_const t 0
  · obtain ⟨_, _, g₀, hg₀⟩ := memReshetnyakWeakStarSobolev_def Ω p f ▸ hf
    obtain ⟨fTil, hfTil_ae, hfTil_acl, _, hfTil_md⟩ :=
      exists_aclAlong_rep_of_memReshetnyakWeakStarSobolev hp hf j
    let fj : Euc n → StrongDual ℝ Y := fun x ↦
      if x ∈ Ωset Ω then weakStarDeriv (fun s : ℝ ↦ fTil (x + s • coordUnit j)) 0 else 0
    let uTil (y₀ : Y) : Euc n → ℝ := (Ωset Ω).indicator (fun x ↦ fTil x y₀)
    have huTil_ae (y₀ : Y) : uTil y₀ =ᵐ[resVol Ω] fun x ↦ f x y₀ := by
      filter_upwards [hfTil_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hxf hxΩ
      simp only [uTil, indicator_of_mem hxΩ, hxf]
    have huTil_aesm (y₀ : Y) : AEStronglyMeasurable (uTil y₀) volume :=
      (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
        ((hf_ws.memLp_eval y₀).aestronglyMeasurable.congr
          (hfTil_ae.symm.mono fun _ hx ↦ congrArg (· y₀) hx))
    have huTil_acl (y₀ : Y) : IsACLAlong Ω j (uTil y₀) := by
      have hcomp := hfTil_acl.lipschitzWith_comp (ContinuousLinearMap.apply ℝ ℝ y₀).lipschitzWith
      rw [isACLAlong_iff] at hcomp ⊢
      filter_upwards [hcomp] with y hy a b hab hsub
      exact (hy a b hab hsub).congr fun t ht ↦ by simp [uTil, hsub t (uIcc_of_le hab ▸ ht)]
    have huTil_nhds (y₀ : Y) {x : Euc n} (hxΩ : x ∈ Ωset Ω) :
        (fun s : ℝ ↦ uTil y₀ (x + s • coordUnit j)) =ᶠ[𝓝 0]
          fun s : ℝ ↦ fTil (x + s • coordUnit j) y₀ := by
      have hcont_sh : Continuous fun s : ℝ ↦ x + s • coordUnit j :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : {s : ℝ | x + s • coordUnit j ∈ Ωset Ω} ∈ 𝓝 (0 : ℝ) :=
        (Ω.isOpen.preimage hcont_sh).mem_nhds (by simpa using hxΩ)
      filter_upwards [hmem] with s hs
      exact indicator_of_mem hs _
    let d : ℕ → Y := TopologicalSpace.denseSeq Y
    have hae_diff_d : ∀ m : ℕ, ∀ᵐ x ∂resVol Ω,
        DifferentiableAt ℝ (fun s : ℝ ↦ fTil (x + s • coordUnit j) (d m)) 0 := fun m ↦ by
      filter_upwards [ae_differentiableAt_shift_zero_of_isACLAlong (huTil_aesm (d m))
        (huTil_acl (d m)), ae_restrict_mem Ω.isOpen.measurableSet] with x hx_diff hxΩ
      exact hx_diff.congr_of_eventuallyEq (huTil_nhds (d m) hxΩ).symm
    have hae_ws : ∀ᵐ x ∂resVol Ω,
        HasWeakStarDerivAt (fun s : ℝ ↦ fTil (x + s • coordUnit j)) (fj x) 0 := by
      filter_upwards [hfTil_md g₀ hg₀, ae_all_iff.2 hae_diff_d,
        ae_restrict_mem Ω.isOpen.measurableSet] with x ⟨L, hL_tend, _⟩ hx_diff hxΩ
      have hex : ∃ vStar, HasWeakStarDerivAt (fun s : ℝ ↦ fTil (x + s • coordUnit j)) vStar 0 :=
        exists_hasWeakStarDerivAt_zero_of_denseSeq
          (by simpa only [zero_smul, add_zero] using hL_tend) hx_diff
      have hfj_eq : fj x = weakStarDeriv (fun s : ℝ ↦ fTil (x + s • coordUnit j)) 0 := by
        dsimp only [fj]
        exact ite_eq_left_iff.2 fun h ↦ absurd hxΩ h
      exact hfj_eq ▸ hasWeakStarDerivAt_weakStarDeriv hex
    have hfj_wsm : IsWeakStarMeasurableOn (Ωset Ω) volume fj := by
      refine isWeakStarMeasurableOn_iff_aemeasurable.2 fun y₀ ↦ ?_
      let step (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
      let dq (k : ℕ) (x : Euc n) : ℝ :=
        ((k : ℝ) + 1) * (uTil y₀ (x + step k • coordUnit j) - uTil y₀ x)
      have hdq_aem (k : ℕ) : AEMeasurable (dq k) (resVol Ω) :=
        ((((huTil_aesm y₀).comp_measurePreserving
          (measurePreserving_add_right volume (step k • coordUnit j))).sub
            (huTil_aesm y₀)).const_smul ((k : ℝ) + 1)).restrict.aemeasurable
      have hseq : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, univ_mem' fun _ ↦ ne_of_gt (by positivity)⟩
      refine aemeasurable_of_tendsto_metrizable_ae atTop hdq_aem ?_
      filter_upwards [hae_ws, ae_restrict_mem Ω.isOpen.measurableSet] with x hx_ws hxΩ
      have hd_u : HasDerivAt (fun s : ℝ ↦ uTil y₀ (x + s • coordUnit j)) (fj x y₀) 0 :=
        ((hasWeakStarDerivAt_iff.1 hx_ws y₀).congr_of_eventuallyEq (huTil_nhds y₀ hxΩ))
      refine (hd_u.tendsto_slope_zero.comp hseq).congr fun k ↦ ?_
      simp only [Function.comp_apply, step, zero_add, zero_smul, add_zero, smul_eq_mul,
        one_div, inv_inv, dq]
    have hfj_bound : ∀ g : Euc n → ℝ, IsWeakStarUpperGradient Ω p f g →
        (∀ᵐ x ∂resVol Ω, 0 ≤ g x) → ∀ᵐ x ∂resVol Ω, ‖fj x‖ ≤ g x := by
      intro g hg hg_nn
      filter_upwards [hae_ws, hfTil_md g hg, hg_nn] with x hx_ws ⟨L, hL_tend, hL_le⟩ hgx_nn
      refine (fj x).opNorm_le_bound hgx_nn fun y₀ ↦ ?_
      have hlim_y := (hasWeakStarDerivAt_iff_tendsto_slope.1 hx_ws y₀).norm
      have hlim_rhs : Tendsto
          (fun h : ℝ ↦ (‖fTil (x + h • coordUnit j) - fTil x‖ / |h|) * ‖y₀‖)
          (𝓝[≠] 0) (𝓝 (L * ‖y₀‖)) := hL_tend.mul_const ‖y₀‖
      have hle_L : ‖fj x y₀‖ ≤ L * ‖y₀‖ := by
        refine le_of_tendsto_of_tendsto hlim_y hlim_rhs (Eventually.of_forall fun h ↦ ?_)
        simp only [zero_smul, add_zero, zero_add, smul_apply, smul_eq_mul, Real.norm_eq_abs,
          ← div_eq_inv_mul, abs_div]
        calc |(fTil (x + h • coordUnit j) - fTil x) y₀| / |h|
            ≤ (‖fTil (x + h • coordUnit j) - fTil x‖ * ‖y₀‖) / |h| := by
              gcongr
              simpa only [Real.norm_eq_abs] using
                (fTil (x + h • coordUnit j) - fTil x).le_opNorm y₀
          _ = (‖fTil (x + h • coordUnit j) - fTil x‖ / |h|) * ‖y₀‖ := by ring
      exact hle_L.trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg y₀))
    have hfj_lp : MemWeakStarLp Ω p fj := by
      obtain ⟨hg₀_lp, _⟩ := isWeakStarUpperGradient_iff.1 hg₀
      refine memWeakStarLp_iff.2 ⟨hfj_wsm, hg₀_lp.mono
        (aestronglyMeasurable_norm_of_isWeakStarMeasurableOn hfj_wsm) ?_⟩
      filter_upwards [hfj_bound g₀ hg₀ hg₀.ae_nonneg] with x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hx.trans (Real.le_norm_self _)
    have hfj_deriv : HasWeakStarPartialDeriv Ω f j fj := by
      refine (hasWeakStarPartialDeriv_iff_forall_hasWeakLineDerivOn hp hf_ws hfj_lp j).2
        fun y₀ ↦ ?_
      have hweak_uTil : TauCeti.HasWeakLineDerivOn volume Ω (uTil y₀) (fun x ↦ fj x y₀)
          (coordUnit j) := by
        refine hasWeakLineDerivOn_of_isACLAlong
          (locallyIntegrableOn_of_memLp hp ((hf_ws.memLp_eval y₀).ae_eq (huTil_ae y₀).symm))
          (locallyIntegrableOn_of_memLp hp (hfj_lp.memLp_eval y₀)) (huTil_acl y₀) ?_
        filter_upwards [ae_coordLine_of_ae_restrict j hae_ws] with y hy
        rw [ae_restrict_iff' (isOpen_preimage_coordLine Ω j y).measurableSet] at hy ⊢
        filter_upwards [hy] with t ht htU
        have ht_line : HasWeakStarDerivAt (fun s ↦ fTil (coordLine j y s))
            (fj (coordLine j y t)) t :=
          hasWeakStarDerivAt_add_zero_iff.1 (by simpa only [coordLine_add] using ht htU)
        have hev : (fun s ↦ uTil y₀ (coordLine j y s)) =ᶠ[𝓝 t]
            fun s ↦ fTil (coordLine j y s) y₀ := by
          filter_upwards [(isOpen_preimage_coordLine Ω j y).mem_nhds htU] with s hs
          exact indicator_of_mem hs _
        exact ((hasWeakStarDerivAt_iff.1 ht_line y₀).congr_of_eventuallyEq hev).deriv
      exact hweak_uTil.congr_ae (huTil_ae y₀)
    refine ⟨fTil, fj, hfTil_ae, hfTil_acl, ⟨hfj_lp, hfj_deriv⟩, hfj_bound,
      fun fj' hfj'_lp hfj'_deriv ↦ ?_⟩
    have hfj_ae_eq : fj =ᵐ[resVol Ω] fj' :=
      hfj_deriv.ae_eq_of_separableSpace hp hf_ws hfj_lp hfj'_lp hfj'_deriv
    have hae_ws' : ∀ᵐ x ∂resVol Ω,
        HasWeakStarDerivAt (fun s : ℝ ↦ fTil (x + s • coordUnit j)) (fj' x) 0 := by
      filter_upwards [hae_ws, hfj_ae_eq] with x hx hxeq
      exact hxeq ▸ hx
    filter_upwards [ae_coordLine_of_ae_restrict j hae_ws'] with y hy a b _ hsub
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun t ht ↦ hsub t ht) hy] with t ht
    exact hasWeakStarDerivAt_add_zero_iff.1 (by simpa only [coordLine_add] using ht)

section MainEquivalences

variable {n : ℕ}

/-- Every `f ∈ R^{1,p}_*(Ω; Y*)` (`1 ≤ p`, `Y` separable) belongs to `W^{1,p}_*(Ω; Y*)`. -/
theorem MemReshetnyakWeakStarSobolev.memWeakStarSobolev {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y} (hf : MemReshetnyakWeakStarSobolev Ω p f) :
    MemWeakStarSobolev Ω p f := by
  rw [memWeakStarSobolev_def]
  refine ⟨(memReshetnyakWeakStarSobolev_def Ω p f ▸ hf).1, fun j ↦ ?_⟩
  obtain ⟨_, fj, _, _, hfj, _, _⟩ :=
    exists_aclAlong_rep_and_weakStarPartialDeriv_of_memReshetnyakWeakStarSobolev hp hf j
  exact ⟨fj, hfj⟩

/-- Equivalence between `MemWeakStarSobolev` and `MemReshetnyakWeakStarSobolev` for `1 ≤ p` and
separable `Y`. -/
theorem memWeakStarSobolev_iff_memReshetnyakWeakStarSobolev {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y} :
    MemWeakStarSobolev Ω p f ↔ MemReshetnyakWeakStarSobolev Ω p f :=
  ⟨fun hf ↦ hf.memReshetnyakWeakStarSobolev hp, fun hf ↦ hf.memWeakStarSobolev hp⟩

/-- Set equality $W^{1,p}_*(\Omega; Y^*) = R^{1,p}_*(\Omega; Y^*)$ for `1 ≤ p` and separable
Banach space `Y`. -/
theorem weakStarSobolevSet_eq_reshetnyakWeakStarSobolevSet (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weakStarSobolevSet Y Ω p = reshetnyakWeakStarSobolevSet Y Ω p := by
  ext f
  simp only [mem_weakStarSobolevSet, mem_reshetnyakWeakStarSobolevSet,
    memWeakStarSobolev_iff_memReshetnyakWeakStarSobolev hp]

/-- For `n ≥ 1`, `1 ≤ p`, separable `Y`, and `f ∈ R^{1,p}_*(Ω; Y*)`,
`‖f‖_{W^{1,p}_*} ≤ √n · ‖f‖_{R^{1,p}_*}`. -/
theorem weakStarSobolevSeminorm_le_sqrt_mul_reshetnyakWeakStarSobolevSeminorm [NeZero n]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y} (hf : MemReshetnyakWeakStarSobolev Ω p f) :
    weakStarSobolevSeminorm Ω p f ≤ Real.sqrt n * reshetnyakWeakStarSobolevSeminorm Ω p f := by
  have hsqrt1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (NeZero.pos n))
  have hpos : 0 < Real.sqrt n := zero_lt_one.trans_le hsqrt1
  obtain ⟨hf_blp, _, g₀, hg₀⟩ := memReshetnyakWeakStarSobolev_def Ω p f ▸ hf
  rw [weakStarSobolevSeminorm_def, reshetnyakWeakStarSobolevSeminorm_def, mul_add]
  refine add_le_add (le_mul_of_one_le_left ENNReal.toReal_nonneg hsqrt1) ?_
  rcases subsingleton_or_nontrivial Y with hsubY | hntY
  · have : Subsingleton (StrongDual ℝ Y) :=
      ⟨fun α β ↦ ContinuousLinearMap.ext fun y ↦ by
        rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
    have hgrad0 : weakStarGradNorm Ω p f = 0 := by
      ext x
      rw [weakStarGradNorm_def]
      have h0 : ∀ j : Fin n, weakStarPartialDeriv Ω p f j x = 0 :=
        fun _ ↦ Subsingleton.elim _ _
      simp [h0]
    rw [hgrad0, eLpNorm_zero, ENNReal.toReal_zero]
    exact mul_nonneg hpos.le
      (le_csInf ⟨_, ⟨g₀, hg₀, rfl⟩⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ ENNReal.toReal_nonneg)
  · choose _ fj _ _ hfj hfj_bound _ using fun j : Fin n ↦
      exists_aclAlong_rep_and_weakStarPartialDeriv_of_memReshetnyakWeakStarSobolev hp hf j
    have hgrad_ae := weakStarGradNorm_ae_eq_of_hasWeakStarPartialDeriv hp hf_blp hfj
    rw [← div_le_iff₀' hpos]
    refine le_csInf ⟨(eLpNorm g₀ p (resVol Ω)).toReal, ⟨g₀, hg₀, rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [div_le_iff₀' hpos]
    obtain ⟨hg_lp, _⟩ := isWeakStarUpperGradient_iff.1 hg
    have hae_le : ∀ᵐ x ∂resVol Ω,
        ‖weakStarGradNorm Ω p f x‖ ≤ ‖(Real.sqrt n • g) x‖ := by
      filter_upwards [hgrad_ae, hg.ae_nonneg,
        ae_all_iff.2 fun j ↦ hfj_bound j g hg hg.ae_nonneg] with x hx_eq hx_nn hx_fj
      have hsum : ∑ j : Fin n, ‖fj j x‖ ^ 2 ≤ (Real.sqrt n * g x) ^ 2 := by
        calc ∑ j : Fin n, ‖fj j x‖ ^ 2
            ≤ ∑ _ : Fin n, g x ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx_fj j) 2
          _ = Real.sqrt n ^ 2 * g x ^ 2 := by simp [Real.sq_sqrt (Nat.cast_nonneg n)]
          _ = (Real.sqrt n * g x) ^ 2 := (mul_pow _ _ 2).symm
      have hgrad_nn : 0 ≤ weakStarGradNorm Ω p f x := by
        rw [weakStarGradNorm_def]; exact Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg hgrad_nn, hx_eq, Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hpos.le hx_nn)]
      exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg hpos.le hx_nn))
    have heLp_le : eLpNorm (weakStarGradNorm Ω p f) p (resVol Ω) ≤
        eLpNorm (Real.sqrt n • g) p (resVol Ω) :=
      eLpNorm_mono_ae (hf.memWeakStarSobolev hp).memLp_weakStarGradNorm.aestronglyMeasurable
        hae_le
    refine (ENNReal.toReal_mono (hg_lp.const_smul (Real.sqrt n)).eLpNorm_lt_top.ne
      heLp_le).trans_eq ?_
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg (Real.sqrt_nonneg n)]

/-- **Equality $W^{1,p}_*(\Omega; Y^*) = R^{1,p}_*(\Omega; Y^*)$ and seminorm equivalence** for
`n ≥ 1`, `1 ≤ p`, and separable Banach space `Y`. -/
theorem weakStarSobolev_eq_reshetnyakWeakStarSobolev_and_seminorm_bounds [NeZero n] (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weakStarSobolevSet Y Ω p = reshetnyakWeakStarSobolevSet Y Ω p ∧
      ∀ f ∈ weakStarSobolevSet Y Ω p,
        reshetnyakWeakStarSobolevSeminorm Ω p f ≤ weakStarSobolevSeminorm Ω p f ∧
        weakStarSobolevSeminorm Ω p f ≤
          Real.sqrt n * reshetnyakWeakStarSobolevSeminorm Ω p f := by
  refine ⟨weakStarSobolevSet_eq_reshetnyakWeakStarSobolevSet Y Ω hp, fun f hf ↦ ?_⟩
  rw [mem_weakStarSobolevSet] at hf
  exact ⟨reshetnyakWeakStarSobolevSeminorm_le_weakStarSobolevSeminorm hp hf,
    weakStarSobolevSeminorm_le_sqrt_mul_reshetnyakWeakStarSobolevSeminorm hp
      (hf.memReshetnyakWeakStarSobolev hp)⟩

/-- Equivalence between `MemWeakStarSobolev` and `MemReshetnyakSobolev` for `1 ≤ p` and separable
Banach space `Y`. -/
theorem memWeakStarSobolev_iff_memReshetnyakSobolev {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y} :
    MemWeakStarSobolev Ω p f ↔ MemReshetnyakSobolev Ω p f :=
  (memWeakStarSobolev_iff_memReshetnyakWeakStarSobolev hp).trans
    (memReshetnyakWeakStarSobolev_iff_memReshetnyakSobolev hp)

/-- **Equality $W^{1,p}_*(\Omega; Y^*) = R^{1,p}(\Omega; Y^*)$** for any open set
`Ω ⊆ EuclideanSpace ℝ (Fin n)`, `1 ≤ p`, and separable Banach space `Y`. -/
theorem weakStarSobolevSet_eq_reshetnyakSobolevSet (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weakStarSobolevSet Y Ω p = reshetnyakSobolevSet (StrongDual ℝ Y) Ω p :=
  (weakStarSobolevSet_eq_reshetnyakWeakStarSobolevSet Y Ω hp).trans
    (reshetnyakWeakStarSobolevSet_eq_reshetnyakSobolevSet Y Ω hp)

/-- **Quantitative equality $W^{1,p}_*(\Omega; Y^*) = R^{1,p}(\Omega; Y^*)$ and seminorm bounds**
for `n ≥ 1`, `1 ≤ p`, and separable Banach space `Y`. -/
theorem weakStarSobolev_eq_reshetnyakSobolev_and_seminorm_bounds [NeZero n] (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weakStarSobolevSet Y Ω p = reshetnyakSobolevSet (StrongDual ℝ Y) Ω p ∧
      ∀ f ∈ weakStarSobolevSet Y Ω p,
        (1 / Real.sqrt n) * reshetnyakSobolevSeminorm Ω p f ≤ weakStarSobolevSeminorm Ω p f ∧
        weakStarSobolevSeminorm Ω p f ≤ Real.sqrt n * reshetnyakSobolevSeminorm Ω p f := by
  have hpos : 0 < Real.sqrt n := Real.sqrt_pos_of_pos (Nat.cast_pos.2 (NeZero.pos n))
  refine ⟨weakStarSobolevSet_eq_reshetnyakSobolevSet Y Ω hp, fun f hf ↦ ?_⟩
  rw [mem_weakStarSobolevSet] at hf
  have hfRstar : MemReshetnyakWeakStarSobolev Ω p f := hf.memReshetnyakWeakStarSobolev hp
  have hfR : MemReshetnyakSobolev Ω p f := hfRstar.memReshetnyakSobolev hp
  refine ⟨?_, ?_⟩
  · rw [one_div_mul_eq_div, div_le_iff₀' hpos]
    calc reshetnyakSobolevSeminorm Ω p f
        ≤ Real.sqrt n * reshetnyakWeakStarSobolevSeminorm Ω p f :=
          reshetnyakSobolevSeminorm_le_sqrt_mul_reshetnyakWeakStarSobolevSeminorm hp hfRstar
      _ ≤ Real.sqrt n * weakStarSobolevSeminorm Ω p f :=
          mul_le_mul_of_nonneg_left
            (reshetnyakWeakStarSobolevSeminorm_le_weakStarSobolevSeminorm hp hf) hpos.le
  · calc weakStarSobolevSeminorm Ω p f
        ≤ Real.sqrt n * reshetnyakWeakStarSobolevSeminorm Ω p f :=
          weakStarSobolevSeminorm_le_sqrt_mul_reshetnyakWeakStarSobolevSeminorm hp hfRstar
      _ ≤ Real.sqrt n * reshetnyakSobolevSeminorm Ω p f :=
          mul_le_mul_of_nonneg_left
            (reshetnyakWeakStarSobolevSeminorm_le_reshetnyakSobolevSeminorm hfR) hpos.le

end MainEquivalences

end ReshetnyakToWeakStar

end Papers.arxiv_2106_15449
