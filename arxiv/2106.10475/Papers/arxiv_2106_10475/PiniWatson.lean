module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10475.Convergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Pini–Watson Balls, Watson Kernel, and the Caloric Mean Value Theorem

This module formalizes the Pini–Watson ball $\Omega_r(z_0)$, the Watson kernel $W(x, t) =
\frac{1}{4}(|x|/t)^2$, the Pini–Watson average operator $M_r(u)(z_0)$, its linearity,
normalization, and strict monotonicity, and the Mean Value Theorem for caloric functions
(`arXiv:2106.10475v1`, Appendix B, `Theorem A2.1`, implications `(iii) → (i)` and `(i) → (ii)`).

## Main declarations

* `Papers.arxiv_2106_10475.piniWatsonBall`, `Papers.arxiv_2106_10475.watsonKernel`,
  `Papers.arxiv_2106_10475.piniWatsonAverage`: Pini–Watson balls $\Omega_r(z_0)$, Watson kernel
  $W$, and average operator $M_r(u)(z_0)$.
* `Papers.arxiv_2106_10475.mem_piniWatsonBall_iff_geom`: explicit parabolic–logarithmic
  characterization of $\Omega_r(z_0)$ for $N \ge 1$ and $r > 0$.
* `Papers.arxiv_2106_10475.integrableOn_watsonKernel_sub`: local integrability of
  $\zeta \mapsto W(z_0 - \zeta)$ on $\Omega_r(z_0)$.
* `Papers.arxiv_2106_10475.piniWatsonAverage_const_one`,
  `Papers.arxiv_2106_10475.piniWatsonAverage_const`,
  `Papers.arxiv_2106_10475.piniWatsonAverage_add`,
  `Papers.arxiv_2106_10475.piniWatsonAverage_sub`,
  `Papers.arxiv_2106_10475.piniWatsonAverage_smul`,
  `Papers.arxiv_2106_10475.piniWatsonAverage_lt_of_lt_on`: normalization, linearity, and strict
  monotonicity of $M_r$.
* `Papers.arxiv_2106_10475.piniWatsonAverage_eq_of_isCaloricOn`,
  `Papers.arxiv_2106_10475.eventually_piniWatsonAverage_eq_of_forall_closure_subset`:
  Theorem `A2.1` `(iii) → (i)` and `(i) → (ii)`.

## Source correspondence

* Appendix B (`dirichlet.tex`, lines 340–350): Pini–Watson ball $\Omega_r(z_0)$, Watson kernel
  $W(x, t)$, and average operator $M_r(u)(z_0)$.
* Appendix B (`dirichlet.tex`, lines 352–364, Theorem `\ref{A2.1}`): Mean Value Theorem for
  caloric functions.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Interval

/-! ### 1. Pini–Watson Ball $\Omega_r(z_0)$ and Watson Kernel $W(z)$ -/

/-- The Pini–Watson ball $\Omega_r(z_0) = \{z \in \mathbb{R}^{N+1} : \Gamma(z_0 - z) >
(4\pi r)^{-N/2}\}$ with pole at $z_0$ and radius $r$. -/
def piniWatsonBall {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) : Set (SpaceTime N) :=
  {z | (4 * Real.pi * r) ^ (-(N : ℝ) / 2) < gaussWeierstrassKernel (z₀ - z)}

/-- Set-level unfolding of `piniWatsonBall`. -/
theorem piniWatsonBall_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    piniWatsonBall z₀ r =
      {z | (4 * Real.pi * r) ^ (-(N : ℝ) / 2) < gaussWeierstrassKernel (z₀ - z)} := by
  rw [piniWatsonBall]

@[simp, grind =]
theorem mem_piniWatsonBall_iff {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} :
    z ∈ piniWatsonBall z₀ r ↔
      (4 * Real.pi * r) ^ (-(N : ℝ) / 2) < gaussWeierstrassKernel (z₀ - z) := by
  rw [piniWatsonBall, mem_ofPred_eq]

/-- Translation characterization of $\Omega_r(z_0)$ via $z - z_0 \in \Omega_r(0)$. -/
theorem mem_piniWatsonBall_iff_sub {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} :
    z ∈ piniWatsonBall z₀ r ↔ z - z₀ ∈ piniWatsonBall 0 r := by
  simp only [mem_piniWatsonBall_iff, zero_sub, neg_sub]

/-- The Pini–Watson ball $\Omega_r(z_0)$ is the left translate $z_0 + \Omega_r(0)$. -/
theorem piniWatsonBall_eq_image_add {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    piniWatsonBall z₀ r = (fun w ↦ z₀ + w) '' piniWatsonBall 0 r := by
  ext z
  refine ⟨fun hz ↦ ⟨z - z₀, mem_piniWatsonBall_iff_sub.mp hz, add_sub_cancel z₀ z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  rwa [mem_piniWatsonBall_iff_sub, add_sub_cancel_left]

/-- **Geometric characterization of the Pini–Watson ball.** For $N \ge 1$ and $r > 0$,
$z \in \Omega_r(z_0)$ if and only if $0 < t_0 - t < r$ and
$|x - x_0|^2 < 2 N (t_0 - t) \log(r / (t_0 - t))$. -/
theorem mem_piniWatsonBall_iff_geom {N : ℕ} (hN : 1 ≤ N) {z₀ z : SpaceTime N} {r : ℝ}
    (hr : 0 < r) :
    z ∈ piniWatsonBall z₀ r ↔
      0 < z₀.2 - z.2 ∧ z₀.2 - z.2 < r ∧
        ‖z.1 - z₀.1‖ ^ 2 < 2 * (N : ℝ) * (z₀.2 - z.2) * Real.log (r / (z₀.2 - z.2)) := by
  rw [mem_piniWatsonBall_iff]
  have h4πr : 0 < 4 * Real.pi * r := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hexp_neg : -(N : ℝ) / 2 < 0 := by linarith
  constructor
  · intro hlt
    have hpos_K : 0 < gaussWeierstrassKernel (z₀ - z) :=
      lt_of_le_of_lt (Real.rpow_nonneg h4πr.le _) hlt
    have hs_pos : 0 < z₀.2 - z.2 := by
      by_contra hle; push Not at hle
      rw [gaussWeierstrassKernel_of_nonpos (show (z₀ - z).2 ≤ 0 from hle)] at hpos_K
      exact lt_irrefl 0 hpos_K
    rw [gaussWeierstrassKernel_of_pos (show 0 < (z₀ - z).2 from hs_pos),
      TauCeti.heatKernel_apply, finrank_euclideanSpace_fin] at hlt
    change (4 * Real.pi * r) ^ (-(N : ℝ) / 2) <
      (4 * Real.pi * (z₀.2 - z.2)) ^ (-(N : ℝ) / 2) *
        Real.exp (-‖z₀.1 - z.1‖ ^ 2 / (4 * (z₀.2 - z.2))) at hlt
    set s : ℝ := z₀.2 - z.2
    have h4πs : 0 < 4 * Real.pi * s := by positivity
    have hs_lt_r : s < r := by
      by_contra hge; push Not at hge
      have hpow_le : (4 * Real.pi * s) ^ (-(N : ℝ) / 2) ≤ (4 * Real.pi * r) ^ (-(N : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos h4πr (by nlinarith) hexp_neg.le
      have hexp_le : Real.exp (-‖z₀.1 - z.1‖ ^ 2 / (4 * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      nlinarith [Real.rpow_pos_of_pos h4πs (-(N : ℝ) / 2)]
    refine ⟨hs_pos, hs_lt_r, ?_⟩
    have hdiv_lt : (r / s) ^ (-(N : ℝ) / 2) < Real.exp (-‖z₀.1 - z.1‖ ^ 2 / (4 * s)) := by
      have h1 : (4 * Real.pi * r) ^ (-(N : ℝ) / 2) / (4 * Real.pi * s) ^ (-(N : ℝ) / 2) <
          Real.exp (-‖z₀.1 - z.1‖ ^ 2 / (4 * s)) :=
        (div_lt_iff₀' (Real.rpow_pos_of_pos h4πs _)).mpr hlt
      rw [← Real.div_rpow h4πr.le h4πs.le,
        show (4 * Real.pi * r) / (4 * Real.pi * s) = r / s by field_simp] at h1
      exact h1
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (div_pos hr hs_pos) _) hdiv_lt
    rw [Real.log_rpow (div_pos hr hs_pos), Real.log_exp, lt_div_iff₀ (by positivity)] at hlog
    rw [norm_sub_rev]
    linarith
  · rintro ⟨hs_pos, hs_lt_r, hnorm⟩
    set s : ℝ := z₀.2 - z.2
    have h4πs : 0 < 4 * Real.pi * s := by positivity
    rw [gaussWeierstrassKernel_of_pos (show 0 < (z₀ - z).2 from hs_pos),
      TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    change (4 * Real.pi * r) ^ (-(N : ℝ) / 2) <
      (4 * Real.pi * s) ^ (-(N : ℝ) / 2) * Real.exp (-‖z₀.1 - z.1‖ ^ 2 / (4 * s))
    have hlog : (-(N : ℝ) / 2) * Real.log (r / s) < -‖z₀.1 - z.1‖ ^ 2 / (4 * s) := by
      rw [lt_div_iff₀ (by positivity), norm_sub_rev]
      linarith
    have hexp : (r / s) ^ (-(N : ℝ) / 2) < Real.exp (-‖z₀.1 - z.1‖ ^ 2 / (4 * s)) := by
      rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (div_pos hr hs_pos) _) (Real.exp_pos _),
        Real.log_rpow (div_pos hr hs_pos), Real.log_exp]
      exact hlog
    rw [show r / s = (4 * Real.pi * r) / (4 * Real.pi * s) by field_simp,
      Real.div_rpow h4πr.le h4πs.le, div_lt_iff₀' (Real.rpow_pos_of_pos h4πs _)] at hexp
    exact hexp

/-- Every point $z \in \Omega_r(z_0)$ has strictly earlier time coordinate $z.2 < z_0.2$. -/
theorem snd_lt_of_mem_piniWatsonBall {N : ℕ} (hN : 1 ≤ N) {z₀ z : SpaceTime N} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ piniWatsonBall z₀ r) :
    z.2 < z₀.2 :=
  sub_pos.mp ((mem_piniWatsonBall_iff_geom hN hr).mp hz).1

/-- For $N \ge 1$ and $r > 0$, the Pini–Watson ball $\Omega_r(z_0)$ is nonempty. -/
theorem nonempty_piniWatsonBall {N : ℕ} (hN : 1 ≤ N) (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    (piniWatsonBall z₀ r).Nonempty := by
  refine ⟨(z₀.1, z₀.2 - r / 2), (mem_piniWatsonBall_iff_geom hN hr).mpr ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hsub : z₀.2 - (z₀.2 - r / 2) = r / 2 := by ring
  rw [hsub, sub_self, norm_zero, zero_pow two_ne_zero,
    show r / (r / 2) = 2 by field_simp]
  refine ⟨half_pos hr, half_lt_self hr, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- Every Pini–Watson ball $\Omega_r(z_0)$ is open in $\mathbb{R}^{N+1}$. -/
theorem isOpen_piniWatsonBall {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    IsOpen (piniWatsonBall z₀ r) := by
  set c : ℝ := (4 * Real.pi * r) ^ (-(N : ℝ) / 2)
  rcases lt_or_ge c 0 with hc | hc
  · have huniv : piniWatsonBall z₀ r = univ :=
      eq_univ_of_forall fun z ↦ hc.trans_le (gaussWeierstrassKernel_nonneg (z₀ - z))
    rw [huniv]; exact isOpen_univ
  · have heq : piniWatsonBall z₀ r =
        {z | 0 < z₀.2 - z.2} ∩ {z | c < gaussWeierstrassKernel (z₀ - z)} := by
      ext z
      simp only [mem_piniWatsonBall_iff, mem_inter_iff, mem_ofPred_eq, c]
      refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
      have hpos : 0 < gaussWeierstrassKernel (z₀ - z) := hc.trans_lt h
      by_contra hle; push Not at hle
      rw [gaussWeierstrassKernel_of_nonpos (show (z₀ - z).2 ≤ 0 from hle)] at hpos
      exact lt_irrefl 0 hpos
    rw [heq]
    have hopen1 : IsOpen {z : SpaceTime N | 0 < z₀.2 - z.2} :=
      isOpen_lt continuous_const (continuous_const.sub continuous_snd)
    have hcont : ContinuousOn (fun z : SpaceTime N ↦ gaussWeierstrassKernel (z₀ - z))
        {z | 0 < z₀.2 - z.2} :=
      contDiffOn_gaussWeierstrassKernel.continuousOn.comp
        (continuous_const.sub continuous_id).continuousOn fun z (hz : 0 < z₀.2 - z.2) h0 ↦ by
          have h2 : (z₀ - z).2 = 0 := congrArg Prod.snd h0
          simp only [Prod.snd_sub] at h2; linarith
    exact hcont.isOpen_inter_preimage hopen1 isOpen_Ioi

/-- Every point of $\overline{\Omega_r(z_0)}$ satisfies $0 \le t_0 - t \le r$ and
$|x - x_0|^2 \le 2 N r$. -/
theorem closure_piniWatsonBall_subset_box {N : ℕ} (hN : 1 ≤ N) (z₀ : SpaceTime N) {r : ℝ}
    (hr : 0 < r) :
    closure (piniWatsonBall z₀ r) ⊆
      {z | 0 ≤ z₀.2 - z.2 ∧ z₀.2 - z.2 ≤ r ∧ ‖z.1 - z₀.1‖ ^ 2 ≤ 2 * (N : ℝ) * r} := by
  have hsub : piniWatsonBall z₀ r ⊆
      {z | 0 ≤ z₀.2 - z.2 ∧ z₀.2 - z.2 ≤ r ∧ ‖z.1 - z₀.1‖ ^ 2 ≤ 2 * (N : ℝ) * r} := by
    intro z hz
    obtain ⟨hs0, hsr, hnorm⟩ := (mem_piniWatsonBall_iff_geom hN hr).mp hz
    set s : ℝ := z₀.2 - z.2
    have hlog : Real.log (r / s) ≤ r / s :=
      (Real.log_le_sub_one_of_pos (div_pos hr hs0)).trans (by linarith)
    have hmul : 2 * (N : ℝ) * s * Real.log (r / s) ≤ 2 * (N : ℝ) * r := by
      calc 2 * (N : ℝ) * s * Real.log (r / s)
          ≤ 2 * (N : ℝ) * s * (r / s) := by gcongr
        _ = 2 * (N : ℝ) * r := by field_simp
    exact ⟨hs0.le, hsr.le, hnorm.le.trans hmul⟩
  refine closure_minimal hsub ?_
  exact (isClosed_le continuous_const (continuous_const.sub continuous_snd)).inter
    ((isClosed_le (continuous_const.sub continuous_snd) continuous_const).inter
      (isClosed_le ((continuous_fst.sub continuous_const).norm.pow 2) continuous_const))

/-- For $N \ge 1$ and $r > 0$, the Pini–Watson ball $\Omega_r(z_0)$ is metrically bounded. -/
theorem isBounded_piniWatsonBall {N : ℕ} (hN : 1 ≤ N) (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded (piniWatsonBall z₀ r) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖z₀‖ + r + (2 * (N : ℝ) * r + 1), fun z hz ↦ ?_⟩
  obtain ⟨hs0, hsr, hx2⟩ := closure_piniWatsonBall_subset_box hN z₀ hr (subset_closure hz)
  have hx : ‖z.1 - z₀.1‖ ≤ 2 * (N : ℝ) * r + 1 := by
    nlinarith [norm_nonneg (z.1 - z₀.1)]
  have ht : |z.2 - z₀.2| ≤ r := by
    rw [abs_sub_comm, abs_of_nonneg hs0]; exact hsr
  have hsub : ‖z - z₀‖ ≤ r + (2 * (N : ℝ) * r + 1) := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (hx.trans (le_add_of_nonneg_left hr.le))
      (ht.trans (le_add_of_nonneg_right (by positivity)))
  calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
    _ ≤ ‖z₀‖ + r + (2 * (N : ℝ) * r + 1) := by linarith

/-- For $N \ge 1$ and $r > 0$, the closure $\overline{\Omega_r(z_0)}$ is compact. -/
theorem isCompact_closure_piniWatsonBall {N : ℕ} (hN : 1 ≤ N) (z₀ : SpaceTime N) {r : ℝ}
    (hr : 0 < r) :
    IsCompact (closure (piniWatsonBall z₀ r)) :=
  (isBounded_piniWatsonBall hN z₀ hr).isCompact_closure

/-- Quantitative shrinking of $\overline{\Omega_r(z_0)}$ into any Euclidean ball around $z_0$. -/
theorem closure_piniWatsonBall_subset_of_lt {N : ℕ} (hN : 1 ≤ N) (z₀ : SpaceTime N) {r δ : ℝ}
    (hr : 0 < r) (hrδ : r < δ) (hxδ : 2 * (N : ℝ) * r < δ ^ 2) :
    closure (piniWatsonBall z₀ r) ⊆ Metric.ball z₀ δ := by
  intro z hz
  obtain ⟨hs0, hsr, hx2⟩ := closure_piniWatsonBall_subset_box hN z₀ hr hz
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm]
    nlinarith [norm_nonneg (z.1 - z₀.1), hrδ]
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hs0]
    exact hsr.trans_lt hrδ

/-- Every neighborhood of $z_0$ contains $\overline{\Omega_r(z_0)}$ for all sufficiently small
$r > 0$. -/
theorem exists_closure_piniWatsonBall_subset {N : ℕ} (hN : 1 ≤ N) {z₀ : SpaceTime N}
    {U : Set (SpaceTime N)} (hU : U ∈ 𝓝 z₀) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → closure (piniWatsonBall z₀ r) ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r₀ : ℝ := min (δ / 2) (δ ^ 2 / (2 * (N : ℝ) + 1))
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ) (by positivity)
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦
    (closure_piniWatsonBall_subset_of_lt hN z₀ hr ?_ ?_).trans hball⟩
  · exact hrr₀.trans_le ((min_le_left _ _).trans (half_lt_self hδ).le)
  · have hlt : r < δ ^ 2 / (2 * (N : ℝ) + 1) := hrr₀.trans_le (min_le_right _ _)
    have hmul : (2 * (N : ℝ) + 1) * r < δ ^ 2 := (lt_div_iff₀' (by positivity)).mp hlt
    nlinarith

/-- The Watson kernel $W(x, t) = \frac{1}{4}(|x|/t)^2$ on $\mathbb{R}^N \times \mathbb{R}$. -/
def watsonKernel {N : ℕ} (z : SpaceTime N) : ℝ :=
  (1 / 4) * (‖z.1‖ / z.2) ^ 2

/-- Pointwise unfolding of `watsonKernel`. -/
theorem watsonKernel_def {N : ℕ} (z : SpaceTime N) :
    watsonKernel z = (1 / 4) * (‖z.1‖ / z.2) ^ 2 := by
  rw [watsonKernel]

@[simp, grind =]
theorem watsonKernel_apply {N : ℕ} (z : SpaceTime N) :
    watsonKernel z = (1 / 4) * (‖z.1‖ / z.2) ^ 2 := by
  rw [watsonKernel]

/-- The Watson kernel is everywhere nonnegative. -/
theorem watsonKernel_nonneg {N : ℕ} (z : SpaceTime N) : 0 ≤ watsonKernel z := by
  rw [watsonKernel_apply]; positivity

/-- The Watson kernel is even: $W(-z) = W(z)$. -/
theorem watsonKernel_neg {N : ℕ} (z : SpaceTime N) : watsonKernel (-z) = watsonKernel z := by
  simp [watsonKernel_apply, div_neg]

/-- Integrability of the shifted Watson kernel $\zeta \mapsto W(z_0 - \zeta)$ on
$\Omega_r(z_0)$ for $N \ge 1$ and $r > 0$. -/
theorem integrableOn_watsonKernel_sub {N : ℕ} (hN : 1 ≤ N) (z₀ : SpaceTime N) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun ζ ↦ watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume := by
  have hvol : (volume : Measure (SpaceTime N)) =
      (volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume :=
    Measure.volume_eq_prod (EuclideanSpace ℝ (Fin N)) ℝ
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (SpaceTime N)) := by
    rw [hvol]; infer_instance
  let D : Set (SpaceTime N) :=
    {z | 0 < z.2 ∧ z.2 < r ∧ ‖z.1‖ ^ 2 < 2 * (N : ℝ) * z.2 * Real.log (r / z.2)}
  have hD_pre : (fun ζ : SpaceTime N ↦ z₀ - ζ) ⁻¹' D = piniWatsonBall z₀ r := by
    ext ζ
    simp only [mem_preimage, mem_piniWatsonBall_iff_geom hN hr, Prod.fst_sub, Prod.snd_sub,
      norm_sub_rev, D, mem_ofPred_eq]
  have hD_open : IsOpen D := by
    have hpre : (Neg.neg : SpaceTime N → SpaceTime N) ⁻¹' piniWatsonBall 0 r = D := by
      ext z
      simp only [mem_preimage, mem_piniWatsonBall_iff_geom hN hr, Prod.fst_neg, Prod.snd_neg,
        Prod.fst_zero, Prod.snd_zero, zero_sub, sub_zero, neg_neg, norm_neg, D, mem_ofPred_eq]
    rw [← hpre]; exact (isOpen_piniWatsonBall 0 r).preimage continuous_neg
  have hw_cont : ContinuousOn (watsonKernel (N := N)) {z | z.2 ≠ 0} := by
    rw [show (watsonKernel (N := N)) = fun z : SpaceTime N ↦ (1 / 4) * (‖z.1‖ / z.2) ^ 2
      from funext watsonKernel_apply]
    exact continuousOn_const.mul ((continuous_fst.norm.continuousOn.div continuous_snd.continuousOn
      fun _ hz ↦ hz).pow 2)
  have hw_meas : AEStronglyMeasurable (D.indicator (watsonKernel (N := N))) volume :=
    (aestronglyMeasurable_indicator_iff hD_open.measurableSet).mpr
      ((hw_cont.mono fun z (hz : z ∈ D) ↦ hz.1.ne').aestronglyMeasurable hD_open.measurableSet)
  rw [← integrable_indicator_iff (isOpen_piniWatsonBall z₀ r).measurableSet]
  have hind_eq : (piniWatsonBall z₀ r).indicator (fun ζ ↦ watsonKernel (z₀ - ζ)) =
      (D.indicator (watsonKernel (N := N))) ∘ (fun ζ : SpaceTime N ↦ z₀ - ζ) := by
    ext ζ
    simp only [Function.comp_apply, indicator, ← hD_pre, mem_preimage]
    split_ifs <;> rfl
  rw [hind_eq, (Measure.measurePreserving_sub_left (volume : Measure (SpaceTime N))
    z₀).integrable_comp_emb (MeasurableEquiv.subLeft z₀).measurableEmbedding, hvol]
  refine (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mp ?_
  have hmeas_swap : AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ D.indicator (watsonKernel (N := N)) (p.2, p.1))
      (volume.prod volume) :=
    hw_meas.comp_measurePreserving Measure.measurePreserving_swap
  change Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ D.indicator (watsonKernel (N := N)) (p.2, p.1))
      (volume.prod volume)
  rw [integrable_prod_iff hmeas_swap]
  dsimp only
  let R : ℝ → ℝ := fun s ↦ Real.sqrt (2 * (N : ℝ) * s * Real.log (r / s))
  have hR_sq : ∀ s ∈ Ioo 0 r, R s ^ 2 = 2 * (N : ℝ) * s * Real.log (r / s) := fun s hs ↦ by
    have hs0 := hs.1
    have hlog : 0 ≤ Real.log (r / s) := Real.log_nonneg ((one_le_div hs0).mpr hs.2.le)
    exact Real.sq_sqrt (by positivity)
  have hslice_eq : ∀ (s : ℝ) (η : EuclideanSpace ℝ (Fin N)),
      D.indicator (watsonKernel (N := N)) (η, s) =
        if s ∈ Ioo 0 r then (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s)).indicator
          (fun x ↦ watsonKernel (x, s)) η else 0 := by
    intro s η
    by_cases hs : s ∈ Ioo 0 r
    · simp only [hs, ↓reduceIte]
      have hmem : (η, s) ∈ D ↔ η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s) := by
        simp only [D, mem_ofPred_eq, hs.1, hs.2, true_and, mem_ball, dist_zero_right]
        constructor
        · intro hlt
          by_contra hge; push Not at hge
          have hsq : R s ^ 2 ≤ ‖η‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
          rw [hR_sq s hs] at hsq; linarith
        · intro hlt
          have hsq : ‖η‖ ^ 2 < R s ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
          rwa [hR_sq s hs] at hsq
      by_cases hη : η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s)
      · rw [indicator_of_mem (hmem.mpr hη), indicator_of_mem hη]
      · rw [indicator_of_notMem (fun hm ↦ hη (hmem.mp hm)), indicator_of_notMem hη]
    · simp only [hs, ↓reduceIte]
      exact indicator_of_notMem (a := (η, s)) (s := D) (fun hm ↦ hs ⟨hm.1, hm.2.1⟩) _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hE_nontriv : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simpa [finrank_euclideanSpace_fin] using Nat.succ_le_iff.mp hN)
  refine ⟨ae_of_all _ fun s ↦ ?_, ?_⟩
  · simp_rw [hslice_eq]
    split_ifs with hs
    · rw [integrable_indicator_iff measurableSet_ball]
      have hcont_s : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ watsonKernel (x, s)) := by
        have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ watsonKernel (x, s)) univ :=
          hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ ↦ hs.1.ne'
        exact continuousOn_univ.mp h1
      exact (hcont_s.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R s))).mono_set
        ball_subset_closedBall
    · exact integrable_zero _ _ _
  · let C₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    let p : ℝ := (N : ℝ) / 2 + 1
    let α : ℝ := 1 / (4 * p)
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hα_pos : 0 < α := by dsimp [α]; positivity
    let C₁ : ℝ := C₀ * (2 * (N : ℝ)) ^ ((N : ℝ) / 2) * ((N : ℝ) / 2) *
      (α ^ (-p) * r ^ ((1 : ℝ) / 4)) * (max 1 r) ^ N
    have hC₁_nonneg : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hint_rpow : IntegrableOn (fun s : ℝ ↦ s ^ (-(3 : ℝ) / 4)) (Ioo 0 r) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
    refine (IntegrableOn.integrable_indicator (hint_rpow.const_mul C₁)
      measurableSet_Ioo).mono' hmeas_swap.norm.integral_prod_right' (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [hslice_eq]
    split_ifs with hs
    · rw [indicator_of_mem hs,
        integral_congr_ae (ae_of_all _ fun x ↦
          Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ watsonKernel_nonneg _) x)),
        integral_indicator measurableSet_ball]
      have hs0 := hs.1
      have hcont_s : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ watsonKernel (x, s)) := by
        have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ watsonKernel (x, s)) univ :=
          hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ ↦ hs0.ne'
        exact continuousOn_univ.mp h1
      have hpt : ∀ η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s),
          watsonKernel (η, s) ≤ (N : ℝ) * Real.log (r / s) / (2 * s) := by
        intro η hη
        rw [mem_ball, dist_zero_right] at hη
        have hsq : ‖η‖ ^ 2 ≤ R s ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hη.le 2
        rw [hR_sq s hs] at hsq
        simp only [watsonKernel_apply, div_pow, ← mul_div_assoc]
        have hdiv : ‖η‖ ^ 2 / s ^ 2 ≤ (2 * (N : ℝ) * s * Real.log (r / s)) / s ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg s)
        have hsimp : (1 / 4) * ((2 * (N : ℝ) * s * Real.log (r / s)) / s ^ 2) =
            (N : ℝ) * Real.log (r / s) / (2 * s) := by field_simp [hs0.ne']; norm_num
        rw [mul_div_assoc]; linarith
      have hvol_ball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s)) =
          R s ^ N * C₀ := by
        have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s)) =
            ENNReal.ofReal (R s) ^ N * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
          simpa [finrank_euclideanSpace_fin] using
            Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin N)))
              (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt_nonneg _)
        simp only [Measure.real, hball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (show 0 ≤ R s from Real.sqrt_nonneg _), C₀]
      have hball_le : ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s), watsonKernel (η, s) ≤
          (R s ^ N * C₀) * ((N : ℝ) * Real.log (r / s) / (2 * s)) := by
        calc ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s), watsonKernel (η, s)
            ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R s),
                (N : ℝ) * Real.log (r / s) / (2 * s) :=
              setIntegral_mono_on
                ((hcont_s.continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 (R s))).mono_set ball_subset_closedBall)
                (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball hpt
          _ = (R s ^ N * C₀) * ((N : ℝ) * Real.log (r / s) / (2 * s)) := by
              rw [setIntegral_const, smul_eq_mul, hvol_ball]
      have hlog_nonneg : 0 ≤ Real.log (r / s) := Real.log_nonneg ((one_le_div hs0).mpr hs.2.le)
      have hR_pow : R s ^ N = (2 * (N : ℝ) * s * Real.log (r / s)) ^ ((N : ℝ) / 2) := by
        rw [← Real.rpow_natCast (R s) N,
          show (N : ℝ) = 2 * ((N : ℝ) / 2) by ring,
          Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, hR_sq s hs]
        congr 1 <;> ring
      have hlog_bound : Real.log (r / s) ^ p ≤ α ^ (-p) * (r / s) ^ ((1 : ℝ) / 4) := by
        have h1 : α * Real.log (r / s) ≤ (r / s) ^ α := by
          rw [← Real.log_rpow (div_pos hr hs0)]
          exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos hr hs0) _)).trans
            (by linarith)
        have h2 : Real.log (r / s) ≤ α⁻¹ * (r / s) ^ α := by
          rw [inv_mul_eq_div, le_div_iff₀' hα_pos]; exact h1
        calc Real.log (r / s) ^ p ≤ (α⁻¹ * (r / s) ^ α) ^ p :=
              Real.rpow_le_rpow hlog_nonneg h2 hp_pos.le
          _ = (α⁻¹) ^ p * ((r / s) ^ α) ^ p :=
              Real.mul_rpow (inv_nonneg.mpr hα_pos.le) (Real.rpow_nonneg (div_pos hr hs0).le _)
          _ = α ^ (-p) * (r / s) ^ ((1 : ℝ) / 4) := by
              rw [Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le,
                ← Real.rpow_mul (div_pos hr hs0).le,
                (show α * p = (1 : ℝ) / 4 by dsimp [α]; field_simp [hp_pos.ne'])]
      have hcombine : (R s ^ N * C₀) * ((N : ℝ) * Real.log (r / s) / (2 * s)) ≤
          C₁ * s ^ (-(3 : ℝ) / 4) := by
        rw [hR_pow, Real.mul_rpow (by positivity) hlog_nonneg,
          Real.mul_rpow (by positivity) hs0.le]
        have hprod_log : Real.log (r / s) ^ ((N : ℝ) / 2) * Real.log (r / s) =
            Real.log (r / s) ^ p := by
          dsimp [p]; rw [Real.rpow_add_one' hlog_nonneg (by positivity)]
        have hinv4 : (s ^ ((1 : ℝ) / 4))⁻¹ = s ^ (-((1 : ℝ) / 4)) :=
          (Real.rpow_neg hs0.le _).symm
        have hs_pow : s ^ ((N : ℝ) / 2) * (1 / s) * (r / s) ^ ((1 : ℝ) / 4) =
            r ^ ((1 : ℝ) / 4) * s ^ ((N : ℝ) / 2 - 5 / 4) := by
          rw [Real.div_rpow hr.le hs0.le, one_div, ← Real.rpow_neg_one s,
            div_eq_mul_inv (r ^ ((1 : ℝ) / 4)), hinv4]
          calc s ^ ((N : ℝ) / 2) * s ^ (-1 : ℝ) * (r ^ ((1 : ℝ) / 4) * s ^ (-((1 : ℝ) / 4)))
              = r ^ ((1 : ℝ) / 4) * (s ^ ((N : ℝ) / 2) * s ^ (-1 : ℝ) * s ^ (-((1 : ℝ) / 4))) := by
                ring
            _ = r ^ ((1 : ℝ) / 4) * s ^ ((N : ℝ) / 2 - 5 / 4) := by
                rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
                congr 2; ring
        have hs_dom : s ^ ((N : ℝ) / 2 - 5 / 4) ≤ (max 1 r) ^ N * s ^ (-(3 : ℝ) / 4) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
          have hexp_ge : -(3 : ℝ) / 4 ≤ (N : ℝ) / 2 - 5 / 4 := by linarith
          rcases le_or_gt s 1 with hs1 | hs1
          · have hle : s ^ ((N : ℝ) / 2 - 5 / 4) ≤ s ^ (-(3 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hexp_ge
            have hmax : (1 : ℝ) ≤ (max 1 r) ^ N := one_le_pow₀ (le_max_left 1 r)
            nlinarith [Real.rpow_pos_of_pos hs0 (-(3 : ℝ) / 4)]
          · have h1 : s ^ ((N : ℝ) / 2 - 1 / 2) ≤ (max 1 r) ^ N := by
              calc s ^ ((N : ℝ) / 2 - 1 / 2) ≤ s ^ (N : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)
                _ ≤ (max 1 r) ^ (N : ℝ) :=
                    Real.rpow_le_rpow hs0.le (hs.2.le.trans (le_max_right 1 r)) hN_pos.le
                _ = (max 1 r) ^ N := Real.rpow_natCast _ _
            have hsplit : s ^ ((N : ℝ) / 2 - 5 / 4) * s ^ ((3 : ℝ) / 4) =
                s ^ ((N : ℝ) / 2 - 1 / 2) := by
              rw [← Real.rpow_add hs0]; congr 1; ring
            have hinv : s ^ (-(3 : ℝ) / 4) * s ^ ((3 : ℝ) / 4) = 1 := by
              rw [← Real.rpow_add hs0]; norm_num
            have hmul : s ^ ((N : ℝ) / 2 - 5 / 4) * s ^ ((3 : ℝ) / 4) ≤
                ((max 1 r) ^ N * s ^ (-(3 : ℝ) / 4)) * s ^ ((3 : ℝ) / 4) := by
              rw [hsplit, mul_assoc, hinv, mul_one]; exact h1
            exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hs0 _)
        have halg :
            ((2 * (N : ℝ)) ^ ((N : ℝ) / 2) * s ^ ((N : ℝ) / 2) * Real.log (r / s) ^ ((N : ℝ) / 2) *
              C₀) * ((N : ℝ) * Real.log (r / s) / (2 * s)) =
            C₀ * (2 * (N : ℝ)) ^ ((N : ℝ) / 2) * ((N : ℝ) / 2) *
              (Real.log (r / s) ^ p * (s ^ ((N : ℝ) / 2) * (1 / s))) := by
          rw [← hprod_log]; ring
        rw [halg]
        calc C₀ * (2 * (N : ℝ)) ^ ((N : ℝ) / 2) * ((N : ℝ) / 2) *
              (Real.log (r / s) ^ p * (s ^ ((N : ℝ) / 2) * (1 / s)))
            ≤ C₀ * (2 * (N : ℝ)) ^ ((N : ℝ) / 2) * ((N : ℝ) / 2) *
                ((α ^ (-p) * (r / s) ^ ((1 : ℝ) / 4)) * (s ^ ((N : ℝ) / 2) * (1 / s))) := by
              gcongr
          _ = C₀ * (2 * (N : ℝ)) ^ ((N : ℝ) / 2) * ((N : ℝ) / 2) *
                (α ^ (-p) * (s ^ ((N : ℝ) / 2) * (1 / s) * (r / s) ^ ((1 : ℝ) / 4))) := by ring
          _ = C₀ * (2 * (N : ℝ)) ^ ((N : ℝ) / 2) * ((N : ℝ) / 2) *
                (α ^ (-p) * (r ^ ((1 : ℝ) / 4) * s ^ ((N : ℝ) / 2 - 5 / 4))) := by rw [hs_pow]
          _ ≤ C₀ * (2 * (N : ℝ)) ^ ((N : ℝ) / 2) * ((N : ℝ) / 2) *
                (α ^ (-p) * (r ^ ((1 : ℝ) / 4) * ((max 1 r) ^ N * s ^ (-(3 : ℝ) / 4)))) := by
              gcongr
          _ = C₁ * s ^ (-(3 : ℝ) / 4) := by dsimp [C₁]; ring
      exact hball_le.trans hcombine
    · rw [indicator_of_notMem hs]; simp

/-- Any function continuous on $\overline{\Omega_r(z_0)}$ is integrable against the shifted
Watson kernel $\zeta \mapsto W(z_0 - \zeta)$ on $\Omega_r(z_0)$. -/
theorem integrableOn_mul_watsonKernel_sub_of_continuousOn {N : ℕ} (hN : 1 ≤ N)
    (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) {u : SpaceTime N → ℝ}
    (hu : ContinuousOn u (closure (piniWatsonBall z₀ r))) :
    IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume := by
  obtain ⟨M, hM⟩ := (isCompact_closure_piniWatsonBall hN z₀ hr).exists_bound_of_continuousOn hu
  have hmeas : AEStronglyMeasurable (fun ζ ↦ u ζ * watsonKernel (z₀ - ζ))
      (volume.restrict (piniWatsonBall z₀ r)) :=
    ((hu.mono subset_closure).aestronglyMeasurable
      (isOpen_piniWatsonBall z₀ r).measurableSet).mul
      (integrableOn_watsonKernel_sub hN z₀ hr).aestronglyMeasurable
  refine ((integrableOn_watsonKernel_sub hN z₀ hr).const_mul (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (isOpen_piniWatsonBall z₀ r).measurableSet] with ζ hζ
  rw [norm_mul, Real.norm_of_nonneg (watsonKernel_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((hM ζ (subset_closure hζ)).trans (le_max_left _ _))
    (watsonKernel_nonneg _)

/-! ### 2. Pini–Watson Average Operator $M_r(u)(z_0)$ -/

/-- The Pini–Watson average operator
$M_r(u)(z_0) = (4\pi r)^{-N/2} \int_{\Omega_r(z_0)} u(\zeta) W(z_0 - \zeta)\, d\zeta$. -/
def piniWatsonAverage {N : ℕ} (r : ℝ) (u : SpaceTime N → ℝ) (z₀ : SpaceTime N) : ℝ :=
  (1 / (4 * Real.pi * r)) ^ ((N : ℝ) / 2) *
    ∫ ζ in piniWatsonBall z₀ r, u ζ * watsonKernel (z₀ - ζ)

/-- Pointwise unfolding of `piniWatsonAverage`. -/
theorem piniWatsonAverage_def {N : ℕ} (r : ℝ) (u : SpaceTime N → ℝ) (z₀ : SpaceTime N) :
    piniWatsonAverage r u z₀ =
      (1 / (4 * Real.pi * r)) ^ ((N : ℝ) / 2) *
        ∫ ζ in piniWatsonBall z₀ r, u ζ * watsonKernel (z₀ - ζ) := by
  rw [piniWatsonAverage]

theorem piniWatsonAverage_apply {N : ℕ} (r : ℝ) (u : SpaceTime N → ℝ) (z₀ : SpaceTime N) :
    piniWatsonAverage r u z₀ =
      (1 / (4 * Real.pi * r)) ^ ((N : ℝ) / 2) *
        ∫ ζ in piniWatsonBall z₀ r, u ζ * watsonKernel (z₀ - ζ) := by
  rw [piniWatsonAverage]

/-- Scalar homogeneity of the Pini–Watson average operator:
$M_r(c \cdot u)(z_0) = c M_r(u)(z_0)$. -/
theorem piniWatsonAverage_smul {N : ℕ} (r c : ℝ) (u : SpaceTime N → ℝ) (z₀ : SpaceTime N) :
    piniWatsonAverage r (c • u) z₀ = c * piniWatsonAverage r u z₀ := by
  simp only [piniWatsonAverage_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  ring

/-- Additivity of the Pini–Watson average operator for integrable functions. -/
theorem piniWatsonAverage_add {N : ℕ} (r : ℝ) {u v : SpaceTime N → ℝ} (z₀ : SpaceTime N)
    (hu : IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume)
    (hv : IntegrableOn (fun ζ ↦ v ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume) :
    piniWatsonAverage r (u + v) z₀ = piniWatsonAverage r u z₀ + piniWatsonAverage r v z₀ := by
  simp only [piniWatsonAverage_apply, Pi.add_apply, add_mul]
  rw [integral_add hu hv, mul_add]

/-- Additivity of the Pini–Watson average operator for functions continuous on
$\overline{\Omega_r(z_0)}$. -/
theorem piniWatsonAverage_add_of_continuousOn {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {u v : SpaceTime N → ℝ} (z₀ : SpaceTime N)
    (hu : ContinuousOn u (closure (piniWatsonBall z₀ r)))
    (hv : ContinuousOn v (closure (piniWatsonBall z₀ r))) :
    piniWatsonAverage r (u + v) z₀ = piniWatsonAverage r u z₀ + piniWatsonAverage r v z₀ :=
  piniWatsonAverage_add r z₀ (integrableOn_mul_watsonKernel_sub_of_continuousOn hN z₀ hr hu)
    (integrableOn_mul_watsonKernel_sub_of_continuousOn hN z₀ hr hv)

/-- Subtractivity of the Pini–Watson average operator for integrable functions. -/
theorem piniWatsonAverage_sub {N : ℕ} (r : ℝ) {u v : SpaceTime N → ℝ} (z₀ : SpaceTime N)
    (hu : IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume)
    (hv : IntegrableOn (fun ζ ↦ v ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume) :
    piniWatsonAverage r (u - v) z₀ = piniWatsonAverage r u z₀ - piniWatsonAverage r v z₀ := by
  simp only [piniWatsonAverage_apply, Pi.sub_apply, sub_mul]
  rw [integral_sub hu hv, mul_sub]

/-- Subtractivity of the Pini–Watson average operator for functions continuous on
$\overline{\Omega_r(z_0)}$. -/
theorem piniWatsonAverage_sub_of_continuousOn {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {u v : SpaceTime N → ℝ} (z₀ : SpaceTime N)
    (hu : ContinuousOn u (closure (piniWatsonBall z₀ r)))
    (hv : ContinuousOn v (closure (piniWatsonBall z₀ r))) :
    piniWatsonAverage r (u - v) z₀ = piniWatsonAverage r u z₀ - piniWatsonAverage r v z₀ :=
  piniWatsonAverage_sub r z₀ (integrableOn_mul_watsonKernel_sub_of_continuousOn hN z₀ hr hu)
    (integrableOn_mul_watsonKernel_sub_of_continuousOn hN z₀ hr hv)

/-- Monotonicity of the Pini–Watson average operator. -/
theorem piniWatsonAverage_mono {N : ℕ} {r : ℝ} (hr : 0 < r) {u v : SpaceTime N → ℝ}
    (z₀ : SpaceTime N)
    (hu : IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume)
    (hv : IntegrableOn (fun ζ ↦ v ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume)
    (hle : ∀ ζ ∈ piniWatsonBall z₀ r, u ζ ≤ v ζ) :
    piniWatsonAverage r u z₀ ≤ piniWatsonAverage r v z₀ := by
  simp only [piniWatsonAverage_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  exact setIntegral_mono_on hu hv (isOpen_piniWatsonBall z₀ r).measurableSet fun ζ hζ ↦
    mul_le_mul_of_nonneg_right (hle ζ hζ) (watsonKernel_nonneg _)

/-- **Strict monotonicity of the Pini–Watson average operator.** If $N \ge 1$, $r > 0$, $u, v$ are
continuous on $\overline{\Omega_r(z_0)}$, and $u < v$ pointwise on $\Omega_r(z_0)$, then
$M_r(u)(z_0) < M_r(v)(z_0)$. -/
theorem piniWatsonAverage_lt_of_lt_on {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {u v : SpaceTime N → ℝ} (z₀ : SpaceTime N)
    (hu : ContinuousOn u (closure (piniWatsonBall z₀ r)))
    (hv : ContinuousOn v (closure (piniWatsonBall z₀ r)))
    (hlt : ∀ ζ ∈ piniWatsonBall z₀ r, u ζ < v ζ) :
    piniWatsonAverage r u z₀ < piniWatsonAverage r v z₀ := by
  have hint_u := integrableOn_mul_watsonKernel_sub_of_continuousOn hN z₀ hr hu
  have hint_v := integrableOn_mul_watsonKernel_sub_of_continuousOn hN z₀ hr hv
  have hdiff_int : IntegrableOn (fun ζ ↦ (v ζ - u ζ) * watsonKernel (z₀ - ζ))
      (piniWatsonBall z₀ r) volume := by
    convert hint_v.sub hint_u using 1; ext ζ; simp [sub_mul]
  have hdiff_pos : 0 < ∫ ζ in piniWatsonBall z₀ r, (v ζ - u ζ) * watsonKernel (z₀ - ζ) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.eventually_of_mem (ae_restrict_mem (isOpen_piniWatsonBall z₀ r).measurableSet)
        fun ζ hζ ↦ mul_nonneg (sub_nonneg.mpr (hlt ζ hζ).le) (watsonKernel_nonneg _))
      hdiff_int]
    let U : Set (SpaceTime N) := piniWatsonBall z₀ r \ {ζ | ζ.1 = z₀.1}
    have hU_open : IsOpen U :=
      (isOpen_piniWatsonBall z₀ r).sdiff (isClosed_eq continuous_fst continuous_const)
    have hU_ne : U.Nonempty := by
      let i₀ : Fin N := ⟨0, Nat.succ_le_iff.mp hN⟩
      let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.basisFun (Fin N) ℝ i₀
      have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.norm_eq_one i₀
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
      let δ : ℝ := Real.sqrt ((N : ℝ) * r * Real.log 2 / 2)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
      refine ⟨(z₀.1 + δ • e₀, z₀.2 - r / 2), ?_, ?_⟩
      · rw [mem_piniWatsonBall_iff_geom hN hr]
        have hsubt : z₀.2 - (z₀.2 - r / 2) = r / 2 := by ring
        have hsubx : ‖(z₀.1 + δ • e₀) - z₀.1‖ ^ 2 = δ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg hδ_pos.le]
        rw [hsubt, hsubx, Real.sq_sqrt (by positivity), show r / (r / 2) = 2 by field_simp]
        refine ⟨half_pos hr, half_lt_self hr, ?_⟩
        have hpos_half : 0 < (N : ℝ) * r * Real.log 2 / 2 := by positivity
        linarith [show 2 * (N : ℝ) * (r / 2) * Real.log 2 =
          (N : ℝ) * r * Real.log 2 / 2 + (N : ℝ) * r * Real.log 2 / 2 by ring]
      · simp only [mem_ofPred_eq, add_eq_left, smul_eq_zero, hδ_pos.ne', false_or]
        intro h0; simp [h0] at he₀
    have hU_sub : U ⊆ Function.support (fun ζ ↦ (v ζ - u ζ) * watsonKernel (z₀ - ζ)) ∩
        piniWatsonBall z₀ r := by
      intro ζ hζ
      refine ⟨Function.mem_support.mpr (mul_ne_zero (sub_ne_zero.mpr (hlt ζ hζ.1).ne') ?_), hζ.1⟩
      rw [watsonKernel_apply]
      have hx_ne : ‖(z₀ - ζ).1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hζ.2))
      have ht_ne : (z₀ - ζ).2 ≠ 0 :=
        (sub_pos.mpr (snd_lt_of_mem_piniWatsonBall hN hr hζ.1)).ne'
      positivity
    exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)
  have hfac : 0 < (1 / (4 * Real.pi * r)) ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hmul : 0 < (1 / (4 * Real.pi * r)) ^ ((N : ℝ) / 2) *
      ∫ ζ in piniWatsonBall z₀ r, (v ζ - u ζ) * watsonKernel (z₀ - ζ) := mul_pos hfac hdiff_pos
  have heq : (1 / (4 * Real.pi * r)) ^ ((N : ℝ) / 2) *
      ∫ ζ in piniWatsonBall z₀ r, (v ζ - u ζ) * watsonKernel (z₀ - ζ) =
      piniWatsonAverage r v z₀ - piniWatsonAverage r u z₀ := by
    simp only [piniWatsonAverage_apply, sub_mul]
    rw [integral_sub hint_v hint_u, mul_sub]
  linarith

end Papers.arxiv_2106_10475

end
