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

public import Papers.arxiv_2106_10475.MeanValueLimits
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Pini–Watson Mean Value Theorem and Supercaloric/Subcaloric Functions

This module proves the Pini–Watson Mean Value Theorem for caloric functions (`arXiv:2106.10475v1`,
Appendix B, Theorem `A2.1`, implications `(i) → (ii)` and `(iii) → (i)`), derives the normalization
of the Pini–Watson average on constant functions, defines supercaloric and subcaloric functions,
and establishes their basic lattice, cone, and sheaf properties (`arXiv:2106.10475v1`,
Appendix B, lines 336–376).

## Main declarations

* `Papers.arxiv_2106_10475.parabolicDilate`,
  `Papers.arxiv_2106_10475.parabolicDilate_preimage_piniWatsonBall`,
  `Papers.arxiv_2106_10475.parabolicDilate_image_piniWatsonBall`,
  `Papers.arxiv_2106_10475.parabolicDilate_image_closure_piniWatsonBall`,
  `Papers.arxiv_2106_10475.heatOp_comp_parabolicDilate`,
  `Papers.arxiv_2106_10475.piniWatsonAverage_eq_parabolicDilate`: parabolic dilation and
  translation $(y, \tau) \mapsto (x_0 + \sqrt{r}\, y, t_0 + r \tau)$, together with its regularity,
  ball-image, heat-operator scaling, and Pini–Watson average scaling identities.
* `Papers.arxiv_2106_10475.piniWatsonBall_mono`: monotonicity $B_r(z_0) \subseteq B_R(z_0)$ for
  $0 < r \le R$.
* `Papers.arxiv_2106_10475.piniWatsonAverage_eq_of_isCaloricOn`: Theorem `A2.1` `(iii) → (i)`:
  $u(z_0) = M_r(u)(z_0)$ whenever $u$ is caloric on an open neighborhood of $\overline{B_r(z_0)}$.
* `Papers.arxiv_2106_10475.eventually_piniWatsonAverage_eq_of_isCaloricOn`: Theorem `A2.1`
  `(i) → (ii)`: for $u \in \mathscr{C}(\Omega)$ and $z_0 \in \Omega$, $u(z_0) = M_r(u)(z_0)$
  for all sufficiently small $r > 0$.
* `Papers.arxiv_2106_10475.piniWatsonAverage_const_one`,
  `Papers.arxiv_2106_10475.piniWatsonAverage_const`: normalization $M_r(1)(z_0) = 1$ and
  $M_r(c)(z_0) = c$ for $r > 0$.
* `Papers.arxiv_2106_10475.aestronglyMeasurable_of_lowerSemicontinuousOn`: measurability of
  lower semicontinuous functions on measurable subsets of $\mathbb{R}^{N+1}$.
* `Papers.arxiv_2106_10475.IsSupercaloricOn`, `Papers.arxiv_2106_10475.supercaloricSet`:
  lower semicontinuous functions on $\Omega$ that are locally Watson-integrable and satisfy
  $M_r(u)(z) \le u(z)$ for small $r > 0$.
* `Papers.arxiv_2106_10475.IsSubcaloricOn`, `Papers.arxiv_2106_10475.subcaloricSet`:
  upper semicontinuous functions $u$ on $\Omega$ with $-u$ supercaloric on $\Omega$.
* `Papers.arxiv_2106_10475.IsCaloricOn.isSupercaloricOn`,
  `Papers.arxiv_2106_10475.IsCaloricOn.isSubcaloricOn`,
  `Papers.arxiv_2106_10475.isSupercaloricOn_const`,
  `Papers.arxiv_2106_10475.IsSupercaloricOn.eventually_integrableOn_watsonKernel`,
  `Papers.arxiv_2106_10475.IsSupercaloricOn.add`,
  `Papers.arxiv_2106_10475.IsSupercaloricOn.smul_nonneg`,
  `Papers.arxiv_2106_10475.IsSupercaloricOn.inf`,
  `Papers.arxiv_2106_10475.isSupercaloricOn_of_forall_open_nhds`: cone, binary infimum, and
  sheaf locality properties of supercaloric functions.

## Source correspondence

* Appendix B (`dirichlet.tex`, lines 340–365): Pini–Watson mean value operator $M_r(u)(z_0)$ and
  Theorem `A2.1` (`(i) → (ii)` and `(iii) → (i)`).
* Appendix B (`dirichlet.tex`, lines 366–376): supercaloric and subcaloric functions
  $\overline{\mathscr{C}}(\Omega)$ and $\underline{\mathscr{C}}(\Omega)$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Parabolic Scaling and the Pini–Watson Mean Value Theorem -/

/-- Parabolic dilation and translation $(y, \tau) \mapsto (x_0 + \sqrt{r}\, y, t_0 + r\tau)$. -/
def parabolicDilate {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (ζ : SpaceTime N) : SpaceTime N :=
  (z₀.1 + Real.sqrt r • ζ.1, z₀.2 + r * ζ.2)

/-- Function-level unfolding of `parabolicDilate`. -/
theorem parabolicDilate_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    parabolicDilate z₀ r = fun ζ ↦ (z₀.1 + Real.sqrt r • ζ.1, z₀.2 + r * ζ.2) := by
  funext ζ; rw [parabolicDilate]

/-- Pointwise evaluation of `parabolicDilate`. -/
@[simp, grind =]
theorem parabolicDilate_apply {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (ζ : SpaceTime N) :
    parabolicDilate z₀ r ζ = (z₀.1 + Real.sqrt r • ζ.1, z₀.2 + r * ζ.2) := by
  rw [parabolicDilate]

/-- Evaluating `parabolicDilate z₀ r` at the space-time origin `0` gives `z₀`. -/
theorem parabolicDilate_zero {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    parabolicDilate z₀ r 0 = z₀ := by
  simp [parabolicDilate_apply]

/-- Smoothness ($C^\infty$) of the parabolic dilation map `parabolicDilate z₀ r`. -/
theorem contDiff_parabolicDilate {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (parabolicDilate z₀ r) := by
  rw [parabolicDilate_def]
  exact (contDiff_const.add ((contDiff_const (c := Real.sqrt r)).smul contDiff_fst)).prodMk
    (contDiff_const.add ((contDiff_const (c := r)).mul contDiff_snd))

/-- Continuity of the parabolic dilation map `parabolicDilate z₀ r`. -/
theorem continuous_parabolicDilate {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    Continuous (parabolicDilate z₀ r) :=
  (contDiff_parabolicDilate z₀ r).continuous

/-- Preimage of the Pini–Watson ball $\Omega_r(z_0)$ under `parabolicDilate z₀ r` ($r > 0$) is
the unit ball $\Omega_1(0)$. -/
theorem parabolicDilate_preimage_piniWatsonBall {N : ℕ} (hN : 1 ≤ N)
    (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    parabolicDilate z₀ r ⁻¹' piniWatsonBall z₀ r = piniWatsonBall 0 1 := by
  ext ζ
  simp only [mem_preimage, parabolicDilate_apply]
  rw [mem_piniWatsonBall_iff_geom hN hr, mem_piniWatsonBall_iff_geom hN zero_lt_one]
  simp only [Prod.fst_zero, sub_zero, Prod.snd_zero, zero_sub, add_sub_cancel_left]
  have hfst : z₀.2 - (z₀.2 + r * ζ.2) = r * -ζ.2 := by ring
  rw [hfst, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt hr.le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hneg_pos : 0 < -ζ.2 := pos_of_mul_pos_right h1 hr.le
    have hneg_lt : -ζ.2 < 1 := by
      have : r * -ζ.2 < r * 1 := by simpa using h2
      exact (mul_lt_mul_iff_right₀ hr).mp this
    refine ⟨hneg_pos, hneg_lt, ?_⟩
    have hdiv : r / (r * -ζ.2) = 1 / -ζ.2 := by simpa using mul_div_mul_left 1 (-ζ.2) hr.ne'
    rw [hdiv] at h3
    have h3' : r * ‖ζ.1‖ ^ 2 < r * (2 * (N : ℝ) * -ζ.2 * Real.log (1 / -ζ.2)) := by
      linarith
    exact (mul_lt_mul_iff_right₀ hr).mp h3'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mul_pos hr h1, ?_, ?_⟩
    · simpa using (mul_lt_mul_iff_right₀ hr).mpr h2
    · have hdiv : r / (r * -ζ.2) = 1 / -ζ.2 := by simpa using mul_div_mul_left 1 (-ζ.2) hr.ne'
      rw [hdiv]
      have h3' := (mul_lt_mul_iff_right₀ hr).mpr h3
      linarith

private def parabolicDilateHomeomorph {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    SpaceTime N ≃ₜ SpaceTime N :=
  ((Homeomorph.smulOfNeZero (Real.sqrt r) (Real.sqrt_pos.mpr hr).ne').prodCongr
    (Homeomorph.smulOfNeZero r hr.ne')).trans (Homeomorph.addLeft z₀)

private lemma parabolicDilateHomeomorph_apply {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    (parabolicDilateHomeomorph z₀ hr : SpaceTime N → SpaceTime N) = parabolicDilate z₀ r := by
  ext ⟨η, τ⟩ <;> simp [parabolicDilateHomeomorph, Homeomorph.addLeft, add_comm]

/-- Image of the unit Pini–Watson ball $\Omega_1(0)$ under `parabolicDilate z₀ r` ($r > 0$) is
$\Omega_r(z_0)$. -/
theorem parabolicDilate_image_piniWatsonBall {N : ℕ} (hN : 1 ≤ N)
    (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    parabolicDilate z₀ r '' piniWatsonBall 0 1 = piniWatsonBall z₀ r := by
  let e := parabolicDilateHomeomorph z₀ hr
  have he_eq : (e : SpaceTime N → SpaceTime N) = parabolicDilate z₀ r :=
    parabolicDilateHomeomorph_apply z₀ hr
  have hpre : (e : SpaceTime N → SpaceTime N) ⁻¹' piniWatsonBall z₀ r = piniWatsonBall 0 1 := by
    rw [he_eq]
    exact parabolicDilate_preimage_piniWatsonBall hN z₀ hr
  rw [← hpre, ← he_eq, e.image_preimage]

/-- Image of the closed unit Pini–Watson ball $\overline{\Omega_1(0)}$ under
`parabolicDilate z₀ r` ($r > 0$) is $\overline{\Omega_r(z_0)}$. -/
theorem parabolicDilate_image_closure_piniWatsonBall {N : ℕ} (hN : 1 ≤ N)
    (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    parabolicDilate z₀ r '' closure (piniWatsonBall 0 1) = closure (piniWatsonBall z₀ r) := by
  let e := parabolicDilateHomeomorph z₀ hr
  have he_eq : (e : SpaceTime N → SpaceTime N) = parabolicDilate z₀ r :=
    parabolicDilateHomeomorph_apply z₀ hr
  rw [← he_eq, e.image_closure, he_eq, parabolicDilate_image_piniWatsonBall hN z₀ hr]

/-- Parabolic scaling of the heat operator under `parabolicDilate z₀ r`:
$H(u \circ D_{z_0, r})(\zeta) = r\, (H u)(D_{z_0, r}(\zeta))$. -/
theorem heatOp_comp_parabolicDilate {N : ℕ} (u : SpaceTime N → ℝ) (z₀ : SpaceTime N)
    {r : ℝ} (hr : 0 ≤ r) (ζ : SpaceTime N)
    (hd : DifferentiableAt ℝ (fun t ↦ u ((parabolicDilate z₀ r ζ).1, t)) (z₀.2 + r * ζ.2)) :
    heatOp (u ∘ parabolicDilate z₀ r) ζ = r * heatOp u (parabolicDilate z₀ r ζ) := by
  rw [heatOp_def, heatOp_def]
  have hlap_fun : (fun x : EuclideanSpace ℝ (Fin N) ↦ (u ∘ parabolicDilate z₀ r) (x, ζ.2)) =
      (fun y : EuclideanSpace ℝ (Fin N) ↦ u (y + z₀.1, z₀.2 + r * ζ.2)) ∘
        (fun x ↦ Real.sqrt r • x) := by
    ext x
    simp [add_comm z₀.1]
  have hlap1 := congrFun (TauCeti.laplacian_comp_smul_right (Real.sqrt r)
    (fun y : EuclideanSpace ℝ (Fin N) ↦ u (y + z₀.1, z₀.2 + r * ζ.2))) ζ.1
  have hlap2 := congrFun (TauCeti.laplacian_comp_add_right
    (fun y : EuclideanSpace ℝ (Fin N) ↦ u (y, z₀.2 + r * ζ.2)) z₀.1) (Real.sqrt r • ζ.1)
  have hlap_eq : Laplacian.laplacian (fun x ↦ (u ∘ parabolicDilate z₀ r) (x, ζ.2)) ζ.1 =
      r * Laplacian.laplacian (fun y ↦ u (y, (parabolicDilate z₀ r ζ).2))
        (parabolicDilate z₀ r ζ).1 := by
    rw [hlap_fun]
    change Laplacian.laplacian (fun x ↦ u (Real.sqrt r • x + z₀.1, z₀.2 + r * ζ.2)) ζ.1 = _
    rw [hlap1, hlap2, smul_eq_mul, Real.sq_sqrt hr]
    simp [add_comm z₀.1]
  have htime_fun : (fun τ : ℝ ↦ (u ∘ parabolicDilate z₀ r) (ζ.1, τ)) =
      (fun t : ℝ ↦ u ((parabolicDilate z₀ r ζ).1, t)) ∘ (fun τ : ℝ ↦ z₀.2 + r * τ) := by
    ext τ
    simp
  have haff : HasDerivAt (fun τ : ℝ ↦ z₀.2 + r * τ) r ζ.2 := by
    simpa using ((hasDerivAt_id ζ.2).const_mul r).const_add z₀.2
  have htime_eq : deriv (fun τ ↦ (u ∘ parabolicDilate z₀ r) (ζ.1, τ)) ζ.2 =
      r * deriv (fun t ↦ u ((parabolicDilate z₀ r ζ).1, t)) (parabolicDilate z₀ r ζ).2 := by
    rw [htime_fun, deriv_comp ζ.2 hd haff.differentiableAt]
    simp [mul_comm]
  rw [hlap_eq, htime_eq]
  ring

private lemma isCaloricOn_comp_parabolicDilate {N : ℕ} {u : SpaceTime N → ℝ}
    {Ω V : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hu : IsCaloricOn u Ω)
    (z₀ : SpaceTime N) {r : ℝ} (hr : 0 ≤ r) (hsub : parabolicDilate z₀ r '' V ⊆ Ω) :
    IsCaloricOn (u ∘ parabolicDilate z₀ r) V := by
  rw [isCaloricOn_iff]
  refine ⟨hu.contDiffOn.comp (contDiff_parabolicDilate z₀ r).contDiffOn
    fun ζ hζ ↦ hsub ⟨ζ, hζ, rfl⟩, fun ζ hζ ↦ ?_⟩
  have hz_mem : parabolicDilate z₀ r ζ ∈ Ω := hsub ⟨ζ, hζ, rfl⟩
  have hdiff_u : DifferentiableAt ℝ u (parabolicDilate z₀ r ζ) :=
    (hu.contDiffOn_two.contDiffAt (hΩ.mem_nhds hz_mem)).differentiableAt (by simp)
  have hdiff_t : DifferentiableAt ℝ (fun t ↦ u ((parabolicDilate z₀ r ζ).1, t))
      (z₀.2 + r * ζ.2) :=
    hdiff_u.comp (z₀.2 + r * ζ.2) (differentiableAt_const _ |>.prodMk differentiableAt_id)
  rw [heatOp_comp_parabolicDilate u z₀ hr ζ hdiff_t, hu.heatOp_eq_zero hz_mem, mul_zero]

private lemma map_volume_parabolicDilate {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    Measure.map (parabolicDilate z₀ r) volume =
      ENNReal.ofReal ((Real.sqrt r ^ N * r)⁻¹) • volume := by
  set σ : ℝ := Real.sqrt r
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hr
  have hmap_space : Measure.map (fun η : EuclideanSpace ℝ (Fin N) ↦ σ • η) volume =
      ENNReal.ofReal ((σ ^ N)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul volume hσ_pos.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hσ_pos N))]
  have hmap_time : Measure.map (fun τ : ℝ ↦ r • τ) volume = ENNReal.ofReal (r⁻¹) • volume := by
    rw [Measure.map_addHaar_smul volume hr.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hr)]
  let S : SpaceTime N → SpaceTime N :=
    Prod.map (fun η : EuclideanSpace ℝ (Fin N) ↦ σ • η) (fun τ : ℝ ↦ r • τ)
  have hprod_smul :
      (ENNReal.ofReal ((σ ^ N)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin N)))).prod
        (ENNReal.ofReal (r⁻¹) • (volume : Measure ℝ)) =
      ENNReal.ofReal ((σ ^ N * r)⁻¹) •
        ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume) := by
    refine Measure.ext fun U hU ↦ ?_
    simp only [Measure.prod_apply hU, smul_apply, smul_eq_mul, lintegral_smul_measure,
      ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hσ_pos.le N)), mul_inv]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  have hmap_S : Measure.map S volume = ENNReal.ofReal ((σ ^ N * r)⁻¹) • volume := by
    rw [Measure.volume_eq_prod,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      hmap_space, hmap_time, hprod_smul]
  have hcomp : parabolicDilate z₀ r = (fun p : SpaceTime N ↦ z₀ + p) ∘ S := by
    ext ⟨η, τ⟩ <;> simp [S, σ, smul_eq_mul]
  have hadd : Measure.map (fun p : SpaceTime N ↦ z₀ + p) volume = volume := by
    have h1 := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin N))) z₀.1).prod
      (measurePreserving_add_left (volume : Measure ℝ) z₀.2)
    rw [← Measure.volume_eq_prod] at h1
    exact h1.map_eq
  rw [hcomp, ← Measure.map_map (measurable_const_add z₀)
    (by fun_prop), hmap_S, Measure.map_smul, hadd]
  exact (measurable_const_add z₀).aemeasurable

/-- Change-of-variables identity reducing the Pini–Watson average $M_r(u)(z_0)$ to the unit-ball
average $M_1(u \circ D_{z_0, r})(0)$. -/
theorem piniWatsonAverage_eq_parabolicDilate {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r)
    (hu_int : IntegrableOn u (piniWatsonBall z₀ r) volume) :
    piniWatsonAverage r u z₀ = piniWatsonAverage 1 (u ∘ parabolicDilate z₀ r) 0 := by
  set σ : ℝ := Real.sqrt r
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hr
  let e : SpaceTime N ≃ₜ SpaceTime N :=
    ((Homeomorph.smulOfNeZero σ hσ_pos.ne').prodCongr
      (Homeomorph.smulOfNeZero r hr.ne')).trans (Homeomorph.addLeft z₀)
  have he_eq : (e : SpaceTime N → SpaceTime N) = parabolicDilate z₀ r := by
    ext ⟨η, τ⟩ <;> simp [e, σ, Homeomorph.addLeft, add_comm]
  have he_me : MeasurableEmbedding (parabolicDilate z₀ r) := he_eq ▸ e.measurableEmbedding
  have hmap := map_volume_parabolicDilate z₀ hr
  let u_ind : SpaceTime N → ℝ := (piniWatsonBall z₀ r).indicator u
  have hu_ind_aem : AEStronglyMeasurable u_ind volume :=
    (hu_int.integrable_indicator (isOpen_piniWatsonBall z₀ r).measurableSet).aestronglyMeasurable
  have hw_meas : Measurable (fun ζ : SpaceTime N ↦ watsonKernel (z₀ - ζ)) := by
    have heq_w : (fun ζ : SpaceTime N ↦ watsonKernel (z₀ - ζ)) =
        fun ζ ↦ (1 / 4) * (‖(z₀ - ζ).1‖ / (z₀ - ζ).2) ^ 2 :=
      funext fun ζ ↦ watsonKernel_apply (z₀ - ζ)
    rw [heq_w]
    fun_prop
  let f : SpaceTime N → ℝ := fun ζ ↦ u_ind ζ * watsonKernel (z₀ - ζ)
  have hf_aem : AEStronglyMeasurable f (Measure.map (parabolicDilate z₀ r) volume) := by
    rw [hmap]
    exact (hu_ind_aem.mul hw_meas.aestronglyMeasurable).smul_measure _
  have hpre : parabolicDilate z₀ r ⁻¹' piniWatsonBall z₀ r = piniWatsonBall 0 1 :=
    parabolicDilate_preimage_piniWatsonBall hN z₀ hr
  have hset_map := MeasureTheory.setIntegral_map (isOpen_piniWatsonBall z₀ r).measurableSet
    hf_aem he_me.measurable.aemeasurable
  rw [hmap, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr
    (mul_nonneg (pow_nonneg hσ_pos.le N) hr.le)), hpre] at hset_map
  have hlhs_eq : (∫ ζ in piniWatsonBall z₀ r, f ζ) =
      ∫ ζ in piniWatsonBall z₀ r, u ζ * watsonKernel (z₀ - ζ) := by
    refine setIntegral_congr_fun (isOpen_piniWatsonBall z₀ r).measurableSet fun ζ hζ ↦ ?_
    simp [f, u_ind, indicator_of_mem hζ]
  have hrhs_eq : (∫ p in piniWatsonBall 0 1, f (parabolicDilate z₀ r p)) =
      r⁻¹ * ∫ p in piniWatsonBall 0 1, (u ∘ parabolicDilate z₀ r) p * watsonKernel (0 - p) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_piniWatsonBall 0 1).measurableSet fun p hp ↦ ?_
    have hp' : parabolicDilate z₀ r p ∈ piniWatsonBall z₀ r := by
      rw [← hpre] at hp; exact hp
    have hw_scale : watsonKernel (z₀ - parabolicDilate z₀ r p) = r⁻¹ * watsonKernel (0 - p) := by
      rw [watsonKernel_apply, watsonKernel_apply]
      simp only [parabolicDilate_apply, σ, Prod.fst_sub, Prod.snd_sub, zero_sub, Prod.fst_neg,
        Prod.snd_neg, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hσ_pos.le,
        div_pow, mul_pow, Real.sq_sqrt hr.le, neg_sq]
      field_simp [hr.ne']
    simp only [f, u_ind, indicator_of_mem hp', Function.comp_apply, hw_scale]
    ring
  rw [hlhs_eq, hrhs_eq] at hset_map
  have hscale_pos : 0 < σ ^ N * r := mul_pos (pow_pos hσ_pos N) hr
  have hint_scale : (∫ ζ in piniWatsonBall z₀ r, u ζ * watsonKernel (z₀ - ζ)) =
      σ ^ N * ∫ p in piniWatsonBall 0 1, (u ∘ parabolicDilate z₀ r) p * watsonKernel (0 - p) := by
    have h1 := congrArg ((σ ^ N * r) * ·) hset_map
    dsimp at h1
    rw [← mul_assoc, mul_inv_cancel₀ hscale_pos.ne', one_mul] at h1
    rw [h1]
    have hcancel : (σ ^ N * r) * r⁻¹ = σ ^ N := by
      rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    calc (σ ^ N * r) *
          (r⁻¹ * ∫ p in piniWatsonBall 0 1, (u ∘ parabolicDilate z₀ r) p * watsonKernel (0 - p))
        = ((σ ^ N * r) * r⁻¹) *
            ∫ p in piniWatsonBall 0 1, (u ∘ parabolicDilate z₀ r) p * watsonKernel (0 - p) := by
          ring
      _ = σ ^ N *
            ∫ p in piniWatsonBall 0 1, (u ∘ parabolicDilate z₀ r) p * watsonKernel (0 - p) := by
          rw [hcancel]
  rw [piniWatsonAverage_apply, piniWatsonAverage_apply, mul_one, hint_scale, ← mul_assoc]
  congr 1
  have hσ_pow : σ ^ N = r ^ ((N : ℝ) / 2) := by
    dsimp [σ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    ring_nf
  rw [hσ_pow, one_div (4 * Real.pi * r), one_div (4 * Real.pi),
    Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
    Real.mul_rpow (by positivity) hr.le, mul_inv, mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne', mul_one]

/-- Monotonicity of Pini–Watson heat balls in the radius parameter (`0 < r₁ ≤ r₂`). -/
theorem piniWatsonBall_mono {N : ℕ} (hN : 1 ≤ N) (z₀ : SpaceTime N)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    piniWatsonBall z₀ r₁ ⊆ piniWatsonBall z₀ r₂ := by
  intro z hz
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr
  rw [mem_piniWatsonBall_iff_geom hN hr₁] at hz
  rw [mem_piniWatsonBall_iff_geom hN hr₂]
  obtain ⟨ht0, htr₁, hnorm⟩ := hz
  refine ⟨ht0, lt_of_lt_of_le htr₁ hr, lt_of_lt_of_le hnorm ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.log_le_log (div_pos hr₁ ht0) (div_le_div_of_nonneg_right hr ht0.le)

/-- **Pini–Watson Mean Value Theorem, implication `(iii) → (i)`** (`arXiv:2106.10475v1`,
Appendix B, Theorem `A2.1`): if $u$ is caloric on an open set $\Omega$ containing
$\overline{B_r(z_0)}$ ($r > 0$, $N \ge 1$), then $u(z_0) = M_r(u)(z_0)$. -/
theorem piniWatsonAverage_eq_of_isCaloricOn {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu : IsCaloricOn u Ω) {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (hsub : closure (piniWatsonBall z₀ r) ⊆ Ω) :
    u z₀ = piniWatsonAverage r u z₀ := by
  let e := parabolicDilateHomeomorph z₀ hr
  have he_eq : (e : SpaceTime N → SpaceTime N) = parabolicDilate z₀ r :=
    parabolicDilateHomeomorph_apply z₀ hr
  let V : Set (SpaceTime N) := parabolicDilate z₀ r ⁻¹' Ω
  have hV_open : IsOpen V := by
    have : V = e ⁻¹' Ω := by rw [he_eq]
    rw [this]
    exact hΩ.preimage e.continuous
  have hV_sub : closure (piniWatsonBall 0 1) ⊆ V := by
    intro ζ hζ
    change parabolicDilate z₀ r ζ ∈ Ω
    apply hsub
    rw [← parabolicDilate_image_closure_piniWatsonBall hN z₀ hr]
    exact ⟨ζ, hζ, rfl⟩
  have hcal_pull : IsCaloricOn (u ∘ parabolicDilate z₀ r) V :=
    isCaloricOn_comp_parabolicDilate hΩ hu z₀ hr.le (Set.image_preimage_subset _ _)
  have hu_int : IntegrableOn u (piniWatsonBall z₀ r) volume :=
    (hu.continuousOn.mono hsub).integrableOn_compact
      (isCompact_closure_piniWatsonBall hN z₀ hr) |>.mono_set subset_closure
  have h0 : (u ∘ parabolicDilate z₀ r) 0 = u z₀ := by
    simp
  rw [← h0, piniWatsonAverage_eq_parabolicDilate hN z₀ hr hu_int]
  exact integral_piniWatsonBall_one_zero hN hV_open hcal_pull hV_sub

/-- **Pini–Watson Mean Value Theorem, implication `(i) → (ii)`** (`arXiv:2106.10475v1`,
Appendix B, Theorem `A2.1`): if $u$ is caloric on an open set $\Omega$ and $z_0 \in \Omega$, then
$u(z_0) = M_r(u)(z_0)$ for all sufficiently small $r > 0$. -/
theorem eventually_piniWatsonAverage_eq_of_isCaloricOn {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu : IsCaloricOn u Ω) {z₀ : SpaceTime N} (hz₀ : z₀ ∈ Ω) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → u z₀ = piniWatsonAverage r u z₀ := by
  obtain ⟨r₀, hr₀, hsub⟩ := exists_closure_piniWatsonBall_subset hN (hΩ.mem_nhds hz₀)
  exact ⟨r₀, hr₀, fun r hr hrr₀ ↦
    piniWatsonAverage_eq_of_isCaloricOn hN hΩ hu hr (hsub r hr hrr₀)⟩

/-- Normalization of the Pini–Watson kernel: $M_r(1)(z_0) = 1$ for every $z_0$ and $r > 0$. -/
@[simp]
theorem piniWatsonAverage_const_one {N : ℕ} (hN : 1 ≤ N) (z₀ : SpaceTime N)
    {r : ℝ} (hr : 0 < r) :
    piniWatsonAverage r (fun _ : SpaceTime N ↦ (1 : ℝ)) z₀ = 1 :=
  (piniWatsonAverage_eq_of_isCaloricOn hN isOpen_univ (isCaloricOn_const 1 univ) hr
    (subset_univ _)).symm

/-- The Pini–Watson average preserves constants: $M_r(c)(z_0) = c$ for $r > 0$. -/
@[simp]
theorem piniWatsonAverage_const {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (z₀ : SpaceTime N)
    {r : ℝ} (hr : 0 < r) :
    piniWatsonAverage r (fun _ : SpaceTime N ↦ c) z₀ = c := by
  have heq : (fun _ : SpaceTime N ↦ c) = c • (fun _ : SpaceTime N ↦ (1 : ℝ)) := by
    ext; simp
  simp [heq, piniWatsonAverage_smul, piniWatsonAverage_const_one hN z₀ hr]

/-! ### 2. Supercaloric and Subcaloric Functions -/

/-- A function that is lower semicontinuous on a measurable set $s \subseteq \mathbb{R}^{N+1}$
is a.e. strongly measurable with respect to the Lebesgue measure restricted to $s$. -/
theorem aestronglyMeasurable_of_lowerSemicontinuousOn {N : ℕ} {f : SpaceTime N → ℝ}
    {s : Set (SpaceTime N)} (hs : MeasurableSet s) (hf : LowerSemicontinuousOn f s) :
    AEStronglyMeasurable f (volume.restrict s) := by
  classical
  have hmeas_ind : Measurable (s.indicator f) := by
    refine measurable_of_Ioi fun c ↦ ?_
    have hopen_sub : IsOpen ((fun x : s ↦ f x.1) ⁻¹' Ioi c) := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      rcases mem_nhdsWithin.mp (hf x.1 x.2 c hx) with ⟨u, hu_open, hxu, hu_sub⟩
      rw [nhds_induced, Filter.mem_comap]
      exact ⟨u, hu_open.mem_nhds hxu, fun y hy ↦ hu_sub ⟨hy, y.2⟩⟩
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hopen_sub
    have hmeas_inter : MeasurableSet (s ∩ f ⁻¹' Ioi c) := by
      have heq : s ∩ f ⁻¹' Ioi c = s ∩ V := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_Ioi]
        refine ⟨fun ⟨hzs, hfz⟩ ↦ ⟨hzs, ?_⟩, fun ⟨hzs, hzV⟩ ↦ ⟨hzs, ?_⟩⟩
        · have hmem : (⟨z, hzs⟩ : s) ∈ (fun x : s ↦ f x.1) ⁻¹' Ioi c := hfz
          rw [← hV_eq] at hmem
          exact hmem
        · have hmem : (⟨z, hzs⟩ : s) ∈ Subtype.val ⁻¹' V := hzV
          rw [hV_eq] at hmem
          exact hmem
      rw [heq]
      exact hs.inter hV_open.measurableSet
    have hpre : s.indicator f ⁻¹' Ioi c =
        if 0 ≤ c then s ∩ f ⁻¹' Ioi c else (s ∩ f ⁻¹' Ioi c) ∪ sᶜ := by
      ext z
      by_cases hzs : z ∈ s
      · split_ifs <;> simp [indicator_of_mem, hzs]
      · by_cases hc : 0 ≤ c
        · simp [indicator_of_notMem, hzs, hc, not_lt.mpr hc]
        · push Not at hc
          simp [indicator_of_notMem, hzs, not_le.mpr hc, hc]
    rw [hpre]
    split_ifs
    · exact hmeas_inter
    · exact hmeas_inter.union hs.compl
  exact (aestronglyMeasurable_indicator_iff hs).mp hmeas_ind.aestronglyMeasurable

/-- A function $u : \mathbb{R}^{N+1} \to \mathbb{R}$ is *supercaloric* on $\Omega$
(`arXiv:2106.10475v1`, Appendix B, line 366) if $u$ is lower semicontinuous on $\Omega$ and at
every $z \in \Omega$, for all sufficiently small $r > 0$, $u(\cdot) W(z - \cdot)$ is integrable
on $\Omega_r(z)$ and $M_r(u)(z) \le u(z)$. -/
def IsSupercaloricOn {N : ℕ} (u : SpaceTime N → ℝ) (Ω : Set (SpaceTime N)) : Prop :=
  LowerSemicontinuousOn u Ω ∧
    ∀ z ∈ Ω, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z - ζ)) (piniWatsonBall z r) volume ∧
        piniWatsonAverage r u z ≤ u z

/-- Pointwise unfolding of `IsSupercaloricOn`. -/
theorem isSupercaloricOn_def {N : ℕ} (u : SpaceTime N → ℝ) (Ω : Set (SpaceTime N)) :
    IsSupercaloricOn u Ω ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ z ∈ Ω, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
          IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z - ζ)) (piniWatsonBall z r) volume ∧
            piniWatsonAverage r u z ≤ u z :=
  Iff.rfl

/-- Characterization of `IsSupercaloricOn`. -/
@[simp]
theorem isSupercaloricOn_iff {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} :
    IsSupercaloricOn u Ω ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ z ∈ Ω, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
          IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z - ζ)) (piniWatsonBall z r) volume ∧
            piniWatsonAverage r u z ≤ u z :=
  Iff.rfl

/-- The set $\overline{\mathscr{C}}(\Omega)$ of supercaloric functions on $\Omega$
(`arXiv:2106.10475v1`, Appendix B, line 366). -/
def supercaloricSet (N : ℕ) (Ω : Set (SpaceTime N)) : Set (SpaceTime N → ℝ) :=
  {u | IsSupercaloricOn u Ω}

/-- A function $u : \mathbb{R}^{N+1} \to \mathbb{R}$ is *subcaloric* on $\Omega$
(`arXiv:2106.10475v1`, Appendix B, line 373) if $-u$ is supercaloric on $\Omega$. -/
def IsSubcaloricOn {N : ℕ} (u : SpaceTime N → ℝ) (Ω : Set (SpaceTime N)) : Prop :=
  IsSupercaloricOn (-u) Ω

/-- Pointwise unfolding of `IsSubcaloricOn`. -/
theorem isSubcaloricOn_def {N : ℕ} (u : SpaceTime N → ℝ) (Ω : Set (SpaceTime N)) :
    IsSubcaloricOn u Ω ↔ IsSupercaloricOn (-u) Ω :=
  Iff.rfl

/-- Characterization of `IsSubcaloricOn`. -/
@[simp]
theorem isSubcaloricOn_iff {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} :
    IsSubcaloricOn u Ω ↔ IsSupercaloricOn (-u) Ω :=
  Iff.rfl

/-- The set $\underline{\mathscr{C}}(\Omega)$ of subcaloric functions on $\Omega$
(`arXiv:2106.10475v1`, Appendix B, line 373). -/
def subcaloricSet (N : ℕ) (Ω : Set (SpaceTime N)) : Set (SpaceTime N → ℝ) :=
  {u | IsSubcaloricOn u Ω}

theorem IsSupercaloricOn.lowerSemicontinuousOn {N : ℕ} {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hu : IsSupercaloricOn u Ω) :
    LowerSemicontinuousOn u Ω :=
  hu.1

/-- Local Watson-integrability extracted from `IsSupercaloricOn`. -/
theorem IsSupercaloricOn.eventually_integrableOn_watsonKernel {N : ℕ} {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hu : IsSupercaloricOn u Ω) {z : SpaceTime N} (hz : z ∈ Ω) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z - ζ)) (piniWatsonBall z r) volume := by
  obtain ⟨r₀, hr₀, h⟩ := hu.2 z hz
  exact ⟨r₀, hr₀, fun r hr hrr₀ ↦ (h r hr hrr₀).1⟩

theorem IsSupercaloricOn.eventually_piniWatsonAverage_le {N : ℕ} {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hu : IsSupercaloricOn u Ω) {z : SpaceTime N} (hz : z ∈ Ω) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → piniWatsonAverage r u z ≤ u z := by
  obtain ⟨r₀, hr₀, h⟩ := hu.2 z hz
  exact ⟨r₀, hr₀, fun r hr hrr₀ ↦ (h r hr hrr₀).2⟩

theorem IsSupercaloricOn.mono {N : ℕ} {u : SpaceTime N → ℝ} {Ω₁ Ω₂ : Set (SpaceTime N)}
    (hu : IsSupercaloricOn u Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsSupercaloricOn u Ω₁ :=
  ⟨hu.1.mono hsub, fun z hz ↦ hu.2 z (hsub hz)⟩

/-- Every caloric function on an open set $\Omega$ is supercaloric on $\Omega$ ($N \ge 1$). -/
theorem IsCaloricOn.isSupercaloricOn {N : ℕ} (hN : 1 ≤ N) {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hu : IsCaloricOn u Ω) :
    IsSupercaloricOn u Ω := by
  refine ⟨hu.continuousOn.lowerSemicontinuousOn, fun z hz ↦ ?_⟩
  obtain ⟨r₀, hr₀, hsub⟩ := exists_closure_piniWatsonBall_subset hN (hΩ.mem_nhds hz)
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ⟨?_, ?_⟩⟩
  · exact integrableOn_mul_watsonKernel_sub_of_continuousOn hN z hr
      (hu.continuousOn.mono (hsub r hr hrr₀))
  · exact (piniWatsonAverage_eq_of_isCaloricOn hN hΩ hu hr (hsub r hr hrr₀)).symm.le

/-- Every caloric function on an open set $\Omega$ is subcaloric on $\Omega$ ($N \ge 1$). -/
theorem IsCaloricOn.isSubcaloricOn {N : ℕ} (hN : 1 ≤ N) {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hu : IsCaloricOn u Ω) :
    IsSubcaloricOn u Ω :=
  hu.neg.isSupercaloricOn hN hΩ

/-- Constant functions are supercaloric on any set $\Omega$ ($N \ge 1$). -/
theorem isSupercaloricOn_const {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (Ω : Set (SpaceTime N)) :
    IsSupercaloricOn (fun _ : SpaceTime N ↦ c) Ω :=
  ⟨continuousOn_const.lowerSemicontinuousOn, fun z _ ↦
    ⟨1, zero_lt_one, fun _ hr _ ↦
      ⟨(integrableOn_watsonKernel_sub hN z hr).const_mul c,
        (piniWatsonAverage_const hN c z hr).le⟩⟩⟩

/-- The sum of two supercaloric functions on $\Omega$ is supercaloric. -/
theorem IsSupercaloricOn.add {N : ℕ} {u v : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsSupercaloricOn u Ω) (hv : IsSupercaloricOn v Ω) :
    IsSupercaloricOn (u + v) Ω := by
  refine ⟨hu.1.add hv.1, fun z hz ↦ ?_⟩
  obtain ⟨r₁, hr₁, h₁⟩ := hu.2 z hz
  obtain ⟨r₂, hr₂, h₂⟩ := hv.2 z hz
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr hrr ↦ ⟨?_, ?_⟩⟩
  · have hrr₁ : r < r₁ := lt_of_lt_of_le hrr (min_le_left _ _)
    have hrr₂ : r < r₂ := lt_of_lt_of_le hrr (min_le_right _ _)
    have heq : (fun ζ ↦ (u + v) ζ * watsonKernel (z - ζ)) =
        fun ζ ↦ u ζ * watsonKernel (z - ζ) + v ζ * watsonKernel (z - ζ) := by
      ext ζ; simp [add_mul]
    rw [heq]
    exact (h₁ r hr hrr₁).1.add (h₂ r hr hrr₂).1
  · have hrr₁ : r < r₁ := lt_of_lt_of_le hrr (min_le_left _ _)
    have hrr₂ : r < r₂ := lt_of_lt_of_le hrr (min_le_right _ _)
    rw [Pi.add_apply, piniWatsonAverage_add r z (h₁ r hr hrr₁).1 (h₂ r hr hrr₂).1]
    exact add_le_add (h₁ r hr hrr₁).2 (h₂ r hr hrr₂).2

/-- Nonnegative scalar multiples of supercaloric functions are supercaloric. -/
theorem IsSupercaloricOn.smul_nonneg {N : ℕ} {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hu : IsSupercaloricOn u Ω) {c : ℝ} (hc : 0 ≤ c) :
    IsSupercaloricOn (c • u) Ω := by
  have hlsc : LowerSemicontinuousOn (c • u) Ω := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have : ((0 : ℝ) • u) = fun _ ↦ (0 : ℝ) := by ext; simp
      rw [this]
      exact continuousOn_const.lowerSemicontinuousOn
    · intro z hz y hy
      simp only [Pi.smul_apply, smul_eq_mul] at hy ⊢
      have hy' : y / c < u z := (div_lt_iff₀' hc_pos).mpr hy
      filter_upwards [hu.1 z hz (y / c) hy'] with z' hz'
      exact (div_lt_iff₀' hc_pos).mp hz'
  refine ⟨hlsc, fun z hz ↦ ?_⟩
  obtain ⟨r₀, hr₀, h⟩ := hu.2 z hz
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ⟨?_, ?_⟩⟩
  · have heq : (fun ζ ↦ (c • u) ζ * watsonKernel (z - ζ)) =
        fun ζ ↦ c * (u ζ * watsonKernel (z - ζ)) := by
      ext ζ; simp [smul_eq_mul, mul_assoc]
    rw [heq]
    exact (h r hr hrr₀).1.const_mul c
  · simp only [Pi.smul_apply, piniWatsonAverage_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h r hr hrr₀).2 hc

/-- The pointwise minimum `u ⊓ v` of two supercaloric functions on an open set $\Omega$ is
supercaloric. -/
theorem IsSupercaloricOn.inf {N : ℕ} (hN : 1 ≤ N) {u v : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu : IsSupercaloricOn u Ω) (hv : IsSupercaloricOn v Ω) :
    IsSupercaloricOn (u ⊓ v) Ω := by
  have hlsc : LowerSemicontinuousOn (u ⊓ v) Ω := hu.1.inf hv.1
  refine ⟨hlsc, fun z hz ↦ ?_⟩
  obtain ⟨r₀, hr₀, hsub⟩ := exists_closure_piniWatsonBall_subset hN (hΩ.mem_nhds hz)
  obtain ⟨r₁, hr₁, h₁⟩ := hu.2 z hz
  obtain ⟨r₂, hr₂, h₂⟩ := hv.2 z hz
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), fun r hr hrr ↦ ?_⟩
  have hrr₀ : r < r₀ := lt_of_lt_of_le hrr (min_le_left _ _)
  have hrr₁ : r < r₁ := lt_of_lt_of_le hrr ((min_le_right _ _).trans (min_le_left _ _))
  have hrr₂ : r < r₂ := lt_of_lt_of_le hrr ((min_le_right _ _).trans (min_le_right _ _))
  have hcl_sub : closure (piniWatsonBall z r) ⊆ Ω := hsub r hr hrr₀
  have hint_u := (h₁ r hr hrr₁).1
  have hint_v := (h₂ r hr hrr₂).1
  have hint_inf :
      IntegrableOn (fun ζ ↦ (u ⊓ v) ζ * watsonKernel (z - ζ)) (piniWatsonBall z r) volume := by
    obtain ⟨z_min, _, hz_min⟩ :=
      (hlsc.mono hcl_sub).exists_isMinOn (nonempty_piniWatsonBall hN z hr).closure
        (isCompact_closure_piniWatsonBall hN z hr)
    set m : ℝ := (u ⊓ v) z_min
    have hmeas_ball : MeasurableSet (piniWatsonBall z r) :=
      (isOpen_piniWatsonBall z r).measurableSet
    have hmeas_inf : AEStronglyMeasurable (u ⊓ v) (volume.restrict (piniWatsonBall z r)) :=
      aestronglyMeasurable_of_lowerSemicontinuousOn hmeas_ball
        (hlsc.mono (subset_closure.trans hcl_sub))
    have hw_meas : AEStronglyMeasurable (fun ζ ↦ watsonKernel (z - ζ))
        (volume.restrict (piniWatsonBall z r)) :=
      (integrableOn_watsonKernel_sub hN z hr).aestronglyMeasurable
    have hdom : IntegrableOn (fun ζ ↦ (|u ζ| + |m|) * watsonKernel (z - ζ))
        (piniWatsonBall z r) volume := by
      have heq_dom : (fun ζ ↦ (|u ζ| + |m|) * watsonKernel (z - ζ)) =
          fun ζ ↦ ‖u ζ * watsonKernel (z - ζ)‖ + |m| * watsonKernel (z - ζ) := by
        ext ζ; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (watsonKernel_nonneg _), add_mul]
      rw [heq_dom]
      exact hint_u.norm.add ((integrableOn_watsonKernel_sub hN z hr).const_mul |m|)
    refine hdom.mono' (hmeas_inf.mul hw_meas) ?_
    filter_upwards [ae_restrict_mem hmeas_ball] with ζ hζ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (watsonKernel_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (watsonKernel_nonneg _)
    have hm_le : m ≤ (u ⊓ v) ζ := isMinOn_iff.mp hz_min ζ (subset_closure hζ)
    have hinf_le : (u ⊓ v) ζ ≤ u ζ := inf_le_left
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le m, abs_nonneg (u ζ)],
      by linarith [le_abs_self (u ζ), abs_nonneg m]⟩
  refine ⟨hint_inf, ?_⟩
  simp only [Pi.inf_apply, le_inf_iff]
  exact ⟨(piniWatsonAverage_mono hr z hint_inf hint_u (fun _ _ ↦ inf_le_left)).trans
      (h₁ r hr hrr₁).2,
    (piniWatsonAverage_mono hr z hint_inf hint_v (fun _ _ ↦ inf_le_right)).trans
      (h₂ r hr hrr₂).2⟩

/-- Sheaf locality for supercaloric functions: `IsSupercaloricOn` is a local property on open
sets. -/
theorem isSupercaloricOn_of_forall_open_nhds {N : ℕ} {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)}
    (hloc : ∀ z ∈ Ω, ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧ IsSupercaloricOn u U) :
    IsSupercaloricOn u Ω := by
  refine ⟨fun z hz y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨U, hU, hzU, _, huU⟩ := hloc z hz
    have hnhds : ∀ᶠ x' in 𝓝 z, y < u x' := by
      simpa [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hzU)] using huU.1 z hzU y hy
    exact nhdsWithin_le_nhds hnhds
  · obtain ⟨U, _, hzU, _, huU⟩ := hloc z hz
    exact huU.2 z hzU

end Papers.arxiv_2106_10475

end
