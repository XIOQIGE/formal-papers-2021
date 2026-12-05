module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, Martin
   Schwingenheuer, "On Langmuir's periodic orbit", arXiv:2108.13762,
   https://arxiv.org/abs/2108.13762, DOI: https://doi.org/10.1007/s00013-022-01709-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13762.LimitOrbit
public import Papers.arxiv_2108_13762.Step2

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Existence and Periodicity of Langmuir's Orbit (STEP 3, STEP 4, and Main Theorem)

Formalization of Section 2, Subsections 2.1 and 2.5 (lines 518--528), and Section 3
(Existence of a Langmuir orbit), Subsections 3.1, 3.4 (STEP 3, lines 871--924), and 3.5 (STEP 4,
lines 926--966) of Cieliebak--Frauenfelder--Schwingenheuer, *On Langmuir's periodic orbit*
(`arXiv:2108.13762`):

- **STEP 3 (`Langmuir.step3_alpha_neg_of_no_orbit`, `Langmuir.step3_momY_neg`)**:
  assuming no energy `-1` Langmuir orbit exists, `alpha` is strictly negative on `(0, 7/2)` by
  continuity and STEP 2, and `momY (langmuirFlow t (langmuirInit (-1) h)) < 0` holds for all
  `h ∈ (0, 7/2)` and `t ∈ (0, tHit h]`, proved by maximal-height / minimal-time compactness and
  magical-line monotonicity.
- **STEP 4 (`Langmuir.exists_alpha_eq_zero`, `Langmuir.step4_exists_neg_one_orbit`)**:
  rescaling to fixed height `1` and energy `-h` via `scaleEquiv h⁻¹`, the stopping time
  `τ_h = (h √h)⁻¹ t_h` diverges as `h ↘ 0` by `Langmuir.inner_pos_mom_pos_of_isLangmuirSolOn`,
  forcing `posY ≤ 1`, `0 < momX`, boundedness of `‖q₀‖ ≤ 8` in `hillRegion 0`, and hence a finite
  `momX` zero by `Langmuir.wronskian_zero_of_accel_le` — yielding `h ∈ (0, 7/2)` with `alpha h = 0`.
- **Main theorem (`Langmuir.exists_langmuirOrbit`)**:
  every negative energy `E < 0` admits a Langmuir orbit by scaling from `E = -1`.
- **Periodic `4T` extension and 8D helium lift (`Langmuir.exists_periodic_of_isLangmuirOrbit`,
  `Langmuir.exists_periodic_langmuirOrbit`)**:
  combining time reversal at `t = T` and `x`-reflection at `t = 0` extends any Langmuir orbit to a
  global `(4T)`-periodic solution of the reduced Langmuir ODE whose embedding
  `t ↦ embedPhase (γ_per (t / 2))` is an `(8T)`-periodic solution of the 8-dimensional helium
  Hamiltonian ODE in `heliumDomain ∩ Fix(τ)`.
- **STEP 1 sign-change witness (`Langmuir.step1_partial_t_not_neg_on_step1W`)**:
  exhibits a periodic orbit `(h, T)` where `(h, T), (h, 2T), (h, 3T) ∈ step1W`,
  `step1F (h, T) = step1F (h, 3T) = 0`, `∂_t step1F (h, 2T) = 0`, and `∂_t step1F (h, 3T) > 0`.

## Main declarations

* `Langmuir.step3_alpha_neg_of_no_orbit`, `Langmuir.step3_momY_neg`
* `Langmuir.exists_alpha_eq_zero`, `Langmuir.exists_neg_one_orbit_height`,
  `Langmuir.step4_exists_neg_one_orbit`
* `Langmuir.exists_langmuirOrbit`
* `Langmuir.exists_periodic_of_isLangmuirOrbit`, `Langmuir.exists_periodic_langmuirOrbit`
* `Langmuir.step1_partial_t_not_neg_on_step1W`

## Source correspondence

* Section 2, Subsection 2.5 (Theorem 1, lines 526--528):
  `Langmuir.exists_langmuirOrbit`
* Section 2, Subsections 2.1 and 2.5 (lines 518--523):
  `Langmuir.exists_periodic_of_isLangmuirOrbit`, `Langmuir.exists_periodic_langmuirOrbit`
* Section 3, Subsections 3.1 and 3.4 (STEP 3, lines 695--744 and 871--924):
  `Langmuir.step3_alpha_neg_of_no_orbit`, `Langmuir.step3_momY_neg`
* Section 3, Subsection 3.5 (STEP 4, lines 926--966):
  `Langmuir.exists_alpha_eq_zero`, `Langmuir.exists_neg_one_orbit_height`,
  `Langmuir.step4_exists_neg_one_orbit`
* Section 3, Subsection 3.2 (STEP 1, lines 799--801):
  `Langmuir.step1_partial_t_not_neg_on_step1W`

## Formalization notes

* Section 3, Subsection 3.2 (STEP 1, lines 799--801 of `arXiv:2108.13762`): the source writes
  that `∂F/∂t(h, t) = \ddot{x}_h(t) < 0` for all `(h, t) ∈ W`, whereas
  `\ddot{x}_h(t) = -8 x_h(t)/‖q_h(t)‖³` vanishes when `x_h(t) = 0` and is positive when
  `x_h(t) < 0`. Along any energy `-1` periodic orbit `(h, T)` from `Langmuir.exists_alpha_eq_zero`
  and `Langmuir.exists_periodic_of_isLangmuirOrbit`, the trajectory exists globally on `ℝ`
  (`t_L(h) = ∞`), crosses back through `x = 0` at `t = 2T`, and attains `x_h(3T) < 0` with
  `\dot{x}_h(3T) = 0`, giving `(h, T), (h, 2T), (h, 3T) ∈ step1W`, `step1F (h, T) = step1F (h, 3T)
  = 0`, `∂_t F(h, 2T) = 0`, and `∂_t F(h, 3T) > 0`
  (`Langmuir.step1_partial_t_not_neg_on_step1W`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2108_13762

namespace Langmuir

private theorem posX_eq (z : Phase) : posX z = z.1 0 := rfl
private theorem posY_eq (z : Phase) : posY z = z.1 1 := rfl
private theorem momX_eq (z : Phase) : momX z = z.2 0 := rfl
private theorem momY_eq (z : Phase) : momY z = z.2 1 := rfl

/-! ### 1. STEP 3: Global Negative Vertical Velocity Under No Energy `-1` Orbit -/

private def paramFlowDomain : Set (ℝ × ℝ) :=
  { p | p.1 ∈ Ioo (0 : ℝ) (7 / 2) ∧ p.2 ∈ flowInterval (langmuirInit (-1) p.1) }

private theorem isOpen_paramFlowDomain : IsOpen paramFlowDomain := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨h, t⟩ ⟨hh, ht⟩
  have hinit : ContinuousAt (langmuirInit (-1)) h :=
    contDiffOn_langmuirInit_neg_one.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hh)
  have hmap : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2, langmuirInit (-1) p.1)) (h, t) :=
    continuousAt_snd.prodMk (by simpa only [Function.comp_def] using hinit.comp continuousAt_fst)
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hh,
    hmap.preimage_mem_nhds (isOpen_flowDomain.mem_nhds (mem_flowDomain_iff.mpr ht))] with p h1 h2
  exact ⟨h1, mem_flowDomain_iff.mp h2⟩

private theorem continuousAt_paramFlow {p : ℝ × ℝ} (hp : p ∈ paramFlowDomain) :
    ContinuousAt (fun q : ℝ × ℝ ↦ langmuirFlow q.2 (langmuirInit (-1) q.1)) p := by
  have hinit : ContinuousAt (langmuirInit (-1)) p.1 :=
    contDiffOn_langmuirInit_neg_one.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hp.1)
  have hmap : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2, langmuirInit (-1) q.1)) p :=
    continuousAt_snd.prodMk (by simpa only [Function.comp_def] using hinit.comp continuousAt_fst)
  exact (continuousAt_langmuirFlow (mem_flowDomain_iff.mpr hp.2)).comp hmap

private theorem alpha_neg_of_forall_ne_zero
    (hno : ∀ h ∈ Ioo (0 : ℝ) (7 / 2), alpha h ≠ 0) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) :
    alpha h < 0 := by
  let b : ℝ := 7 / 2 - step2Delta
  have hb_mem : b ∈ Ici (7 / 2 - step2Delta) ∩ Iio (7 / 2) :=
    ⟨mem_Ici.mpr le_rfl, mem_Iio.mpr (sub_lt_self _ step2Delta_pos)⟩
  have hb_alpha : alpha b < 0 := step2_alpha_neg hb_mem
  rcases lt_or_ge h b with hlt | hge
  · by_contra hge0
    push Not at hge0
    have hsub : Icc h b ⊆ Ioo (0 : ℝ) (7 / 2) :=
      fun _ hx ↦ ⟨hh.1.trans_le hx.1, hx.2.trans_lt (sub_lt_self _ step2Delta_pos)⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hlt.le (continuousOn_alpha.mono hsub)
      ⟨hb_alpha.le, hge0⟩
    exact hno c (hsub hc) hc0
  · exact step2_alpha_neg ⟨mem_Ici.mpr hge, mem_Iio.mpr hh.2⟩

/-- Assuming no Langmuir orbit exists at energy `-1`, the shooting vertical-velocity map `alpha`
is strictly negative on all of `(0, 7/2)`. -/
theorem step3_alpha_neg_of_no_orbit (hno : ¬ ∃ γ : ℝ → Phase, IsLangmuirOrbit (-1) γ)
    {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) : alpha h < 0 :=
  alpha_neg_of_forall_ne_zero (fun _ hh' hα ↦ hno ⟨_, isLangmuirOrbit_of_alpha_eq_zero hh' hα⟩) hh

private theorem exists_uniform_momY_neg_on_Icc {h₁ b : ℝ} (hh₁ : h₁ ∈ Ioo (0 : ℝ) (7 / 2))
    (hb : b ∈ Ioo (0 : ℝ) (7 / 2)) (hle : h₁ ≤ b) :
    ∃ τ > 0, ∀ h ∈ Icc h₁ b, τ < tHit h ∧
      ∀ t ∈ Ioc 0 τ, momY (langmuirFlow t (langmuirInit (-1) h)) < 0 := by
  have hsubIoo : Icc h₁ b ⊆ Ioo (0 : ℝ) (7 / 2) :=
    fun _ hh ↦ ⟨hh₁.1.trans_le hh.1, hh.2.trans_lt hb.2⟩
  obtain ⟨h_min, hh_min, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨h₁, le_rfl, hle⟩ (continuousOn_tHit.mono hsubIoo)
  let m_t : ℝ := tHit h_min
  have hm_t : 0 < m_t := tHit_pos (hsubIoo hh_min)
  let U : Set (ℝ × ℝ) :=
    { p | p ∈ paramFlowDomain ∧
      |posX (langmuirFlow p.2 (langmuirInit (-1) p.1))| <
        √3 * posY (langmuirFlow p.2 (langmuirInit (-1) p.1)) }
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hp, hlt⟩
    let f : ℝ × ℝ → ℝ := fun q ↦
      √3 * posY (langmuirFlow q.2 (langmuirInit (-1) q.1)) -
        |posX (langmuirFlow q.2 (langmuirInit (-1) q.1))|
    have hf_cont : ContinuousAt f p :=
      (continuousAt_const.mul
        (posYCLM.continuous.continuousAt.comp (continuousAt_paramFlow hp))).sub
        (continuous_abs.continuousAt.comp
          (posXCLM.continuous.continuousAt.comp (continuousAt_paramFlow hp)))
    filter_upwards [isOpen_paramFlowDomain.mem_nhds hp,
      hf_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt))] with q hq1 hq2
    exact ⟨hq1, sub_pos.mp hq2⟩
  have hsubU : Icc h₁ b ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨h, t⟩ ⟨hh, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    have hh_Ioo := hsubIoo hh
    refine ⟨⟨hh_Ioo, zero_mem_flowInterval (langmuirInit_mem_domain hh_Ioo.1)⟩, ?_⟩
    simp only [langmuirFlow_zero, posX_langmuirInit, abs_zero, posY_langmuirInit]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hh_Ioo.1
  obtain ⟨u, v, hu_open, hv_open, hIu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU_open hsubU
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hv_open 0 (h0v rfl)
  let τ : ℝ := min (d / 2) (m_t / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hd) (half_pos hm_t)
  refine ⟨τ, hτ_pos, fun h hh ↦ ?_⟩
  have hh_Ioo := hsubIoo hh
  have hτ_lt : τ < tHit h :=
    (min_le_right _ _).trans_lt ((half_lt_self hm_t).trans_le (hmin hh))
  refine ⟨hτ_lt, fun t ht ↦ ?_⟩
  let z₀ := langmuirInit (-1) h
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh_Ioo.1
  have hIcc_τ : Icc 0 τ ⊆ flowInterval z₀ :=
    (Icc_subset_Icc_right hτ_lt.le).trans
      (Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh_Ioo))
  have hsol_full := isLangmuirSolOn_langmuirFlow z₀ hz₀
  have hsol := hsol_full.mono hIcc_τ
  let f : ℝ → ℝ := fun r ↦ 2 * momY (langmuirFlow r z₀)
  have hf_cont : ContinuousOn f (Icc 0 τ) :=
    continuousOn_const.mul (momYCLM.continuous.comp_continuousOn hsol.continuousOn)
  have hf_anti : StrictAntiOn f (Icc 0 τ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 τ) hf_cont fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr_flow : r ∈ flowInterval z₀ := hIcc_τ (Ioo_subset_Icc_self hr)
    have hderiv := hsol_full.hasDerivAt_two_mul_momY ((flowInterval_isOpen z₀).mem_nhds hr_flow)
    rw [hderiv.deriv]
    have hmem_v : r ∈ v := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans ((min_le_left _ _).trans_lt (half_lt_self hd))))
    have hU : (h, r) ∈ U := huv (mk_mem_prod (hIu hh) hmem_v)
    have hy_pos : 0 < posY (langmuirFlow r z₀) := posY_langmuirFlow_pos hz₀
    rw [accelY_neg_iff (by rwa [← posY_eq]), ← posX_eq, ← posY_eq]
    exact hU.2
  have hlt := hf_anti (left_mem_Icc.mpr hτ_pos.le) ⟨ht.1.le, ht.2⟩ ht.1
  have hf0 : f 0 = 0 := by simp [f, z₀]
  linarith

private theorem isClosed_nonneg_momY_set {h₁ b τ : ℝ} (hh₁ : 0 < h₁) (hb : b < 7 / 2)
    (hτ : 0 < τ) :
    IsClosed { h ∈ Icc h₁ b |
      ∃ t ∈ Icc τ (tHit h), 0 ≤ momY (langmuirFlow t (langmuirInit (-1) h)) } := by
  refine IsSeqClosed.isClosed fun u h hu hlim ↦ ?_
  have hh_Icc : h ∈ Icc h₁ b :=
    isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hu n).1)
  have hsubIoo : Icc h₁ b ⊆ Ioo (0 : ℝ) (7 / 2) :=
    fun _ hx ↦ ⟨hh₁.trans_le hx.1, hx.2.trans_lt hb⟩
  have hh_Ioo : h ∈ Ioo (0 : ℝ) (7 / 2) := hsubIoo hh_Icc
  choose s hs_Icc hs_nn using fun n ↦ (hu n).2
  have hs_box : ∀ n : ℕ, s n ∈ Icc τ tMaxNegOne := fun n ↦
    ⟨(hs_Icc n).1, (hs_Icc n).2.trans (tHit_le_tMaxNegOne (hsubIoo (hu n).1))⟩
  obtain ⟨t_star, ht_star_box, φ, hφ_mono, ht_star_tend⟩ :=
    isCompact_Icc.tendsto_subseq hs_box
  have hu_tend : Tendsto (u ∘ φ) atTop (𝓝 h) := hlim.comp hφ_mono.tendsto_atTop
  have htHit_tend : Tendsto (fun n ↦ tHit (u (φ n))) atTop (𝓝 (tHit h)) :=
    (continuousAt_tHit hh_Ioo).tendsto.comp hu_tend
  have ht_star_le : t_star ≤ tHit h :=
    le_of_tendsto_of_tendsto ht_star_tend htHit_tend (Eventually.of_forall fun n ↦ (hs_Icc (φ n)).2)
  have ht_star_Icc : t_star ∈ Icc τ (tHit h) := ⟨ht_star_box.1, ht_star_le⟩
  have ht_star_flow : t_star ∈ flowInterval (langmuirInit (-1) h) :=
    Icc_subset_flowInterval_of_mem (langmuirInit_mem_domain hh_Ioo.1) (tHit_mem_flowInterval hh_Ioo)
      ⟨hτ.le.trans ht_star_Icc.1, ht_star_Icc.2⟩
  have hp_tend : Tendsto (fun n ↦ (u (φ n), s (φ n))) atTop (𝓝 (h, t_star)) :=
    hu_tend.prodMk_nhds ht_star_tend
  have hmom_tend :
      Tendsto (fun n ↦ momY (langmuirFlow (s (φ n)) (langmuirInit (-1) (u (φ n)))))
        atTop (𝓝 (momY (langmuirFlow t_star (langmuirInit (-1) h)))) :=
    (momYCLM.continuous.continuousAt.comp
      (continuousAt_paramFlow ⟨hh_Ioo, ht_star_flow⟩)).tendsto.comp hp_tend
  have hmom_nn : 0 ≤ momY (langmuirFlow t_star (langmuirInit (-1) h)) :=
    ge_of_tendsto hmom_tend (Eventually.of_forall fun n ↦ hs_nn (φ n))
  exact ⟨hh_Icc, t_star, ht_star_Icc, hmom_nn⟩

private theorem momY_neg_contradiction_at_magicalLine {h₀ t₀ : ℝ} (hh₀ : h₀ ∈ Ioo (0 : ℝ) (7 / 2))
    (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < tHit h₀)
    (hpy_zero : momY (langmuirFlow t₀ (langmuirInit (-1) h₀)) = 0)
    (hpy_neg : ∀ s ∈ Ioo 0 t₀, momY (langmuirFlow s (langmuirInit (-1) h₀)) < 0)
    (hacc_zero : accelY (langmuirFlow t₀ (langmuirInit (-1) h₀)).1 = 0) : False := by
  let z₀ := langmuirInit (-1) h₀
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh₀.1
  have hIcc_hit := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh₀)
  have hy₀_pos : 0 < posY (langmuirFlow t₀ z₀) := posY_langmuirFlow_pos hz₀
  have hx₀_pos : 0 < posX (langmuirFlow t₀ z₀) :=
    posX_langmuirFlow_pos_of_le_tHit hh₀ ⟨ht₀_pos, ht₀_lt.le⟩
  have hmagic : √3 * posY (langmuirFlow t₀ z₀) = posX (langmuirFlow t₀ z₀) := by
    have heq := (accelY_eq_zero_iff (by rwa [← posY_eq])).mp hacc_zero
    rwa [← posY_eq, ← posX_eq, abs_of_pos hx₀_pos] at heq
  have hIcc_t₀ : Icc 0 t₀ ⊆ flowInterval z₀ :=
    (Icc_subset_Icc_right ht₀_lt.le).trans hIcc_hit
  have hsol_t₀ := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIcc_t₀
  let g : ℝ → ℝ := fun r ↦ √3 * posY (langmuirFlow r z₀) - posX (langmuirFlow r z₀)
  have hg_cont : ContinuousOn g (Icc 0 t₀) :=
    (continuousOn_const.mul (posYCLM.continuous.comp_continuousOn hsol_t₀.continuousOn)).sub
      (posXCLM.continuous.comp_continuousOn hsol_t₀.continuousOn)
  have hg_anti : StrictAntiOn g (Icc 0 t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₀) hg_cont fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr_flow : r ∈ flowInterval z₀ := hIcc_t₀ (Ioo_subset_Icc_self hr)
    have hr_sol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).hasDerivAt_of_mem_nhds
      ((flowInterval_isOpen z₀).mem_nhds hr_flow)
    have hy' : HasDerivAt (fun s ↦ posY (langmuirFlow s z₀)) (2 * momY (langmuirFlow r z₀)) r := by
      simpa only [Function.comp_def, posYCLM_apply, posY_vectorField] using
        posYCLM.hasFDerivAt.comp_hasDerivAt r hr_sol
    have hx' : HasDerivAt (fun s ↦ posX (langmuirFlow s z₀)) (2 * momX (langmuirFlow r z₀)) r := by
      simpa only [Function.comp_def, posXCLM_apply, posX_vectorField] using
        posXCLM.hasFDerivAt.comp_hasDerivAt r hr_sol
    dsimp only [g]
    rw [((hy'.const_mul √3).fun_sub hx').deriv]
    have hmy : momY (langmuirFlow r z₀) < 0 := hpy_neg r hr
    have hmx : 0 < momX (langmuirFlow r z₀) :=
      momX_langmuirFlow_pos_of_lt_tHit hh₀ ⟨hr.1.le, hr.2.trans ht₀_lt⟩
    have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hm_cont : ContinuousOn (fun r ↦ 2 * momY (langmuirFlow r z₀)) (Icc 0 t₀) :=
    continuousOn_const.mul (momYCLM.continuous.comp_continuousOn hsol_t₀.continuousOn)
  have hm_anti : StrictAntiOn (fun r ↦ 2 * momY (langmuirFlow r z₀)) (Icc 0 t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₀) hm_cont fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr_flow : r ∈ flowInterval z₀ := hIcc_t₀ (Ioo_subset_Icc_self hr)
    rw [((isLangmuirSolOn_langmuirFlow z₀ hz₀).hasDerivAt_two_mul_momY
      ((flowInterval_isOpen z₀).mem_nhds hr_flow)).deriv]
    have hyr : 0 < posY (langmuirFlow r z₀) := posY_langmuirFlow_pos hz₀
    have hxr : 0 < posX (langmuirFlow r z₀) :=
      posX_langmuirFlow_pos_of_le_tHit hh₀ ⟨hr.1, hr.2.le.trans ht₀_lt.le⟩
    have hgr := hg_anti ⟨hr.1.le, hr.2.le⟩ (right_mem_Icc.mpr ht₀_pos.le) hr.2
    have hg_t₀ : g t₀ = 0 := by dsimp only [g]; linarith
    rw [accelY_neg_iff (by rwa [← posY_eq]), ← posX_eq, ← posY_eq, abs_of_pos hxr]
    dsimp only [g] at hgr
    linarith
  have hlt := hm_anti (left_mem_Icc.mpr ht₀_pos.le) (right_mem_Icc.mpr ht₀_pos.le) ht₀_pos
  have hm0 : momY (langmuirFlow 0 z₀) = 0 := by simp [z₀]
  linarith

private theorem momY_neg_of_forall_alpha_ne_zero
    (hno : ∀ h ∈ Ioo (0 : ℝ) (7 / 2), alpha h ≠ 0) {h t : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2))
    (ht : t ∈ Ioc 0 (tHit h)) :
    momY (langmuirFlow t (langmuirInit (-1) h)) < 0 := by
  by_contra hpy_ge
  push Not at hpy_ge
  let b : ℝ := 7 / 2 - step2Delta
  have hb_Ioo : b ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨sub_pos.mpr step2Delta_lt, sub_lt_self _ step2Delta_pos⟩
  have hb_mem : b ∈ Ici (7 / 2 - step2Delta) ∩ Iio (7 / 2) :=
    ⟨mem_Ici.mpr le_rfl, mem_Iio.mpr hb_Ioo.2⟩
  have hh₁_lt_b : h < b := by
    by_contra hge
    push Not at hge
    exact (step2_momY_neg ⟨mem_Ici.mpr hge, mem_Iio.mpr hh.2⟩ ht).not_ge hpy_ge
  obtain ⟨τ, hτ_pos, hτ_prop⟩ := exists_uniform_momY_neg_on_Icc hh hb_Ioo hh₁_lt_b.le
  let S : Set ℝ :=
    { r ∈ Icc h b | ∃ s ∈ Icc τ (tHit r), 0 ≤ momY (langmuirFlow s (langmuirInit (-1) r)) }
  have hS_closed : IsClosed S := isClosed_nonneg_momY_set hh.1 hb_Ioo.2 hτ_pos
  have hh_mem_S : h ∈ S := by
    have hτ_lt_t : τ < t := by
      by_contra hle
      push Not at hle
      exact ((hτ_prop h ⟨le_rfl, hh₁_lt_b.le⟩).2 t ⟨ht.1, hle⟩).not_ge hpy_ge
    exact ⟨⟨le_rfl, hh₁_lt_b.le⟩, t, ⟨hτ_lt_t.le, ht.2⟩, hpy_ge⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hr ↦ hr.1.2⟩
  let h₀ : ℝ := sSup S
  have hh₀_mem : h₀ ∈ S := hS_closed.csSup_mem ⟨h, hh_mem_S⟩ hS_bdd
  have hh₀_Ioo : h₀ ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨hh.1.trans_le hh₀_mem.1.1, hh₀_mem.1.2.trans_lt hb_Ioo.2⟩
  have hh₀_lt_b : h₀ < b := by
    refine lt_of_le_of_ne hh₀_mem.1.2 fun heq ↦ ?_
    rw [heq] at hh₀_mem
    obtain ⟨s, hs, hmom⟩ := hh₀_mem.2
    exact (step2_momY_neg hb_mem ⟨hτ_pos.trans_le hs.1, hs.2⟩).not_ge hmom
  let z₀ := langmuirInit (-1) h₀
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh₀_Ioo.1
  have hIcc_hit := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh₀_Ioo)
  have hcont_py : ContinuousOn (fun s ↦ momY (langmuirFlow s z₀)) (Icc τ (tHit h₀)) :=
    momYCLM.continuous.comp_continuousOn
      ((isLangmuirSolOn_langmuirFlow z₀ hz₀).mono
        ((Icc_subset_Icc_left hτ_pos.le).trans hIcc_hit)).continuousOn
  let T₀ : Set ℝ := Icc τ (tHit h₀) ∩ (fun s ↦ momY (langmuirFlow s z₀)) ⁻¹' Ici 0
  have hT₀_closed : IsClosed T₀ :=
    hcont_py.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hT₀_ne : T₀.Nonempty := by
    obtain ⟨s, hs, hmom⟩ := hh₀_mem.2
    exact ⟨s, hs, hmom⟩
  let t₀ : ℝ := sInf T₀
  have ht₀_mem : t₀ ∈ T₀ := hT₀_closed.csInf_mem hT₀_ne ⟨τ, fun _ hs ↦ hs.1.1⟩
  have hτ_lt_t₀ : τ < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 fun heq ↦ ?_
    have hneg := (hτ_prop h₀ hh₀_mem.1).2 τ ⟨hτ_pos, le_rfl⟩
    exact hneg.not_ge (heq ▸ ht₀_mem.2)
  have ht₀_lt_hit : t₀ < tHit h₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ ?_
    have hα : alpha h₀ < 0 := alpha_neg_of_forall_ne_zero hno hh₀_Ioo
    rw [alpha_def] at hα
    have hmom : momY (langmuirFlow (tHit h₀) z₀) < 0 := by linarith
    exact hmom.not_ge (heq ▸ ht₀_mem.2)
  have ht₀_pos : 0 < t₀ := hτ_pos.trans hτ_lt_t₀
  have hpy_neg : ∀ s ∈ Ioo 0 t₀, momY (langmuirFlow s z₀) < 0 := fun s hs ↦ by
    rcases le_or_gt s τ with hsτ | hsτ
    · exact (hτ_prop h₀ hh₀_mem.1).2 s ⟨hs.1, hsτ⟩
    · by_contra hge
      push Not at hge
      exact hs.2.not_ge (csInf_le ⟨τ, fun _ hr ↦ hr.1.1⟩
        ⟨⟨hsτ.le, hs.2.le.trans ht₀_mem.1.2⟩, hge⟩)
  have ht₀_flow : t₀ ∈ flowInterval z₀ := hIcc_hit ⟨ht₀_pos.le, ht₀_lt_hit.le⟩
  have hpy_zero : momY (langmuirFlow t₀ z₀) = 0 := by
    have hcont_t₀ : ContinuousAt (fun s ↦ momY (langmuirFlow s z₀)) t₀ :=
      momYCLM.continuous.continuousAt.comp
        ((continuousAt_paramFlow ⟨hh₀_Ioo, ht₀_flow⟩).comp
          (continuousAt_const.prodMk continuousAt_id))
    have hle : momY (langmuirFlow t₀ z₀) ≤ 0 :=
      le_of_tendsto (hcont_t₀.tendsto.mono_left nhdsWithin_le_nhds)
        (mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun s hs ↦ (hpy_neg s hs).le)
    exact le_antisymm hle ht₀_mem.2
  have hderiv_t₀ := (isLangmuirSolOn_langmuirFlow z₀ hz₀).hasDerivAt_two_mul_momY
    ((flowInterval_isOpen z₀).mem_nhds ht₀_flow)
  have hacc_nn : 0 ≤ accelY (langmuirFlow t₀ z₀).1 := by
    have htend : Tendsto (slope (fun r ↦ 2 * momY (langmuirFlow r z₀)) t₀) (𝓝[<] t₀)
        (𝓝 (accelY (langmuirFlow t₀ z₀).1)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_t₀).mono_left
        (nhdsWithin_mono t₀ (show Iio t₀ ⊆ {t₀}ᶜ from fun _ hs ↦ ne_of_lt hs))
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
    rw [slope_def_field, hpy_zero, mul_zero, sub_zero]
    exact div_nonneg_of_nonpos (by linarith [hpy_neg s hs]) (sub_neg.mpr hs.2).le
  have hacc_zero : accelY (langmuirFlow t₀ z₀).1 = 0 := by
    refine le_antisymm (not_lt.mp fun hpos ↦ ?_) hacc_nn
    have htend : Tendsto (slope (fun r ↦ 2 * momY (langmuirFlow r z₀)) t₀) (𝓝[>] t₀)
        (𝓝 (accelY (langmuirFlow t₀ z₀).1)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_t₀).mono_left
        (nhdsWithin_mono t₀ (show Ioi t₀ ⊆ {t₀}ᶜ from fun _ hs ↦ ne_of_gt hs))
    have hslope_gt : ∀ᶠ s in 𝓝[>] t₀,
        0 < slope (fun r ↦ 2 * momY (langmuirFlow r z₀)) t₀ s :=
      htend (Ioi_mem_nhds hpos)
    obtain ⟨t₂, ht₂_slope, ht₂_Ioo⟩ :=
      (hslope_gt.and (Ioo_mem_nhdsGT ht₀_lt_hit)).exists
    have hmom₂_pos : 0 < momY (langmuirFlow t₂ z₀) := by
      rw [slope_def_field, hpy_zero, mul_zero, sub_zero] at ht₂_slope
      have hsub_pos : 0 < t₂ - t₀ := sub_pos.mpr ht₂_Ioo.1
      have h2m : 0 < 2 * momY (langmuirFlow t₂ z₀) :=
        (div_pos_iff.mp ht₂_slope).elim (fun h ↦ h.1) (fun h ↦ (h.2.not_gt hsub_pos).elim)
      linarith
    have ht₂_flow : t₂ ∈ flowInterval z₀ :=
      hIcc_hit ⟨ht₀_pos.le.trans ht₂_Ioo.1.le, ht₂_Ioo.2.le⟩
    have htHit_cont : ContinuousAt tHit h₀ := continuousAt_tHit hh₀_Ioo
    have hmom_cont : ContinuousAt (fun r ↦ momY (langmuirFlow t₂ (langmuirInit (-1) r))) h₀ :=
      momYCLM.continuous.continuousAt.comp
        ((continuousAt_paramFlow ⟨hh₀_Ioo, ht₂_flow⟩).comp
          (continuousAt_id.prodMk continuousAt_const))
    have hev_r : ∀ᶠ r in 𝓝[>] h₀,
        r ∈ Ioo h₀ b ∧ t₂ < tHit r ∧ 0 < momY (langmuirFlow t₂ (langmuirInit (-1) r)) := by
      filter_upwards [Ioo_mem_nhdsGT hh₀_lt_b,
        nhdsWithin_le_nhds (htHit_cont.preimage_mem_nhds (Ioi_mem_nhds ht₂_Ioo.2)),
        nhdsWithin_le_nhds (hmom_cont.preimage_mem_nhds (Ioi_mem_nhds hmom₂_pos))] with r h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨r, hr_Ioo, hr_hit, hr_mom⟩ := hev_r.exists
    have hr_S : r ∈ S := ⟨⟨hh₀_mem.1.1.trans hr_Ioo.1.le, hr_Ioo.2.le⟩, t₂,
      ⟨hτ_lt_t₀.le.trans ht₂_Ioo.1.le, hr_hit.le⟩, hr_mom.le⟩
    exact hr_Ioo.1.not_ge (le_csSup hS_bdd hr_S)
  exact momY_neg_contradiction_at_magicalLine hh₀_Ioo ht₀_pos ht₀_lt_hit hpy_zero hpy_neg hacc_zero

/-- Assuming no Langmuir orbit exists at energy `-1`, `momY (langmuirFlow t (langmuirInit (-1) h))`
is strictly negative for all `h ∈ (0, 7/2)` and all `t ∈ (0, tHit h]`. -/
theorem step3_momY_neg (hno : ¬ ∃ γ : ℝ → Phase, IsLangmuirOrbit (-1) γ)
    {h t : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) (ht : t ∈ Ioc 0 (tHit h)) :
    momY (langmuirFlow t (langmuirInit (-1) h)) < 0 :=
  momY_neg_of_forall_alpha_ne_zero
    (fun _ hh' hα ↦ hno ⟨_, isLangmuirOrbit_of_alpha_eq_zero hh' hα⟩) hh ht

/-! ### 2. STEP 4 & Main Theorem: Limit Energy Scaling and Existence of a Langmuir Orbit -/

private noncomputable def tauHit (h : ℝ) : ℝ := (h * √h)⁻¹ * tHit h

private theorem continuous_langmuirInit_one : Continuous fun E : ℝ ↦ langmuirInit E 1 := by
  have heq : (fun E : ℝ ↦ langmuirInit E 1) =
      fun E : ℝ ↦ (mkPlane 0 1, √(7 / 2 + E) • mkPlane 1 0) := by
    funext E
    apply phase_ext
    · rw [posX_langmuirInit, posX_eq]; simp
    · rw [posY_langmuirInit, posY_eq]; simp
    · rw [momX_langmuirInit, momX_eq]; simp [PiLp.smul_apply, smul_eq_mul]
    · rw [momY_langmuirInit, momY_eq]; simp [PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  exact continuous_const.prodMk
    (((continuous_const.add continuous_id).sqrt).smul continuous_const)

private theorem langmuirFlow_scale_neg_height {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (t ∈ flowInterval (langmuirInit (-h) 1) ↔
      h * √h * t ∈ flowInterval (langmuirInit (-1) h)) ∧
    langmuirFlow t (langmuirInit (-h) 1) =
      scaleEquiv h⁻¹ (inv_pos.mpr hh) (langmuirFlow (h * √h * t) (langmuirInit (-1) h)) := by
  have ha : 0 < h⁻¹ := inv_pos.mpr hh
  have hinit : scaleEquiv h⁻¹ ha (langmuirInit (-1) h) = langmuirInit (-h) 1 := by
    rw [scaleEquiv_langmuirInit ha, inv_inv, mul_neg_one, inv_mul_cancel₀ hh.ne']
  have hcoef : (h⁻¹ * √h⁻¹)⁻¹ * t = h * √h * t := by
    rw [Real.sqrt_inv, ← mul_inv, inv_inv]
  simpa only [hinit, hcoef] using langmuirFlow_scaleEquiv ha t (langmuirInit (-1) h)

private theorem tauHit_props (hno : ∀ h ∈ Ioo (0 : ℝ) (7 / 2), alpha h ≠ 0)
    {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) :
    0 < tauHit h ∧ Icc 0 (tauHit h) ⊆ flowInterval (langmuirInit (-h) 1) ∧
      momX (langmuirFlow (tauHit h) (langmuirInit (-h) 1)) = 0 ∧
      (∀ t ∈ Ico 0 (tauHit h), 0 < momX (langmuirFlow t (langmuirInit (-h) 1))) ∧
      (∀ t ∈ Ioc 0 (tauHit h), momY (langmuirFlow t (langmuirInit (-h) 1)) < 0) := by
  have hc : 0 < h * √h := mul_pos hh.1 (Real.sqrt_pos.mpr hh.1)
  have hτ_pos : 0 < tauHit h := mul_pos (inv_pos.mpr hc) (tHit_pos hh)
  have hprod : h * √h * tauHit h = tHit h := by
    dsimp only [tauHit]; rw [mul_inv_cancel_left₀ hc.ne']
  have hIcc_neg1 :=
    Icc_subset_flowInterval_of_mem (langmuirInit_mem_domain hh.1) (tHit_mem_flowInterval hh)
  have hIcc : Icc 0 (tauHit h) ⊆ flowInterval (langmuirInit (-h) 1) := fun t ht ↦ by
    rw [(langmuirFlow_scale_neg_height hh.1 t).1]
    exact hIcc_neg1 ⟨mul_nonneg hc.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq hprod⟩
  have hsqrt_pos : 0 < (√h⁻¹)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (inv_pos.mpr hh.1))
  refine ⟨hτ_pos, hIcc, ?_, ?_, ?_⟩
  · rw [(langmuirFlow_scale_neg_height hh.1 (tauHit h)).2, momX_scaleEquiv, hprod,
      momX_langmuirFlow_tHit hh, mul_zero]
  · intro t ht
    rw [(langmuirFlow_scale_neg_height hh.1 t).2, momX_scaleEquiv]
    refine mul_pos hsqrt_pos (momX_langmuirFlow_pos_of_lt_tHit hh ⟨mul_nonneg hc.le ht.1, ?_⟩)
    exact (mul_lt_mul_of_pos_left ht.2 hc).trans_eq hprod
  · intro t ht
    rw [(langmuirFlow_scale_neg_height hh.1 t).2, momY_scaleEquiv]
    refine mul_neg_of_pos_of_neg hsqrt_pos (momY_neg_of_forall_alpha_ne_zero hno hh
      ⟨mul_pos hc ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq hprod⟩)

private theorem tendsto_tauHit_atTop (hno : ∀ h ∈ Ioo (0 : ℝ) (7 / 2), alpha h ≠ 0) :
    Tendsto tauHit (𝓝[>] 0) atTop := by
  by_contra hnot
  rw [tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨B, hfreq⟩ := hnot
  let T : ℝ := max B 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfreqT : ∃ᶠ h in 𝓝[>] (0 : ℝ), tauHit h < T :=
    hfreq.mono fun _ hh ↦ hh.trans_le (le_max_left _ _)
  have hex : ∀ n : ℕ, ∃ h ∈ Ioo (0 : ℝ) (min (7 / 2) (1 / (n + 1 : ℝ))), tauHit h < T := fun n ↦
    let ⟨h, hlt, hh_mem⟩ := (hfreqT.and_eventually (Ioo_mem_nhdsGT
      (lt_min (by norm_num : (0 : ℝ) < 7 / 2) (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))))).exists
    ⟨h, hh_mem, hlt⟩
  choose h hh_Ioo hτ_lt using hex
  have hh_mem : ∀ n : ℕ, h n ∈ Ioo (0 : ℝ) (7 / 2) :=
    fun n ↦ ⟨(hh_Ioo n).1, (hh_Ioo n).2.trans_le (min_le_left _ _)⟩
  have hτ_box : ∀ n : ℕ, tauHit (h n) ∈ Icc 0 T :=
    fun n ↦ ⟨(tauHit_props hno (hh_mem n)).1.le, (hτ_lt n).le⟩
  obtain ⟨τ₀, hτ₀_box, φ, hφ_mono, hτ_tend⟩ := isCompact_Icc.tendsto_subseq hτ_box
  have h1_tend : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hh_tend : Tendsto (h ∘ φ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1_tend
      (fun n ↦ (hh_Ioo (φ n)).1.le) fun n ↦
        ((hh_Ioo (φ n)).2.trans_le (min_le_right _ _)).le.trans
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le n) 1))
  have hinit_tend : Tendsto (fun n ↦ langmuirInit (-h (φ n)) 1) atTop (𝓝 (langmuirInit 0 1)) := by
    have hneg : Tendsto (fun n ↦ -h (φ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, neg_zero] using hh_tend.neg
    exact (continuous_langmuirInit_one.continuousAt.tendsto).comp hneg
  have hτ₀_flow : τ₀ ∈ flowInterval (langmuirInit 0 1) :=
    flowInterval_limitOrbit_eq_univ.symm ▸ mem_univ τ₀
  have hflow_tend :
      Tendsto (fun n ↦ langmuirFlow (tauHit (h (φ n))) (langmuirInit (-h (φ n)) 1))
        atTop (𝓝 (langmuirFlow τ₀ (langmuirInit 0 1))) :=
    (continuousAt_langmuirFlow (mem_flowDomain_iff.mpr hτ₀_flow)).tendsto.comp
      (hτ_tend.prodMk_nhds hinit_tend)
  have hmomX_zero : momX (langmuirFlow τ₀ (langmuirInit 0 1)) = 0 :=
    tendsto_nhds_unique (momXCLM.continuous.continuousAt.tendsto.comp hflow_tend)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
        (tauHit_props hno (hh_mem (φ n))).2.2.1.symm))
  have hmomY_nonpos : momY (langmuirFlow τ₀ (langmuirInit 0 1)) ≤ 0 :=
    le_of_tendsto (momYCLM.continuous.continuousAt.tendsto.comp hflow_tend)
      (Eventually.of_forall fun n ↦ by
        have hp := tauHit_props hno (hh_mem (φ n))
        exact (hp.2.2.2.2 (tauHit (h (φ n))) (right_mem_Ioc.mpr hp.1)).le)
  have hτ₀_pos : 0 < τ₀ := by
    refine lt_of_le_of_ne hτ₀_box.1 fun heq ↦ ?_
    rw [← heq, langmuirFlow_zero, momX_langmuirInit] at hmomX_zero
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7 / (2 * 1) + 0)).ne' hmomX_zero
  have hinner_pos :
      0 < ⟪(langmuirFlow τ₀ (langmuirInit 0 1)).1, (langmuirFlow τ₀ (langmuirInit 0 1)).2⟫_ℝ :=
    inner_pos_mom_pos_of_isLangmuirSolOn isLangmuirSolOn_limitOrbit convex_univ (mem_univ 0)
      (langmuirFlow_zero _) (mem_univ τ₀) hτ₀_pos
  have hy_pos : 0 < posY (langmuirFlow τ₀ (langmuirInit 0 1)) :=
    posY_langmuirFlow_pos (langmuirInit_mem_domain one_pos)
  rw [plane_inner_eq, ← posX_eq, ← posY_eq, ← momX_eq, ← momY_eq, hmomX_zero, mul_zero,
    zero_add] at hinner_pos
  linarith [mul_nonpos_of_nonneg_of_nonpos hy_pos.le hmomY_nonpos]

private theorem exists_alpha_eq_zero_aux : ∃ h ∈ Ioo (0 : ℝ) (7 / 2), alpha h = 0 := by
  by_contra hno_ex
  push Not at hno_ex
  let z_0 : ℝ → Phase := fun t ↦ langmuirFlow t (langmuirInit 0 1)
  have hz₀ : langmuirInit 0 1 ∈ domain := langmuirInit_mem_domain one_pos
  have htau_tend := tendsto_tauHit_atTop hno_ex
  have hmom_signs : ∀ t ∈ Ici (0 : ℝ), 0 ≤ momX (z_0 t) ∧ momY (z_0 t) ≤ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [z_0, langmuirFlow_zero, momX_langmuirInit, momY_langmuirInit, Real.sqrt_nonneg,
        le_refl, and_true]
    · have ht_flow : t ∈ flowInterval (langmuirInit 0 1) :=
        flowInterval_limitOrbit_eq_univ.symm ▸ mem_univ t
      have hinit_tend :
          Tendsto (fun h : ℝ ↦ langmuirInit (-h) 1) (𝓝[>] 0) (𝓝 (langmuirInit 0 1)) := by
        simpa only [Function.comp_def, neg_zero] using
          (((continuous_langmuirInit_one.comp continuous_neg).continuousAt
            (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      have hflow_tend :
          Tendsto (fun h : ℝ ↦ langmuirFlow t (langmuirInit (-h) 1)) (𝓝[>] 0) (𝓝 (z_0 t)) :=
        (continuousAt_langmuirFlow (mem_flowDomain_iff.mpr ht_flow)).tendsto.comp
          (tendsto_const_nhds.prodMk_nhds hinit_tend)
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          0 ≤ momX (langmuirFlow t (langmuirInit (-h) 1)) ∧
          momY (langmuirFlow t (langmuirInit (-h) 1)) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 7 / 2),
          htau_tend (eventually_gt_atTop t)] with h hh hgt
        have hp := tauHit_props hno_ex hh
        exact ⟨(hp.2.2.2.1 t ⟨ht_pos.le, hgt⟩).le, (hp.2.2.2.2 t ⟨ht_pos, hgt.le⟩).le⟩
      exact ⟨ge_of_tendsto (momXCLM.continuous.continuousAt.tendsto.comp hflow_tend)
          (hev.mono fun _ h ↦ h.1),
        le_of_tendsto (momYCLM.continuous.continuousAt.tendsto.comp hflow_tend)
          (hev.mono fun _ h ↦ h.2)⟩
  have hsol := isLangmuirSolOn_limitOrbit
  have hy_anti : AntitoneOn (fun t ↦ posY (z_0 t)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (posYCLM.continuous.comp_continuousOn (hsol.mono (subset_univ _)).continuousOn)
      (fun t ht ↦ (hsol.hasDerivWithinAt_posY (mem_univ t)).mono (subset_univ _))
      fun t ht ↦ by linarith [(hmom_signs t (interior_subset ht)).2]
  have hy_le : ∀ t ∈ Ici (0 : ℝ), posY (z_0 t) ≤ 1 := fun t ht ↦ by
    have := hy_anti (mem_Ici.mpr le_rfl) ht ht
    simpa only [z_0, langmuirFlow_zero, posY_langmuirInit] using this
  have hmomX_pos : ∀ t ∈ Ici (0 : ℝ), 0 < momX (z_0 t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [z_0, langmuirFlow_zero, momX_langmuirInit]
      exact Real.sqrt_pos.mpr (by norm_num)
    · have hinner := inner_pos_mom_pos_of_isLangmuirSolOn hsol convex_univ (mem_univ 0)
        (langmuirFlow_zero _) (mem_univ t) ht_pos
      have hy_pos : 0 < posY (z_0 t) := posY_langmuirFlow_pos hz₀
      have hx_nn : 0 ≤ posX (z_0 t) := by
        have hx_mono : MonotoneOn (fun r ↦ posX (z_0 r)) (Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
            (posXCLM.continuous.comp_continuousOn (hsol.mono (subset_univ _)).continuousOn)
            (fun r hr ↦ (hsol.hasDerivWithinAt_posX (mem_univ r)).mono (subset_univ _))
            fun r hr ↦ by linarith [(hmom_signs r (interior_subset hr)).1]
        have h0 := hx_mono (mem_Ici.mpr le_rfl) ht ht
        simpa only [z_0, langmuirFlow_zero, posX_langmuirInit] using h0
      rw [plane_inner_eq, ← posX_eq, ← posY_eq, ← momX_eq, ← momY_eq] at hinner
      have hpy_neg : posY (z_0 t) * momY (z_0 t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hy_pos.le (hmom_signs t ht).2
      have hprod : 0 < posX (z_0 t) * momX (z_0 t) := by linarith
      exact (mul_pos_iff.mp hprod).elim (fun h ↦ h.2) fun h ↦ (h.1.not_ge hx_nn).elim
  let w : ℝ := 1 / 8
  have hw : 0 < w := by norm_num
  have hsol_Icc := hsol.mono (subset_univ (Icc 0 (Real.pi / (2 * w))))
  obtain ⟨t₁, ht₁, hzero, -⟩ := wronskian_zero_of_accel_le hw
    (by simp) (by simp only [langmuirFlow_zero, momX_langmuirInit]; positivity)
    (fun t ht ↦ hsol_Icc.hasDerivWithinAt_posX ht)
    (fun t ht ↦ hsol_Icc.hasDerivWithinAt_two_mul_momX ht) fun t ht hq ↦ by
      have ht_Ici : t ∈ Ici (0 : ℝ) := ht.1
      have hhill : (z_0 t).1 ∈ hillRegion 0 :=
        mem_hillRegion_of_isLangmuirSolOn hsol convex_univ (mem_univ 0)
          (by rw [langmuirFlow_zero]; exact hamiltonian_langmuirInit one_pos (by norm_num))
          (mem_univ t)
      obtain ⟨hy_pos, hx_abs⟩ := mem_hillRegion_zero_iff.mp hhill
      have hx_le : |(z_0 t).1 0| ≤ √63 := hx_abs.trans (by
        have hy1 := hy_le t ht_Ici
        rw [← posY_eq]
        nlinarith [Real.sqrt_nonneg 63])
      have hx_sq : (z_0 t).1 0 ^ 2 ≤ 63 := by
        rw [← sq_abs ((z_0 t).1 0)]
        have := mul_self_le_mul_self (abs_nonneg _) hx_le
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)]
      have hy_sq : (z_0 t).1 1 ^ 2 ≤ 1 := by
        have hy1 := hy_le t ht_Ici
        rw [← posY_eq]
        nlinarith [posY_langmuirFlow_pos hz₀ (t := t)]
      have hnorm_sq : ‖(z_0 t).1‖ ^ 2 ≤ 8 ^ 2 := by
        rw [plane_norm_sq]
        linarith
      have hnorm_le : ‖(z_0 t).1‖ ≤ 8 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm_sq
      have hcube_le : ‖(z_0 t).1‖ ^ 3 ≤ 512 := by
        calc ‖(z_0 t).1‖ ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3
          _ = 512 := by norm_num
      have hr_pos : 0 < ‖(z_0 t).1‖ := norm_pos_of_posY hy_pos
      have h8 : 8 / 512 ≤ 8 / ‖(z_0 t).1‖ ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hr_pos 3) hcube_le
      dsimp only [z_0] at hq hnorm_sq hnorm_le hcube_le hr_pos h8 ⊢
      have hmul :
          w ^ 2 * posX (langmuirFlow t (langmuirInit 0 1)) ≤
            8 * posX (langmuirFlow t (langmuirInit 0 1)) /
              ‖(langmuirFlow t (langmuirInit 0 1)).1‖ ^ 3 := by
        have hmul0 := mul_le_mul_of_nonneg_right h8 hq
        have hw_eq : w ^ 2 * posX (langmuirFlow t (langmuirInit 0 1)) =
            (8 / 512) * posX (langmuirFlow t (langmuirInit 0 1)) := by norm_num [w]
        rw [hw_eq]
        simpa only [div_mul_eq_mul_div, mul_comm _ 8] using hmul0
      rw [accelX_eq, ← posX_eq, neg_div]
      linarith
  exact (hmomX_pos t₁ ht₁.1.le).ne' (by linarith)

/-- Existence of a height `h ∈ (0, 7/2)` where the shooting vertical-velocity map vanishes. -/
theorem exists_alpha_eq_zero : ∃ h ∈ Ioo (0 : ℝ) (7 / 2), alpha h = 0 :=
  exists_alpha_eq_zero_aux

/-- Explicit energy `-1` Langmuir orbit witnessed at a zero of `alpha` on `(0, 7/2)`. -/
theorem exists_neg_one_orbit_height :
    ∃ h ∈ Ioo (0 : ℝ) (7 / 2), alpha h = 0 ∧
      IsLangmuirOrbit (-1) (fun t ↦ langmuirFlow t (langmuirInit (-1) h)) :=
  let ⟨h, hh, hα⟩ := exists_alpha_eq_zero
  ⟨h, hh, hα, isLangmuirOrbit_of_alpha_eq_zero hh hα⟩

/-- STEP 4: there exists a Langmuir orbit at energy `E = -1`. -/
theorem step4_exists_neg_one_orbit : ∃ γ : ℝ → Phase, IsLangmuirOrbit (-1) γ :=
  let ⟨_, _, _, hγ⟩ := exists_neg_one_orbit_height
  ⟨_, hγ⟩

/-- Main theorem: for every negative energy `E < 0`, there exists a Langmuir orbit of energy `E`. -/
theorem exists_langmuirOrbit {E : ℝ} (hE : E < 0) : ∃ γ : ℝ → Phase, IsLangmuirOrbit E γ :=
  let ⟨_, hγ⟩ := step4_exists_neg_one_orbit
  ⟨_, hγ.of_neg_one hE⟩

/-! ### 3. Periodic `4T` Extension, 8D Helium Lift, and STEP 1 Erratum Witness -/

private theorem langmuirFlow_periodic_of_mom_zero {E h T : ℝ} (hh : 0 < h) (hT : 0 < T)
    (hT_mem : T ∈ flowInterval (langmuirInit E h))
    (hT_mom : (langmuirFlow T (langmuirInit E h)).2 = 0) :
    flowInterval (langmuirInit E h) = univ ∧
      Function.Periodic (fun t ↦ langmuirFlow t (langmuirInit E h)) (4 * T) ∧
      langmuirFlow (2 * T) (langmuirInit E h) = reversePhase (langmuirInit E h) ∧
      langmuirFlow (3 * T) (langmuirInit E h) =
        reflectXPhase (langmuirFlow T (langmuirInit E h)) := by
  let z₀ := langmuirInit E h
  let ψ : ℝ → Phase := fun t ↦ langmuirFlow t z₀
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh
  have hrevT : reversePhase (ψ T) = ψ T := by
    apply phase_ext
    · rw [posX_reversePhase]
    · rw [posY_reversePhase]
    · rw [momX_reversePhase, momX_eq, hT_mom]; simp
    · rw [momY_reversePhase, momY_eq, hT_mom]; simp
  have hnegT_mem : -T ∈ flowInterval (ψ T) := by
    rw [mem_flowInterval_langmuirFlow_iff hT_mem, add_neg_cancel]
    exact zero_mem_flowInterval hz₀
  have hnegT_eq : langmuirFlow (-T) (ψ T) = z₀ := by
    rw [(langmuirFlow_add hT_mem hnegT_mem).2, add_neg_cancel, langmuirFlow_zero]
  have hT_mem2 : T ∈ flowInterval (ψ T) := by
    have h1 := (langmuirFlow_reversePhase (-T) (ψ T)).1
    rw [neg_neg, hrevT] at h1
    exact h1.mpr hnegT_mem
  have hT_eq2 : langmuirFlow T (ψ T) = reversePhase z₀ := by
    have h2 := (langmuirFlow_reversePhase (-T) (ψ T)).2
    rw [neg_neg, hrevT, hnegT_eq] at h2
    exact h2
  have h2T_mem : 2 * T ∈ flowInterval z₀ := by
    rw [two_mul]
    exact (langmuirFlow_add hT_mem hT_mem2).1
  have h2T_eq : ψ (2 * T) = reversePhase z₀ := by
    dsimp only [ψ]
    rw [two_mul, ← (langmuirFlow_add hT_mem hT_mem2).2]
    exact hT_eq2
  have hneg2T_mem : -(2 * T) ∈ flowInterval z₀ :=
    (neg_mem_flowInterval_langmuirInit_iff E h (2 * T)).mpr h2T_mem
  have hneg2T_eq : ψ (-(2 * T)) = reversePhase z₀ := by
    dsimp only [ψ]
    rw [langmuirFlow_neg_reversePhase_reflectX, show langmuirFlow (2 * T) z₀ = ψ (2 * T) from rfl,
      h2T_eq, reversePhase_reflectXPhase, reversePhase_reversePhase, reflectXPhase_langmuirInit]
  have h2T_rev_mem : 2 * T ∈ flowInterval (reversePhase z₀) := by
    have h1 := (langmuirFlow_reversePhase (-(2 * T)) z₀).1
    rw [neg_neg] at h1
    exact h1.mpr hneg2T_mem
  have h2T_rev_eq : langmuirFlow (2 * T) (reversePhase z₀) = z₀ := by
    have h2 := (langmuirFlow_reversePhase (-(2 * T)) z₀).2
    rw [neg_neg] at h2
    change langmuirFlow (2 * T) (reversePhase z₀) = reversePhase (ψ (-(2 * T))) at h2
    rw [hneg2T_eq, reversePhase_reversePhase] at h2
    exact h2
  have h2T_mem2 : 2 * T ∈ flowInterval (ψ (2 * T)) := by
    rwa [h2T_eq]
  have h4T_mem : 4 * T ∈ flowInterval z₀ := by
    rw [show 4 * T = 2 * T + 2 * T by ring]
    exact (langmuirFlow_add h2T_mem h2T_mem2).1
  have h4T_eq : ψ (4 * T) = z₀ := by
    dsimp only [ψ]
    rw [show 4 * T = 2 * T + 2 * T by ring, ← (langmuirFlow_add h2T_mem h2T_mem2).2,
      show langmuirFlow (2 * T) z₀ = ψ (2 * T) from rfl, h2T_eq, h2T_rev_eq]
  have hmul : ∀ n : ℕ, (n : ℝ) * (4 * T) ∈ flowInterval z₀ ∧ ψ ((n : ℝ) * (4 * T)) = z₀ := by
    intro n
    induction n with
    | zero => simp [zero_mem_flowInterval hz₀, ψ]
    | succ k ih =>
      have hk := langmuirFlow_add ih.1 (ih.2 ▸ h4T_mem)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      refine ⟨hk.1, ?_⟩
      dsimp only [ψ]
      rw [← hk.2, show langmuirFlow ((k : ℝ) * (4 * T)) z₀ = ψ ((k : ℝ) * (4 * T)) from rfl,
        ih.2]
      exact h4T_eq
  have huniv : flowInterval z₀ = univ := by
    refine eq_univ_iff_forall.mpr fun t ↦ ?_
    have hpos : ∀ s : ℝ, 0 ≤ s → s ∈ flowInterval z₀ := fun s hs ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (s / (4 * T))
      have hle : s ≤ (n : ℝ) * (4 * T) :=
        (div_lt_iff₀ (by linarith)).mp hn |>.le
      exact (flowInterval_ordConnected z₀).out (zero_mem_flowInterval hz₀) (hmul n).1 ⟨hs, hle⟩
    rcases le_or_gt 0 t with ht | ht
    · exact hpos t ht
    · rw [← neg_mem_flowInterval_langmuirInit_iff E h t]
      exact hpos (-t) (neg_nonneg.mpr ht.le)
  have hper : Function.Periodic ψ (4 * T) := fun t ↦ by
    have ht_mem : t ∈ flowInterval (ψ (4 * T)) := by rw [h4T_eq, huniv]; exact mem_univ t
    dsimp only [ψ]
    rw [add_comm t (4 * T), ← (langmuirFlow_add h4T_mem ht_mem).2,
      show langmuirFlow (4 * T) z₀ = ψ (4 * T) from rfl, h4T_eq]
  have h3T_eq : ψ (3 * T) = reflectXPhase (ψ T) := by
    calc ψ (3 * T) = ψ (-T + 4 * T) := by ring_nf
      _ = ψ (-T) := hper (-T)
      _ = reversePhase (reflectXPhase (ψ T)) := langmuirFlow_neg_reversePhase_reflectX E h T
      _ = reflectXPhase (ψ T) := by
        apply phase_ext
        · rw [posX_reversePhase]
        · rw [posY_reversePhase]
        · rw [momX_reversePhase, momX_reflectXPhase, momX_eq, hT_mom]; simp
        · rw [momY_reversePhase, momY_reflectXPhase, momY_eq, hT_mom]; simp
  exact ⟨huniv, hper, h2T_eq, h3T_eq⟩

/-- Any Langmuir orbit of energy `E` extends to a global `(4T)`-periodic reduced Langmuir solution
whose embedding into `HeliumPhase` is an `(8T)`-periodic solution of the 8-dimensional helium
Hamiltonian ODE inside `heliumDomain ∩ Fix(τ)`. -/
theorem exists_periodic_of_isLangmuirOrbit {E : ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirOrbit E γ) :
    ∃ h > 0, 0 ≤ 7 / (2 * h) + E ∧ ∃ T > 0, ∃ γ_per : ℝ → Phase,
      Function.Periodic γ_per (4 * T) ∧
      IsLangmuirSolOn univ γ_per ∧
      IsLangmuirOrbit E γ_per ∧
      γ_per 0 = langmuirInit E h ∧
      (γ_per T).2 = 0 ∧
      γ_per (2 * T) = reversePhase (langmuirInit E h) ∧
      EqOn γ_per γ (Icc 0 T) ∧
      (∀ t : ℝ, embedPhase (γ_per (t / 2)) ∈ heliumDomain ∧
        embedPhase (γ_per (t / 2)) ∈ tauFixedSubspace ∧
        HasDerivAt (fun r ↦ embedPhase (γ_per (r / 2)))
          (heliumVectorField (embedPhase (γ_per (t / 2)))) t) ∧
      Function.Periodic (fun t ↦ embedPhase (γ_per (t / 2))) (8 * T) := by
  rcases isLangmuirOrbit_iff.mp hγ with ⟨hE, h, hh, hEh, T, hT, hsol, h0, hT_mom⟩
  obtain ⟨hIcc_flow, heq_flow⟩ := eqOn_langmuirFlow_Icc hsol hT.le
  rw [h0] at hIcc_flow heq_flow
  let γ_per : ℝ → Phase := fun t ↦ langmuirFlow t (langmuirInit E h)
  have hT_mem : T ∈ flowInterval (langmuirInit E h) := hIcc_flow (right_mem_Icc.mpr hT.le)
  have hT_per_mom : (γ_per T).2 = 0 := by
    have hT_eq := heq_flow (right_mem_Icc.mpr hT.le)
    dsimp only at hT_eq
    change (langmuirFlow T (langmuirInit E h)).2 = 0
    rw [← hT_eq]
    exact hT_mom
  obtain ⟨huniv, hper, h2T, -⟩ := langmuirFlow_periodic_of_mom_zero hh hT hT_mem hT_per_mom
  have hsol_univ : IsLangmuirSolOn univ γ_per := by
    rw [← huniv]
    exact isLangmuirSolOn_langmuirFlow (langmuirInit E h) (langmuirInit_mem_domain hh)
  have hγ_per_orbit : IsLangmuirOrbit E γ_per :=
    isLangmuirOrbit_iff.mpr ⟨hE, h, hh, hEh, T, hT, hsol_univ.mono (subset_univ _),
      langmuirFlow_zero _, hT_per_mom⟩
  refine ⟨h, hh, hEh, T, hT, γ_per, hper, hsol_univ, hγ_per_orbit, langmuirFlow_zero _,
    hT_per_mom, h2T, fun _ ht ↦ (heq_flow ht).symm, fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨hdom, hfix, hderiv⟩ := hsol_univ.heliumLift (mapsTo_univ _ _) (mem_univ t)
    exact ⟨hdom, hfix, hderiv.hasDerivAt univ_mem⟩
  · change embedPhase (γ_per ((t + 8 * T) / 2)) = embedPhase (γ_per (t / 2))
    rw [show (t + 8 * T) / 2 = t / 2 + 4 * T by ring]
    exact congrArg embedPhase (hper (t / 2))

/-- For every negative energy `E < 0`, there exists a global `(4T)`-periodic Langmuir orbit whose
8-dimensional helium lift is `(8T)`-periodic in `heliumDomain ∩ Fix(τ)`. -/
theorem exists_periodic_langmuirOrbit {E : ℝ} (hE : E < 0) :
    ∃ h > 0, 0 ≤ 7 / (2 * h) + E ∧ ∃ T > 0, ∃ γ_per : ℝ → Phase,
      Function.Periodic γ_per (4 * T) ∧
      IsLangmuirSolOn univ γ_per ∧
      IsLangmuirOrbit E γ_per ∧
      γ_per 0 = langmuirInit E h ∧
      (γ_per T).2 = 0 ∧
      γ_per (2 * T) = reversePhase (langmuirInit E h) ∧
      (∀ t : ℝ, embedPhase (γ_per (t / 2)) ∈ heliumDomain ∧
        embedPhase (γ_per (t / 2)) ∈ tauFixedSubspace ∧
        HasDerivAt (fun r ↦ embedPhase (γ_per (r / 2)))
          (heliumVectorField (embedPhase (γ_per (t / 2)))) t) ∧
      Function.Periodic (fun t ↦ embedPhase (γ_per (t / 2))) (8 * T) := by
  obtain ⟨γ, hγ⟩ := exists_langmuirOrbit hE
  obtain ⟨h, hh, hEh, T, hT, γ_per, hper, hsol, horb, h0, hT2, h2T, -, h8, h8per⟩ :=
    exists_periodic_of_isLangmuirOrbit hγ
  exact ⟨h, hh, hEh, T, hT, γ_per, hper, hsol, horb, h0, hT2, h2T, h8, h8per⟩

/-- Counterexample witnessing that `∂F/∂t` changes sign on `step1W`: along the energy `-1`
periodic orbit `(h, tHit h)`, `(h, T)`, `(h, 2T)`, and `(h, 3T)` all lie in `step1W` with
`step1F (h, T) = step1F (h, 3T) = 0`, `deriv (step1F (h, ·)) (2T) = 0`, and
`0 < deriv (step1F (h, ·)) (3T)`. -/
theorem step1_partial_t_not_neg_on_step1W :
    ∃ h ∈ Ioo (0 : ℝ) (7 / 2), ∃ T > 0,
      (h, T) ∈ step1W ∧ (h, 2 * T) ∈ step1W ∧ (h, 3 * T) ∈ step1W ∧ T < 3 * T ∧
      step1F (h, T) = 0 ∧ step1F (h, 3 * T) = 0 ∧
      deriv (fun t ↦ step1F (h, t)) (2 * T) = 0 ∧
      0 < deriv (fun t ↦ step1F (h, t)) (3 * T) := by
  obtain ⟨h, hh, hα⟩ := exists_alpha_eq_zero
  let T : ℝ := tHit h
  have hT_pos : 0 < T := tHit_pos hh
  have hpy_T : momY (langmuirFlow T (langmuirInit (-1) h)) = 0 := by
    rw [alpha_def] at hα
    linarith
  have hT_mom : (langmuirFlow T (langmuirInit (-1) h)).2 = 0 :=
    plane_ext (momX_langmuirFlow_tHit hh) hpy_T
  obtain ⟨huniv, -, h2T, h3T⟩ :=
    langmuirFlow_periodic_of_mom_zero hh.1 hT_pos (tHit_mem_flowInterval hh) hT_mom
  have hW_T : (h, T) ∈ step1W := mem_step1W_tHit hh
  have hW_2T : (h, 2 * T) ∈ step1W :=
    mem_step1W_iff.mpr ⟨hh, by linarith, huniv.symm ▸ mem_univ (2 * T)⟩
  have hW_3T : (h, 3 * T) ∈ step1W :=
    mem_step1W_iff.mpr ⟨hh, by linarith, huniv.symm ▸ mem_univ (3 * T)⟩
  have hF_3T : step1F (h, 3 * T) = 0 := by
    rw [step1F_def, h3T, momX_reflectXPhase, momX_langmuirFlow_tHit hh, neg_zero, mul_zero]
  have hd_2T : deriv (fun t ↦ step1F (h, t)) (2 * T) = 0 := by
    rw [(hasDerivAt_step1F_snd hW_2T).deriv, h2T, accelX_eq, ← posX_eq, posX_reversePhase,
      posX_langmuirInit]
    norm_num
  have hd_3T : 0 < deriv (fun t ↦ step1F (h, t)) (3 * T) := by
    rw [(hasDerivAt_step1F_snd hW_3T).deriv, h3T, accelX_eq, ← posX_eq, posX_reflectXPhase]
    have hx_pos : 0 < posX (langmuirFlow T (langmuirInit (-1) h)) :=
      posX_langmuirFlow_pos_of_le_tHit hh (right_mem_Ioc.mpr hT_pos)
    have hr_pos : 0 < ‖(reflectXPhase (langmuirFlow T (langmuirInit (-1) h))).1‖ :=
      norm_pos_of_posY (posY_langmuirFlow_pos (langmuirInit_mem_domain hh.1) |> fun hp ↦ by
        rwa [← posY_eq, posY_reflectXPhase])
    rw [mul_neg, neg_neg]
    exact div_pos (mul_pos (by norm_num) hx_pos) (pow_pos hr_pos 3)
  exact ⟨h, hh, T, hT_pos, hW_T, hW_2T, hW_3T, by linarith, step1F_tHit hh, hF_3T, hd_2T, hd_3T⟩

end Langmuir

end Papers.arxiv_2108_13762
