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

public import Papers.arxiv_2106_10475.MeanValue
public import Papers.arxiv_2106_10475.Solvability

/-!
# Full Caloric Mean Value Equivalence and Caloric Perron-Type Regularization

This module formalizes Theorem `A2.1` and Theorem `A2.2` of Appendix B of `arXiv:2106.10475v1`
(`dirichlet.tex`, lines 352–364 and 377–418):
1. Converse `(ii) → (iii)` (`isCaloricOn_of_eventually_piniWatsonAverage_eq`) and the full
   three-way equivalence (`Theorem A2.1`, `caloric_meanValue_tfae`) between the global
   Pini–Watson mean value property, the asymptotic Pini–Watson mean value property, and
   smoothness with $H u = 0$.
2. The caloric Perron-type regularization $u_B$ on a caloric bowl $B = B(z_0, r)$ with
   $2B \subseteq \Omega$ (`caloricPerronReg` and `Theorem A2.2`, `caloricPerronReg_spec`).

## Main declarations

* `Papers.arxiv_2106_10475.isCaloricOn_of_eventually_piniWatsonAverage_eq`,
  `Papers.arxiv_2106_10475.caloric_meanValue_tfae`: Theorem `A2.1`, full equivalence of the
  caloric mean value property on open sets.
* `Papers.arxiv_2106_10475.caloricPerronReg`,
  `Papers.arxiv_2106_10475.caloricPerronReg_le`,
  `Papers.arxiv_2106_10475.isCaloricOn_caloricPerronReg`,
  `Papers.arxiv_2106_10475.continuousOn_caloricBowlHat_caloricPerronReg`,
  `Papers.arxiv_2106_10475.integrableOn_caloricPerronReg_mul_watsonKernel`,
  `Papers.arxiv_2106_10475.isSupercaloricOn_caloricPerronReg`,
  `Papers.arxiv_2106_10475.caloricPerronReg_mono`,
  `Papers.arxiv_2106_10475.caloricPerronReg_spec`: Theorem `A2.2`, properties of the caloric
  Perron regularization $u_B$.

## Source correspondence

* Appendix B (`dirichlet.tex`, lines 352–364, Theorem `\ref{A2.1}`): full three-way equivalence
  of the Pini–Watson mean value property and caloricity.
* Appendix B (`dirichlet.tex`, lines 377–418, Theorem `\ref{A2.2}`): definition and properties of
  the caloric Perron-type regularization $u_B$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Interior Bowl Minimum Principle and Full Theorem `A2.1` -/

/-- Every point of an open set $\Omega$ lies in a caloric bowl $B(z_b, r_b)$ whose closure is
contained in $\Omega$. -/
private lemma exists_caloricBowl_closure_subset {N : ℕ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) {z₀ : SpaceTime N} (hz₀ : z₀ ∈ Ω) :
    ∃ (z_b : SpaceTime N) (r_b : ℝ),
      0 < r_b ∧ z₀ ∈ caloricBowl z_b r_b ∧ closure (caloricBowl z_b r_b) ⊆ Ω := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let r_b : ℝ := min (1 / 2) (δ / 4)
  have hr_pos : 0 < r_b := lt_min (by norm_num) (by positivity)
  have hr_le : r_b ≤ 1 / 2 := min_le_left _ _
  have hr_lt : r_b < δ / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hr2_le : r_b ^ 2 ≤ r_b / 2 := by nlinarith
  let z_b : SpaceTime N := (z₀.1, z₀.2 - r_b ^ 2 / 2)
  refine ⟨z_b, r_b, hr_pos, ?_, ?_⟩
  · simp only [z_b, mem_caloricBowl_iff, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_sub_cancel]
    exact ⟨by positivity, by nlinarith [sq_pos_of_pos hr_pos]⟩
  · intro z hz
    rw [closure_caloricBowl_eq z_b hr_pos] at hz
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : ‖z.1 - z₀.1‖ ≤ r_b := by
      have : z.1 - z₀.1 = z.1 - z_b.1 := rfl
      rw [this]
      nlinarith [norm_nonneg (z.1 - z_b.1), hz.1, hz.2]
    have h2 : |z.2 - z₀.2| ≤ r_b ^ 2 / 2 := by
      rw [abs_le]
      have hz2 : z.2 - z₀.2 = (z.2 - z_b.2) - r_b ^ 2 / 2 := by simp [z_b]; ring
      constructor <;> linarith [sq_nonneg ‖z.1 - z_b.1‖, hz.1, hz.2]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm]; linarith
    · rw [Real.dist_eq]; linarith

/-- Strict monotonicity of the Pini–Watson average when $m < v(\zeta)$ strictly on $B_r(z_0)$
and $v(\cdot) W(z_0 - \cdot)$ is integrable on $B_r(z_0)$. -/
private lemma piniWatsonAverage_const_lt_of_lt_on {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {v : SpaceTime N → ℝ} (z₀ : SpaceTime N) (m : ℝ)
    (hv_int : IntegrableOn (fun ζ ↦ v ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume)
    (hlt : ∀ ζ ∈ piniWatsonBall z₀ r, m < v ζ) :
    m < piniWatsonAverage r v z₀ := by
  have hm_int : IntegrableOn (fun ζ ↦ m * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume :=
    (integrableOn_watsonKernel_sub hN z₀ hr).const_mul m
  have hdiff_int : IntegrableOn (fun ζ ↦ (v ζ - m) * watsonKernel (z₀ - ζ))
      (piniWatsonBall z₀ r) volume := by
    convert hv_int.sub hm_int using 1; ext ζ; simp [sub_mul]
  have hdiff_pos : 0 < ∫ ζ in piniWatsonBall z₀ r, (v ζ - m) * watsonKernel (z₀ - ζ) := by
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
    have hU_sub : U ⊆ Function.support (fun ζ ↦ (v ζ - m) * watsonKernel (z₀ - ζ)) ∩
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
      ∫ ζ in piniWatsonBall z₀ r, (v ζ - m) * watsonKernel (z₀ - ζ) := mul_pos hfac hdiff_pos
  have heq : (1 / (4 * Real.pi * r)) ^ ((N : ℝ) / 2) *
      ∫ ζ in piniWatsonBall z₀ r, (v ζ - m) * watsonKernel (z₀ - ζ) =
      piniWatsonAverage r v z₀ - piniWatsonAverage r (fun _ : SpaceTime N ↦ m) z₀ := by
    simp only [piniWatsonAverage_apply, sub_mul]
    rw [integral_sub hv_int hm_int, mul_sub]
  rw [piniWatsonAverage_const hN m z₀ hr] at heq
  linarith

/-- A lower semicontinuous function on $B(z_0, R) \cup \partial_n B(z_0, R)$ that is supercaloric
on the open bowl $B(z_0, R)$ and nonnegative on $\partial_n B(z_0, R)$ is nonnegative throughout
$B(z_0, R)$. -/
private lemma nonneg_on_caloricBowl_of_isSupercaloricOn {N : ℕ} (hN : 1 ≤ N)
    {v : SpaceTime N → ℝ} {z₀ : SpaceTime N} {R : ℝ} (hR : 0 < R)
    (hv_lsc : LowerSemicontinuousOn v (caloricBowl z₀ R ∪ caloricNormalBoundary z₀ R))
    (hv_super : IsSupercaloricOn v (caloricBowl z₀ R))
    (hbdry : ∀ z ∈ caloricNormalBoundary z₀ R, 0 ≤ v z) :
    ∀ z ∈ caloricBowl z₀ R, 0 ≤ v z := by
  classical
  intro zstar hzstar
  by_contra hneg
  push Not at hneg
  have hzstar_b := mem_caloricBowl_iff.mp hzstar
  set τ : ℝ := zstar.2 - z₀.2
  have hτ_lt : τ < R ^ 2 := hzstar_b.2
  let K : Set (SpaceTime N) := {z | ‖z.1 - z₀.1‖ ^ 2 ≤ z.2 - z₀.2 ∧ z.2 - z₀.2 ≤ τ}
  have hK_sub_union : K ⊆ caloricBowl z₀ R ∪ caloricNormalBoundary z₀ R := by
    intro z hz
    rcases hz.1.lt_or_eq with hlt | heq
    · exact Or.inl (mem_caloricBowl_iff.mpr ⟨hlt, hz.2.trans_lt hτ_lt⟩)
    · exact Or.inr
        (mem_caloricNormalBoundary_iff.mpr ⟨heq, heq ▸ sq_nonneg _, hz.2.trans hτ_lt.le⟩)
  have hK_sub_cl : K ⊆ closure (caloricBowl z₀ R) :=
    hK_sub_union.trans (union_subset subset_closure (caloricNormalBoundary_subset_closure z₀ hR))
  have hK_closed : IsClosed K :=
    (isClosed_le ((continuous_fst.sub continuous_const).norm.pow 2)
      (continuous_snd.sub continuous_const)).inter
      (isClosed_le (continuous_snd.sub continuous_const) continuous_const)
  have hK_compact : IsCompact K :=
    (isCompact_closure_caloricBowl z₀ R).of_isClosed_subset hK_closed hK_sub_cl
  have hzstar_K : zstar ∈ K := ⟨hzstar_b.1.le, le_rfl⟩
  obtain ⟨z_min, hz_min_K, hz_min_le⟩ :=
    (hv_lsc.mono hK_sub_union).exists_isMinOn ⟨zstar, hzstar_K⟩ hK_compact
  set μ : ℝ := v z_min
  have hμ_neg : μ < 0 := lt_of_le_of_lt (isMinOn_iff.mp hz_min_le zstar hzstar_K) hneg
  let K_min : Set (SpaceTime N) := {z ∈ K | v z ≤ μ}
  have hKmin_ne : K_min.Nonempty := ⟨z_min, hz_min_K, le_rfl⟩
  have hKmin_sub_bowl : K_min ⊆ caloricBowl z₀ R := by
    intro z ⟨hzK, hzv⟩
    rcases hzK.1.lt_or_eq with hlt | heq
    · exact mem_caloricBowl_iff.mpr ⟨hlt, hzK.2.trans_lt hτ_lt⟩
    · exfalso
      have hz_nb : z ∈ caloricNormalBoundary z₀ R :=
        mem_caloricNormalBoundary_iff.mpr ⟨heq, heq ▸ sq_nonneg _, hzK.2.trans hτ_lt.le⟩
      linarith [hbdry z hz_nb]
  have hKmin_closed : IsClosed K_min := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    rw [mem_compl_iff] at hz
    by_cases hzK : z ∈ K
    · have hgt : μ < v z := by
        by_contra hle; push Not at hle; exact hz ⟨hzK, hle⟩
      have hev : ∀ᶠ z' in 𝓝[caloricBowl z₀ R ∪ caloricNormalBoundary z₀ R] z, μ < v z' :=
        hv_lsc z (hK_sub_union hzK) μ hgt
      rw [eventually_nhdsWithin_iff] at hev
      refine hev.mono fun z' hz' hz'K ↦ ?_
      exact not_le_of_gt (hz' (hK_sub_union hz'K.1)) hz'K.2
    · refine Filter.mem_of_superset (hK_closed.isOpen_compl.mem_nhds hzK) fun z' hz' hz'K ↦ ?_
      exact hz' hz'K.1
  have hKmin_compact : IsCompact K_min :=
    hK_compact.of_isClosed_subset hKmin_closed fun _ hz ↦ hz.1
  obtain ⟨z_star, hz_star_Kmin, hz_star_time⟩ :=
    hKmin_compact.exists_isMinOn hKmin_ne continuous_snd.continuousOn
  have hz_star_bowl : z_star ∈ caloricBowl z₀ R := hKmin_sub_bowl hz_star_Kmin
  have hv_z_star : v z_star = μ :=
    le_antisymm hz_star_Kmin.2 (isMinOn_iff.mp hz_min_le z_star hz_star_Kmin.1)
  obtain ⟨r₁, hr₁, hsub_ball⟩ :=
    exists_closure_piniWatsonBall_subset hN ((isOpen_caloricBowl z₀ R).mem_nhds hz_star_bowl)
  obtain ⟨r₂, hr₂, hsup_avg⟩ := hv_super.eventually_piniWatsonAverage_le hz_star_bowl
  obtain ⟨r₃, hr₃, hint_avg⟩ := hv_super.eventually_integrableOn_watsonKernel hz_star_bowl
  set r' : ℝ := min (min r₁ r₂) r₃ / 2
  have hr'_pos : 0 < r' := half_pos (lt_min (lt_min hr₁ hr₂) hr₃)
  have hr'_lt₁ : r' < r₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr₁ hr₂) hr₃))
      ((min_le_left _ _).trans (min_le_left _ _))
  have hr'_lt₂ : r' < r₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr₁ hr₂) hr₃))
      ((min_le_left _ _).trans (min_le_right _ _))
  have hr'_lt₃ : r' < r₃ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr₁ hr₂) hr₃)) (min_le_right _ _)
  have hball_bowl : piniWatsonBall z_star r' ⊆ caloricBowl z₀ R :=
    subset_closure.trans (hsub_ball r' hr'_pos hr'_lt₁)
  have hgt_on_ball : ∀ ζ ∈ piniWatsonBall z_star r', μ < v ζ := by
    intro ζ hζ
    have hζ_bowl : ζ ∈ caloricBowl z₀ R := hball_bowl hζ
    have htime_lt : ζ.2 < z_star.2 := snd_lt_of_mem_piniWatsonBall hN hr'_pos hζ
    have hζK : ζ ∈ K :=
      ⟨(mem_caloricBowl_iff.mp hζ_bowl).1.le, by linarith [hz_star_Kmin.1.2]⟩
    have hge_μ : μ ≤ v ζ := isMinOn_iff.mp hz_min_le ζ hζK
    refine lt_of_le_of_ne hge_μ fun heq ↦ ?_
    exact not_le_of_gt htime_lt (isMinOn_iff.mp hz_star_time ζ ⟨hζK, heq.symm.le⟩)
  have havg_gt : μ < piniWatsonAverage r' v z_star :=
    piniWatsonAverage_const_lt_of_lt_on hN hr'_pos z_star μ
      (hint_avg r' hr'_pos hr'_lt₃) hgt_on_ball
  have havg_le : piniWatsonAverage r' v z_star ≤ μ :=
    hv_z_star ▸ hsup_avg r' hr'_pos hr'_lt₂
  linarith

/-- **Pini–Watson Mean Value Theorem, implication `(ii) → (iii)`** (`arXiv:2106.10475v1`,
Appendix B, Theorem `A2.1`): if $u \in C(\Omega, \mathbb{R})$ satisfies $u(z) = M_r(u)(z)$ for
all sufficiently small $r > 0$ at every $z \in \Omega$ ($N \ge 1$), then $u \in C^\infty(\Omega)$
and $H u = 0$ on $\Omega$. -/
theorem isCaloricOn_of_eventually_piniWatsonAverage_eq {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu_cont : ContinuousOn u Ω)
    (havg : ∀ z ∈ Ω, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → u z = piniWatsonAverage r u z) :
    IsCaloricOn u Ω := by
  refine isCaloricOn_of_forall_open_nhds fun z₀ hz₀ ↦ ?_
  obtain ⟨z_b, r_b, hr_b, hz₀B, hcl_sub⟩ := exists_caloricBowl_closure_subset hΩ hz₀
  let B : Set (SpaceTime N) := caloricBowl z_b r_b
  have hB_open : IsOpen B := isOpen_caloricBowl z_b r_b
  have hu_nb_cont : ContinuousOn u (caloricNormalBoundary z_b r_b) :=
    hu_cont.mono ((caloricNormalBoundary_subset_closure z_b hr_b).trans hcl_sub)
  let h : SpaceTime N → ℝ := caloricBowlSolution z_b r_b u
  have hh_cal : IsCaloricOn h B := isCaloricOn_caloricBowlSolution hr_b hu_nb_cont
  have hh_cont : ContinuousOn h (closure B) :=
    continuousOn_closure_caloricBowlSolution hr_b hu_nb_cont
  have hh_bdry : Set.EqOn h u (caloricNormalBoundary z_b r_b) :=
    eqOn_normalBoundary_caloricBowlSolution hr_b hu_nb_cont
  have hint_of_cont : ∀ {w : SpaceTime N → ℝ}, ContinuousOn w (closure B) →
      ∀ z ∈ B, ∃ r₁ > 0, ∀ r', 0 < r' → r' < r₁ →
        IntegrableOn (fun ζ ↦ w ζ * watsonKernel (z - ζ)) (piniWatsonBall z r') volume := by
    intro w hw z hz
    obtain ⟨r₁, hr₁, hsub⟩ := exists_closure_piniWatsonBall_subset hN (hB_open.mem_nhds hz)
    refine ⟨r₁, hr₁, fun r' hr' hrr₁ ↦
      integrableOn_mul_watsonKernel_sub_of_continuousOn hN z hr'
        (hw.mono ((hsub r' hr' hrr₁).trans subset_closure))⟩
  have hu_super : IsSupercaloricOn u B := by
    rw [isSupercaloricOn_iff]
    refine ⟨(hu_cont.mono (subset_closure.trans hcl_sub)).lowerSemicontinuousOn, fun z hz ↦ ?_⟩
    obtain ⟨r₁, hr₁, heq⟩ := havg z (hcl_sub (subset_closure hz))
    obtain ⟨r₂, hr₂, hint⟩ := hint_of_cont (hu_cont.mono hcl_sub) z hz
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr hrr ↦
      ⟨hint r hr (hrr.trans_le (min_le_right _ _)),
        (heq r hr (hrr.trans_le (min_le_left _ _))).symm.le⟩⟩
  have hnegu_super : IsSupercaloricOn (-u) B := by
    rw [isSupercaloricOn_iff]
    refine ⟨(hu_cont.neg.mono (subset_closure.trans hcl_sub)).lowerSemicontinuousOn,
      fun z hz ↦ ?_⟩
    obtain ⟨r₁, hr₁, heq⟩ := havg z (hcl_sub (subset_closure hz))
    obtain ⟨r₂, hr₂, hint⟩ := hint_of_cont (hu_cont.neg.mono hcl_sub) z hz
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
      fun r hr hrr ↦ ⟨hint r hr (hrr.trans_le (min_le_right _ _)), ?_⟩⟩
    have hneg_fn : (-u) = (-1 : ℝ) • u := by ext w; simp
    rw [hneg_fn, piniWatsonAverage_smul]
    simp [heq r hr (hrr.trans_le (min_le_left _ _))]
  have hB_un_cl : B ∪ caloricNormalBoundary z_b r_b ⊆ closure B :=
    union_subset subset_closure (caloricNormalBoundary_subset_closure z_b hr_b)
  have hu_ge_h : ∀ z ∈ B, h z ≤ u z := by
    intro z hz
    have hnonneg := nonneg_on_caloricBowl_of_isSupercaloricOn hN hr_b
      (((hu_cont.mono hcl_sub).sub hh_cont).mono hB_un_cl).lowerSemicontinuousOn
      (hu_super.add (isSubcaloricOn_iff.mp (hh_cal.isSubcaloricOn hN hB_open)))
      (fun w hw ↦ by rw [Pi.sub_apply, hh_bdry hw, sub_self]) z hz
    rw [Pi.sub_apply] at hnonneg
    linarith
  have hh_ge_u : ∀ z ∈ B, u z ≤ h z := by
    intro z hz
    have hnonneg := nonneg_on_caloricBowl_of_isSupercaloricOn hN hr_b
      ((hh_cont.sub (hu_cont.mono hcl_sub)).mono hB_un_cl).lowerSemicontinuousOn
      ((hh_cal.isSupercaloricOn hN hB_open).add hnegu_super)
      (fun w hw ↦ by rw [Pi.sub_apply, hh_bdry hw, sub_self]) z hz
    rw [Pi.sub_apply] at hnonneg
    linarith
  exact ⟨B, hB_open, hz₀B,
    hh_cal.congr hB_open fun z hz ↦ le_antisymm (hu_ge_h z hz) (hh_ge_u z hz)⟩

/-- **Theorem `A2.1`** (`arXiv:2106.10475v1`, Appendix B, lines 352–364): for a continuous
function $u \in C(\Omega, \mathbb{R})$ on an open set $\Omega \subseteq \mathbb{R}^{N+1}$
($N \ge 1$), the global Pini–Watson mean value property, the asymptotic Pini–Watson mean value
property, and caloricity ($u \in C^\infty(\Omega)$ and $H u = 0$) are equivalent. -/
theorem caloric_meanValue_tfae {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu_cont : ContinuousOn u Ω) :
    [ ∀ z ∈ Ω, ∀ r > 0, closure (piniWatsonBall z r) ⊆ Ω → u z = piniWatsonAverage r u z,
      ∀ z ∈ Ω, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → u z = piniWatsonAverage r u z,
      IsCaloricOn u Ω ].TFAE := by
  tfae_have 1 → 2 := by
    intro h1 z hz
    obtain ⟨r₀, hr₀, hsub⟩ := exists_closure_piniWatsonBall_subset hN (hΩ.mem_nhds hz)
    exact ⟨r₀, hr₀, fun r hr hrr₀ ↦ h1 z hz r hr (hsub r hr hrr₀)⟩
  tfae_have 2 → 3 := isCaloricOn_of_eventually_piniWatsonAverage_eq hN hΩ hu_cont
  tfae_have 3 → 1 := fun hcal _ _ _ hr hsub ↦ piniWatsonAverage_eq_of_isCaloricOn hN hΩ hcal hr hsub
  tfae_finish

/-! ### 2. Caloric Perron-Type Regularization $u_B$ (Theorem `A2.2`) -/

/-- The caloric Perron-type regularization $u_B$ of $u$ on a caloric bowl $B = B(z_0, r)$:
$u_B(z) = h_{u|_{\partial_n 2B}}^{2B}(z)$ for $z \in \hat{B}$, and $u_B(z) = u(z)$ for
$z \notin \hat{B}$ (`arXiv:2106.10475v1`, Appendix B, lines 388–393). -/
def caloricPerronReg {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (u : SpaceTime N → ℝ)
    (z : SpaceTime N) : ℝ :=
  let := Classical.propDecidable (z ∈ caloricBowlHat z₀ r)
  if z ∈ caloricBowlHat z₀ r then caloricBowlLscExtension z₀ (2 * r) u z else u z

/-- Pointwise unfolding of `caloricPerronReg`. -/
theorem caloricPerronReg_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (u : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    caloricPerronReg z₀ r u z =
      let := Classical.propDecidable (z ∈ caloricBowlHat z₀ r)
      if z ∈ caloricBowlHat z₀ r then caloricBowlLscExtension z₀ (2 * r) u z else u z := by
  rw [caloricPerronReg]

@[simp, grind =]
theorem caloricPerronReg_apply {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (u : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    caloricPerronReg z₀ r u z =
      let := Classical.propDecidable (z ∈ caloricBowlHat z₀ r)
      if z ∈ caloricBowlHat z₀ r then caloricBowlLscExtension z₀ (2 * r) u z else u z := by
  rw [caloricPerronReg]

/-- Inside $\hat{B}(z_0, r)$, `caloricPerronReg` agrees with $h_u^{2B}$. -/
theorem caloricPerronReg_eq_of_mem_caloricBowlHat {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ}
    (u : SpaceTime N → ℝ) (hz : z ∈ caloricBowlHat z₀ r) :
    caloricPerronReg z₀ r u z = caloricBowlLscExtension z₀ (2 * r) u z := by
  let := Classical.propDecidable (z ∈ caloricBowlHat z₀ r)
  rw [caloricPerronReg_apply]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)

/-- Outside $\hat{B}(z_0, r)$, `caloricPerronReg` agrees with $u$. -/
theorem caloricPerronReg_eq_of_notMem_caloricBowlHat {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ}
    (u : SpaceTime N → ℝ) (hz : z ∉ caloricBowlHat z₀ r) :
    caloricPerronReg z₀ r u z = u z := by
  let := Classical.propDecidable (z ∈ caloricBowlHat z₀ r)
  rw [caloricPerronReg_apply]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)

private lemma eventually_piniWatsonBall_subset_caloricBowl_of_mem_hat {N : ℕ}
    (hN : 1 ≤ N) {z₀ z_star : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (hz : z_star ∈ caloricBowlHat z₀ r) :
    ∃ r₀ > 0, ∀ r', 0 < r' → r' < r₀ →
      piniWatsonBall z_star r' ⊆ caloricBowl z₀ r := by
  rw [mem_caloricBowlHat_iff hr] at hz
  let W : Set (SpaceTime N) :=
    {ζ | 0 < ζ.2 - z₀.2 ∧ ‖ζ.1 - z₀.1‖ ^ 2 < ζ.2 - z₀.2}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (continuous_snd.sub continuous_const)).inter
      (isOpen_lt ((continuous_fst.sub continuous_const).norm.pow 2)
        (continuous_snd.sub continuous_const))
  have hz_W : z_star ∈ W := ⟨lt_of_le_of_lt (sq_nonneg _) hz.1, hz.1⟩
  obtain ⟨r₀, hr₀, hsub⟩ := exists_closure_piniWatsonBall_subset hN (hW_open.mem_nhds hz_W)
  refine ⟨r₀, hr₀, fun r' hr' hrr₀ ζ hζ ↦ ?_⟩
  have hζW : ζ ∈ W := hsub r' hr' hrr₀ (subset_closure hζ)
  have htime_lt : ζ.2 < z_star.2 := snd_lt_of_mem_piniWatsonBall hN hr' hζ
  rw [mem_caloricBowl_iff]
  exact ⟨hζW.2, lt_of_lt_of_le (sub_lt_sub_right htime_lt z₀.2) hz.2⟩

/-- **Theorem `A2.2 (ii)`**: the caloric Perron-type regularization satisfies $u_B \le u$ on
$\Omega$. -/
theorem caloricPerronReg_le {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} {u : SpaceTime N → ℝ}
    (hu_super : IsSupercaloricOn u Ω)
    {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    ∀ z ∈ Ω, caloricPerronReg z₀ r u z ≤ u z := by
  have hr2 : 0 < 2 * r := by positivity
  have hnb_sub : caloricNormalBoundary z₀ (2 * r) ⊆ Ω := subset_union_right.trans h2B
  have hf_lsc : LowerSemicontinuousOn u (caloricNormalBoundary z₀ (2 * r)) :=
    hu_super.lowerSemicontinuousOn.mono hnb_sub
  have hne : Nonempty (caloricBowlLscFamily z₀ (2 * r) u) :=
    (nonempty_caloricBowlLscFamily hr2 hf_lsc).to_subtype
  intro z _
  by_cases hz : z ∈ caloricBowlHat z₀ r
  · rw [caloricPerronReg_eq_of_mem_caloricBowlHat u hz, caloricBowlLscExtension_apply]
    refine @ciSup_le ℝ _ _ hne _ _ fun ⟨w, hw⟩ ↦ ?_
    obtain ⟨φ, hφ, hle_u, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hw
    have hz_2B : z ∈ caloricBowl z₀ (2 * r) := caloricBowlHat_subset_caloricBowl_two z₀ hr hz
    have hsol_cont := continuousOn_caloricBowlSolution hr2 hφ
    have hsol_cal := isCaloricOn_caloricBowlSolution hr2 hφ
    have hnonneg := nonneg_on_caloricBowl_of_isSupercaloricOn hN hr2
      ((hu_super.lowerSemicontinuousOn.mono h2B).add hsol_cont.neg.lowerSemicontinuousOn)
      ((hu_super.mono (subset_union_left.trans h2B)).add
        (isSubcaloricOn_iff.mp (hsol_cal.isSubcaloricOn hN (isOpen_caloricBowl z₀ (2 * r)))))
      (fun x hx ↦ by
        simp only [Pi.neg_apply, eqOn_normalBoundary_caloricBowlSolution hr2 hφ hx]
        linarith [hle_u x hx])
      z hz_2B
    simp only [Pi.neg_apply] at hnonneg
    linarith
  · rw [caloricPerronReg_eq_of_notMem_caloricBowlHat u hz]

private lemma normalBoundary_two_r_data {N : ℕ} {Ω : Set (SpaceTime N)} {u : SpaceTime N → ℝ}
    (hu_bdd : ∃ C, ∀ z ∈ Ω, u z ≤ C) {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    0 < 2 * r ∧ caloricNormalBoundary z₀ (2 * r) ⊆ Ω ∧
      BddAbove (u '' caloricNormalBoundary z₀ (2 * r)) := by
  have hr2 : 0 < 2 * r := by positivity
  have hnb_sub : caloricNormalBoundary z₀ (2 * r) ⊆ Ω := subset_union_right.trans h2B
  obtain ⟨C, hC⟩ := hu_bdd
  exact ⟨hr2, hnb_sub, ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hC z (hnb_sub hz)⟩⟩

/-- **Theorem `A2.2 (iii)` (caloricity)**: $u_B$ is caloric on the open bowl $B(z_0, r)$. -/
theorem isCaloricOn_caloricPerronReg {N : ℕ}
    {Ω : Set (SpaceTime N)} {u : SpaceTime N → ℝ}
    (hu_super : IsSupercaloricOn u Ω) (hu_bdd : ∃ C, ∀ z ∈ Ω, u z ≤ C)
    {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    IsCaloricOn (caloricPerronReg z₀ r u) (caloricBowl z₀ r) := by
  obtain ⟨hr2, hnb_sub, hf_bdd⟩ := normalBoundary_two_r_data hu_bdd hr h2B
  have hext_cal := isCaloricOn_caloricBowlLscExtension hr2
    (hu_super.lowerSemicontinuousOn.mono hnb_sub) hf_bdd
  exact (hext_cal.mono (caloricBowl_mono z₀ hr.le (by linarith))).congr
    (isOpen_caloricBowl z₀ r) fun z hz ↦
      (caloricPerronReg_eq_of_mem_caloricBowlHat u (caloricBowl_subset_caloricBowlHat z₀ r hz)).symm

/-- **Theorem `A2.2 (iii)` (continuity)**: $u_B$ is continuous on $\hat{B}(z_0, r)$. -/
theorem continuousOn_caloricBowlHat_caloricPerronReg {N : ℕ}
    {Ω : Set (SpaceTime N)} {u : SpaceTime N → ℝ}
    (hu_super : IsSupercaloricOn u Ω) (hu_bdd : ∃ C, ∀ z ∈ Ω, u z ≤ C)
    {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    ContinuousOn (caloricPerronReg z₀ r u) (caloricBowlHat z₀ r) := by
  obtain ⟨hr2, hnb_sub, hf_bdd⟩ := normalBoundary_two_r_data hu_bdd hr h2B
  have hext_cont := continuousOn_caloricBowlHat_caloricBowlLscExtension hr2
    (hu_super.lowerSemicontinuousOn.mono hnb_sub) hf_bdd
  have hhat_sub : caloricBowlHat z₀ r ⊆ caloricBowlHat z₀ (2 * r) :=
    (caloricBowlHat_subset_caloricBowl_two z₀ hr).trans
      (caloricBowl_subset_caloricBowlHat z₀ (2 * r))
  exact (hext_cont.mono hhat_sub).congr fun z hz ↦
    caloricPerronReg_eq_of_mem_caloricBowlHat u hz

private lemma caloricPerronReg_ge_min_normalBoundary {N : ℕ}
    {Ω : Set (SpaceTime N)} {u : SpaceTime N → ℝ}
    (hu_super : IsSupercaloricOn u Ω) (hu_bdd : ∃ C, ∀ z ∈ Ω, u z ≤ C)
    {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    ∃ m : ℝ, ∀ z ∈ Ω, min (u z) m ≤ caloricPerronReg z₀ r u z := by
  have hr2 : 0 < 2 * r := by positivity
  have hnb_sub : caloricNormalBoundary z₀ (2 * r) ⊆ Ω := subset_union_right.trans h2B
  obtain ⟨C, hC⟩ := hu_bdd
  have hf_lsc : LowerSemicontinuousOn u (caloricNormalBoundary z₀ (2 * r)) :=
    hu_super.lowerSemicontinuousOn.mono hnb_sub
  obtain ⟨z_min, _, hz_min⟩ :=
    hf_lsc.exists_isMinOn (nonempty_caloricNormalBoundary z₀ hr2.le)
      (isCompact_caloricNormalBoundary z₀ (2 * r))
  refine ⟨u z_min, fun z _ ↦ ?_⟩
  by_cases hz : z ∈ caloricBowlHat z₀ r
  · rw [caloricPerronReg_eq_of_mem_caloricBowlHat u hz, caloricBowlLscExtension_apply]
    have hmem : caloricBowlSolution z₀ (2 * r) (fun _ ↦ u z_min) ∈
        caloricBowlLscFamily z₀ (2 * r) u :=
      mem_caloricBowlLscFamily_iff.mpr
        ⟨fun _ ↦ u z_min, continuousOn_const, fun w hw ↦ isMinOn_iff.mp hz_min w hw, rfl⟩
    have hz_cl : z ∈ closure (caloricBowl z₀ (2 * r)) :=
      subset_closure (caloricBowlHat_subset_caloricBowl_two z₀ hr hz)
    have hbdd_z : BddAbove (Set.range fun w : caloricBowlLscFamily z₀ (2 * r) u ↦
        (w : SpaceTime N → ℝ) z) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      obtain ⟨φ, hφ, hle, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hw
      exact caloricBowlSolution_le_of_le hr2 hφ (fun x hx ↦ (hle x hx).trans (hC x (hnb_sub hx)))
        z hz_cl
    have hle_sol : u z_min ≤ caloricBowlSolution z₀ (2 * r) (fun _ ↦ u z_min) z :=
      (caloricBowlSolution_const z₀ hr2 (u z_min) z hz_cl).ge
    exact (min_le_right _ _).trans (hle_sol.trans (le_ciSup hbdd_z ⟨_, hmem⟩))
  · rw [caloricPerronReg_eq_of_notMem_caloricBowlHat u hz]
    exact min_le_left _ _

/-- **Theorem `A2.2 (i)` (local Watson-integrability)**: $u_B$ is locally Watson-integrable on
$\Omega$. -/
theorem integrableOn_caloricPerronReg_mul_watsonKernel {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) {u : SpaceTime N → ℝ}
    (hu_super : IsSupercaloricOn u Ω) (hu_bdd : ∃ C, ∀ z ∈ Ω, u z ≤ C)
    {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    ∀ z ∈ Ω, ∃ r₁ > 0, ∀ r', 0 < r' → r' < r₁ →
      IntegrableOn (fun ζ ↦ caloricPerronReg z₀ r u ζ * watsonKernel (z - ζ))
        (piniWatsonBall z r') volume := by
  obtain ⟨hr2, hnb_sub, hf_bdd⟩ := normalBoundary_two_r_data hu_bdd hr h2B
  obtain ⟨m, hm⟩ := caloricPerronReg_ge_min_normalBoundary hu_super hu_bdd hr h2B
  have hle_u := caloricPerronReg_le hN hu_super hr h2B
  have hext_lsc := lowerSemicontinuousOn_closure_caloricBowlLscExtension hr2 hf_bdd
  intro z hz
  obtain ⟨r₁, hr₁, hsub_Ω⟩ := exists_closure_piniWatsonBall_subset hN (hΩ.mem_nhds hz)
  obtain ⟨r₂, hr₂, hint_u⟩ := hu_super.eventually_integrableOn_watsonKernel hz
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r' hr' hrr ↦ ?_⟩
  have hrr₁ : r' < r₁ := lt_of_lt_of_le hrr (min_le_left _ _)
  have hrr₂ : r' < r₂ := lt_of_lt_of_le hrr (min_le_right _ _)
  have hball_Ω : piniWatsonBall z r' ⊆ Ω := subset_closure.trans (hsub_Ω r' hr' hrr₁)
  have hmeas_ball : MeasurableSet (piniWatsonBall z r') :=
    (isOpen_piniWatsonBall z r').measurableSet
  have hmeas_hat : MeasurableSet (caloricBowlHat z₀ r) := by
    rw [caloricBowlHat_def]
    exact isClosed_closure.measurableSet.diff (isClosed_caloricNormalBoundary z₀ r).measurableSet
  have hmeas_u : AEStronglyMeasurable u (volume.restrict (piniWatsonBall z r')) :=
    aestronglyMeasurable_of_lowerSemicontinuousOn hmeas_ball
      (hu_super.lowerSemicontinuousOn.mono hball_Ω)
  have hmeas_ext : AEStronglyMeasurable (caloricBowlLscExtension z₀ (2 * r) u)
      (volume.restrict (piniWatsonBall z r' ∩ caloricBowlHat z₀ r)) := by
    refine aestronglyMeasurable_of_lowerSemicontinuousOn (hmeas_ball.inter hmeas_hat) ?_
    refine hext_lsc.mono fun w hw ↦ ?_
    exact subset_closure (caloricBowlHat_subset_caloricBowl_two z₀ hr hw.2)
  have hmeas_reg : AEStronglyMeasurable (caloricPerronReg z₀ r u)
      (volume.restrict (piniWatsonBall z r')) := by
    have heq : (piniWatsonBall z r').indicator (caloricPerronReg z₀ r u) =
        (piniWatsonBall z r' ∩ caloricBowlHat z₀ r).indicator
          (caloricBowlLscExtension z₀ (2 * r) u) +
        (piniWatsonBall z r' \ caloricBowlHat z₀ r).indicator u := by
      ext ζ
      by_cases h1 : ζ ∈ piniWatsonBall z r'
      · by_cases h2 : ζ ∈ caloricBowlHat z₀ r
        · have h12 : ζ ∈ piniWatsonBall z r' ∩ caloricBowlHat z₀ r := ⟨h1, h2⟩
          simp only [Pi.add_apply, indicator_of_mem h12, indicator_of_mem h1,
            indicator_of_notMem (show ζ ∉ piniWatsonBall z r' \ caloricBowlHat z₀ r from
              fun h ↦ h.2 h2), add_zero]
          exact caloricPerronReg_eq_of_mem_caloricBowlHat u h2
        · have h12 : ζ ∈ piniWatsonBall z r' \ caloricBowlHat z₀ r := ⟨h1, h2⟩
          simp only [Pi.add_apply, indicator_of_mem h1,
            indicator_of_notMem (show ζ ∉ piniWatsonBall z r' ∩ caloricBowlHat z₀ r from
              fun h ↦ h2 h.2), indicator_of_mem h12, zero_add]
          exact caloricPerronReg_eq_of_notMem_caloricBowlHat u h2
      · simp [indicator_of_notMem, h1]
    rw [← aestronglyMeasurable_indicator_iff hmeas_ball, heq]
    exact ((aestronglyMeasurable_indicator_iff (hmeas_ball.inter hmeas_hat)).mpr hmeas_ext).add
      ((aestronglyMeasurable_indicator_iff (hmeas_ball.diff hmeas_hat)).mpr
        (hmeas_u.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)))
  have hw_meas : AEStronglyMeasurable (fun ζ ↦ watsonKernel (z - ζ))
      (volume.restrict (piniWatsonBall z r')) :=
    (integrableOn_watsonKernel_sub hN z hr').aestronglyMeasurable
  have hdom : IntegrableOn (fun ζ ↦ (|u ζ| + |m|) * watsonKernel (z - ζ))
      (piniWatsonBall z r') volume := by
    have heq_dom : (fun ζ ↦ (|u ζ| + |m|) * watsonKernel (z - ζ)) =
        (fun ζ ↦ ‖u ζ * watsonKernel (z - ζ)‖ + |m| * watsonKernel (z - ζ)) := by
      ext ζ; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (watsonKernel_nonneg _), add_mul]
    rw [heq_dom]
    exact (hint_u r' hr' hrr₂).norm.add ((integrableOn_watsonKernel_sub hN z hr').const_mul |m|)
  refine hdom.mono' (hmeas_reg.mul hw_meas) ?_
  filter_upwards [ae_restrict_mem hmeas_ball] with ζ hζ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (watsonKernel_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (watsonKernel_nonneg _)
  have hlo := hm ζ (hball_Ω hζ)
  have hhi := hle_u ζ (hball_Ω hζ)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -|u ζ| ≤ u ζ := neg_abs_le (u ζ)
    have h2 : -|m| ≤ m := neg_abs_le m
    have hmin : min (u ζ) m ≥ -(|u ζ| + |m|) := le_min (by linarith [abs_nonneg m])
      (by linarith [abs_nonneg (u ζ)])
    linarith
  · linarith [le_abs_self (u ζ), abs_nonneg m]

/-- **Theorem `A2.2 (i)`**: the caloric Perron-type regularization $u_B$ is supercaloric on
$\Omega$. -/
theorem isSupercaloricOn_caloricPerronReg {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) {u : SpaceTime N → ℝ}
    (hu_super : IsSupercaloricOn u Ω) (hu_bdd : ∃ C, ∀ z ∈ Ω, u z ≤ C)
    {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    IsSupercaloricOn (caloricPerronReg z₀ r u) Ω := by
  classical
  have hr2 : 0 < 2 * r := by positivity
  have hnb_sub : caloricNormalBoundary z₀ (2 * r) ⊆ Ω := subset_union_right.trans h2B
  obtain ⟨C, hC⟩ := hu_bdd
  have hf_lsc : LowerSemicontinuousOn u (caloricNormalBoundary z₀ (2 * r)) :=
    hu_super.lowerSemicontinuousOn.mono hnb_sub
  have hf_bdd : BddAbove (u '' caloricNormalBoundary z₀ (2 * r)) :=
    ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hC z (hnb_sub hz)⟩
  have hle_u := caloricPerronReg_le hN hu_super hr h2B
  have hcal_B := isCaloricOn_caloricPerronReg hu_super ⟨C, hC⟩ hr h2B
  have hcont_hat := continuousOn_caloricBowlHat_caloricPerronReg hu_super ⟨C, hC⟩ hr h2B
  have hext_lsc := lowerSemicontinuousOn_closure_caloricBowlLscExtension hr2 hf_bdd
  have hext_nb := eqOn_normalBoundary_caloricBowlLscExtension hr2 hf_lsc hf_bdd
  rw [isSupercaloricOn_iff]
  refine ⟨?_, ?_⟩
  · intro z hz y hy
    by_cases hzB : z ∈ caloricBowl z₀ r
    · have hnhds_B : ∀ᶠ w in 𝓝 z, y < caloricPerronReg z₀ r u w := by
        have h1 := hcal_B.continuousOn.lowerSemicontinuousOn z hzB y hy
        rwa [nhdsWithin_eq_nhds.mpr ((isOpen_caloricBowl z₀ r).mem_nhds hzB)] at h1
      exact nhdsWithin_le_nhds hnhds_B
    · by_cases hz_cl : z ∈ closure (caloricBowl z₀ r)
      · have hcl_union := closure_caloricBowl_eq_hat_union_normalBoundary z₀ hr
        rcases hcl_union ▸ hz_cl with hz_hat | hz_nb
        · -- `z ∈ top(B)`: `z ∈ caloricBowlHat z₀ r` and `z ∉ caloricNormalBoundary z₀ r`
          have hz_not_nb : z ∉ caloricNormalBoundary z₀ r := by
            rw [caloricBowlHat_def] at hz_hat; exact hz_hat.2
          have hy_ext : y < caloricBowlLscExtension z₀ (2 * r) u z := by
            rwa [caloricPerronReg_eq_of_mem_caloricBowlHat u hz_hat] at hy
          have hy_u : y < u z := lt_of_lt_of_le hy_ext
            (by have h := hle_u z hz; rwa [caloricPerronReg_eq_of_mem_caloricBowlHat u hz_hat] at h)
          have hnhds1 : ∀ᶠ w in 𝓝 z, w ∈ (caloricNormalBoundary z₀ r)ᶜ :=
            (isClosed_caloricNormalBoundary z₀ r).isOpen_compl.mem_nhds hz_not_nb
          have hnhds2 : ∀ᶠ w in 𝓝 z, w ∈ caloricBowlHat z₀ r → y < caloricPerronReg z₀ r u w := by
            rw [← eventually_nhdsWithin_iff]
            exact hcont_hat.lowerSemicontinuousOn z hz_hat y hy
          have hnhds3 : ∀ᶠ w in 𝓝 z, y < u w := by
            have h1 := hu_super.lowerSemicontinuousOn z hz y hy_u
            rwa [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hz)] at h1
          refine nhdsWithin_le_nhds ?_
          filter_upwards [hnhds1, hnhds2, hnhds3] with w hw1 hw2 hw3
          by_cases hw_cl : w ∈ closure (caloricBowl z₀ r)
          · have hw_hat : w ∈ caloricBowlHat z₀ r := by
              rw [caloricBowlHat_def]; exact ⟨hw_cl, hw1⟩
            exact hw2 hw_hat
          · have hw_not_hat : w ∉ caloricBowlHat z₀ r := fun h ↦ by
              rw [caloricBowlHat_def] at h; exact hw_cl h.1
            rwa [caloricPerronReg_eq_of_notMem_caloricBowlHat u hw_not_hat]
        · -- `z ∈ ∂_n B`: `z ∉ caloricBowlHat z₀ r`, so `u_B z = u z`
          have hz_not_hat : z ∉ caloricBowlHat z₀ r :=
            Set.disjoint_right.mp (by
              rw [caloricBowlHat_def]; exact disjoint_sdiff_self_left) hz_nb
          have hy_u : y < u z := by
            rwa [caloricPerronReg_eq_of_notMem_caloricBowlHat u hz_not_hat] at hy
          have hz_nb2 : z ∈ caloricNormalBoundary z₀ (2 * r) :=
            caloricNormalBoundary_mono z₀ hr.le (by linarith) hz_nb
          have hy_ext : y < caloricBowlLscExtension z₀ (2 * r) u z := by
            rwa [hext_nb hz_nb2]
          have hnhds1 : ∀ᶠ w in 𝓝 z, y < u w := by
            have h1 := hu_super.lowerSemicontinuousOn z hz y hy_u
            rwa [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hz)] at h1
          have hnhds2 : ∀ᶠ w in 𝓝 z, w ∈ closure (caloricBowl z₀ (2 * r)) →
              y < caloricBowlLscExtension z₀ (2 * r) u w := by
            rw [← eventually_nhdsWithin_iff]
            exact hext_lsc z (caloricNormalBoundary_subset_closure z₀ hr2 hz_nb2) y hy_ext
          refine nhdsWithin_le_nhds ?_
          filter_upwards [hnhds1, hnhds2] with w hw1 hw2
          by_cases hw_hat : w ∈ caloricBowlHat z₀ r
          · rw [caloricPerronReg_eq_of_mem_caloricBowlHat u hw_hat]
            exact hw2 (subset_closure (caloricBowlHat_subset_caloricBowl_two z₀ hr hw_hat))
          · rwa [caloricPerronReg_eq_of_notMem_caloricBowlHat u hw_hat]
      · -- `z ∈ Ω \ closure B`: open neighborhood on which `u_B = u`
        have hopen_out : IsOpen (Ω \ closure (caloricBowl z₀ r)) := hΩ.sdiff isClosed_closure
        have hz_out : z ∈ Ω \ closure (caloricBowl z₀ r) := ⟨hz, hz_cl⟩
        have hy_u : y < u z := by
          have hz_not_hat : z ∉ caloricBowlHat z₀ r := fun h ↦ by
            rw [caloricBowlHat_def] at h; exact hz_cl h.1
          rwa [caloricPerronReg_eq_of_notMem_caloricBowlHat u hz_not_hat] at hy
        have hnhds_u : ∀ᶠ w in 𝓝 z, y < u w := by
          have h1 := hu_super.lowerSemicontinuousOn z hz y hy_u
          rwa [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hz)] at h1
        refine nhdsWithin_le_nhds ?_
        filter_upwards [hopen_out.mem_nhds hz_out, hnhds_u] with w hw_out hw_u
        have hw_not_hat : w ∉ caloricBowlHat z₀ r := fun h ↦ by
          rw [caloricBowlHat_def] at h; exact hw_out.2 h.1
        rwa [caloricPerronReg_eq_of_notMem_caloricBowlHat u hw_not_hat]
  · intro z hz
    by_cases hz_hat : z ∈ caloricBowlHat z₀ r
    · obtain ⟨r₁, hr₁, hsub_B⟩ :=
        eventually_piniWatsonBall_subset_caloricBowl_of_mem_hat hN hr hz_hat
      have hz_2B : z ∈ caloricBowl z₀ (2 * r) := caloricBowlHat_subset_caloricBowl_two z₀ hr hz_hat
      obtain ⟨r₂, hr₂, hsub_2B⟩ :=
        exists_closure_piniWatsonBall_subset hN ((isOpen_caloricBowl z₀ (2 * r)).mem_nhds hz_2B)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r' hr' hrr ↦ ⟨?_, ?_⟩⟩
      · have hrr₁ : r' < r₁ := lt_of_lt_of_le hrr (min_le_left _ _)
        have hrr₂ : r' < r₂ := lt_of_lt_of_le hrr (min_le_right _ _)
        have hext_cal := isCaloricOn_caloricBowlLscExtension hr2 hf_lsc hf_bdd
        have hint_ext := integrableOn_mul_watsonKernel_sub_of_continuousOn hN z hr'
          (hext_cal.continuousOn.mono (hsub_2B r' hr' hrr₂))
        refine hint_ext.congr_fun (fun ζ hζ ↦ ?_) (isOpen_piniWatsonBall z r').measurableSet
        rw [caloricPerronReg_eq_of_mem_caloricBowlHat u
          (caloricBowl_subset_caloricBowlHat z₀ r (hsub_B r' hr' hrr₁ hζ))]
      · have hrr₁ : r' < r₁ := lt_of_lt_of_le hrr (min_le_left _ _)
        have hrr₂ : r' < r₂ := lt_of_lt_of_le hrr (min_le_right _ _)
        have hext_cal := isCaloricOn_caloricBowlLscExtension hr2 hf_lsc hf_bdd
        have havg_eq : piniWatsonAverage r' (caloricPerronReg z₀ r u) z =
            piniWatsonAverage r' (caloricBowlLscExtension z₀ (2 * r) u) z := by
          simp only [piniWatsonAverage_apply]
          congr 1
          refine setIntegral_congr_fun (isOpen_piniWatsonBall z r').measurableSet fun ζ hζ ↦ ?_
          rw [caloricPerronReg_eq_of_mem_caloricBowlHat u
            (caloricBowl_subset_caloricBowlHat z₀ r (hsub_B r' hr' hrr₁ hζ))]
        rw [havg_eq, ← piniWatsonAverage_eq_of_isCaloricOn hN (isOpen_caloricBowl z₀ (2 * r))
          hext_cal hr' (hsub_2B r' hr' hrr₂), caloricPerronReg_eq_of_mem_caloricBowlHat u hz_hat]
    · obtain ⟨r₁, hr₁, havg_u⟩ := hu_super.eventually_piniWatsonAverage_le hz
      obtain ⟨r₂, hr₂, hint_u⟩ := hu_super.eventually_integrableOn_watsonKernel hz
      obtain ⟨r₃, hr₃, hint_reg⟩ :=
        integrableOn_caloricPerronReg_mul_watsonKernel hN hΩ hu_super ⟨C, hC⟩ hr h2B z hz
      obtain ⟨r₄, hr₄, hsub_Ω⟩ := exists_closure_piniWatsonBall_subset hN (hΩ.mem_nhds hz)
      refine ⟨min (min r₁ r₂) (min r₃ r₄),
        lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄), fun r' hr' hrr ↦ ⟨?_, ?_⟩⟩
      · exact hint_reg r' hr' (lt_of_lt_of_le hrr ((min_le_right _ _).trans (min_le_left _ _)))
      · have hrr₁ : r' < r₁ := lt_of_lt_of_le hrr ((min_le_left _ _).trans (min_le_left _ _))
        have hrr₂ : r' < r₂ := lt_of_lt_of_le hrr ((min_le_left _ _).trans (min_le_right _ _))
        have hrr₃ : r' < r₃ := lt_of_lt_of_le hrr ((min_le_right _ _).trans (min_le_left _ _))
        have hrr₄ : r' < r₄ := lt_of_lt_of_le hrr ((min_le_right _ _).trans (min_le_right _ _))
        rw [caloricPerronReg_eq_of_notMem_caloricBowlHat u hz_hat]
        exact (piniWatsonAverage_mono hr' z (hint_reg r' hr' hrr₃) (hint_u r' hr' hrr₂)
          fun ζ hζ ↦ hle_u ζ (hsub_Ω r' hr' hrr₄ (subset_closure hζ))).trans
          (havg_u r' hr' hrr₁)

/-- **Theorem `A2.2 (iv)`**: monotonicity of the caloric Perron-type regularization: if
$v \in \overline{\mathscr{C}}(\Omega)$ and $v \le u$ on $\Omega$, then $v_B \le u_B$ on $\Omega$.
-/
theorem caloricPerronReg_mono {N : ℕ}
    {Ω : Set (SpaceTime N)} {u v : SpaceTime N → ℝ}
    (hu_bdd : ∃ C, ∀ z ∈ Ω, u z ≤ C)
    (hv_super : IsSupercaloricOn v Ω)
    (hle : ∀ z ∈ Ω, v z ≤ u z)
    {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    ∀ z ∈ Ω, caloricPerronReg z₀ r v z ≤ caloricPerronReg z₀ r u z := by
  have hr2 : 0 < 2 * r := by positivity
  have hnb_sub : caloricNormalBoundary z₀ (2 * r) ⊆ Ω := subset_union_right.trans h2B
  obtain ⟨C, hC⟩ := hu_bdd
  have hu_bdd_nb : BddAbove (u '' caloricNormalBoundary z₀ (2 * r)) :=
    ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hC z (hnb_sub hz)⟩
  have hv_lsc_nb : LowerSemicontinuousOn v (caloricNormalBoundary z₀ (2 * r)) :=
    hv_super.lowerSemicontinuousOn.mono hnb_sub
  intro z hz
  by_cases hz_hat : z ∈ caloricBowlHat z₀ r
  · rw [caloricPerronReg_eq_of_mem_caloricBowlHat v hz_hat,
      caloricPerronReg_eq_of_mem_caloricBowlHat u hz_hat]
    exact caloricBowlLscExtension_mono hr2 hv_lsc_nb hu_bdd_nb
      (fun w hw ↦ hle w (hnb_sub hw)) z
      (subset_closure (caloricBowlHat_subset_caloricBowl_two z₀ hr hz_hat))
  · rw [caloricPerronReg_eq_of_notMem_caloricBowlHat v hz_hat,
      caloricPerronReg_eq_of_notMem_caloricBowlHat u hz_hat]
    exact hle z hz

/-- **Theorem `A2.2`** (`arXiv:2106.10475v1`, Appendix B, lines 399–414): combined summary of the
four properties of the caloric Perron-type regularization $u_B$ of a bounded-above supercaloric
function $u$ on $\Omega$ for a caloric bowl $B = B(z_0, r)$ with
$2B \cup \partial_n(2B) \subseteq \Omega$. -/
theorem caloricPerronReg_spec {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) {u : SpaceTime N → ℝ}
    (hu_super : IsSupercaloricOn u Ω) (hu_bdd : ∃ C, ∀ z ∈ Ω, u z ≤ C)
    {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : caloricBowl z₀ (2 * r) ∪ caloricNormalBoundary z₀ (2 * r) ⊆ Ω) :
    IsSupercaloricOn (caloricPerronReg z₀ r u) Ω ∧
    (∀ z ∈ Ω, caloricPerronReg z₀ r u z ≤ u z) ∧
    IsCaloricOn (caloricPerronReg z₀ r u) (caloricBowl z₀ r) ∧
    ContinuousOn (caloricPerronReg z₀ r u) (caloricBowlHat z₀ r) ∧
    (∀ v : SpaceTime N → ℝ, IsSupercaloricOn v Ω → (∀ z ∈ Ω, v z ≤ u z) →
      ∀ z ∈ Ω, caloricPerronReg z₀ r v z ≤ caloricPerronReg z₀ r u z) :=
  ⟨isSupercaloricOn_caloricPerronReg hN hΩ hu_super hu_bdd hr h2B,
   caloricPerronReg_le hN hu_super hr h2B,
   isCaloricOn_caloricPerronReg hu_super hu_bdd hr h2B,
   continuousOn_caloricBowlHat_caloricPerronReg hu_super hu_bdd hr h2B,
   fun _ hv hle ↦ caloricPerronReg_mono hu_bdd hv hle hr h2B⟩

end Papers.arxiv_2106_10475

end
