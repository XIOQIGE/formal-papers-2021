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

public import Papers.arxiv_2106_10475.Bowl
public import Papers.arxiv_2106_10475.MeanValueTheorem

/-!
# Watson's Minimum Principle for Supercaloric Functions

This module proves Watson's minimum principle for supercaloric functions on bounded open sets
(`arXiv:2106.10475v1`, Appendix B, lines 416–417 and 432, citing Watson 2012, Theorem 3.11),
together with its constant-bound corollary, the dual maximum principle for subcaloric functions,
and the parabolic minimum principle on caloric bowls $B(z_0, r)$ and $\overline{B(z_0, r)}$ with
data prescribed only on the normal boundary $\partial_n B(z_0, r)$.

## Main declarations

* `Papers.arxiv_2106_10475.isSupercaloricOn_nonneg_of_liminf_frontier_nonneg`: Watson's minimum
  principle: if $u$ is locally Watson-integrable and supercaloric on a bounded open set
  $\Omega \subseteq \mathbb{R}^{N+1}$ ($N \ge 1$) and $\liminf_{\Omega \ni z \to \zeta} u(z) \ge 0$
  for every $\zeta \in \partial \Omega$, then $u \ge 0$ on $\Omega$.
* `Papers.arxiv_2106_10475.le_of_isSupercaloricOn_of_liminf_frontier_ge`: constant lower bound
  $m \le u$ on $\Omega$ when $\liminf_{\Omega \ni z \to \zeta} u(z) \ge m$ for all
  $\zeta \in \partial \Omega$.
* `Papers.arxiv_2106_10475.le_of_isSubcaloricOn_of_limsup_frontier_le`: dual constant upper
  bound $u \le M$ on $\Omega$ for subcaloric functions.
* `Papers.arxiv_2106_10475.ge_on_closure_caloricBowl_of_isSupercaloricOn`,
  `Papers.arxiv_2106_10475.ge_on_caloricBowl_of_isSupercaloricOn`: parabolic minimum principle on
  $\overline{B(z_0, r)}$ and $B(z_0, r)$ from lower bounds on the normal boundary
  $\partial_n B(z_0, r)$ alone.

## Source correspondence

* Appendix B (`dirichlet.tex`, lines 416–417): minimum principle for supercaloric functions
  (Watson 2012, Theorem 3.11).
* Appendix B (`dirichlet.tex`, line 432): constant bounds
  $m \le \underline{H}_\varphi^\Omega \le \overline{H}_\varphi^\Omega \le M$ derived from the
  minimum principle for supercaloric functions.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Compact Minimum Attainment and Strict Monotonicity of Pini–Watson Averages -/

/-- A lower semicontinuous real-valued function on a nonempty compact set attains its minimum. -/
private lemma exists_min_on_compact_of_lsc {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsCompact s) (hne : s.Nonempty)
    {f : α → ℝ} (hf : LowerSemicontinuousOn f s) :
    ∃ x₀ ∈ s, ∀ x ∈ s, f x₀ ≤ f x := by
  have hopen_gt : ∀ c : ℝ, ∃ O : Set α, IsOpen O ∧ s ∩ O = s ∩ {x | c < f x} := by
    intro c
    let V : Set α := {x | c < f x}
    have hV_nhds : ∀ x ∈ s ∩ V, ∃ W : Set α, IsOpen W ∧ x ∈ W ∧ s ∩ W ⊆ V := by
      intro x ⟨hxs, hxc⟩
      have hev : ∀ᶠ y in 𝓝[s] x, c < f y := hf x hxs c hxc
      rw [eventually_nhdsWithin_iff] at hev
      refine ⟨interior {y | y ∈ s → c < f y}, isOpen_interior,
        mem_interior_iff_mem_nhds.mpr hev, fun y ⟨hys, hyW⟩ ↦ interior_subset hyW hys⟩
    choose W hW_open hxW hW_sub using hV_nhds
    let O : Set α := ⋃ p : {x // x ∈ s ∩ V}, W p.1 p.2
    refine ⟨O, isOpen_iUnion fun p ↦ hW_open p.1 p.2, ?_⟩
    ext x
    simp only [O, mem_inter_iff, mem_iUnion, Subtype.exists, mem_ofPred_eq, V]
    constructor
    · rintro ⟨hxs, y, ⟨hys, hyc⟩, hxW⟩
      exact ⟨hxs, hW_sub y ⟨hys, hyc⟩ ⟨hxs, hxW⟩⟩
    · rintro ⟨hxs, hxc⟩
      exact ⟨hxs, x, ⟨hxs, hxc⟩, hxW x ⟨hxs, hxc⟩⟩
  have hbdd : BddBelow (f '' s) := by
    have hO : ∀ x : α, ∃ O : Set α, IsOpen O ∧ s ∩ O = s ∩ {y | f x - 1 < f y} :=
      fun x ↦ hopen_gt (f x - 1)
    choose O hO_open hO_eq using hO
    have hcov : s ⊆ ⋃ p : s, O p.1 := by
      intro x hx
      have hxO : x ∈ s ∩ O x := by
        rw [hO_eq x]
        exact ⟨hx, sub_one_lt (f x)⟩
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxO.2⟩
    obtain ⟨t, ht_cov⟩ := hs.elim_finite_subcover (fun p : s ↦ O p.1) (fun p ↦ hO_open p.1) hcov
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · obtain ⟨x₀, hx₀⟩ := hne
      simpa using ht_cov hx₀
    · refine ⟨t.inf' ht_ne (fun p : s ↦ f p.1 - 1), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨p, hpt, hyO⟩ := mem_iUnion₂.mp (ht_cov hy)
      have hyx : f p.1 - 1 < f y := by
        have : y ∈ s ∩ {z | f p.1 - 1 < f z} := by
          rw [← hO_eq p.1]
          exact ⟨hy, hyO⟩
        exact this.2
      exact (Finset.inf'_le (fun q : s ↦ f q.1 - 1) hpt).trans hyx.le
  set m : ℝ := sInf (f '' s)
  by_contra hno
  push Not at hno
  have hO2 : ∀ x : α, ∃ O : Set α, IsOpen O ∧ s ∩ O = s ∩ {y | (m + f x) / 2 < f y} :=
    fun x ↦ hopen_gt ((m + f x) / 2)
  choose V hV_open hV_eq using hO2
  have hcovV : s ⊆ ⋃ p : s, V p.1 := by
    intro x hx
    obtain ⟨y, hy, hfy⟩ := hno x hx
    have hm_le : m ≤ f y := csInf_le hbdd ⟨y, hy, rfl⟩
    have hmid : (m + f x) / 2 < f x := by linarith
    have hxV : x ∈ s ∩ V x := by
      rw [hV_eq x]
      exact ⟨hx, hmid⟩
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV.2⟩
  obtain ⟨t, ht_cov⟩ := hs.elim_finite_subcover (fun p : s ↦ V p.1) (fun p ↦ hV_open p.1) hcovV
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · obtain ⟨x₀, hx₀⟩ := hne
    simpa using ht_cov hx₀
  · set m' : ℝ := t.inf' ht_ne (fun p : s ↦ (m + f p.1) / 2)
    have hm_lt_m' : m < m' := by
      rw [Finset.lt_inf'_iff]
      intro p _
      obtain ⟨y, hy, hfy⟩ := hno p.1 p.2
      have hm_le : m ≤ f y := csInf_le hbdd ⟨y, hy, rfl⟩
      linarith
    have hm'_le : m' ≤ m := by
      refine le_csInf (hne.image f) ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨p, hpt, hyV⟩ := mem_iUnion₂.mp (ht_cov hy)
      have hyx : (m + f p.1) / 2 < f y := by
        have : y ∈ s ∩ {z | (m + f p.1) / 2 < f z} := by
          rw [← hV_eq p.1]
          exact ⟨hy, hyV⟩
        exact this.2
      exact (Finset.inf'_le (fun q : s ↦ (m + f q.1) / 2) hpt).trans hyx.le
    linarith

/-- Strict monotonicity of the Pini–Watson average when $m < u(\zeta)$ strictly on $B_r(z_0)$ and
$u(\cdot) W(z_0 - \cdot)$ is integrable on $B_r(z_0)$. -/
private lemma piniWatsonAverage_const_lt_of_lt_on {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {u : SpaceTime N → ℝ} (z₀ : SpaceTime N) (m : ℝ)
    (hu_int : IntegrableOn (fun ζ ↦ u ζ * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume)
    (hlt : ∀ ζ ∈ piniWatsonBall z₀ r, m < u ζ) :
    m < piniWatsonAverage r u z₀ := by
  have hm_int : IntegrableOn (fun ζ ↦ m * watsonKernel (z₀ - ζ)) (piniWatsonBall z₀ r) volume :=
    (integrableOn_watsonKernel_sub hN z₀ hr).const_mul m
  have hdiff_int : IntegrableOn (fun ζ ↦ (u ζ - m) * watsonKernel (z₀ - ζ))
      (piniWatsonBall z₀ r) volume := by
    convert hu_int.sub hm_int using 1
    ext ζ
    simp [sub_mul]
  have hdiff_pos : 0 < ∫ ζ in piniWatsonBall z₀ r, (u ζ - m) * watsonKernel (z₀ - ζ) := by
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
        intro h0
        simp [h0] at he₀
    have hU_sub : U ⊆ Function.support (fun ζ ↦ (u ζ - m) * watsonKernel (z₀ - ζ)) ∩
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
      ∫ ζ in piniWatsonBall z₀ r, (u ζ - m) * watsonKernel (z₀ - ζ) := mul_pos hfac hdiff_pos
  have heq : (1 / (4 * Real.pi * r)) ^ ((N : ℝ) / 2) *
      ∫ ζ in piniWatsonBall z₀ r, (u ζ - m) * watsonKernel (z₀ - ζ) =
      piniWatsonAverage r u z₀ - piniWatsonAverage r (fun _ : SpaceTime N ↦ m) z₀ := by
    simp only [piniWatsonAverage_apply, sub_mul]
    rw [integral_sub hu_int hm_int, mul_sub]
  rw [piniWatsonAverage_const hN m z₀ hr] at heq
  linarith

/-! ### 2. Watson's Minimum Principle for Supercaloric Functions -/

/-- **Watson's Minimum Principle for supercaloric functions** (`arXiv:2106.10475v1`, Appendix B,
lines 416–417; Watson 2012, Theorem 3.11): if $u$ is supercaloric on a bounded open set
$\Omega \subseteq \mathbb{R}^{N+1}$ ($N \ge 1$) and satisfies
$\liminf_{\Omega \ni z \to \zeta} u(z) \ge 0$ at every frontier point $\zeta \in \partial\Omega$,
then $u(z) \ge 0$ for all $z \in \Omega$. -/
theorem isSupercaloricOn_nonneg_of_liminf_frontier_nonneg {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hu : IsSupercaloricOn u Ω)
    (hbdry : ∀ ζ ∈ frontier Ω, ∀ ε > 0, ∃ U ∈ 𝓝 ζ, ∀ z ∈ U ∩ Ω, -ε ≤ u z) :
    ∀ z ∈ Ω, 0 ≤ u z := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨z₁, hz₁, hu_z₁⟩ := hneg
  let u_ext : SpaceTime N → ℝ := fun z ↦ if z ∈ Ω then u z else 0
  have hu_ext_lsc : LowerSemicontinuousOn u_ext (closure Ω) := by
    intro z hz y hy
    by_cases hzΩ : z ∈ Ω
    · have hu_y : y < u z := by simpa [u_ext, hzΩ] using hy
      have hnhds_Ω : ∀ᶠ z' in 𝓝 z, y < u z' := by
        have h1 := hu.lowerSemicontinuousOn z hzΩ y hu_y
        rwa [nhdsWithin_eq_nhds.mpr (IsOpen.mem_nhds hΩ hzΩ)] at h1
      have hboth : ∀ᶠ z' in 𝓝 z, z' ∈ Ω ∧ y < u z' :=
        Filter.inter_mem (IsOpen.mem_nhds hΩ hzΩ) hnhds_Ω
      refine nhdsWithin_le_nhds (hboth.mono fun z' hz' ↦ ?_)
      simp [u_ext, hz'.1, hz'.2]
    · have hz_fr : z ∈ frontier Ω := by
        rw [frontier, hΩ.interior_eq]
        exact ⟨hz, hzΩ⟩
      have hy_neg : y < 0 := by simpa [u_ext, hzΩ] using hy
      have hε : 0 < -y / 2 := by linarith
      obtain ⟨U, hU, hU_bound⟩ := hbdry z hz_fr (-y / 2) hε
      refine nhdsWithin_le_nhds (Filter.mem_of_superset hU fun z' hz'U ↦ ?_)
      by_cases hz'Ω : z' ∈ Ω
      · have hge := hU_bound z' ⟨hz'U, hz'Ω⟩
        dsimp [u_ext]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz'Ω)]
        linarith
      · dsimp [u_ext]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz'Ω h)]
        exact hy_neg
  have hcl_compact : IsCompact (closure Ω) := hb.isCompact_closure
  have hcl_ne : (closure Ω).Nonempty := ⟨z₁, subset_closure hz₁⟩
  obtain ⟨z_min, hz_min_cl, hz_min_le⟩ := exists_min_on_compact_of_lsc hcl_compact hcl_ne hu_ext_lsc
  set m : ℝ := u_ext z_min
  have hm_neg : m < 0 := by
    have hle1 : m ≤ u_ext z₁ := hz_min_le z₁ (subset_closure hz₁)
    dsimp [u_ext] at hle1
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz₁)] at hle1
    linarith
  let K : Set (SpaceTime N) := {z ∈ closure Ω | u_ext z ≤ m}
  have hK_ne : K.Nonempty := ⟨z_min, hz_min_cl, le_rfl⟩
  have hK_sub_Ω : K ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have h0 : u_ext z = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hzΩ h)
    linarith [hz.2]
  have hK_closed : IsClosed K := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    rw [mem_compl_iff] at hz
    by_cases hz_cl : z ∈ closure Ω
    · have hgt : m < u_ext z := by
        by_contra hle
        push Not at hle
        exact hz ⟨hz_cl, hle⟩
      have hev_within : ∀ᶠ z' in 𝓝[closure Ω] z, m < u_ext z' := hu_ext_lsc z hz_cl m hgt
      rw [eventually_nhdsWithin_iff] at hev_within
      refine hev_within.mono fun z' hz' hz'K ↦ ?_
      exact not_le_of_gt (hz' hz'K.1) hz'K.2
    · refine Filter.mem_of_superset
        (isClosed_closure.isOpen_compl.mem_nhds hz_cl) fun z' hz' hz'K ↦ ?_
      exact hz' hz'K.1
  have hK_compact : IsCompact K := hcl_compact.of_isClosed_subset hK_closed fun _ hz ↦ hz.1
  obtain ⟨z_star, hz_star_K, hz_star_time⟩ :=
    hK_compact.exists_isMinOn hK_ne continuous_snd.continuousOn
  have hz_star_Ω : z_star ∈ Ω := hK_sub_Ω hz_star_K
  have hu_z_star : u z_star = m := by
    have hle : u_ext z_star ≤ m := hz_star_K.2
    have hge : m ≤ u_ext z_star := hz_min_le z_star hz_star_K.1
    dsimp [u_ext] at hle hge
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz_star_Ω)] at hle hge
    linarith
  obtain ⟨r₁, hr₁, hsub_ball⟩ := exists_closure_piniWatsonBall_subset hN (hΩ.mem_nhds hz_star_Ω)
  obtain ⟨r₂, hr₂, hsup_avg⟩ := hu.eventually_piniWatsonAverage_le hz_star_Ω
  obtain ⟨r₃, hr₃, hint_avg⟩ := hu.eventually_integrableOn_watsonKernel hz_star_Ω
  set r : ℝ := min (min r₁ r₂) r₃ / 2
  have hr_pos : 0 < r := half_pos (lt_min (lt_min hr₁ hr₂) hr₃)
  have hr_lt₁ : r < r₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr₁ hr₂) hr₃))
      ((min_le_left _ _).trans (min_le_left _ _))
  have hr_lt₂ : r < r₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr₁ hr₂) hr₃))
      ((min_le_left _ _).trans (min_le_right _ _))
  have hr_lt₃ : r < r₃ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr₁ hr₂) hr₃)) (min_le_right _ _)
  have hball_Ω : piniWatsonBall z_star r ⊆ Ω :=
    subset_closure.trans (hsub_ball r hr_pos hr_lt₁)
  have hgt_on_ball : ∀ ζ ∈ piniWatsonBall z_star r, m < u ζ := by
    intro ζ hζ
    have hζΩ : ζ ∈ Ω := hball_Ω hζ
    have hge_m : m ≤ u ζ := by
      have hge := hz_min_le ζ (subset_closure hζΩ)
      dsimp [u_ext] at hge
      rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h hζΩ)] at hge
    have htime_lt : ζ.2 < z_star.2 := snd_lt_of_mem_piniWatsonBall hN hr_pos hζ
    refine lt_of_le_of_ne hge_m fun heq ↦ ?_
    have hζK : ζ ∈ K := by
      refine ⟨subset_closure hζΩ, ?_⟩
      dsimp [u_ext]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hζΩ)]
      exact heq.symm.le
    exact not_le_of_gt htime_lt (hz_star_time hζK)
  have havg_gt : m < piniWatsonAverage r u z_star :=
    piniWatsonAverage_const_lt_of_lt_on hN hr_pos z_star m (hint_avg r hr_pos hr_lt₃) hgt_on_ball
  have havg_le : piniWatsonAverage r u z_star ≤ m :=
    hu_z_star ▸ hsup_avg r hr_pos hr_lt₂
  linarith

/-- Constant lower bound from Watson's minimum principle (`arXiv:2106.10475v1`, Appendix B,
line 432): if $u$ is supercaloric on a bounded open set $\Omega$ ($N \ge 1$) and
$\liminf_{\Omega \ni z \to \zeta} u(z) \ge m$ for all $\zeta \in \partial\Omega$,
then $m \le u(z)$ for all $z \in \Omega$. -/
theorem le_of_isSupercaloricOn_of_liminf_frontier_ge {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hu : IsSupercaloricOn u Ω)
    (m : ℝ) (hbdry : ∀ ζ ∈ frontier Ω, ∀ ε > 0, ∃ U ∈ 𝓝 ζ, ∀ z ∈ U ∩ Ω, m - ε ≤ u z) :
    ∀ z ∈ Ω, m ≤ u z := by
  let v : SpaceTime N → ℝ := u + fun _ ↦ -m
  have hv : IsSupercaloricOn v Ω := hu.add (isSupercaloricOn_const hN (-m) Ω)
  have hv_bdry : ∀ ζ ∈ frontier Ω, ∀ ε > 0, ∃ U ∈ 𝓝 ζ, ∀ z ∈ U ∩ Ω, -ε ≤ v z := by
    intro ζ hζ ε hε
    obtain ⟨U, hU, hU_bound⟩ := hbdry ζ hζ ε hε
    refine ⟨U, hU, fun z hz ↦ ?_⟩
    have hge := hU_bound z hz
    simp only [v, Pi.add_apply]
    linarith
  intro z hz
  have hnonneg := isSupercaloricOn_nonneg_of_liminf_frontier_nonneg hN hΩ hb hv hv_bdry z hz
  simp only [v, Pi.add_apply] at hnonneg
  linarith

/-- Dual constant upper bound for subcaloric functions (`arXiv:2106.10475v1`, Appendix B,
line 432): if $u$ is subcaloric on a bounded open set $\Omega$ ($N \ge 1$) and
$\limsup_{\Omega \ni z \to \zeta} u(z) \le M$ for all $\zeta \in \partial\Omega$,
then $u(z) \le M$ for all $z \in \Omega$. -/
theorem le_of_isSubcaloricOn_of_limsup_frontier_le {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hu : IsSubcaloricOn u Ω)
    (M : ℝ) (hbdry : ∀ ζ ∈ frontier Ω, ∀ ε > 0, ∃ U ∈ 𝓝 ζ, ∀ z ∈ U ∩ Ω, u z ≤ M + ε) :
    ∀ z ∈ Ω, u z ≤ M := by
  have hneg_bdry : ∀ ζ ∈ frontier Ω, ∀ ε > 0, ∃ U ∈ 𝓝 ζ, ∀ z ∈ U ∩ Ω, -M - ε ≤ (-u) z := by
    intro ζ hζ ε hε
    obtain ⟨U, hU, hU_bound⟩ := hbdry ζ hζ ε hε
    refine ⟨U, hU, fun z hz ↦ ?_⟩
    have hle := hU_bound z hz
    simp only [Pi.neg_apply]
    linarith
  intro z hz
  have hge := le_of_isSupercaloricOn_of_liminf_frontier_ge hN hΩ hb
    (isSubcaloricOn_iff.mp hu) (-M) hneg_bdry z hz
  simp only [Pi.neg_apply] at hge
  linarith

/-! ### 3. Parabolic Minimum Principle on Caloric Bowls -/

/-- For every point $z_* \in \hat{B}(z_0, r) = \overline{B(z_0, r)} \setminus \partial_n B(z_0, r)$,
all sufficiently small Pini–Watson balls $B_{r'}(z_*)$ lie inside the open bowl $B(z_0, r)$. -/
private lemma eventually_piniWatsonBall_subset_caloricBowl_of_mem_hat {N : ℕ} (hN : 1 ≤ N)
    {z₀ z_star : SpaceTime N} {r : ℝ} (hr : 0 < r) (hz : z_star ∈ caloricBowlHat z₀ r) :
    ∃ r₀ > 0, ∀ r', 0 < r' → r' < r₀ → piniWatsonBall z_star r' ⊆ caloricBowl z₀ r := by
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

/-- **Parabolic Minimum Principle on $\overline{B(z_0, r)}$ for supercaloric functions**
(`arXiv:2106.10475v1`, Appendix B): if $u$ is lower semicontinuous on $\overline{B(z_0, r)}$ and
supercaloric on $\hat{B}(z_0, r)$, with $r > 0$, $N \ge 1$, and $m \le u$ on the normal boundary
$\partial_n B(z_0, r)$, then $m \le u(z)$ for every $z \in \overline{B(z_0, r)}$. -/
theorem ge_on_closure_caloricBowl_of_isSupercaloricOn {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (hu_lsc : LowerSemicontinuousOn u (closure (caloricBowl z₀ r)))
    (hu_hat : IsSupercaloricOn u (caloricBowlHat z₀ r))
    (m : ℝ) (hbdry : ∀ z ∈ caloricNormalBoundary z₀ r, m ≤ u z) :
    ∀ z ∈ closure (caloricBowl z₀ r), m ≤ u z := by
  classical
  have hcl_compact : IsCompact (closure (caloricBowl z₀ r)) := isCompact_closure_caloricBowl z₀ r
  have hcl_ne : (closure (caloricBowl z₀ r)).Nonempty :=
    ⟨z₀, caloricNormalBoundary_subset_closure z₀ hr (mem_caloricNormalBoundary_self z₀ hr.le)⟩
  obtain ⟨z_min, hz_min_cl, hz_min_le⟩ := exists_min_on_compact_of_lsc hcl_compact hcl_ne hu_lsc
  set μ : ℝ := u z_min
  by_contra hneg
  push Not at hneg
  obtain ⟨z₁, hz₁_cl, hu_z₁⟩ := hneg
  have hμ_lt_m : μ < m := lt_of_le_of_lt (hz_min_le z₁ hz₁_cl) hu_z₁
  let K : Set (SpaceTime N) := {z ∈ closure (caloricBowl z₀ r) | u z ≤ μ}
  have hK_ne : K.Nonempty := ⟨z_min, hz_min_cl, le_rfl⟩
  have hK_sub_hat : K ⊆ caloricBowlHat z₀ r := by
    intro z hz
    have hcl_union := closure_caloricBowl_eq_hat_union_normalBoundary z₀ hr
    have hz_in : z ∈ caloricBowlHat z₀ r ∪ caloricNormalBoundary z₀ r := hcl_union ▸ hz.1
    rcases hz_in with hz_hat | hz_nb
    · exact hz_hat
    · exfalso
      linarith [hz.2, hbdry z hz_nb]
  have hK_closed : IsClosed K := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    rw [mem_compl_iff] at hz
    by_cases hz_cl : z ∈ closure (caloricBowl z₀ r)
    · have hgt : μ < u z := by
        by_contra hle
        push Not at hle
        exact hz ⟨hz_cl, hle⟩
      have hev_within : ∀ᶠ z' in 𝓝[closure (caloricBowl z₀ r)] z, μ < u z' :=
        hu_lsc z hz_cl μ hgt
      rw [eventually_nhdsWithin_iff] at hev_within
      refine hev_within.mono fun z' hz' hz'K ↦ ?_
      exact not_le_of_gt (hz' hz'K.1) hz'K.2
    · refine Filter.mem_of_superset
        ((isClosed_closure (s := caloricBowl z₀ r)).isOpen_compl.mem_nhds hz_cl)
        fun z' hz' hz'K ↦ ?_
      exact hz' hz'K.1
  have hK_compact : IsCompact K := hcl_compact.of_isClosed_subset hK_closed fun _ hz ↦ hz.1
  obtain ⟨z_star, hz_star_K, hz_star_time⟩ :=
    hK_compact.exists_isMinOn hK_ne continuous_snd.continuousOn
  have hz_star_hat : z_star ∈ caloricBowlHat z₀ r := hK_sub_hat hz_star_K
  have hu_z_star : u z_star = μ :=
    le_antisymm hz_star_K.2 (hz_min_le z_star hz_star_K.1)
  obtain ⟨r₁, hr₁, hsub_ball⟩ :=
    eventually_piniWatsonBall_subset_caloricBowl_of_mem_hat hN hr hz_star_hat
  obtain ⟨r₂, hr₂, hsup_avg⟩ := hu_hat.eventually_piniWatsonAverage_le hz_star_hat
  obtain ⟨r₃, hr₃, hint_avg⟩ := hu_hat.eventually_integrableOn_watsonKernel hz_star_hat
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
  have hball_cl : piniWatsonBall z_star r' ⊆ closure (caloricBowl z₀ r) :=
    (hsub_ball r' hr'_pos hr'_lt₁).trans subset_closure
  have hgt_on_ball : ∀ ζ ∈ piniWatsonBall z_star r', μ < u ζ := by
    intro ζ hζ
    have hζ_cl : ζ ∈ closure (caloricBowl z₀ r) := hball_cl hζ
    have hge_μ : μ ≤ u ζ := hz_min_le ζ hζ_cl
    have htime_lt : ζ.2 < z_star.2 := snd_lt_of_mem_piniWatsonBall hN hr'_pos hζ
    refine lt_of_le_of_ne hge_μ fun heq ↦ ?_
    exact not_le_of_gt htime_lt (hz_star_time ⟨hζ_cl, heq.symm.le⟩)
  have havg_gt : μ < piniWatsonAverage r' u z_star :=
    piniWatsonAverage_const_lt_of_lt_on hN hr'_pos z_star μ
      (hint_avg r' hr'_pos hr'_lt₃) hgt_on_ball
  have havg_le : piniWatsonAverage r' u z_star ≤ μ :=
    hu_z_star ▸ hsup_avg r' hr'_pos hr'_lt₂
  linarith

/-- Interior restriction of `ge_on_closure_caloricBowl_of_isSupercaloricOn`: $m \le u(z)$ for every
$z \in B(z_0, r)$. -/
theorem ge_on_caloricBowl_of_isSupercaloricOn {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (hu_lsc : LowerSemicontinuousOn u (closure (caloricBowl z₀ r)))
    (hu_hat : IsSupercaloricOn u (caloricBowlHat z₀ r))
    (m : ℝ) (hbdry : ∀ z ∈ caloricNormalBoundary z₀ r, m ≤ u z) :
    ∀ z ∈ caloricBowl z₀ r, m ≤ u z :=
  fun z hz ↦ ge_on_closure_caloricBowl_of_isSupercaloricOn hN hr hu_lsc hu_hat m hbdry z
    (subset_closure hz)

end Papers.arxiv_2106_10475

end
