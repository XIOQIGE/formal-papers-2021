module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.CornerCompatibility
public import Papers.arxiv_2111_04583.ExternalPotential
public import Papers.arxiv_2111_04583.MomentBoundsAndErrata
public import Papers.arxiv_2111_04583.ReflectedFieldBounds

import Mathlib.Analysis.Calculus.MeanValue

/-!
# External Field Bounds, Initial-Data Regularity, and Boundary-Vanishing Bootstrap

This module establishes the foundational $C^1$ regularity and uniform a priori bounds needed for
the derivative estimates and local-in-time existence theory of Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms:

1. **External magnetic field $C^1$ bounds**: `contDiffOn_externalMagField` and
   `exists_rect_c0_c1_bounds`.
2. **Smooth extension of compactly supported initial data**: `contDiff_f0_of_Ioo` and
   `exists_global_c0_c1_bounds_of_initialSupport`.
3. **Uniform-horizon continuity bootstrap**: `exists_uniform_horizon_field_bounds` and
   `ibvp_hbdry_and_field_bounds`, deducing $\partial\Omega$ vanishing, exponential field bounds,
   uniform spatial collar confinement, and uniform momentum-support radius for any sub-horizon
   classical IBVP solution on $[0, T'] \subseteq [0, T]$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. External magnetic field $C^1$ regularity and rectangle bounds -/

/-- The external magnetic field
$B_{\mathrm{ext}}(t, r) = \frac{1}{r} \partial_r(r \psi_{\mathrm{ext}})$
is $C^1$ on $[0, T] \times [r_1, r_2]$ whenever $\psi_{\mathrm{ext}}$ is $C^2$ on
$[0, \infty) \times [r_1, r_2]$. -/
theorem contDiffOn_externalMagField {r₁ r₂ T : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    {ψext : ℝ → ℝ → ℝ}
    (hψext : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂)) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ externalMagField r₁ r₂ ψext q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
  have hψ_T : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hψext.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩
  have hH_c2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.2 * ψext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    contDiffOn_snd.mul hψ_T
  have hUS : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hr)
  have hd_c1 : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ s * ψext q.1 s) (Icc r₁ r₂) q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
    have hf1 : ContDiffOn ℝ 1 (fderivWithin ℝ (fun q : ℝ × ℝ ↦ q.2 * ψext q.1 q.2)
        (Icc 0 T ×ˢ Icc r₁ r₂)) (Icc 0 T ×ˢ Icc r₁ r₂) :=
      hH_c2.fderivWithin hUS le_rfl
    have heq : EqOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ s * ψext q.1 s) (Icc r₁ r₂) q.2)
        (fun q : ℝ × ℝ ↦ fderivWithin ℝ (fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2)
          (Icc 0 T ×ˢ Icc r₁ r₂) q (0, 1)) (Icc 0 T ×ˢ Icc r₁ r₂) := fun q hq ↦ by
      have hin : HasDerivWithinAt (fun s : ℝ ↦ (q.1, s)) (0, 1) (Icc r₁ r₂) q.2 :=
        (hasDerivWithinAt_const q.2 (Icc r₁ r₂) q.1).prodMk (hasDerivWithinAt_id q.2 (Icc r₁ r₂))
      have hmaps : MapsTo (fun s : ℝ ↦ (q.1, s)) (Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
        fun s hs ↦ ⟨hq.1, hs⟩
      have hcomp : HasDerivWithinAt
          ((fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2) ∘ fun s : ℝ ↦ (q.1, s))
          (fderivWithin ℝ (fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2)
            (Icc 0 T ×ˢ Icc r₁ r₂) q (0, 1)) (Icc r₁ r₂) q.2 :=
        ((hH_c2.differentiableOn (by simp) q hq).hasFDerivWithinAt).comp_hasDerivWithinAt
          q.2 hin hmaps
      exact hcomp.derivWithin (uniqueDiffOn_Icc hr q.2 hq.2)
    exact (hf1.clm_apply contDiffOn_const).congr heq
  have hinv_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ 1 / q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    contDiffOn_const.div contDiffOn_snd fun q hq ↦ (hr₁.trans_le hq.2.1).ne'
  exact (hinv_c1.mul hd_c1).congr fun q _ ↦ externalMagField_apply r₁ r₂ ψext q.1 q.2

/-- Uniform $C^0$ and $C^1$ bounds on $[0, T] \times [r_1, r_2]$ for any $C^1$ function $g$. -/
theorem exists_rect_c0_c1_bounds {r₁ r₂ T : ℝ} (hr : r₁ < r₂) (hT : 0 < T) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |g t r| ≤ M) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        |derivWithin (fun τ ↦ g τ r) (Icc 0 T) t| ≤ L ∧
        |derivWithin (fun s ↦ g t s) (Icc r₁ r₂) r| ≤ L) := by
  have hQ_cp : IsCompact (Icc 0 T ×ˢ Icc r₁ r₂) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hQ_cp.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨hgt_c, hgr_c, _, _⟩ := partials_of_contDiffOn_rect hT hr hg
  obtain ⟨Lt, hLt⟩ := hQ_cp.exists_bound_of_continuousOn hgt_c
  obtain ⟨Lr, hLr⟩ := hQ_cp.exists_bound_of_continuousOn hgr_c
  refine ⟨max M₀ 0, max (max Lt Lr) 0, le_max_right _ _, le_max_right _ _,
    fun t ht r hr_m ↦ (Real.norm_eq_abs _ ▸ hM₀ (t, r) ⟨ht, hr_m⟩).trans (le_max_left _ _),
    fun t ht r hr_m ↦ ⟨
      (Real.norm_eq_abs _ ▸ hLt (t, r) ⟨ht, hr_m⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _)),
      (Real.norm_eq_abs _ ▸ hLr (t, r) ⟨ht, hr_m⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

/-! ### 2. Global $C^1$ extension and bounds for compactly supported initial plasma data -/

/-- Any initial distribution $f^0$ satisfying `HasInitialSupport r₁ r₂ δ₀ M₀ f₀` ($0 < \delta_0 <
(r_2 - r_1)/2$) that is $C^1$ on $(r_1, r_2) \times \mathbb{R}^2$ is globally $C^1$ on
$\mathbb{R} \times \mathbb{R}^2$. -/
theorem contDiff_f0_of_Ioo {r₁ r₂ δ₀ M₀ : ℝ} (hδ₀ : 0 < δ₀) (_hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    {f₀ : ℝ → Vec2 → ℝ} (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀ : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) (Ioo r₁ r₂ ×ˢ univ)) :
    ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨r, p⟩
  rcases lt_or_ge r (r₁ + δ₀) with hlt1 | hge1
  · have hopen : IsOpen (Iio (r₁ + δ₀) ×ˢ (univ : Set Vec2)) := isOpen_Iio.prod isOpen_univ
    have hev : (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) =ᶠ[𝓝 (r, p)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds ⟨hlt1, mem_univ _⟩] with z hz
      by_contra hne
      linarith [(hsupp₀ z.1 z.2 hne).1.1, mem_Iio.mp hz.1]
    exact ((contDiff_const (c := (0 : ℝ))).contDiffAt).congr_of_eventuallyEq hev
  · rcases lt_or_ge (r₂ - δ₀) r with hgt2 | hle2
    · have hopen : IsOpen (Ioi (r₂ - δ₀) ×ˢ (univ : Set Vec2)) := isOpen_Ioi.prod isOpen_univ
      have hev : (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) =ᶠ[𝓝 (r, p)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ⟨hgt2, mem_univ _⟩] with z hz
        by_contra hne
        linarith [(hsupp₀ z.1 z.2 hne).1.2, mem_Ioi.mp hz.1]
      exact ((contDiff_const (c := (0 : ℝ))).contDiffAt).congr_of_eventuallyEq hev
    · have hopen : IsOpen (Ioo r₁ r₂ ×ˢ (univ : Set Vec2)) := isOpen_Ioo.prod isOpen_univ
      have hr_oo : (r, p) ∈ Ioo r₁ r₂ ×ˢ (univ : Set Vec2) :=
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
      exact hf₀.contDiffAt (hopen.mem_nhds hr_oo)

/-- Global $L^\infty$ and global $C^1$ / Lipschitz bounds on $\mathbb{R} \times \mathbb{R}^2$ for
a $C^1$ initial distribution satisfying `HasInitialSupport`. -/
theorem exists_global_c0_c1_bounds_of_initialSupport {r₁ r₂ δ₀ M₀ : ℝ}
    (_hδ₀_lt : δ₀ < (r₂ - r₁) / 2) (_hM₀ : 0 ≤ M₀) {f₀ : ℝ → Vec2 → ℝ}
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀ : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2)) :
    ∃ M_f L_f : ℝ, 0 ≤ M_f ∧ 0 ≤ L_f ∧
      (∀ r p, |f₀ r p| ≤ M_f) ∧
      (∀ z : ℝ × Vec2, ‖fderiv ℝ (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) z‖ ≤ L_f) ∧
      (∀ z₁ z₂ : ℝ × Vec2, |f₀ z₁.1 z₁.2 - f₀ z₂.1 z₂.2| ≤ L_f * ‖z₁ - z₂‖) := by
  let K : Set (ℝ × Vec2) := Icc (r₁ + δ₀) (r₂ - δ₀) ×ˢ closedBall (0 : Vec2) M₀
  have hK_cp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 M₀)
  have hK_cl : IsClosed K := isClosed_Icc.prod isClosed_closedBall
  have hsupp_K : ∀ z : ℝ × Vec2, z ∉ K → f₀ z.1 z.2 = 0 := fun z hz ↦ by
    by_contra hne
    have hs := hsupp₀ z.1 z.2 hne
    exact hz ⟨hs.1, mem_closedBall_zero_iff.mpr hs.2⟩
  have hfd_K : ∀ z : ℝ × Vec2, z ∉ K →
      fderiv ℝ (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) z = 0 := fun z hz ↦ by
    have hev : (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (hK_cl.isOpen_compl.mem_nhds hz) hsupp_K
    rw [hev.fderiv_eq, fderiv_const_apply]
  obtain ⟨M₀', hM₀'⟩ := hK_cp.exists_bound_of_continuousOn hf₀.continuous.continuousOn
  obtain ⟨L₀', hL₀'⟩ := hK_cp.exists_bound_of_continuousOn
    (hf₀.continuous_fderiv one_ne_zero).continuousOn
  let M_f : ℝ := max M₀' 0
  let L_f : ℝ := max L₀' 0
  have hMf_nn : 0 ≤ M_f := le_max_right _ _
  have hLf_nn : 0 ≤ L_f := le_max_right _ _
  have hbd0 : ∀ r p, |f₀ r p| ≤ M_f := fun r p ↦ by
    by_cases hmem : (r, p) ∈ K
    · exact (Real.norm_eq_abs _ ▸ hM₀' (r, p) hmem).trans (le_max_left _ _)
    · rw [hsupp_K (r, p) hmem, abs_zero]; exact hMf_nn
  have hbd1 : ∀ z : ℝ × Vec2, ‖fderiv ℝ (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) z‖ ≤ L_f := fun z ↦ by
    by_cases hmem : z ∈ K
    · exact (hL₀' z hmem).trans (le_max_left _ _)
    · rw [hfd_K z hmem, norm_zero]; exact hLf_nn
  have hlip : ∀ z₁ z₂ : ℝ × Vec2, |f₀ z₁.1 z₁.2 - f₀ z₂.1 z₂.2| ≤ L_f * ‖z₁ - z₂‖ :=
    fun z₁ z₂ ↦ by
      simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hf₀.differentiable one_ne_zero z) (fun z _ ↦ hbd1 z)
        (mem_univ z₂) (mem_univ z₁)
  exact ⟨M_f, L_f, hMf_nn, hLf_nn, hbd0, hbd1, hlip⟩

/-! ### 3. Boundary vanishing, uniform a priori bounds, and radial collar on $[0, T']$ -/

private lemma ibvp_restrict_prefix {r₁ r₂ T' s lam : ℝ} (hr : r₁ < r₂)
    (hs_pos : 0 < s) (hs_le : s ≤ T')
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B) :
    IsVlasovMaxwellIBVPOn r₁ r₂ s lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B := by
  have hT' : 0 < T' := hs_pos.trans_le hs_le
  have hsub : Icc 0 s ⊆ Icc 0 T' := Icc_subset_Icc_right hs_le
  have hprod : Icc 0 s ×ˢ Icc r₁ r₂ ⊆ Icc 0 T' ×ˢ Icc r₁ r₂ := Set.prod_mono hsub Subset.rfl
  have hprod3 : Icc 0 s ×ˢ Icc r₁ r₂ ×ˢ (univ : Set Vec2) ⊆
      Icc 0 T' ×ˢ Icc r₁ r₂ ×ˢ (univ : Set Vec2) := Set.prod_mono hsub Subset.rfl
  have hdt_eq : ∀ {g : ℝ → ℝ → ℝ},
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T' ×ˢ Icc r₁ r₂) →
      ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun u ↦ g u r) (Icc 0 s) τ = derivWithin (fun u ↦ g u r) (Icc 0 T') τ :=
    fun hg τ hτ r hr_m ↦ by
      have hd := hasDerivWithinAt_fst_of_contDiffOn_prod hT' hr hg (hsub hτ) hr_m
      exact (hd.mono hsub).derivWithin (uniqueDiffOn_Icc hs_pos τ hτ)
  obtain ⟨hv, hm, hf0, hE0, hB0, hlam, hEb, hbc⟩ := isVlasovMaxwellIBVPOn_iff.mp hibvp
  obtain ⟨hf_c1, hv_eq⟩ := isVlasovSolutionOn_def r₁ r₂ T' Bext f Er Eθ B ▸ hv
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, hG, hAr, hAθ, hFar⟩ :=
    isMaxwellSolutionOn_def r₁ r₂ T' f Er Eθ B ▸ hm
  refine ⟨⟨hf_c1.mono hprod3, fun t ht r hr_m p ↦ ?_⟩,
    ⟨hEr_c1.mono hprod, hEθ_c1.mono hprod, hB_c1.mono hprod,
      fun t ht r hr_m ↦ hG t (hsub ht) r hr_m,
      fun t ht r hr_m ↦ by rw [hdt_eq hEr_c1 t ht r hr_m]; exact hAr t (hsub ht) r hr_m,
      fun t ht r hr_m ↦ by rw [hdt_eq hEθ_c1 t ht r hr_m]; exact hAθ t (hsub ht) r hr_m,
      fun t ht r hr_m ↦ by rw [hdt_eq hB_c1 t ht r hr_m]; exact hFar t (hsub ht) r hr_m⟩,
    hf0, hE0, hB0, hlam, fun t ht ↦ hEb t (hsub ht), fun t ht p ↦ hbc t (hsub ht) p⟩
  have htT' : t ∈ Icc 0 T' := hsub ht
  have hslice : ContDiffOn ℝ 1 (fun u ↦ f u r p) (Icc 0 T') :=
    hf_c1.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk contDiffOn_const))
      fun u hu ↦ ⟨hu, hr_m, mem_univ _⟩
  have hd_f := (hslice.differentiableOn one_ne_zero t htT').hasDerivWithinAt
  have hdt_f : derivWithin (fun u ↦ f u r p) (Icc 0 s) t =
      derivWithin (fun u ↦ f u r p) (Icc 0 T') t := by
    rw [← hd_f.derivWithin (uniqueDiffOn_Icc hT' t htT')]
    exact (hd_f.mono hsub).derivWithin (uniqueDiffOn_Icc hs_pos t ht)
  rw [hdt_f]
  exact hv_eq t htT' r hr_m p

/-- Uniform-in-subhorizon $L^\infty$ electromagnetic bound, momentum-support radius, and
interior radial collar margin over $s \in [0, T]$. -/
theorem exists_uniform_horizon_field_bounds {r₁ r₂ δ δ₀ M₀ T : ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (lam : ℝ) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ) (ψbase : ℝ → ℝ)
    (hEb_cont : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T) ∧
      ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T))
    (hψbase : IsBasePotential r₁ r₂ δ ψbase) :
    ∃ (η_T M_EB_max Rp_max : ℝ),
      0 < η_T ∧ r₁ + δ + η_T < r₂ - δ - η_T ∧ 0 ≤ M_EB_max ∧ 0 ≤ Rp_max ∧
      ∀ s ∈ Icc 0 T,
        1 / r₁ ≤ fieldGrowthRate r₁ r₂ Eb s ∧
        0 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s ∧
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
          Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) ≤ M_EB_max ∧
        M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
          Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) /
            fieldGrowthRate r₁ r₂ Eb s ≤ Rp_max ∧
        ∀ r ∈ Ioo (r₁ + δ) (r₂ - δ),
          |ψbase r| ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase
              (fieldGrowthRate r₁ r₂ Eb s) (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s) s →
            r ∈ Icc (r₁ + δ + η_T) (r₂ - δ - η_T) := by
  have hr : r₁ < r₂ := by linarith
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hIcc_ne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT.le⟩
  have hEb1_bdd := isCompact_Icc.bddAbove_image hEb_cont.1.abs
  have hEb2_bdd := isCompact_Icc.bddAbove_image hEb_cont.2.abs
  let M_eb : ℝ := boundarySupNorm r₁ r₂ Eb T
  let N_T : ℝ := (⌈T / (r₂ - r₁)⌉₊ : ℝ)
  let C_max : ℝ := (1 / r₁) * (1 + 4 * r₂ * N_T * M_eb)
  have hm_nn : 0 ≤ radialMassL1 r₁ r₂ f₀ := by
    rw [radialMassL1_apply]
    exact intervalIntegral.integral_nonneg hr.le fun r hr_m ↦
      MeasureTheory.integral_nonneg fun p ↦ mul_nonneg (hr₁.le.trans hr_m.1) (abs_nonneg _)
  have he_nn : 0 ≤ radialEnergyL1 r₁ r₂ f₀ := by
    rw [radialEnergyL1_apply]
    exact intervalIntegral.integral_nonneg hr.le fun r hr_m ↦
      MeasureTheory.integral_nonneg fun p ↦
        mul_nonneg (mul_nonneg (hr₁.le.trans hr_m.1) (MeasureTheory.lorentzFactor_pos p).le)
          (abs_nonneg _)
  have hEθ_nn : 0 ≤ supNormIcc Eθ₀ r₁ r₂ := supNormIcc_nonneg hr.le
  have hB_nn : 0 ≤ supNormIcc B₀ r₁ r₂ := supNormIcc_nonneg hr.le
  have hEr_nn : 0 ≤ radialFieldBound r₁ r₂ lam f₀ := by
    rw [radialFieldBound_apply]; positivity
  let Ct_max : ℝ := totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T
  have hCt_max_nn : 0 ≤ Ct_max := by
    dsimp only [Ct_max]
    rw [totalFieldAmp_apply, fieldGrowthAmp_apply]
    have hbn_T := boundarySupNorm_nonneg r₁ r₂ Eb hT.le
    positivity
  have hC_max_pos : 0 < C_max := by
    have hbn_T := boundarySupNorm_nonneg r₁ r₂ Eb hT.le
    dsimp only [C_max, M_eb, N_T]
    positivity
  let K_max : ℝ := confinementConstK r₁ r₂ M₀ (1 / r₁) Ct_max
  let Λ_max : ℝ := (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
    (K_max / r₁) * Real.exp (C_max * T)
  obtain ⟨η_T, hη_pos, hη_gap, hmargin⟩ :=
    exists_radial_margin_of_isBasePotential (hδ₀.trans hδ₀_lt) hψbase Λ_max
  let M_EB_max : ℝ := Ct_max * Real.exp (C_max * T)
  let Rp_max : ℝ := M₀ + 4 * M_EB_max * r₁
  refine ⟨η_T, M_EB_max, Rp_max, hη_pos, hη_gap,
    by dsimp only [M_EB_max]; positivity, by dsimp only [Rp_max, M_EB_max]; positivity,
    fun s hs ↦ ?_⟩
  have hbn_s_nn : 0 ≤ boundarySupNorm r₁ r₂ Eb s := boundarySupNorm_nonneg r₁ r₂ Eb hs.1
  have hbn_le : boundarySupNorm r₁ r₂ Eb s ≤ M_eb := max_le
    ((csSup_le_csSup hEb1_bdd ((nonempty_Icc.mpr hs.1).image _)
      (image_mono (Icc_subset_Icc_right hs.2))).trans (le_max_left _ _))
    ((csSup_le_csSup hEb2_bdd ((nonempty_Icc.mpr hs.1).image _)
      (image_mono (Icc_subset_Icc_right hs.2))).trans (le_max_right _ _))
  have hN_le : (⌈s / (r₂ - r₁)⌉₊ : ℝ) ≤ N_T := by
    dsimp only [N_T]
    exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right hs.2 (sub_pos.mpr hr).le)
  have hN_s_nn : (0 : ℝ) ≤ ⌈s / (r₂ - r₁)⌉₊ := Nat.cast_nonneg _
  have hC_ge : 1 / r₁ ≤ fieldGrowthRate r₁ r₂ Eb s := by
    rw [fieldGrowthRate_apply]
    have hnn : 0 ≤ 4 * r₂ * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb s := by positivity
    linarith [mul_nonneg (one_div_nonneg.mpr hr₁.le) hnn]
  have hC_pos : 0 < fieldGrowthRate r₁ r₂ Eb s := (one_div_pos.mpr hr₁).trans_le hC_ge
  have hC_le : fieldGrowthRate r₁ r₂ Eb s ≤ C_max := by
    rw [fieldGrowthRate_apply]; dsimp only [C_max]; gcongr
  have hCt_nn : 0 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s := by
    rw [totalFieldAmp_apply, fieldGrowthAmp_apply]; positivity
  have hCt_le : totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s ≤ Ct_max := by
    dsimp only [Ct_max]
    rw [totalFieldAmp_apply, totalFieldAmp_apply, fieldGrowthAmp_apply, fieldGrowthAmp_apply]
    gcongr
  have hexp_le : Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) ≤ Real.exp (C_max * T) :=
    Real.exp_le_exp.mpr (mul_le_mul hC_le hs.2 hs.1 hC_max_pos.le)
  have hEB_le : totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
      Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) ≤ M_EB_max :=
    mul_le_mul hCt_le hexp_le (Real.exp_pos _).le hCt_max_nn
  have hinvC_le : (fieldGrowthRate r₁ r₂ Eb s)⁻¹ ≤ r₁ := by
    have h := inv_anti₀ (one_div_pos.mpr hr₁) hC_ge
    rwa [one_div, inv_inv] at h
  have hRp_le : M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
      Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) / fieldGrowthRate r₁ r₂ Eb s ≤ Rp_max := by
    have hdiv : 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
        Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) / fieldGrowthRate r₁ r₂ Eb s ≤
        4 * M_EB_max * r₁ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (by linarith) hinvC_le (inv_nonneg.mpr hC_pos.le) (by positivity)
    dsimp only [Rp_max]; linarith
  have hK_le : confinementConstK r₁ r₂ M₀ (fieldGrowthRate r₁ r₂ Eb s)
      (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s) ≤ K_max := by
    have hrm_pos : 0 < medianRadius r₁ r₂ := by rw [medianRadius_apply]; linarith
    have h1 : 2 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s / fieldGrowthRate r₁ r₂ Eb s ≤
        2 * Ct_max / (1 / r₁) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_div, inv_inv]
      exact mul_le_mul (by linarith) hinvC_le (inv_nonneg.mpr hC_pos.le) (by positivity)
    have h2 : totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * medianRadius r₁ r₂ /
        fieldGrowthRate r₁ r₂ Eb s ≤ Ct_max * medianRadius r₁ r₂ / (1 / r₁) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_div, inv_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hCt_le hrm_pos.le) hinvC_le
        (inv_nonneg.mpr hC_pos.le) (by positivity)
    have h2r : 0 ≤ 2 * r₂ - r₁ := by linarith
    have hpos_f : 0 ≤ (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) :=
      mul_nonneg (by linarith) (sub_pos.mpr hr).le
    have hterm1 : (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s / 2) *
        (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) ≤
        (Ct_max / 2) * (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (by linarith) hpos_f
    have hterm2 := mul_le_mul_of_nonneg_left (add_le_add_right h1 M₀) h2r
    rw [confinementConstK_apply]; dsimp only [K_max]; rw [confinementConstK_apply]
    linarith
  have hK_s_nn : 0 ≤ confinementConstK r₁ r₂ M₀ (fieldGrowthRate r₁ r₂ Eb s)
      (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s) := by
    rw [confinementConstK_apply, medianRadius_apply]
    have : 0 ≤ 2 * r₂ - r₁ := by linarith
    have : 0 ≤ r₂ - r₁ := by linarith
    positivity
  have hthresh_le : confinementThreshold r₁ r₂ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb s)
      (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s) s ≤ Λ_max := by
    rw [confinementThreshold_apply]; dsimp only [Λ_max]
    have hp := mul_le_mul (div_le_div_of_nonneg_right hK_le hr₁.le) hexp_le
      (Real.exp_pos _).le (div_nonneg (hK_s_nn.trans hK_le) hr₁.le)
    linarith
  exact ⟨hC_ge, hCt_nn, hEB_le, hRp_le, fun r hr_oo hψ_le ↦
    hmargin r hr_oo (hψ_le.trans hthresh_le)⟩

/-- Continuity bootstrap on $[0, T'] \subseteq [0, T]$: any classical IBVP solution with
compactly supported nonnegative initial data $f^0 \ge 0$ satisfies zero boundary traces
$f(t, r_1, p) = f(t, r_2, p) = 0$, the exponential a priori field bounds, spatial confinement
inside $[r_1 + \delta + \eta_T, r_2 - \delta - \eta_T]$, and uniform bounds
$M_{EB,\max}, R_{p,\max}$ depending only on $T$ and initial/boundary data. -/
theorem ibvp_hbdry_and_field_bounds {r₁ r₂ δ δ₀ M₀ T T' lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hT' : 0 < T') (hT'_le : T' ≤ T) (hM₀ : 0 ≤ M₀)
    (hEb_cont : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T) ∧
      ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B) :
    ∃ η_T M_EB_max Rp_max : ℝ,
      0 < η_T ∧ r₁ + δ + η_T < r₂ - δ - η_T ∧ 0 ≤ M_EB_max ∧ 0 ≤ Rp_max ∧
      (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p) ∧
      (∀ t ∈ Icc 0 T', ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0) ∧
      (∀ s ∈ Icc 0 T', ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
        Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
          totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
        |B τ r| ≤
          totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ)) ∧
      (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
        |Er t r| ≤ M_EB_max ∧ |Eθ t r| ≤ M_EB_max ∧ |B t r| ≤ M_EB_max) ∧
      (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f t r p ≠ 0 →
        r ∈ Icc (r₁ + δ + η_T) (r₂ - δ - η_T) ∧ ‖p‖ ≤ Rp_max) := by
  have hr : r₁ < r₂ := by linarith
  obtain ⟨η_T, M_EB_max, Rp_max, hη_pos, hη_gap, hMEB_nn, hRpmax_nn, hunif⟩ :=
    exists_uniform_horizon_field_bounds hr₁ hδ hδ₀ hδ₀_lt hT hM₀ lam f₀ Eθ₀ B₀ Eb ψbase
      hEb_cont hψext.1
  have hnonneg : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p := fun t ht r hr_m p ↦
    vlasov_nonneg_of_nonneg hr₁ hr hψext.2.1 hibvp hf₀_nn ht hr_m p
  have hmax := hibvp.2.1
  obtain ⟨ME_loc, hME_nn, hE_loc⟩ : ∃ ME ≥ 0,
      ∀ q ∈ Icc 0 T' ×ˢ Icc r₁ r₂, Real.sqrt (Er q.1 q.2 ^ 2 + Eθ q.1 q.2 ^ 2) ≤ ME := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sqrt (Er q.1 q.2 ^ 2 + Eθ q.1 q.2 ^ 2))
        (Icc 0 T' ×ˢ Icc r₁ r₂) :=
      ((hmax.1.continuousOn.pow 2).add (hmax.2.1.continuousOn.pow 2)).sqrt
    obtain ⟨ME₀, hME₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    exact ⟨max ME₀ 0, le_max_right _ _, fun q hq ↦
      (Real.le_norm_self _).trans ((hME₀ q hq).trans (le_max_left _ _))⟩
  let Rp_loc : ℝ := M₀ + 2 * ME_loc * T'
  have hRp_loc_nn : 0 ≤ Rp_loc := by dsimp only [Rp_loc]; positivity
  have hsupp_loc : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp_loc < ‖p‖ → f t r p = 0 := by
    intro t ht r hr_m p hp_gt
    by_contra hf_ne
    obtain ⟨R, P, hchar, _, hPt, hconst⟩ :=
      exists_backward_characteristic_of_vlasov_ne_zero hr₁ hr hψext.2.1 hibvp ht hr_m hf_ne
    have hf0_ne : f₀ (R 0) (P 0) ≠ 0 := by
      have h0 := hconst 0 (left_mem_Icc.mpr ht.1)
      rw [hibvp.2.2.1 (R 0) (hchar 0 (left_mem_Icc.mpr ht.1)).1 (P 0)] at h0
      exact h0 ▸ hf_ne
    have hP0_le : ‖P 0‖ ≤ M₀ := (hsupp₀ (R 0) (P 0) hf0_ne).2
    have hnorm_P_sq : ∀ τ ∈ Icc 0 t,
        ‖P τ‖ ^ 2 - ‖P 0‖ ^ 2 ≤ 2 * ME_loc * (∫ u in (0 : ℝ)..τ, ‖P u‖) := by
      intro τ hτ
      have hcont_g : ContinuousOn (fun u ↦ 2 * (P u 0 * Er u (R u) + P u 1 * Eθ u (R u)))
          (Icc 0 t) := by
        have hP0_c : ContinuousOn (fun u ↦ P u 0) (Icc 0 t) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
            hchar.continuousOn_P
        have hP1_c : ContinuousOn (fun u ↦ P u 1) (Icc 0 t) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
            hchar.continuousOn_P
        have hErR_c : ContinuousOn (fun u ↦ Er u (R u)) (Icc 0 t) :=
          hmax.1.continuousOn.comp (continuousOn_id.prodMk hchar.continuousOn_R)
            fun u hu ↦ ⟨⟨hu.1, hu.2.trans ht.2⟩, (hchar u hu).1⟩
        have hEθR_c : ContinuousOn (fun u ↦ Eθ u (R u)) (Icc 0 t) :=
          hmax.2.1.continuousOn.comp (continuousOn_id.prodMk hchar.continuousOn_R)
            fun u hu ↦ ⟨⟨hu.1, hu.2.trans ht.2⟩, (hchar u hu).1⟩
        exact continuousOn_const.mul ((hP0_c.mul hErR_c).add (hP1_c.mul hEθR_c))
      have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hτ.1
        (fun u hu ↦ (hasDerivWithinAt_norm_momentum_sq hchar ⟨hu.1, hu.2.trans hτ.2⟩).mono
          (Icc_subset_Icc_right hτ.2))
        (hcont_g.mono (Icc_subset_Icc_right hτ.2))
      have hint_lhs : IntervalIntegrable (fun u ↦ 2 * (P u 0 * Er u (R u) + P u 1 * Eθ u (R u)))
          volume 0 τ :=
        (hcont_g.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
      have hint_rhs : IntervalIntegrable (fun u ↦ (2 * ME_loc) * ‖P u‖) volume 0 τ :=
        ((continuousOn_const.mul (continuous_norm.comp_continuousOn hchar.continuousOn_P)).mono
          (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
      have hmono := intervalIntegral.integral_mono_on hτ.1 hint_lhs hint_rhs fun u hu ↦ by
        have hu_t : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans hτ.2⟩
        have hcs := real_inner_le_norm (P u) (vec2 (Er u (R u)) (Eθ u (R u)))
        rw [inner_vec2_eq, vec2_zero_apply, vec2_one_apply, norm_vec2] at hcs
        have hE := hE_loc (u, R u) ⟨⟨hu_t.1, hu_t.2.trans ht.2⟩, (hchar u hu_t).1⟩
        have hmul : ‖P u‖ * Real.sqrt (Er u (R u) ^ 2 + Eθ u (R u) ^ 2) ≤ ‖P u‖ * ME_loc :=
          mul_le_mul_of_nonneg_left hE (norm_nonneg (P u))
        change 2 * (P u 0 * Er u (R u) + P u 1 * Eθ u (R u)) ≤ 2 * ME_loc * ‖P u‖
        linarith
      have hmul_c : (∫ u in (0 : ℝ)..τ, (2 * ME_loc) * ‖P u‖) =
          (2 * ME_loc) * ∫ u in (0 : ℝ)..τ, ‖P u‖ :=
        intervalIntegral.integral_const_mul (2 * ME_loc) _
      linarith [hmono, hmul_c, hint]
    have hP_cont : ContinuousOn (fun u ↦ ‖P u‖) (Icc 0 t) :=
      continuous_norm.comp_continuousOn hchar.continuousOn_P
    obtain ⟨τm, hτm, hmax_P⟩ := isCompact_Icc.exists_isMaxOn ⟨t, right_mem_Icc.mpr ht.1⟩ hP_cont
    let MP : ℝ := ‖P τm‖
    have hsq := hnorm_P_sq τm hτm
    have hint_bd : (∫ u in (0 : ℝ)..τm, ‖P u‖) ≤ MP * T' := by
      have h1 := intervalIntegral.integral_mono_on hτm.1
        ((hP_cont.mono (Icc_subset_Icc_right hτm.2)).intervalIntegrable_of_Icc hτm.1)
        (intervalIntegrable_const (μ := volume))
        fun u hu ↦ hmax_P ⟨hu.1, hu.2.trans hτm.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      have hτm_le : τm ≤ T' := hτm.2.trans ht.2
      nlinarith [norm_nonneg (P τm)]
    have hquad : MP ^ 2 ≤ ‖P 0‖ ^ 2 + 2 * ME_loc * T' * MP := by nlinarith
    have hMP_le : MP ≤ ‖P 0‖ + 2 * ME_loc * T' := by
      by_cases hle0 : MP ≤ ‖P 0‖
      · have : 0 ≤ 2 * ME_loc * T' := by positivity
        linarith
      · push Not at hle0
        have hMP_pos : 0 < MP := (norm_nonneg _).trans_lt hle0
        have hq : MP * MP ≤ (‖P 0‖ + 2 * ME_loc * T') * MP := by
          have h1 : ‖P 0‖ * ‖P 0‖ ≤ ‖P 0‖ * MP := mul_le_mul_of_nonneg_left hle0.le (norm_nonneg _)
          nlinarith
        exact le_of_mul_le_mul_right hq hMP_pos
    have hPt_le : ‖p‖ ≤ Rp_loc := by
      have h1 : ‖P t‖ ≤ MP := hmax_P (right_mem_Icc.mpr ht.1)
      rw [hPt] at h1; dsimp only [Rp_loc]; linarith
    linarith
  let G : Set ℝ := {s ∈ Icc 0 T' | ∀ τ ∈ Icc 0 s, ∀ p : Vec2, f τ r₁ p = 0 ∧ f τ r₂ p = 0}
  have h0_G : 0 ∈ G := ⟨left_mem_Icc.mpr hT'.le, fun τ hτ p ↦ by
    obtain rfl : τ = 0 := le_antisymm hτ.2 hτ.1
    rw [hibvp.2.2.1 r₁ (left_mem_Icc.mpr hr.le) p, hibvp.2.2.1 r₂ (right_mem_Icc.mpr hr.le) p]
    refine ⟨?_, ?_⟩ <;> by_contra hne
    · linarith [(hsupp₀ r₁ p hne).1.1]
    · linarith [(hsupp₀ r₂ p hne).1.2]⟩
  have hG_bdd : BddAbove G := ⟨T', fun _ hs ↦ hs.1.2⟩
  let sStar : ℝ := sSup G
  have hsStar_Icc : sStar ∈ Icc 0 T' := ⟨le_csSup hG_bdd h0_G, csSup_le ⟨0, h0_G⟩ fun _ hs ↦ hs.1.2⟩
  have hIco_sStar : ∀ τ ∈ Ico 0 sStar, ∀ p : Vec2, f τ r₁ p = 0 ∧ f τ r₂ p = 0 :=
    fun τ hτ p ↦ by
      obtain ⟨s, hsG, hlt⟩ := (lt_csSup_iff hG_bdd ⟨0, h0_G⟩).mp hτ.2
      exact hsG.2 τ ⟨hτ.1, hlt.le⟩ p
  have hsStar_in_G : sStar ∈ G := by
    rcases eq_or_lt_of_le hsStar_Icc.1 with h0 | hsStar_pos
    · exact h0 ▸ h0_G
    · refine ⟨hsStar_Icc, fun τ hτ p ↦ ?_⟩
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · have hIcc_lt : Icc 0 T' ∈ 𝓝[<] sStar := Filter.mem_of_superset (Icc_mem_nhdsLT hsStar_pos)
          fun _ hu ↦ ⟨hu.1, hu.2.trans hsStar_Icc.2⟩
        have hf_c := hibvp.1.1.continuousOn
        have htend : ∀ r ∈ Icc r₁ r₂, Tendsto (fun u ↦ f u r p) (𝓝[<] sStar) (𝓝 (f sStar r p)) :=
          fun r hr_m ↦ ((hf_c.comp (continuousOn_id.prodMk (continuousOn_const.prodMk
            continuousOn_const)) fun u hu ↦ ⟨hu, hr_m, mem_univ _⟩) sStar
            hsStar_Icc).mono_of_mem_nhdsWithin hIcc_lt
        exact ⟨tendsto_nhds_unique (htend r₁ (left_mem_Icc.mpr hr.le))
            (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ico_mem_nhdsLT hsStar_pos)
              fun u hu ↦ (hIco_sStar u hu p).1.symm)),
          tendsto_nhds_unique (htend r₂ (right_mem_Icc.mpr hr.le))
            (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ico_mem_nhdsLT hsStar_pos)
              fun u hu ↦ (hIco_sStar u hu p).2.symm))⟩
      · exact hIco_sStar τ ⟨hτ.1, hlt⟩ p
  have hsStar_eq : sStar = T' := by
    by_contra hne
    have hlt_T' : sStar < T' := lt_of_le_of_ne hsStar_Icc.2 hne
    let s₁ : ℝ := min T' (sStar + δ / 2)
    have hs₁_gt : sStar < s₁ := lt_min hlt_T' (by linarith)
    have hs₁_T' : s₁ ≤ T' := min_le_left _ _
    have hs₁_in_G : s₁ ∈ G := by
      refine ⟨⟨hsStar_Icc.1.trans hs₁_gt.le, hs₁_T'⟩, fun τ hτ p ↦ ?_⟩
      rcases le_or_gt τ sStar with hle | hgt
      · exact hsStar_in_G.2 τ ⟨hτ.1, hle⟩ p
      · have hno_bdry : ∀ r ∈ ({r₁, r₂} : Set ℝ), f τ r p = 0 := by
          intro r hr_eq
          have hr_m : r ∈ Icc r₁ r₂ := by
            rcases hr_eq with rfl | rfl
            · exact left_mem_Icc.mpr hr.le
            · exact right_mem_Icc.mpr hr.le
          by_contra hf_ne
          have hτT' : τ ∈ Icc 0 T' := ⟨hτ.1, hτ.2.trans hs₁_T'⟩
          obtain ⟨R, P, hchar, hRt, _, hconst⟩ :=
            exists_backward_characteristic_of_vlasov_ne_zero hr₁ hr hψext.2.1 hibvp hτT' hr_m hf_ne
          have hsStar_le_τ : sStar ≤ τ := hgt.le
          have hmvt : |R τ - R sStar| ≤ τ - sStar := by
            have hsub_st : Icc sStar τ ⊆ Icc 0 τ := fun u hu ↦ ⟨hsStar_Icc.1.trans hu.1, hu.2⟩
            have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := R)
              (s := Icc sStar τ) (C := 1)
              (fun u hu ↦ (hchar u (hsub_st hu)).2.1.mono hsub_st)
              (fun u _ ↦ by rw [Real.norm_eq_abs]; exact abs_relVelR_le_one (P u))
              (convex_Icc sStar τ) (left_mem_Icc.mpr hsStar_le_τ) (right_mem_Icc.mpr hsStar_le_τ)
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsStar_le_τ),
              one_mul] at hb
            exact hb
          have hgap : τ - sStar ≤ δ / 2 := by linarith [hτ.2, min_le_right T' (sStar + δ / 2)]
          have hR_in_δ : R sStar ∈ Ioo (r₁ + δ) (r₂ - δ) := by
            rcases eq_or_lt_of_le hsStar_Icc.1 with h0eq | hsStar_pos
            · have hf0_ne : f₀ (R sStar) (P sStar) ≠ 0 := by
                have h0 := hconst 0 (left_mem_Icc.mpr hτ.1)
                rw [hibvp.2.2.1 (R 0) (hchar 0 (left_mem_Icc.mpr hτ.1)).1 (P 0)] at h0
                rw [← h0eq]
                exact h0 ▸ hf_ne
              have hs0 := (hsupp₀ (R sStar) (P sStar) hf0_ne).1
              exact ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
            · have hib_s := ibvp_restrict_prefix hr hsStar_pos hsStar_Icc.2 hibvp
              have hEB_s := norm_electric_and_mag_le_totalFieldAmp hr₁ hr hsStar_pos hib_s
                (fun u hu y hy q ↦ hnonneg u ⟨hu.1, hu.2.trans hsStar_Icc.2⟩ y hy q)
                ⟨Rp_loc, hRp_loc_nn, fun u hu y hy q ↦
                  hsupp_loc u ⟨hu.1, hu.2.trans hsStar_Icc.2⟩ y hy q⟩
                (fun u hu q ↦ hsStar_in_G.2 u hu q)
              have hconf_s := (confined_support_of_ibvp hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB_s hψext hib_s
                hsupp₀ (right_mem_Icc.mpr hsStar_pos.le)).1
              have hRs_mem := (hchar sStar ⟨hsStar_Icc.1, hsStar_le_τ⟩).1
              have hRs_pos : 0 < R sStar := hr₁.trans_le hRs_mem.1
              have hf_s_ne : f sStar (R sStar) (P sStar) ≠ 0 :=
                (hconst sStar ⟨hsStar_Icc.1, hsStar_le_τ⟩) ▸ hf_ne
              have hx_sp : (R sStar • radialUnit 0) ∈ spatialSupport r₁ r₂ f sStar := by
                rw [mem_spatialSupport_iff, mem_annulus_iff, norm_smul, norm_radialUnit, mul_one,
                  Real.norm_of_nonneg hRs_pos.le]
                have hno_eq : R sStar ≠ r₁ ∧ R sStar ≠ r₂ := by
                  constructor <;> intro heq
                  · exact hf_s_ne (heq ▸ (hsStar_in_G.2 sStar
                      (right_mem_Icc.mpr hsStar_pos.le) (P sStar)).1)
                  · exact hf_s_ne (heq ▸ (hsStar_in_G.2 sStar
                      (right_mem_Icc.mpr hsStar_pos.le) (P sStar)).2)
                exact ⟨⟨lt_of_le_of_ne hRs_mem.1 (Ne.symm hno_eq.1),
                  lt_of_le_of_ne hRs_mem.2 hno_eq.2⟩, P sStar, hf_s_ne⟩
              have hc := hconf_s hx_sp
              rw [mem_confinementRegion_iff, norm_smul, norm_radialUnit, mul_one,
                Real.norm_of_nonneg hRs_pos.le] at hc
              exact hc.2.1
          rw [hRt] at hmvt
          have hab := abs_le.mp hmvt
          rcases hr_eq with rfl | rfl
          · linarith [hR_in_δ.1, hab.1]
          · linarith [hR_in_δ.2, hab.2]
        exact ⟨hno_bdry r₁ (Or.inl rfl), hno_bdry r₂ (Or.inr rfl)⟩
    exact not_lt_of_ge (le_csSup hG_bdd hs₁_in_G) hs₁_gt
  have hbdry : ∀ t ∈ Icc 0 T', ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0 :=
    (hsStar_eq ▸ hsStar_in_G).2
  have hEB := norm_electric_and_mag_le_totalFieldAmp hr₁ hr hT' hibvp hnonneg
    ⟨Rp_loc, hRp_loc_nn, hsupp_loc⟩ hbdry
  have hconf := fun (t : ℝ) (ht : t ∈ Icc 0 T') ↦
    confined_support_of_ibvp hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp hsupp₀ ht
  refine ⟨η_T, M_EB_max, Rp_max, hη_pos, hη_gap, hMEB_nn, hRpmax_nn,
    hnonneg, hbdry, hEB, fun t ht r hr_m ↦ ?_, fun t ht r hr_m p hf_ne ↦ ?_⟩
  · have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT'_le⟩
    obtain ⟨hE, hB⟩ := hEB t ht t (right_mem_Icc.mpr ht.1) r hr_m
    have hM := (hunif t htT).2.2.1
    have hle_Er : |Er t r| ≤ Real.sqrt (Er t r ^ 2 + Eθ t r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Eθ t r)])
    have hle_Eθ : |Eθ t r| ≤ Real.sqrt (Er t r ^ 2 + Eθ t r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Er t r)])
    exact ⟨hle_Er.trans (hE.trans hM), hle_Eθ.trans (hE.trans hM), hB.trans hM⟩
  · have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT'_le⟩
    have hno_bd : r ≠ r₁ ∧ r ≠ r₂ := ⟨fun heq ↦ hf_ne (heq ▸ (hbdry t ht p).1),
      fun heq ↦ hf_ne (heq ▸ (hbdry t ht p).2)⟩
    have hr_oo : r ∈ Ioo r₁ r₂ :=
      ⟨lt_of_le_of_ne hr_m.1 (Ne.symm hno_bd.1), lt_of_le_of_ne hr_m.2 hno_bd.2⟩
    have hx_sp : r • radialUnit 0 ∈ spatialSupport r₁ r₂ f t := by
      rw [mem_spatialSupport_iff, mem_annulus_iff, norm_smul, norm_radialUnit, mul_one,
        Real.norm_of_nonneg (hr₁.trans_le hr_m.1).le]
      exact ⟨hr_oo, p, hf_ne⟩
    have hc := (hconf t ht).1 hx_sp
    rw [mem_confinementRegion_iff, norm_smul, norm_radialUnit, mul_one,
      Real.norm_of_nonneg (hr₁.trans_le hr_m.1).le] at hc
    have hcol := (hunif t htT).2.2.2.2 r hc.2.1 hc.2.2
    have hM_rad := momentumSupportRadius_le hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp hsupp₀ ht
    have hp_mem : p ∈ momentumSupport r₁ r₂ f t := ⟨r, hr_m, hf_ne⟩
    have hbdd_M : BddAbove (norm '' momentumSupport r₁ r₂ f t) :=
      ⟨Rp_loc, by
        rintro _ ⟨q, ⟨y, hy, hq_ne⟩, rfl⟩; by_contra hgt
        exact hq_ne (hsupp_loc t ht y hy q (not_le.mp hgt))⟩
    have hp_le_M : ‖p‖ ≤ momentumSupportRadius r₁ r₂ f t := by
      rw [momentumSupportRadius_apply]; exact le_csSup hbdd_M ⟨p, hp_mem, rfl⟩
    exact ⟨hcol, (hp_le_M.trans hM_rad).trans (hunif t htT).2.2.2.1⟩

end Papers.arxiv_2111_04583
