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

public import Papers.arxiv_2111_04583.TimeGluing
public import Papers.arxiv_2111_04583.LocalExistence
public import Papers.arxiv_2111_04583.GlobalUniqueness
public import Papers.arxiv_2111_04583.VlasovDerivativeEstimates

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite-Horizon Continuation and Global Classical Solutions on $[0, \infty)$

This module iterates the uniform short-time Picard existence theorem across a uniform restart step
`T_step > 0` via the uniform $C^0$/$C^1$ a priori bounds and `ibvp_glue` to obtain classical $C^1$
non-negative solutions on arbitrary finite horizons $[0, T]$ (`exists_ibvp_on_horizon`), and glues
finite-horizon solutions via `ibvp_unique_on` to construct a global classical solution on
$[0, \infty)$ (`exists_global_vlasov_maxwell_solution`) for Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».exists_ibvp_on_horizon`:
  existence of a classical $C^1$ non-negative IBVP solution on any finite horizon $[0, T]$.
- `Papers.«arxiv-2111.04583».exists_global_vlasov_maxwell_solution`:
  existence of a global classical $C^1$ non-negative solution on $[0, \infty)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Restart regularity, support extension, and interior corner compatibility -/

private lemma derivWithin_shift_Icc {T t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 < s) (hsT : t₀ + s ≤ T)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T)) {τ : ℝ} (hτ : τ ∈ Icc 0 s) :
    derivWithin (fun u ↦ g (t₀ + u)) (Icc 0 s) τ = derivWithin g (Icc 0 T) (t₀ + τ) := by
  have _hT : 0 < T := by linarith
  have hτT : t₀ + τ ∈ Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hd := (hg.differentiableOn one_ne_zero (t₀ + τ) hτT).hasDerivWithinAt
  have hin : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Icc 0 s) τ := by
    simpa using (hasDerivWithinAt_id τ (Icc 0 s)).const_add t₀
  have hmap : MapsTo (fun u : ℝ ↦ t₀ + u) (Icc 0 s) (Icc 0 T) :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact ((hd.comp τ hin hmap).congr_deriv (mul_one _)).derivWithin
    (uniqueDiffOn_Icc hs τ hτ)

private lemma fderiv_norm_le_of_rect {r₁ r₂ t₀ δ_star Rp_max C_f : ℝ}
    (hδ_pos : 0 < δ_star) (hδ_lt : r₁ + δ_star < r₂ - δ_star) (hCf_nn : 0 ≤ C_f)
    {f : ℝ → ℝ → Vec2 → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 t₀ ×ˢ Icc r₁ r₂ ×ˢ univ))
    (ht₀_mem : t₀ ∈ Icc 0 t₀)
    (hsupp : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      f t₀ r p ≠ 0 → r ∈ Icc (r₁ + δ_star) (r₂ - δ_star) ∧ ‖p‖ ≤ Rp_max)
    (hC_f : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      |derivWithin (fun y ↦ f t₀ y p) (Icc r₁ r₂) r| ≤ C_f ∧
      ‖fderiv ℝ (fun q : Vec2 ↦ f t₀ r q) p‖ ≤ C_f) :
    let f_init : ℝ → Vec2 → ℝ := fun r p ↦ if r ∈ Icc r₁ r₂ then f t₀ r p else 0
    HasInitialSupport r₁ r₂ δ_star Rp_max f_init ∧
    ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f_init z.1 z.2) ∧
    (∀ z : ℝ × Vec2, ‖fderiv ℝ (fun w : ℝ × Vec2 ↦ f_init w.1 w.2) z‖ ≤ 2 * C_f) ∧
    (∀ z₁ z₂ : ℝ × Vec2, |f_init z₁.1 z₁.2 - f_init z₂.1 z₂.2| ≤ (2 * C_f) * ‖z₁ - z₂‖) := by
  intro f_init
  have hr : r₁ < r₂ := by linarith
  have hsupp_init : HasInitialSupport r₁ r₂ δ_star Rp_max f_init := by
    rw [hasInitialSupport_iff]
    intro r p hne
    dsimp only [f_init] at hne
    split_ifs at hne with hm
    · exact hsupp r hm p hne
    · exact False.elim (hne rfl)
  have hIoo : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f_init z.1 z.2) (Ioo r₁ r₂ ×ˢ univ) := by
    have hf_sl : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f t₀ z.1 z.2) (Ioo r₁ r₂ ×ˢ univ) :=
      hf_c1.comp (contDiffOn_const.prodMk (contDiffOn_fst.prodMk contDiffOn_snd))
        fun z hz ↦ ⟨ht₀_mem, Ioo_subset_Icc_self hz.1, mem_univ _⟩
    exact hf_sl.congr fun z hz ↦
      (ite_eq_left (Ioo_subset_Icc_self hz.1) : f_init z.1 z.2 = f t₀ z.1 z.2)
  have hf_init_c1 : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f_init z.1 z.2) :=
    contDiff_f0_of_Ioo hδ_pos (by linarith : δ_star < (r₂ - r₁) / 2) hsupp_init hIoo
  let F : ℝ × Vec2 → ℝ := fun w ↦ f_init w.1 w.2
  have hfd_bd : ∀ z : ℝ × Vec2, ‖fderiv ℝ F z‖ ≤ 2 * C_f := fun z ↦ by
    rcases lt_or_ge z.1 (r₁ + δ_star) with hlt1 | hge1
    · have hopen : IsOpen (Iio (r₁ + δ_star) ×ˢ (univ : Set Vec2)) :=
        isOpen_Iio.prod isOpen_univ
      have hev : F =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ⟨hlt1, mem_univ _⟩] with w hw
        by_contra hne
        linarith [(hasInitialSupport_iff.mp hsupp_init w.1 w.2 hne).1.1, mem_Iio.mp hw.1]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      positivity
    · rcases lt_or_ge (r₂ - δ_star) z.1 with hgt2 | hle2
      · have hopen : IsOpen (Ioi (r₂ - δ_star) ×ˢ (univ : Set Vec2)) :=
          isOpen_Ioi.prod isOpen_univ
        have hev : F =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds ⟨hgt2, mem_univ _⟩] with w hw
          by_contra hne
          linarith [(hasInitialSupport_iff.mp hsupp_init w.1 w.2 hne).1.2, mem_Ioi.mp hw.1]
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
        positivity
      · have hz_Icc : z.1 ∈ Icc r₁ r₂ := ⟨by linarith, by linarith⟩
        have hF_at : HasFDerivAt F (fderiv ℝ F z) z :=
          (hf_init_c1.differentiable one_ne_zero z).hasFDerivAt
        have hin_r : HasDerivAt (fun y : ℝ ↦ (y, z.2)) ((1 : ℝ), (0 : Vec2)) z.1 :=
          (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
        have hcomp_r : HasDerivWithinAt (fun y ↦ f t₀ y z.2) (fderiv ℝ F z (1, 0))
            (Icc r₁ r₂) z.1 := by
          have h : HasDerivWithinAt (F ∘ fun y ↦ (y, z.2))
              (fderiv ℝ F z (1, 0)) (Icc r₁ r₂) z.1 :=
            (hF_at.comp_hasDerivAt z.1 hin_r).hasDerivWithinAt
          change HasDerivWithinAt (fun y ↦ f_init y z.2) (fderiv ℝ F z (1, 0))
            (Icc r₁ r₂) z.1 at h
          exact h.congr
            (fun y hy ↦ (ite_eq_left hy : f_init y z.2 = f t₀ y z.2).symm)
            (ite_eq_left hz_Icc : f_init z.1 z.2 = f t₀ z.1 z.2).symm
        have hdr_eq : fderiv ℝ F z (1, 0) =
            derivWithin (fun y ↦ f t₀ y z.2) (Icc r₁ r₂) z.1 :=
          (hcomp_r.derivWithin (uniqueDiffOn_Icc hr z.1 hz_Icc)).symm
        have hdr_bd : |fderiv ℝ F z (1, 0)| ≤ C_f := hdr_eq ▸ (hC_f z.1 hz_Icc z.2).1
        let ι : Vec2 →L[ℝ] ℝ × Vec2 :=
          ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Vec2)
        have hin_p : HasFDerivAt (fun q : Vec2 ↦ (z.1, q)) ι z.2 :=
          (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
        have hcomp_p : HasFDerivAt (fun q : Vec2 ↦ f t₀ z.1 q)
            ((fderiv ℝ F z).comp ι) z.2 := by
          have h := hF_at.comp z.2 hin_p
          have hfun_p : (fun q : Vec2 ↦ f t₀ z.1 q) = F ∘ fun q : Vec2 ↦ (z.1, q) :=
            funext fun q ↦ (ite_eq_left hz_Icc : f_init z.1 q = f t₀ z.1 q).symm
          rwa [← hfun_p] at h
        have hdp_eq : fderiv ℝ (fun q : Vec2 ↦ f t₀ z.1 q) z.2 = (fderiv ℝ F z).comp ι :=
          hcomp_p.fderiv
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have hv_split : v = v.1 • ((1 : ℝ), (0 : Vec2)) + ((0 : ℝ), v.2) := by
          ext <;> simp
        have hv_eval : fderiv ℝ F z v =
            v.1 * fderiv ℝ F z (1, 0) + fderiv ℝ (fun q : Vec2 ↦ f t₀ z.1 q) z.2 v.2 := by
          nth_rw 1 [hv_split]
          rw [map_add, map_smul, smul_eq_mul, hdp_eq]
          rfl
        rw [Real.norm_eq_abs, hv_eval]
        have h1 : |v.1 * fderiv ℝ F z (1, 0)| ≤ C_f * ‖v‖ := by
          rw [abs_mul]
          calc |v.1| * |fderiv ℝ F z (1, 0)|
              ≤ ‖v‖ * C_f := mul_le_mul (norm_fst_le v) hdr_bd (abs_nonneg _) (norm_nonneg _)
            _ = C_f * ‖v‖ := mul_comm _ _
        have h2 : |fderiv ℝ (fun q : Vec2 ↦ f t₀ z.1 q) z.2 v.2| ≤ C_f * ‖v‖ := by
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ (fun q : Vec2 ↦ f t₀ z.1 q) z.2 v.2‖
              ≤ ‖fderiv ℝ (fun q : Vec2 ↦ f t₀ z.1 q) z.2‖ * ‖v.2‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ C_f * ‖v‖ :=
                mul_le_mul (hC_f z.1 hz_Icc z.2).2 (norm_snd_le v) (norm_nonneg _) hCf_nn
        linarith [abs_add_le (v.1 * fderiv ℝ F z (1, 0))
          (fderiv ℝ (fun q : Vec2 ↦ f t₀ z.1 q) z.2 v.2)]
  have hlip : ∀ z₁ z₂ : ℝ × Vec2, |f_init z₁.1 z₁.2 - f_init z₂.1 z₂.2| ≤ (2 * C_f) * ‖z₁ - z₂‖ :=
    fun z₁ z₂ ↦ by
      simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hf_init_c1.differentiable one_ne_zero z) (fun z _ ↦ hfd_bd z)
        (mem_univ z₂) (mem_univ z₁)
  exact ⟨hsupp_init, hf_init_c1, hfd_bd, hlip⟩

private lemma hasCornerCompatibility_at_time {r₁ r₂ t₀ lam : ℝ} (hr : r₁ < r₂) (ht₀ : 0 < t₀)
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f₁ : ℝ → ℝ → Vec2 → ℝ} {Er₁ Eθ₁ B₁ : ℝ → ℝ → ℝ}
    (hib₁ : IsVlasovMaxwellIBVPOn r₁ r₂ t₀ lam f₀ Eθ₀ B₀ Eb Bext f₁ Er₁ Eθ₁ B₁)
    (hbdry_t₀ : ∀ p : Vec2, f₁ t₀ r₁ p = 0 ∧ f₁ t₀ r₂ p = 0)
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Ici 0))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Ici 0)) :
    HasCornerCompatibility r₁ r₂ (Eθ₁ t₀) (B₁ t₀) (fun τ r ↦ Eb (t₀ + τ) r) := by
  have hr₁_m : r₁ ∈ Icc r₁ r₂ := left_mem_Icc.mpr hr.le
  have hr₂_m : r₂ ∈ Icc r₁ r₂ := right_mem_Icc.mpr hr.le
  have ht₀_m : t₀ ∈ Icc 0 t₀ := right_mem_Icc.mpr ht₀.le
  have hIci_nhds : Ici (0 : ℝ) ∈ 𝓝 t₀ := mem_of_superset (Ioi_mem_nhds ht₀) Ioi_subset_Ici_self
  have hdt_at : ∀ {r : ℝ}, r ∈ Icc r₁ r₂ →
      ContDiffOn ℝ 1 (fun τ ↦ Eb τ r) (Ici 0) →
      (∀ τ ∈ Icc 0 t₀, Eθ₁ τ r = Eb τ r) →
      (∀ p : Vec2, f₁ t₀ r p = 0) →
      derivWithin (fun τ ↦ Eb (t₀ + τ) r) (Ici 0) 0 =
        -derivWithin (B₁ t₀) (Icc r₁ r₂) r := fun {r} hr_m hEb_c hE_eq hf_zero ↦ by
    have hd_Eb : HasDerivAt (fun τ ↦ Eb τ r) (deriv (fun τ ↦ Eb τ r) t₀) t₀ :=
      ((hEb_c.differentiableOn one_ne_zero t₀ ht₀.le).differentiableAt hIci_nhds).hasDerivAt
    have hin : HasDerivWithinAt (fun τ : ℝ ↦ t₀ + τ) 1 (Ici 0) 0 := by
      simpa using (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_add t₀
    have hd_sh : HasDerivWithinAt (fun τ ↦ Eb (t₀ + τ) r)
        (deriv (fun τ ↦ Eb τ r) t₀) (Ici 0) 0 := by
      have hd_Eb0 : HasDerivAt (fun τ ↦ Eb τ r) (deriv (fun τ ↦ Eb τ r) t₀) (t₀ + 0) := by
        simpa only [add_zero] using hd_Eb
      exact (hd_Eb0.comp_hasDerivWithinAt (0 : ℝ) hin).congr_deriv (mul_one _)
    have h1 : derivWithin (fun τ ↦ Eb (t₀ + τ) r) (Ici 0) 0 =
        deriv (fun τ ↦ Eb τ r) t₀ :=
      hd_sh.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    have hd_Eθ : HasDerivWithinAt (fun τ ↦ Eθ₁ τ r)
        (deriv (fun τ ↦ Eb τ r) t₀) (Icc 0 t₀) t₀ :=
      ((hd_Eb.hasDerivWithinAt (s := Ici 0)).mono
        (fun τ (hτ : τ ∈ Icc 0 t₀) ↦ hτ.1)).congr hE_eq (hE_eq t₀ ht₀_m)
    have h2 : deriv (fun τ ↦ Eb τ r) t₀ =
        derivWithin (fun τ ↦ Eθ₁ τ r) (Icc 0 t₀) t₀ :=
      (hd_Eθ.derivWithin (uniqueDiffOn_Icc ht₀ t₀ ht₀_m)).symm
    have hAmp := hib₁.2.1.2.2.2.2.2.1 t₀ ht₀_m r hr_m
    have hj0 : angularCurrent f₁ t₀ r = 0 := by
      rw [angularCurrent_apply]
      simp [hf_zero]
    rw [h1, h2, hAmp, hj0, sub_zero]
  rw [hasCornerCompatibility_iff]
  exact ⟨(hib₁.2.2.2.2.2.2.1 t₀ ht₀_m).1.trans (by rw [add_zero]),
    (hib₁.2.2.2.2.2.2.1 t₀ ht₀_m).2.trans (by rw [add_zero]),
    hdt_at hr₁_m hEb₁_c1 (fun τ hτ ↦ (hib₁.2.2.2.2.2.2.1 τ hτ).1) fun p ↦ (hbdry_t₀ p).1,
    hdt_at hr₂_m hEb₂_c1 (fun τ hτ ↦ (hib₁.2.2.2.2.2.2.1 τ hτ).2) fun p ↦ (hbdry_t₀ p).2⟩

private lemma ibvp_restart_data_bounds {r₁ r₂ δ δ₀ M₀ T t₀ lam
    η_T M_EB_max Rp_max C_T C_f M_f : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f₁ : ℝ → ℝ → Vec2 → ℝ} {Er₁ Eθ₁ B₁ : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (ht₀ : 0 < t₀) (ht₀_T : t₀ ≤ T) (hM₀ : 0 ≤ M₀)
    (hEb_cont : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T) ∧
      ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T))
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Ici 0))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Ici 0))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p)
    (hf₀_bd0 : ∀ r p, |f₀ r p| ≤ M_f)
    (hunif_t₀ :
      totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t₀ *
          Real.exp (fieldGrowthRate r₁ r₂ Eb t₀ * t₀) ≤ M_EB_max ∧
      M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t₀ *
          Real.exp (fieldGrowthRate r₁ r₂ Eb t₀ * t₀) /
            fieldGrowthRate r₁ r₂ Eb t₀ ≤ Rp_max ∧
      ∀ r ∈ Ioo (r₁ + δ) (r₂ - δ),
        |ψbase r| ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase
            (fieldGrowthRate r₁ r₂ Eb t₀) (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t₀) t₀ →
          r ∈ Icc (r₁ + δ + η_T) (r₂ - δ - η_T))
    (hderiv_T : ∀ {T' : ℝ}, 0 < T' → T' ≤ T →
      ∀ {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ},
        (∀ s ∈ Icc 0 T', ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
          Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
            totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
          |B τ r| ≤
            totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ)) →
        IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb
          (externalMagField r₁ r₂ ψext) f Er Eθ B →
        HasInitialSupport r₁ r₂ δ₀ M₀ f₀ →
        ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
          |derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r| ≤ C_T ∧
          |derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r| ≤ C_T ∧
          |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ C_T ∧
          |derivWithin (B t) (Icc r₁ r₂) r| ≤ C_T ∧
          |derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T') t| ≤ C_T ∧
          |derivWithin (fun τ ↦ B τ r) (Icc 0 T') t| ≤ C_T)
    (hC_f : ∀ {T' : ℝ}, 0 < T' → T' ≤ T →
      ∀ {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ},
        IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb
          (externalMagField r₁ r₂ ψext) f Er Eθ B →
        ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
          |derivWithin (fun τ ↦ f τ r p) (Icc 0 T') t| ≤ C_f ∧
          |derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r| ≤ C_f ∧
          ‖fderiv ℝ (fun q : Vec2 ↦ f t r q) p‖ ≤ C_f)
    (hib₁ : IsVlasovMaxwellIBVPOn r₁ r₂ t₀ lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f₁ Er₁ Eθ₁ B₁) :
    (∀ r ∈ Icc r₁ r₂, |Er₁ t₀ r| ≤ M_EB_max ∧ |Eθ₁ t₀ r| ≤ M_EB_max ∧ |B₁ t₀ r| ≤ M_EB_max) ∧
    (∀ r ∈ Icc r₁ r₂,
      |derivWithin (Eθ₁ t₀) (Icc r₁ r₂) r| ≤ C_T ∧
      |derivWithin (B₁ t₀) (Icc r₁ r₂) r| ≤ C_T) ∧
    (∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f₁ t₀ r p ≠ 0 →
      r ∈ Icc (r₁ + (δ + η_T)) (r₂ - (δ + η_T)) ∧ ‖p‖ ≤ Rp_max) ∧
    (∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      |derivWithin (fun y ↦ f₁ t₀ y p) (Icc r₁ r₂) r| ≤ C_f ∧
      ‖fderiv ℝ (fun q : Vec2 ↦ f₁ t₀ r q) p‖ ≤ C_f) ∧
    (∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t₀ r p| ≤ M_f) ∧
    HasCornerCompatibility r₁ r₂ (Eθ₁ t₀) (B₁ t₀) (fun τ r ↦ Eb (t₀ + τ) r) := by
  have hr : r₁ < r₂ := by linarith
  have ht₀_m : t₀ ∈ Icc 0 t₀ := right_mem_Icc.mpr ht₀.le
  obtain ⟨_, _, Rp_k, _, _, _, hRp_k_nn, _, hbdry₁, hEB₁, _, hsupp₁_k⟩ :=
    ibvp_hbdry_and_field_bounds hr₁ hδ hδ₀ hδ₀_lt hT ht₀ ht₀_T hM₀ hEb_cont hψext
      hsupp₀ hf₀_nn hib₁
  have hEB_bd : ∀ r ∈ Icc r₁ r₂,
      |Er₁ t₀ r| ≤ M_EB_max ∧ |Eθ₁ t₀ r| ≤ M_EB_max ∧ |B₁ t₀ r| ≤ M_EB_max := fun r hr_m ↦ by
    obtain ⟨hE, hB⟩ := hEB₁ t₀ ht₀_m t₀ ht₀_m r hr_m
    have hle_Er : |Er₁ t₀ r| ≤ Real.sqrt (Er₁ t₀ r ^ 2 + Eθ₁ t₀ r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Eθ₁ t₀ r)])
    have hle_Eθ : |Eθ₁ t₀ r| ≤ Real.sqrt (Er₁ t₀ r ^ 2 + Eθ₁ t₀ r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Er₁ t₀ r)])
    exact ⟨hle_Er.trans (hE.trans hunif_t₀.1), hle_Eθ.trans (hE.trans hunif_t₀.1),
      hB.trans hunif_t₀.1⟩
  have hd_field : ∀ r ∈ Icc r₁ r₂,
      |derivWithin (Eθ₁ t₀) (Icc r₁ r₂) r| ≤ C_T ∧
      |derivWithin (B₁ t₀) (Icc r₁ r₂) r| ≤ C_T := fun r hr_m ↦
    let h := hderiv_T ht₀ ht₀_T hEB₁ hib₁ hsupp₀ t₀ ht₀_m r hr_m
    ⟨h.2.2.1, h.2.2.2.1⟩
  have hconf₁ := (confined_support_of_ibvp hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB₁ hψext hib₁ hsupp₀ ht₀_m).1
  have hM_rad := momentumSupportRadius_le hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB₁ hψext hib₁ hsupp₀ ht₀_m
  have hsupp_bd : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f₁ t₀ r p ≠ 0 →
      r ∈ Icc (r₁ + (δ + η_T)) (r₂ - (δ + η_T)) ∧ ‖p‖ ≤ Rp_max := fun r hr_m p hf_ne ↦ by
    have hno_bd : r ≠ r₁ ∧ r ≠ r₂ := ⟨fun heq ↦ hf_ne (heq ▸ (hbdry₁ t₀ ht₀_m p).1),
      fun heq ↦ hf_ne (heq ▸ (hbdry₁ t₀ ht₀_m p).2)⟩
    have hr_oo : r ∈ Ioo r₁ r₂ :=
      ⟨lt_of_le_of_ne hr_m.1 (Ne.symm hno_bd.1), lt_of_le_of_ne hr_m.2 hno_bd.2⟩
    have hx_sp : r • radialUnit 0 ∈ spatialSupport r₁ r₂ f₁ t₀ := by
      rw [mem_spatialSupport_iff, mem_annulus_iff, norm_smul, norm_radialUnit, mul_one,
        Real.norm_of_nonneg (hr₁.trans_le hr_m.1).le]
      exact ⟨hr_oo, p, hf_ne⟩
    have hc := hconf₁ hx_sp
    rw [mem_confinementRegion_iff, norm_smul, norm_radialUnit, mul_one,
      Real.norm_of_nonneg (hr₁.trans_le hr_m.1).le] at hc
    have hcol := hunif_t₀.2.2 r hc.2.1 hc.2.2
    have hp_mem : p ∈ momentumSupport r₁ r₂ f₁ t₀ := ⟨r, hr_m, hf_ne⟩
    have hbdd_M : BddAbove (norm '' momentumSupport r₁ r₂ f₁ t₀) :=
      ⟨Rp_k, by rintro _ ⟨q, ⟨y, hy, hq_ne⟩, rfl⟩; exact (hsupp₁_k t₀ ht₀_m y hy q hq_ne).2⟩
    have hp_le_M : ‖p‖ ≤ momentumSupportRadius r₁ r₂ f₁ t₀ := by
      rw [momentumSupportRadius_apply]; exact le_csSup hbdd_M ⟨p, hp_mem, rfl⟩
    exact ⟨⟨by linarith [hcol.1], by linarith [hcol.2]⟩, (hp_le_M.trans hM_rad).trans hunif_t₀.2.1⟩
  have hd_f : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      |derivWithin (fun y ↦ f₁ t₀ y p) (Icc r₁ r₂) r| ≤ C_f ∧
      ‖fderiv ℝ (fun q : Vec2 ↦ f₁ t₀ r q) p‖ ≤ C_f := fun r hr_m p ↦
    let h := hC_f ht₀ ht₀_T hib₁ t₀ ht₀_m r hr_m p
    ⟨h.2.1, h.2.2⟩
  have hf_sup_le : initialVlasovSup r₁ r₂ f₀ ≤ M_f := by
    rw [initialVlasovSup_apply]
    exact csSup_le (⟨|f₀ r₁ 0|, ⟨(r₁, 0), ⟨left_mem_Icc.mpr hr.le, mem_univ _⟩, rfl⟩⟩ :
      ((fun z : ℝ × Vec2 ↦ |f₀ z.1 z.2|) '' (Icc r₁ r₂ ×ˢ univ)).Nonempty)
      (by rintro _ ⟨z, _, rfl⟩; exact hf₀_bd0 z.1 z.2)
  have hf_bd : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t₀ r p| ≤ M_f := fun r hr_m p ↦
    (vlasov_abs_le_initial_sup hr₁ hr ht₀.le hψext.2.1 hib₁ hsupp₀ ht₀_m hr_m p).trans hf_sup_le
  have hcompat_t₀ := hasCornerCompatibility_at_time hr ht₀ hib₁ (hbdry₁ t₀ ht₀_m) hEb₁_c1 hEb₂_c1
  exact ⟨hEB_bd, hd_field, hsupp_bd, hd_f, hf_bd, hcompat_t₀⟩

/-! ### 2. Finite-horizon continuation and global existence on $[0, \infty)$ -/

/-- Existence of a classical $C^1$ non-negative solution to the axisymmetric relativistic
Vlasov–Maxwell initial-boundary value problem on any finite time horizon $[0, T]$ ($T > 0$). -/
theorem exists_ibvp_on_horizon {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hf₀_c1 : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) (Ioo r₁ r₂ ×ˢ univ))
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p)
    (hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Ici 0))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Ici 0))
    (hcompat : HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb) :
    ∃ f Er Eθ B,
      IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B ∧
      ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p := by
  have hr : r₁ < r₂ := by linarith
  have hf₀_glob : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) :=
    contDiff_f0_of_Ioo (hδ.trans hδ₀) hδ₀_lt hsupp₀ hf₀_c1
  obtain ⟨M_f, L_f, hMf_nn, hLf_nn, hf₀_bd0, hf₀_bd1, hf₀_lip⟩ :=
    exists_global_c0_c1_bounds_of_initialSupport hδ₀_lt hM₀ hsupp₀ hf₀_glob
  have hf₀_nn_all : ∀ r p, 0 ≤ f₀ r p := fun r p ↦ by
    by_cases hm : r ∈ Icc r₁ r₂
    · exact hf₀_nn r hm p
    · by_contra hlt
      have hs := (hsupp₀ r p (ne_of_lt (not_le.mp hlt))).1
      exact hm ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hEb₁_T : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Icc 0 T) := hEb₁_c1.mono fun _ hτ ↦ hτ.1
  have hEb₂_T : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Icc 0 T) := hEb₂_c1.mono fun _ hτ ↦ hτ.1
  have hBext_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ externalMagField r₁ r₂ ψext q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_externalMagField hr₁ hr hT hψext.2.1
  obtain ⟨M_Bext, L_Bext, hMBext_nn, hLBext_nn, hBext_bd0, hBext_bd1⟩ :=
    exists_rect_c0_c1_bounds hr hT hBext_c1
  obtain ⟨M_Eb1, L_Eb1, _, _, hEb1_bd0, hEb1_bd1⟩ :=
    exists_rect_c0_c1_bounds (g := fun τ _ ↦ Eb τ r₁) hr hT
      (hEb₁_T.comp contDiffOn_fst fun q (hq : q ∈ Icc 0 T ×ˢ Icc r₁ r₂) ↦ hq.1)
  obtain ⟨M_Eb2, L_Eb2, _, _, hEb2_bd0, hEb2_bd1⟩ :=
    exists_rect_c0_c1_bounds (g := fun τ _ ↦ Eb τ r₂) hr hT
      (hEb₂_T.comp contDiffOn_fst fun q (hq : q ∈ Icc 0 T ×ˢ Icc r₁ r₂) ↦ hq.1)
  let M_Eb : ℝ := max M_Eb1 M_Eb2
  let L_Eb : ℝ := max L_Eb1 L_Eb2
  have hMEb_nn : 0 ≤ M_Eb := (abs_nonneg _).trans
    ((hEb1_bd0 0 (left_mem_Icc.mpr hT.le) r₁ (left_mem_Icc.mpr hr.le)).trans (le_max_left _ _))
  have hLEb_nn : 0 ≤ L_Eb := (abs_nonneg _).trans
    ((hEb1_bd1 0 (left_mem_Icc.mpr hT.le) r₁ (left_mem_Icc.mpr hr.le)).1.trans (le_max_left _ _))
  obtain ⟨M_E0, L_E0, _, _, hE0_bd0, hE0_bd1⟩ :=
    exists_rect_c0_c1_bounds (g := fun _ r ↦ Eθ₀ r) hr hT
      (hEθ₀_c1.comp contDiffOn_snd fun q (hq : q ∈ Icc 0 T ×ˢ Icc r₁ r₂) ↦ hq.2)
  obtain ⟨M_B0, L_B0, _, _, hB0_bd0, hB0_bd1⟩ :=
    exists_rect_c0_c1_bounds (g := fun _ r ↦ B₀ r) hr hT
      (hB₀_c1.comp contDiffOn_snd fun q (hq : q ∈ Icc 0 T ×ˢ Icc r₁ r₂) ↦ hq.2)
  let M_init0 : ℝ := max M_E0 M_B0
  let L_init0 : ℝ := max L_E0 L_B0
  have hMi0_nn : 0 ≤ M_init0 := (abs_nonneg _).trans
    ((hE0_bd0 0 (left_mem_Icc.mpr hT.le) r₁ (left_mem_Icc.mpr hr.le)).trans (le_max_left _ _))
  have hLi0_nn : 0 ≤ L_init0 := (abs_nonneg _).trans
    ((hE0_bd1 0 (left_mem_Icc.mpr hT.le) r₁ (left_mem_Icc.mpr hr.le)).2.trans (le_max_left _ _))
  obtain ⟨T_step₀, hTstep0_pos, _, hloc0⟩ := exists_local_vlasov_maxwell_ibvp_uniform
    hr₁ (hδ.trans hδ₀) hδ₀_lt hM₀ hMf_nn hLf_nn hMi0_nn hLi0_nn hMEb_nn hLEb_nn
    (abs_nonneg lam) hMBext_nn hLBext_nn
  let s₀ : ℝ := min T T_step₀
  have hs₀_pos : 0 < s₀ := lt_min hT hTstep0_pos
  have hs₀_T : s₀ ≤ T := min_le_left _ _
  have hs₀_step : s₀ ≤ T_step₀ := min_le_right _ _
  obtain ⟨f_init0, Er_init0, Eθ_init0, B_init0, hib_init0, hf_nn0⟩ := hloc0 hs₀_pos hs₀_step
    le_rfl hf₀_glob hsupp₀ hf₀_bd0 hf₀_bd1 hf₀_lip hEθ₀_c1 hB₀_c1
    (fun r hr_m ↦ ⟨(hE0_bd0 0 (left_mem_Icc.mpr hT.le) r hr_m).trans (le_max_left _ _),
      (hB0_bd0 0 (left_mem_Icc.mpr hT.le) r hr_m).trans (le_max_right _ _)⟩)
    (fun r hr_m ↦ ⟨(hE0_bd1 0 (left_mem_Icc.mpr hT.le) r hr_m).2.trans (le_max_left _ _),
      (hB0_bd1 0 (left_mem_Icc.mpr hT.le) r hr_m).2.trans (le_max_right _ _)⟩)
    (hEb₁_T.mono (Icc_subset_Icc_right hs₀_T)) (hEb₂_T.mono (Icc_subset_Icc_right hs₀_T))
    (fun τ hτ ↦ ⟨(hEb1_bd0 τ ⟨hτ.1, hτ.2.trans hs₀_T⟩ r₁ (left_mem_Icc.mpr hr.le)).trans
        (le_max_left _ _),
      (hEb2_bd0 τ ⟨hτ.1, hτ.2.trans hs₀_T⟩ r₁ (left_mem_Icc.mpr hr.le)).trans
        (le_max_right _ _)⟩)
    (fun τ hτ ↦ ⟨by
      have hsh := derivWithin_shift_Icc le_rfl hs₀_pos (by linarith) hEb₁_T hτ
      simp only [zero_add] at hsh
      rw [hsh]
      exact (hEb1_bd1 τ ⟨hτ.1, hτ.2.trans hs₀_T⟩ r₁ (left_mem_Icc.mpr hr.le)).1.trans
        (le_max_left _ _), by
      have hsh := derivWithin_shift_Icc le_rfl hs₀_pos (by linarith) hEb₂_T hτ
      simp only [zero_add] at hsh
      rw [hsh]
      exact (hEb2_bd1 τ ⟨hτ.1, hτ.2.trans hs₀_T⟩ r₁ (left_mem_Icc.mpr hr.le)).1.trans
        (le_max_right _ _)⟩)
    hcompat (hBext_c1.mono (Set.prod_mono (Icc_subset_Icc_right hs₀_T) Subset.rfl))
    (fun t ht r hr_m ↦ hBext_bd0 t ⟨ht.1, ht.2.trans hs₀_T⟩ r hr_m)
    (fun t ht r hr_m ↦ (hBext_bd1 t ⟨ht.1, ht.2.trans hs₀_T⟩ r hr_m).2)
  obtain ⟨η_T, M_EB_max, Rp_max, hη_pos, hη_gap, hMEB_nn, hRpmax_nn, hunif⟩ :=
    exists_uniform_horizon_field_bounds hr₁ hδ hδ₀ hδ₀_lt hT hM₀ lam f₀ Eθ₀ B₀ Eb ψbase
      ⟨hEb₁_T.continuousOn, hEb₂_T.continuousOn⟩ hψext.1
  let δ_star : ℝ := δ + η_T
  have hδstar_pos : 0 < δ_star := by dsimp only [δ_star]; linarith
  have hδstar_lt : δ_star < (r₂ - r₁) / 2 := by dsimp only [δ_star]; linarith
  obtain ⟨C_T, hCT_nn, hderiv_T⟩ := deriv_rEθ_and_rB_bound_uniform hr₁ hδ hδ₀ hδ₀_lt hT hM₀
    hψext hEθ₀_c1 hB₀_c1 hEb₁_T hEb₂_T
  obtain ⟨C_f, hCf_nn, hC_f⟩ := vlasov_c1_bound_uniform hr₁ hδ hδ₀ hδ₀_lt hT hM₀
    hψext hf₀_c1 hsupp₀ hf₀_nn hEθ₀_c1 hB₀_c1 hEb₁_T hEb₂_T
  obtain ⟨T_step, hTstep_pos, _, hloc⟩ := exists_local_vlasov_maxwell_ibvp_uniform
    hr₁ hδstar_pos hδstar_lt hRpmax_nn hMf_nn (by positivity : 0 ≤ 2 * C_f) hMEB_nn hCT_nn
    hMEb_nn hLEb_nn hMEB_nn hMBext_nn hLBext_nn
  have hstep : ∀ k : ℕ, ∃ f Er Eθ B,
      IsVlasovMaxwellIBVPOn r₁ r₂ (min T (s₀ + (k : ℝ) * T_step)) lam f₀ Eθ₀ B₀ Eb
        (externalMagField r₁ r₂ ψext) f Er Eθ B ∧
      ∀ t ∈ Icc 0 (min T (s₀ + (k : ℝ) * T_step)), ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p := by
    intro k
    induction k with
    | zero =>
      have heq : min T (s₀ + ((0 : ℕ) : ℝ) * T_step) = s₀ := by
        simpa using min_eq_right hs₀_T
      rw [heq]
      exact ⟨f_init0, Er_init0, Eθ_init0, B_init0, hib_init0, hf_nn0 hf₀_nn_all⟩
    | succ k ih =>
      let t₀ : ℝ := s₀ + (k : ℝ) * T_step
      have hsucc : s₀ + ((k + 1 : ℕ) : ℝ) * T_step = t₀ + T_step := by
        dsimp only [t₀]; push_cast; ring
      by_cases hT_le : T ≤ t₀
      · have heq1 : min T t₀ = T := min_eq_left hT_le
        have heq2 : min T (s₀ + ((k + 1 : ℕ) : ℝ) * T_step) = T :=
          min_eq_left (hT_le.trans (by linarith))
        rw [heq1] at ih; rw [heq2]; exact ih
      · push Not at hT_le
        have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hs₀_pos (le_add_of_nonneg_right (by positivity))
        have heq1 : min T t₀ = t₀ := min_eq_right hT_le.le
        rw [heq1] at ih
        obtain ⟨f₁, Er₁, Eθ₁, B₁, hib₁, hnn₁⟩ := ih
        let s : ℝ := min (T - t₀) T_step
        have hs_pos : 0 < s := lt_min (sub_pos.mpr hT_le) hTstep_pos
        have hs_step : s ≤ T_step := min_le_right _ _
        have hsT : t₀ + s ≤ T := by linarith [min_le_left (T - t₀) T_step]
        have heq2 : min T (s₀ + ((k + 1 : ℕ) : ℝ) * T_step) = t₀ + s := by
          rw [hsucc]; dsimp only [s]
          rcases le_total (T - t₀) T_step with hle | hge
          · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
          · rw [min_eq_right hge, min_eq_right (by linarith)]
        obtain ⟨hEB_bd, hd_field, hsupp_bd, hd_f, hf_bd, hcompat_t₀⟩ :=
          ibvp_restart_data_bounds hr₁ hδ hδ₀ hδ₀_lt hT ht₀_pos hT_le.le hM₀
            ⟨hEb₁_T.continuousOn, hEb₂_T.continuousOn⟩ hEb₁_c1 hEb₂_c1 hψext hsupp₀ hf₀_nn
            hf₀_bd0
            (let hu := hunif t₀ ⟨ht₀_pos.le, hT_le.le⟩
             ⟨hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩)
            hderiv_T hC_f hib₁
        let f_init : ℝ → Vec2 → ℝ := fun r p ↦ if r ∈ Icc r₁ r₂ then f₁ t₀ r p else 0
        obtain ⟨hsupp_init, hf_init_c1, hfd_init_bd, hf_init_lip⟩ :=
          fderiv_norm_le_of_rect hδstar_pos (by dsimp only [δ_star]; linarith) hCf_nn
            hib₁.1.1 (right_mem_Icc.mpr ht₀_pos.le) hsupp_bd hd_f
        have hf_init_bd0 : ∀ r p, |f_init r p| ≤ M_f := fun r p ↦ by
          dsimp only [f_init]; split_ifs with hm
          · exact hf_bd r hm p
          · rw [abs_zero]; exact hMf_nn
        have hf_init_nn : ∀ r p, 0 ≤ f_init r p := fun r p ↦ by
          dsimp only [f_init]; split_ifs with hm
          · exact hnn₁ t₀ (right_mem_Icc.mpr ht₀_pos.le) r hm p
          · exact le_rfl
        have hEr_lam : |Er₁ t₀ r₁| ≤ M_EB_max := (hEB_bd r₁ (left_mem_Icc.mpr hr.le)).1
        have hEθ_c1 : ContDiffOn ℝ 1 (Eθ₁ t₀) (Icc r₁ r₂) :=
          hib₁.2.1.2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun y hy ↦ ⟨right_mem_Icc.mpr ht₀_pos.le, hy⟩
        have hB_c1 : ContDiffOn ℝ 1 (B₁ t₀) (Icc r₁ r₂) :=
          hib₁.2.1.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun y hy ↦ ⟨right_mem_Icc.mpr ht₀_pos.le, hy⟩
        have hmaps_s : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Icc 0 s) (Icc 0 T) :=
          fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hsh_prod : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (t₀ + q.1, q.2))
            (Icc 0 s ×ˢ Icc r₁ r₂) :=
          (contDiffOn_const.add contDiffOn_fst).prodMk contDiffOn_snd
        have hmaps_prod : MapsTo (fun q : ℝ × ℝ ↦ (t₀ + q.1, q.2))
            (Icc 0 s ×ˢ Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
          fun q hq ↦ ⟨hmaps_s hq.1, hq.2⟩
        have hEb₁_sh : ContDiffOn ℝ 1 (fun τ ↦ Eb (t₀ + τ) r₁) (Icc 0 s) :=
          hEb₁_T.comp (contDiffOn_const.add contDiffOn_id) hmaps_s
        have hEb₂_sh : ContDiffOn ℝ 1 (fun τ ↦ Eb (t₀ + τ) r₂) (Icc 0 s) :=
          hEb₂_T.comp (contDiffOn_const.add contDiffOn_id) hmaps_s
        have hBext_sh : ContDiffOn ℝ 1
            (fun q : ℝ × ℝ ↦ externalMagField r₁ r₂ ψext (t₀ + q.1) q.2)
            (Icc 0 s ×ˢ Icc r₁ r₂) :=
          hBext_c1.comp hsh_prod hmaps_prod
        obtain ⟨f₂, Er₂, Eθ₂, B₂, hib₂, hf_nn₂⟩ := hloc
          (Eb := fun τ r ↦ Eb (t₀ + τ) r)
          (Bext := fun τ r ↦ externalMagField r₁ r₂ ψext (t₀ + τ) r)
          hs_pos hs_step hEr_lam
          hf_init_c1 hsupp_init hf_init_bd0 hfd_init_bd hf_init_lip hEθ_c1 hB_c1
          (fun r hr_m ↦ ⟨(hEB_bd r hr_m).2.1, (hEB_bd r hr_m).2.2⟩) hd_field
          hEb₁_sh hEb₂_sh
          (fun τ hτ ↦ ⟨(hEb1_bd0 (t₀ + τ) (hmaps_s hτ) r₁ (left_mem_Icc.mpr hr.le)).trans
              (le_max_left _ _),
            (hEb2_bd0 (t₀ + τ) (hmaps_s hτ) r₁ (left_mem_Icc.mpr hr.le)).trans
              (le_max_right _ _)⟩)
          (fun τ hτ ↦ ⟨by
            rw [derivWithin_shift_Icc ht₀_pos.le hs_pos hsT hEb₁_T hτ]
            exact (hEb1_bd1 (t₀ + τ) (hmaps_s hτ) r₁ (left_mem_Icc.mpr hr.le)).1.trans
              (le_max_left _ _), by
            rw [derivWithin_shift_Icc ht₀_pos.le hs_pos hsT hEb₂_T hτ]
            exact (hEb2_bd1 (t₀ + τ) (hmaps_s hτ) r₁ (left_mem_Icc.mpr hr.le)).1.trans
              (le_max_right _ _)⟩)
          hcompat_t₀ hBext_sh
          (fun τ hτ r hr_m ↦ hBext_bd0 (t₀ + τ) (hmaps_s hτ) r hr_m)
          (fun τ hτ r hr_m ↦ (hBext_bd1 (t₀ + τ) (hmaps_s hτ) r hr_m).2)
        have hib₂' : IsVlasovMaxwellIBVPOn r₁ r₂ s (Er₁ t₀ r₁) (f₁ t₀) (Eθ₁ t₀) (B₁ t₀)
            (fun τ r ↦ Eb (t₀ + τ) r) (fun τ r ↦ externalMagField r₁ r₂ ψext (t₀ + τ) r)
            f₂ Er₂ Eθ₂ B₂ :=
          ⟨hib₂.1, hib₂.2.1,
            fun r hr_m p ↦
              (hib₂.2.2.1 r hr_m p).trans (ite_eq_left hr_m : f_init r p = f₁ t₀ r p),
            hib₂.2.2.2⟩
        obtain ⟨hglue, _⟩ := ibvp_glue hr₁ hr ht₀_pos hs_pos hib₁ hib₂'
        rw [heq2]
        refine ⟨_, _, _, _, hglue, fun t ht r hr_m p ↦ ?_⟩
        rcases le_or_gt t t₀ with hle | hgt
        · rw [ite_eq_left hle]
          exact hnn₁ t ⟨ht.1, hle⟩ r hr_m p
        · rw [ite_eq_right (not_le.mpr hgt)]
          exact hf_nn₂ hf_init_nn (t - t₀) ⟨by linarith, by linarith [ht.2]⟩ r hr_m p
  let k : ℕ := ⌈T / T_step⌉₊
  have hT_le_k : T ≤ s₀ + (k : ℝ) * T_step := by
    have hk := (div_le_iff₀ hTstep_pos).mp (Nat.le_ceil (T / T_step))
    linarith [hs₀_pos]
  obtain ⟨f, Er, Eθ, B, hib, hnn⟩ := hstep k
  rw [min_eq_left hT_le_k] at hib hnn
  exact ⟨f, Er, Eθ, B, hib, hnn⟩

/-- Global existence of a classical $C^1$ non-negative solution on $[0, \infty)$ obtained by
patching unique finite-horizon solutions across all $T > 0$. -/
theorem exists_global_vlasov_maxwell_solution {r₁ r₂ δ δ₀ M₀ lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2) (hM₀ : 0 ≤ M₀)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hf₀_c1 : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) (Ioo r₁ r₂ ×ˢ univ))
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p)
    (hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Ici 0))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Ici 0))
    (hcompat : HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb) :
    ∃ f Er Eθ B, IsGlobalVlasovMaxwellSolution r₁ r₂ lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B := by
  classical
  have hr : r₁ < r₂ := by linarith
  have hex : ∀ T : ℝ, 0 < T → ∃ f Er Eθ B,
      IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B ∧
      ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p := fun T hT ↦
    exists_ibvp_on_horizon hr₁ hδ hδ₀ hδ₀_lt hT hM₀ hψext hf₀_c1 hsupp₀ hf₀_nn
      hEθ₀_c1 hB₀_c1 hEb₁_c1 hEb₂_c1 hcompat
  let fH : ℝ → ℝ → ℝ → Vec2 → ℝ := fun T ↦
    if hT : 0 < T then Classical.choose (hex T hT) else fun _ _ _ ↦ 0
  let ErH : ℝ → ℝ → ℝ → ℝ := fun T ↦
    if hT : 0 < T then Classical.choose (Classical.choose_spec (hex T hT)) else fun _ _ ↦ 0
  let EθH : ℝ → ℝ → ℝ → ℝ := fun T ↦
    if hT : 0 < T then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hex T hT)))
    else fun _ _ ↦ 0
  let BH : ℝ → ℝ → ℝ → ℝ := fun T ↦
    if hT : 0 < T then
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hex T hT))))
    else fun _ _ ↦ 0
  have hspec : ∀ {T : ℝ} (hT : 0 < T),
      IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext)
        (fH T) (ErH T) (EθH T) (BH T) ∧
      ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ fH T t r p := fun {T} hT ↦ by
    dsimp only [fH, ErH, EθH, BH]
    rw [dite_eq_left hT, dite_eq_left hT, dite_eq_left hT, dite_eq_left hT]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hex T hT))))
  have hagree : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) {t r : ℝ},
      t ∈ Icc 0 T₁ → t ∈ Icc 0 T₂ → r ∈ Icc r₁ r₂ →
      (∀ p : Vec2, fH T₁ t r p = fH T₂ t r p) ∧
        ErH T₁ t r = ErH T₂ t r ∧ EθH T₁ t r = EθH T₂ t r ∧ BH T₁ t r = BH T₂ t r := by
    intro T₁ T₂ hT₁ hT₂ t r ht₁ ht₂ hr_m
    let M : ℝ := max T₁ T₂
    have hM_pos : 0 < M := lt_of_lt_of_le hT₁ (le_max_left _ _)
    have hBext₁ := contDiffOn_externalMagField hr₁ hr hT₁ hψext.2.1
    have hBext₂ := contDiffOn_externalMagField hr₁ hr hT₂ hψext.2.1
    have hM₁ := isVlasovMaxwellIBVPOn_mono hr hT₁ (le_max_left T₁ T₂) (hspec hM_pos).1
    have hM₂ := isVlasovMaxwellIBVPOn_mono hr hT₂ (le_max_right T₁ T₂) (hspec hM_pos).1
    have hu₁ := ibvp_unique_on hr₁ hr hT₁ hsupp₀ hBext₁ (hspec hT₁).1 hM₁ t ht₁ r hr_m
    have hu₂ := ibvp_unique_on hr₁ hr hT₂ hsupp₀ hBext₂ (hspec hT₂).1 hM₂ t ht₂ r hr_m
    exact ⟨fun p ↦ (hu₁.1 p).trans (hu₂.1 p).symm, hu₁.2.1.trans hu₂.2.1.symm,
      hu₁.2.2.1.trans hu₂.2.2.1.symm, hu₁.2.2.2.trans hu₂.2.2.2.symm⟩
  let hor : ℝ → ℝ := fun t ↦ (⌊max t 0⌋₊ : ℝ) + 1
  have hhor_pos : ∀ t : ℝ, 0 < hor t := fun t ↦ by dsimp only [hor]; positivity
  let f_glob : ℝ → ℝ → Vec2 → ℝ := fun t ↦ fH (hor t) t
  let Er_glob : ℝ → ℝ → ℝ := fun t ↦ ErH (hor t) t
  let Eθ_glob : ℝ → ℝ → ℝ := fun t ↦ EθH (hor t) t
  let B_glob : ℝ → ℝ → ℝ := fun t ↦ BH (hor t) t
  refine ⟨f_glob, Er_glob, Eθ_glob, B_glob, isGlobalVlasovMaxwellSolution_iff.mpr ⟨?_, ?_⟩⟩
  · intro t ht r hr_m p
    have ht_mem : t ∈ Icc 0 (hor t) :=
      ⟨ht, by dsimp only [hor]; linarith [Nat.lt_floor_add_one (max t 0), le_max_left t 0]⟩
    exact (hspec (hhor_pos t)).2 t ht_mem r hr_m p
  · intro T hT
    have hcongr : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        (∀ p : Vec2, f_glob t r p = fH T t r p) ∧
        Er_glob t r = ErH T t r ∧ Eθ_glob t r = EθH T t r ∧ B_glob t r = BH T t r :=
      fun t ht r hr_m ↦ by
        have ht_hor : t ∈ Icc 0 (hor t) :=
          ⟨ht.1, by dsimp only [hor]; linarith [Nat.lt_floor_add_one (max t 0), le_max_left t 0]⟩
        exact hagree (hhor_pos t) hT ht_hor ht hr_m
    exact isVlasovMaxwellIBVPOn_congr hT.le hr.le
      (fun t ht r hr_m p ↦ (hcongr t ht r hr_m).1 p)
      (fun t ht r hr_m ↦ (hcongr t ht r hr_m).2.1)
      (fun t ht r hr_m ↦ (hcongr t ht r hr_m).2.2.1)
      (fun t ht r hr_m ↦ (hcongr t ht r hr_m).2.2.2)
      (hspec hT).1

end Papers.arxiv_2111_04583
