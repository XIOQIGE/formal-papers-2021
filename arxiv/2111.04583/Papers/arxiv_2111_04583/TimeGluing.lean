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
public import Papers.arxiv_2111_04583.RadialElectricEstimate

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Horizon Restriction, Equivalence, and Classical $C^1$ Time-Gluing

This module proves basic invariance properties of `IsVlasovMaxwellIBVPOn` — restriction to shorter
positive time horizons (`isVlasovMaxwellIBVPOn_mono`), pointwise congruence on
$[0, T] \times [r_1, r_2] \times \mathbb{R}^2$ (`isVlasovMaxwellIBVPOn_congr`), and classical $C^1$
time-gluing across an interior time interface $t_0$ (`ibvp_glue`) — for Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».isVlasovMaxwellIBVPOn_mono`:
  restriction of an IBVP solution to a shorter positive time horizon $[0, T'] \subseteq [0, T]$.
- `Papers.«arxiv-2111.04583».isVlasovMaxwellIBVPOn_congr`:
  congruence of `IsVlasovMaxwellIBVPOn` under pointwise equality on $[0, T] \times [r_1, r_2]$.
- `Papers.«arxiv-2111.04583».ibvp_glue`:
  classical $C^1$ time-gluing of two consecutive IBVP solutions across an interior interface $t_0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Horizon restriction and domain congruence -/

/-- Restriction of a classical `IsVlasovMaxwellIBVPOn` solution on $[0, T]$ to any positive
sub-horizon $[0, T'] \subseteq [0, T]$. -/
theorem isVlasovMaxwellIBVPOn_mono {r₁ r₂ T T' lam : ℝ} (hr : r₁ < r₂)
    (hT' : 0 < T') (hT'_le : T' ≤ T)
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B) :
    IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B := by
  have hT : 0 < T := hT'.trans_le hT'_le
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'_le
  have hprod : Icc 0 T' ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ := Set.prod_mono hsub Subset.rfl
  have hprod3 : Icc 0 T' ×ˢ Icc r₁ r₂ ×ˢ (univ : Set Vec2) ⊆
      Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ (univ : Set Vec2) := Set.prod_mono hsub Subset.rfl
  have hdt_eq : ∀ {g : ℝ → ℝ → ℝ},
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      ∀ τ ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
        derivWithin (fun u ↦ g u r) (Icc 0 T') τ = derivWithin (fun u ↦ g u r) (Icc 0 T) τ :=
    fun hg τ hτ r hr_m ↦
      ((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hg (hsub hτ) hr_m).mono hsub).derivWithin
        (uniqueDiffOn_Icc hT' τ hτ)
  obtain ⟨hv, hm, hf0, hE0, hB0, hlam, hEb, hbc⟩ := isVlasovMaxwellIBVPOn_iff.mp hibvp
  obtain ⟨hf_c1, hv_eq⟩ := isVlasovSolutionOn_def r₁ r₂ T Bext f Er Eθ B ▸ hv
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, hG, hAr, hAθ, hFar⟩ :=
    isMaxwellSolutionOn_def r₁ r₂ T f Er Eθ B ▸ hm
  refine ⟨⟨hf_c1.mono hprod3, fun t ht r hr_m p ↦ ?_⟩,
    ⟨hEr_c1.mono hprod, hEθ_c1.mono hprod, hB_c1.mono hprod,
      fun t ht r hr_m ↦ hG t (hsub ht) r hr_m,
      fun t ht r hr_m ↦ by rw [hdt_eq hEr_c1 t ht r hr_m]; exact hAr t (hsub ht) r hr_m,
      fun t ht r hr_m ↦ by rw [hdt_eq hEθ_c1 t ht r hr_m]; exact hAθ t (hsub ht) r hr_m,
      fun t ht r hr_m ↦ by rw [hdt_eq hB_c1 t ht r hr_m]; exact hFar t (hsub ht) r hr_m⟩,
    hf0, hE0, hB0, hlam, fun t ht ↦ hEb t (hsub ht), fun t ht p ↦ hbc t (hsub ht) p⟩
  have htT : t ∈ Icc 0 T := hsub ht
  have hslice : ContDiffOn ℝ 1 (fun u ↦ f u r p) (Icc 0 T) :=
    hf_c1.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk contDiffOn_const))
      fun u hu ↦ ⟨hu, hr_m, mem_univ _⟩
  have hd_f := (hslice.differentiableOn one_ne_zero t htT).hasDerivWithinAt
  have hdt_f : derivWithin (fun u ↦ f u r p) (Icc 0 T') t =
      derivWithin (fun u ↦ f u r p) (Icc 0 T) t := by
    rw [← hd_f.derivWithin (uniqueDiffOn_Icc hT t htT)]
    exact (hd_f.mono hsub).derivWithin (uniqueDiffOn_Icc hT' t ht)
  rw [hdt_f]
  exact hv_eq t htT r hr_m p

/-- Congruence of `IsVlasovMaxwellIBVPOn` under pointwise equality of `(f, E_r, E_\theta, B)` on
$[0, T] \times [r_1, r_2]$ (and all $p \in \mathbb{R}^2$). -/
theorem isVlasovMaxwellIBVPOn_congr {r₁ r₂ T lam : ℝ} (hT : 0 ≤ T) (hr : r₁ ≤ r₂)
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ} {Er₁ Eθ₁ B₁ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f₂ t r p = f₁ t r p)
    (hEr : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, Er₂ t r = Er₁ t r)
    (hEθ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, Eθ₂ t r = Eθ₁ t r)
    (hB : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, B₂ t r = B₁ t r)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f₁ Er₁ Eθ₁ B₁) :
    IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f₂ Er₂ Eθ₂ B₂ := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hr₁_m : r₁ ∈ Icc r₁ r₂ := left_mem_Icc.mpr hr
  have hr₂_m : r₂ ∈ Icc r₁ r₂ := right_mem_Icc.mpr hr
  obtain ⟨hv, hm, hf0, hE0, hB0, hlam, hEb, hbc⟩ := isVlasovMaxwellIBVPOn_iff.mp hibvp
  obtain ⟨hf_c1, hv_eq⟩ := isVlasovSolutionOn_def r₁ r₂ T Bext f₁ Er₁ Eθ₁ B₁ ▸ hv
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, hG, hAr, hAθ, hFar⟩ :=
    isMaxwellSolutionOn_def r₁ r₂ T f₁ Er₁ Eθ₁ B₁ ▸ hm
  have hrho : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, chargeDensity f₂ t r = chargeDensity f₁ t r :=
    fun t ht r hr_m ↦ by
      rw [chargeDensity_apply, chargeDensity_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hf t ht r hr_m p)
  have hjr : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, radialCurrent f₂ t r = radialCurrent f₁ t r :=
    fun t ht r hr_m ↦ by
      rw [radialCurrent_apply, radialCurrent_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
        congrArg (relVelR p * ·) (hf t ht r hr_m p))
  have hjθ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, angularCurrent f₂ t r = angularCurrent f₁ t r :=
    fun t ht r hr_m ↦ by
      rw [angularCurrent_apply, angularCurrent_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
        congrArg (relVelTheta p * ·) (hf t ht r hr_m p))
  refine ⟨⟨hf_c1.congr fun z hz ↦ hf z.1 hz.1 z.2.1 hz.2.1 z.2.2, fun t ht r hr_m p ↦ ?_⟩,
    ⟨hEr_c1.congr fun q hq ↦ hEr q.1 hq.1 q.2 hq.2,
      hEθ_c1.congr fun q hq ↦ hEθ q.1 hq.1 q.2 hq.2,
      hB_c1.congr fun q hq ↦ hB q.1 hq.1 q.2 hq.2,
      fun t ht r hr_m ↦ ?_, fun t ht r hr_m ↦ ?_, fun t ht r hr_m ↦ ?_, fun t ht r hr_m ↦ ?_⟩,
    fun r hr_m p ↦ (hf 0 h0T r hr_m p).trans (hf0 r hr_m p),
    fun r hr_m ↦ (hEθ 0 h0T r hr_m).trans (hE0 r hr_m),
    fun r hr_m ↦ (hB 0 h0T r hr_m).trans (hB0 r hr_m),
    (hEr 0 h0T r₁ hr₁_m).trans hlam,
    fun t ht ↦ ⟨(hEθ t ht r₁ hr₁_m).trans (hEb t ht).1, (hEθ t ht r₂ hr₂_m).trans (hEb t ht).2⟩,
    fun t ht p ↦ ⟨fun hp ↦ (hf t ht r₁ hr₁_m p).trans ((hbc t ht p).1 hp),
      fun hp ↦ (hf t ht r₂ hr₂_m p).trans ((hbc t ht p).2 hp)⟩⟩
  · have hdt : derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 T) t =
        derivWithin (fun τ ↦ f₁ τ r p) (Icc 0 T) t :=
      derivWithin_congr (fun τ hτ ↦ hf τ hτ r hr_m p) (hf t ht r hr_m p)
    have hdr : derivWithin (fun s ↦ f₂ t s p) (Icc r₁ r₂) r =
        derivWithin (fun s ↦ f₁ t s p) (Icc r₁ r₂) r :=
      derivWithin_congr (fun s hs ↦ hf t ht s hs p) (hf t ht r hr_m p)
    have hdp : fderiv ℝ (fun q : Vec2 ↦ f₂ t r q) p = fderiv ℝ (fun q : Vec2 ↦ f₁ t r q) p := by
      congr 1; exact funext fun q ↦ hf t ht r hr_m q
    rw [hdt, hdr, hdp, hEr t ht r hr_m, hEθ t ht r hr_m, hB t ht r hr_m]
    exact hv_eq t ht r hr_m p
  · rw [derivWithin_congr (fun s hs ↦ congrArg (s * ·) (hEr t ht s hs))
        (congrArg (r * ·) (hEr t ht r hr_m)), hrho t ht r hr_m]
    exact hG t ht r hr_m
  · rw [derivWithin_congr (fun τ hτ ↦ hEr τ hτ r hr_m) (hEr t ht r hr_m), hjr t ht r hr_m]
    exact hAr t ht r hr_m
  · rw [derivWithin_congr (fun τ hτ ↦ hEθ τ hτ r hr_m) (hEθ t ht r hr_m),
      derivWithin_congr (fun s hs ↦ hB t ht s hs) (hB t ht r hr_m), hjθ t ht r hr_m]
    exact hAθ t ht r hr_m
  · rw [derivWithin_congr (fun τ hτ ↦ hB τ hτ r hr_m) (hB t ht r hr_m),
      derivWithin_congr (fun s hs ↦ congrArg (s * ·) (hEθ t ht s hs))
        (congrArg (r * ·) (hEθ t ht r hr_m))]
    exact hFar t ht r hr_m

/-! ### 2. Classical $C^1$ time-gluing across an interior interface -/

private lemma continuousOn_glue_prod {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsClosed K) {t₀ s : ℝ} (ht₀ : 0 < t₀) (_hs : 0 < s) {g₁ g₂ : ℝ → X → ℝ}
    (hg₁ : ContinuousOn (fun q : ℝ × X ↦ g₁ q.1 q.2) (Icc 0 t₀ ×ˢ K))
    (hg₂ : ContinuousOn (fun q : ℝ × X ↦ g₂ q.1 q.2) (Icc 0 s ×ˢ K))
    (hmatch : ∀ x ∈ K, g₂ 0 x = g₁ t₀ x) :
    ContinuousOn (fun q : ℝ × X ↦ if q.1 ≤ t₀ then g₁ q.1 q.2 else g₂ (q.1 - t₀) q.2)
      (Icc 0 (t₀ + s) ×ˢ K) := by
  have hcov : Icc 0 (t₀ + s) ×ˢ K = (Icc 0 t₀ ×ˢ K) ∪ (Icc t₀ (t₀ + s) ×ˢ K) := by
    ext ⟨t, x⟩
    simp only [mem_prod, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨h0, hts⟩, hx⟩
      rcases le_or_gt t t₀ with hle | hgt
      · exact Or.inl ⟨⟨h0, hle⟩, hx⟩
      · exact Or.inr ⟨⟨hgt.le, hts⟩, hx⟩
    · rintro (⟨⟨h0, hle⟩, hx⟩ | ⟨⟨hle, hts⟩, hx⟩)
      · exact ⟨⟨h0, hle.trans (by linarith)⟩, hx⟩
      · exact ⟨⟨ht₀.le.trans hle, hts⟩, hx⟩
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hK) (isClosed_Icc.prod hK)
  · exact hg₁.congr fun q hq ↦ ite_eq_left hq.1.2
  · have hsh : Continuous (fun q : ℝ × X ↦ (q.1 - t₀, q.2)) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd
    have hcomp : ContinuousOn (fun q : ℝ × X ↦ g₂ (q.1 - t₀) q.2) (Icc t₀ (t₀ + s) ×ˢ K) :=
      hg₂.comp hsh.continuousOn fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    refine hcomp.congr fun q hq ↦ ?_
    dsimp only
    split_ifs with hle
    · obtain rfl : q.1 = t₀ := le_antisymm hle hq.1.1
      rw [sub_self, hmatch q.2 hq.2]
    · rfl

private lemma glue_hasDerivWithinAt {t₀ s : ℝ} (ht₀ : 0 < t₀) (_hs : 0 < s)
    {u₁ u₂ : ℝ → ℝ}
    (h₁ : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt u₁ (derivWithin u₁ (Icc 0 t₀) t) (Icc 0 t₀) t)
    (h₂ : ∀ t ∈ Icc 0 s, HasDerivWithinAt u₂ (derivWithin u₂ (Icc 0 s) t) (Icc 0 s) t)
    (hval : u₂ 0 = u₁ t₀)
    (hderiv : derivWithin u₁ (Icc 0 t₀) t₀ = derivWithin u₂ (Icc 0 s) 0) :
    let u := fun t ↦ if t ≤ t₀ then u₁ t else u₂ (t - t₀)
    let ut := fun t ↦ if t ≤ t₀ then derivWithin u₁ (Icc 0 t₀) t
      else derivWithin u₂ (Icc 0 s) (t - t₀)
    ∀ t ∈ Icc 0 (t₀ + s), HasDerivWithinAt u (ut t) (Icc 0 (t₀ + s)) t := by
  intro u ut t ht
  have hu_left : ∀ τ ∈ Icc 0 t₀, u τ = u₁ τ := fun τ hτ ↦ ite_eq_left hτ.2
  have hu_right : ∀ τ ∈ Icc t₀ (t₀ + s), u τ = u₂ (τ - t₀) := fun τ hτ ↦ by
    dsimp only [u]; split_ifs with hle
    · obtain rfl : τ = t₀ := le_antisymm hle hτ.1
      rw [sub_self, hval]
    · rfl
  have hhd_left : ∀ τ ∈ Icc 0 t₀, HasDerivWithinAt u (derivWithin u₁ (Icc 0 t₀) τ) (Icc 0 t₀) τ :=
    fun τ hτ ↦ (h₁ τ hτ).congr hu_left (hu_left τ hτ)
  have hhd_right : ∀ τ ∈ Icc t₀ (t₀ + s),
      HasDerivWithinAt u (derivWithin u₂ (Icc 0 s) (τ - t₀)) (Icc t₀ (t₀ + s)) τ := by
    intro τ hτ
    have hτs : τ - t₀ ∈ Icc 0 s := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hin : HasDerivWithinAt (fun y : ℝ ↦ y - t₀) 1 (Icc t₀ (t₀ + s)) τ := by
      simpa using (hasDerivWithinAt_id τ (Icc t₀ (t₀ + s))).sub_const t₀
    have hmap : MapsTo (fun y : ℝ ↦ y - t₀) (Icc t₀ (t₀ + s)) (Icc 0 s) :=
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (((h₂ (τ - t₀) hτs).comp τ hin hmap).congr_deriv (mul_one _)).congr
      hu_right (hu_right τ hτ)
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Icc 0 (t₀ + s) ∩ Iio t₀ = Icc 0 t₀ ∩ Iio t₀ := by
      ext τ; simp only [mem_inter_iff, mem_Icc, mem_Iio]; grind
    have hl := hhd_left t ⟨ht.1, hlt.le⟩
    rw [← hasDerivWithinAt_inter (Iio_mem_nhds hlt), ← hsub,
      hasDerivWithinAt_inter (Iio_mem_nhds hlt)] at hl
    simpa only [ut, ite_eq_left hlt.le] using hl
  · have hl := hhd_left t ⟨ht₀.le, le_rfl⟩
    have hr' := hhd_right t ⟨le_rfl, by linarith⟩
    rw [sub_self, ← hderiv] at hr'
    have hunion : Icc 0 t ∪ Icc t (t + s) = Icc 0 (t + s) :=
      Icc_union_Icc_eq_Icc ht₀.le (by linarith)
    rw [← hunion]
    simpa only [ut, ite_eq_left le_rfl] using hl.union hr'
  · have hsub : Icc 0 (t₀ + s) ∩ Ioi t₀ = Icc t₀ (t₀ + s) ∩ Ioi t₀ := by
      ext τ; simp only [mem_inter_iff, mem_Icc, mem_Ioi]; grind
    have hr' := hhd_right t ⟨hgt.le, ht.2⟩
    rw [← hasDerivWithinAt_inter (Ioi_mem_nhds hgt), ← hsub,
      hasDerivWithinAt_inter (Ioi_mem_nhds hgt)] at hr'
    simpa only [ut, ite_eq_right (not_le.mpr hgt)] using hr'

private lemma contDiffOn_glue_rect {t₀ s r₁ r₂ : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s) (hr : r₁ < r₂)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u₁ q.1 q.2) (Icc 0 t₀ ×ˢ Icc r₁ r₂))
    (hu₂ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u₂ q.1 q.2) (Icc 0 s ×ˢ Icc r₁ r₂))
    (hval : ∀ r ∈ Icc r₁ r₂, u₂ 0 r = u₁ t₀ r)
    (hderiv : ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ u₁ τ r) (Icc 0 t₀) t₀ = derivWithin (fun τ ↦ u₂ τ r) (Icc 0 s) 0) :
    let u := fun t r ↦ if t ≤ t₀ then u₁ t r else u₂ (t - t₀) r
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 (t₀ + s) ×ˢ Icc r₁ r₂) ∧
    (∀ t ∈ Icc 0 t₀, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ u τ r) (Icc 0 (t₀ + s)) t =
        derivWithin (fun τ ↦ u₁ τ r) (Icc 0 t₀) t ∧
      derivWithin (fun y ↦ u t y) (Icc r₁ r₂) r = derivWithin (u₁ t) (Icc r₁ r₂) r) ∧
    (∀ t ∈ Icc t₀ (t₀ + s), ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ u τ r) (Icc 0 (t₀ + s)) t =
        derivWithin (fun τ ↦ u₂ τ r) (Icc 0 s) (t - t₀) ∧
      derivWithin (fun y ↦ u t y) (Icc r₁ r₂) r = derivWithin (u₂ (t - t₀)) (Icc r₁ r₂) r) := by
  intro u
  have ht₀_s : 0 < t₀ + s := by linarith
  obtain ⟨h1t_c, h1r_c, h1t_d, h1r_d⟩ := partials_of_contDiffOn_rect ht₀ hr hu₁
  obtain ⟨h2t_c, h2r_c, h2t_d, h2r_d⟩ := partials_of_contDiffOn_rect hs hr hu₂
  let ut : ℝ → ℝ → ℝ := fun t r ↦
    if t ≤ t₀ then derivWithin (fun τ ↦ u₁ τ r) (Icc 0 t₀) t
    else derivWithin (fun τ ↦ u₂ τ r) (Icc 0 s) (t - t₀)
  let ur : ℝ → ℝ → ℝ := fun t r ↦
    if t ≤ t₀ then derivWithin (u₁ t) (Icc r₁ r₂) r
    else derivWithin (u₂ (t - t₀)) (Icc r₁ r₂) r
  have hut_c : ContinuousOn (fun q : ℝ × ℝ ↦ ut q.1 q.2) (Icc 0 (t₀ + s) ×ˢ Icc r₁ r₂) := by
    have hc := continuousOn_glue_prod (K := Icc r₁ r₂)
      (g₁ := fun τ r ↦ derivWithin (fun u ↦ u₁ u r) (Icc 0 t₀) τ)
      (g₂ := fun τ r ↦ derivWithin (fun u ↦ u₂ u r) (Icc 0 s) τ)
      isClosed_Icc ht₀ hs h1t_c h2t_c fun r hr_m ↦ (hderiv r hr_m).symm
    simpa only [ut] using hc
  have hur_c : ContinuousOn (fun q : ℝ × ℝ ↦ ur q.1 q.2) (Icc 0 (t₀ + s) ×ˢ Icc r₁ r₂) := by
    have hc := continuousOn_glue_prod (K := Icc r₁ r₂)
      (g₁ := fun t r ↦ derivWithin (u₁ t) (Icc r₁ r₂) r)
      (g₂ := fun t r ↦ derivWithin (u₂ t) (Icc r₁ r₂) r)
      isClosed_Icc ht₀ hs h1r_c h2r_c fun r hr_m ↦
        derivWithin_congr (fun y hy ↦ hval y hy) (hval r hr_m)
    simpa only [ur] using hc
  have hdt_u : ∀ t ∈ Icc 0 (t₀ + s), ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ u τ r) (ut t r) (Icc 0 (t₀ + s)) t := fun t ht r hr_m ↦
    glue_hasDerivWithinAt ht₀ hs (fun τ hτ ↦ h1t_d τ hτ r hr_m) (fun τ hτ ↦ h2t_d τ hτ r hr_m)
      (hval r hr_m) (hderiv r hr_m) t ht
  have hdr_u : ∀ t ∈ Icc 0 (t₀ + s), ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun y ↦ u t y) (ur t r) (Icc r₁ r₂) r := fun t ht r hr_m ↦ by
    rcases le_or_gt t t₀ with hle | hgt
    · have ht₁ : t ∈ Icc 0 t₀ := ⟨ht.1, hle⟩
      simpa only [u, ur, ite_eq_left hle] using h1r_d t ht₁ r hr_m
    · have ht₂ : t - t₀ ∈ Icc 0 s := ⟨by linarith, by linarith [ht.2]⟩
      simpa only [u, ur, ite_eq_right (not_le.mpr hgt)] using h2r_d (t - t₀) ht₂ r hr_m
  refine ⟨contDiffOn_one_rect_of_partials ht₀_s hr hut_c hur_c hdt_u hdr_u,
    fun t ht r hr_m ↦ ?_, fun t ht r hr_m ↦ ?_⟩
  · have ht_all : t ∈ Icc 0 (t₀ + s) := ⟨ht.1, ht.2.trans (by linarith)⟩
    have hd_eq : ut t r = derivWithin (fun τ ↦ u₁ τ r) (Icc 0 t₀) t := ite_eq_left ht.2
    have hr_eq : ur t r = derivWithin (u₁ t) (Icc r₁ r₂) r := ite_eq_left ht.2
    exact ⟨(hdt_u t ht_all r hr_m).derivWithin (uniqueDiffOn_Icc ht₀_s t ht_all) ▸ hd_eq,
      (hdr_u t ht_all r hr_m).derivWithin (uniqueDiffOn_Icc hr r hr_m) ▸ hr_eq⟩
  · have ht_all : t ∈ Icc 0 (t₀ + s) := ⟨ht₀.le.trans ht.1, ht.2⟩
    have hd_t : derivWithin (fun τ ↦ u τ r) (Icc 0 (t₀ + s)) t = ut t r :=
      (hdt_u t ht_all r hr_m).derivWithin (uniqueDiffOn_Icc ht₀_s t ht_all)
    have hd_r : derivWithin (fun y ↦ u t y) (Icc r₁ r₂) r = ur t r :=
      (hdr_u t ht_all r hr_m).derivWithin (uniqueDiffOn_Icc hr r hr_m)
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [hd_t, hd_r]
      dsimp only [ut, ur]
      rw [ite_eq_left le_rfl, ite_eq_left le_rfl, sub_self, hderiv r hr_m]
      exact ⟨rfl, derivWithin_congr (fun y hy ↦ (hval y hy).symm) (hval r hr_m).symm⟩
    · rw [hd_t, hd_r]
      dsimp only [ut, ur]
      rw [ite_eq_right (not_le.mpr hgt), ite_eq_right (not_le.mpr hgt)]
      exact ⟨rfl, rfl⟩

private lemma contDiffOn_glue_vlasov {t₀ s r₁ r₂ : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s) (hr : r₁ < r₂)
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ}
    (hf₁ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f₁ z.1 z.2.1 z.2.2)
      (Icc 0 t₀ ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hf₂ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f₂ z.1 z.2.1 z.2.2)
      (Icc 0 s ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hval : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f₂ 0 r p = f₁ t₀ r p)
    (hderiv : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      derivWithin (fun τ ↦ f₁ τ r p) (Icc 0 t₀) t₀ =
        derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 s) 0) :
    let f := fun t r p ↦ if t ≤ t₀ then f₁ t r p else f₂ (t - t₀) r p
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 (t₀ + s) ×ˢ Icc r₁ r₂ ×ˢ univ) ∧
    (∀ t ∈ Icc 0 t₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      derivWithin (fun τ ↦ f τ r p) (Icc 0 (t₀ + s)) t =
        derivWithin (fun τ ↦ f₁ τ r p) (Icc 0 t₀) t ∧
      derivWithin (fun y ↦ f t y p) (Icc r₁ r₂) r =
        derivWithin (fun y ↦ f₁ t y p) (Icc r₁ r₂) r) ∧
    (∀ t ∈ Icc t₀ (t₀ + s), ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      derivWithin (fun τ ↦ f τ r p) (Icc 0 (t₀ + s)) t =
        derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 s) (t - t₀) ∧
      derivWithin (fun y ↦ f t y p) (Icc r₁ r₂) r =
        derivWithin (fun y ↦ f₂ (t - t₀) y p) (Icc r₁ r₂) r) := by
  intro f
  have ht₀_s : 0 < t₀ + s := by linarith
  let D₁ : Set (ℝ × ℝ × Vec2) := Icc 0 t₀ ×ˢ Icc r₁ r₂ ×ˢ univ
  let D₂ : Set (ℝ × ℝ × Vec2) := Icc t₀ (t₀ + s) ×ˢ Icc r₁ r₂ ×ˢ univ
  let D : Set (ℝ × ℝ × Vec2) := Icc 0 (t₀ + s) ×ˢ Icc r₁ r₂ ×ˢ univ
  have hD₁_u : UniqueDiffOn ℝ D₁ :=
    (uniqueDiffOn_Icc ht₀).prod ((uniqueDiffOn_Icc hr).prod uniqueDiffOn_univ)
  have hD₂_u : UniqueDiffOn ℝ D₂ :=
    (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + s)).prod
      ((uniqueDiffOn_Icc hr).prod uniqueDiffOn_univ)
  have hD_u : UniqueDiffOn ℝ D :=
    (uniqueDiffOn_Icc ht₀_s).prod ((uniqueDiffOn_Icc hr).prod uniqueDiffOn_univ)
  let F₁ : ℝ × ℝ × Vec2 → ℝ := fun z ↦ f₁ z.1 z.2.1 z.2.2
  let F₂ : ℝ × ℝ × Vec2 → ℝ := fun z ↦ f₂ (z.1 - t₀) z.2.1 z.2.2
  let F : ℝ × ℝ × Vec2 → ℝ := fun z ↦ f z.1 z.2.1 z.2.2
  have hsh : ContDiff ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ (z.1 - t₀, z.2.1, z.2.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hF₂_c1 : ContDiffOn ℝ 1 F₂ D₂ :=
    hf₂.comp hsh.contDiffOn fun z hz ↦ ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hiff₁ := (contDiffOn_succ_iff_fderivWithin (n := (0 : ℕ∞ω)) hD₁_u).mp hf₁
  have hiff₂ := (contDiffOn_succ_iff_fderivWithin (n := (0 : ℕ∞ω)) hD₂_u).mp hF₂_c1
  have hF₁_c : ContinuousOn (fderivWithin ℝ F₁ D₁) D₁ := contDiffOn_zero.mp hiff₁.2.2
  have hF₂_c : ContinuousOn (fderivWithin ℝ F₂ D₂) D₂ := contDiffOn_zero.mp hiff₂.2.2
  have hfd_match : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      fderivWithin ℝ F₁ D₁ (t₀, r, p) = fderivWithin ℝ F₂ D₂ (t₀, r, p) := by
    intro r hr_m p
    let z₀ : ℝ × ℝ × Vec2 := (t₀, r, p)
    have hz₀_1 : z₀ ∈ D₁ := ⟨⟨ht₀.le, le_rfl⟩, hr_m, mem_univ _⟩
    have hz₀_2 : z₀ ∈ D₂ := ⟨⟨le_rfl, by linarith⟩, hr_m, mem_univ _⟩
    have hdF₁ := (hiff₁.1 z₀ hz₀_1).hasFDerivWithinAt
    have hdF₂ := (hiff₂.1 z₀ hz₀_2).hasFDerivWithinAt
    have ht_1 : HasDerivWithinAt (fun τ : ℝ ↦ (τ, r, p)) (1, 0, 0) (Icc 0 t₀) t₀ :=
      (hasDerivWithinAt_id t₀ (Icc 0 t₀)).prodMk (hasDerivWithinAt_const t₀ (Icc 0 t₀) (r, p))
    have ht_eq1 : fderivWithin ℝ F₁ D₁ z₀ (1, 0, 0) =
        derivWithin (fun τ ↦ f₁ τ r p) (Icc 0 t₀) t₀ :=
      ((hdF₁.comp_hasDerivWithinAt t₀ ht_1
        (fun τ (hτ : τ ∈ Icc 0 t₀) ↦ (⟨hτ, hr_m, mem_univ _⟩ :
          (τ, r, p) ∈ Icc 0 t₀ ×ˢ Icc r₁ r₂ ×ˢ univ))).derivWithin
        (uniqueDiffOn_Icc ht₀ t₀ ⟨ht₀.le, le_rfl⟩)).symm
    have hts : t₀ < t₀ + s := by linarith
    have ht_2 : HasDerivWithinAt (fun τ : ℝ ↦ (τ, r, p)) (1, 0, 0) (Icc t₀ (t₀ + s)) t₀ :=
      (hasDerivWithinAt_id t₀ (Icc t₀ (t₀ + s))).prodMk
        (hasDerivWithinAt_const t₀ (Icc t₀ (t₀ + s)) (r, p))
    have hcomp_s2 : HasDerivWithinAt (fun τ ↦ f₂ (τ - t₀) r p)
        (fderivWithin ℝ F₂ D₂ z₀ (1, 0, 0)) (Icc t₀ (t₀ + s)) t₀ :=
      hdF₂.comp_hasDerivWithinAt t₀ ht_2
        (fun τ (hτ : τ ∈ Icc t₀ (t₀ + s)) ↦ (⟨hτ, hr_m, mem_univ _⟩ :
          (τ, r, p) ∈ Icc t₀ (t₀ + s) ×ˢ Icc r₁ r₂ ×ˢ univ))
    have hslice₂ : ContDiffOn ℝ 1 (fun τ ↦ f₂ τ r p) (Icc 0 s) :=
      hf₂.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk contDiffOn_const))
        fun τ hτ ↦ ⟨hτ, hr_m, mem_univ _⟩
    have hd_slice₂ : HasDerivWithinAt (fun τ ↦ f₂ τ r p)
        (derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 s) 0) (Icc 0 s) (t₀ - t₀) := by
      rw [sub_self]
      exact (hslice₂.differentiableOn one_ne_zero 0 (left_mem_Icc.mpr hs.le)).hasDerivWithinAt
    have hin_sub : HasDerivWithinAt (fun τ : ℝ ↦ τ - t₀) 1 (Icc t₀ (t₀ + s)) t₀ := by
      simpa using (hasDerivWithinAt_id t₀ (Icc t₀ (t₀ + s))).sub_const t₀
    have hcomp_t2 : HasDerivWithinAt (fun τ ↦ f₂ (τ - t₀) r p)
        (derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 s) 0) (Icc t₀ (t₀ + s)) t₀ :=
      (hd_slice₂.comp (h := fun τ : ℝ ↦ τ - t₀) t₀ hin_sub
        (fun τ (hτ : τ ∈ Icc t₀ (t₀ + s)) ↦ (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ :
          τ - t₀ ∈ Icc 0 s))).congr_deriv (mul_one _)
    have ht_eq2 : fderivWithin ℝ F₂ D₂ z₀ (1, 0, 0) =
        derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 s) 0 := by
      rw [(hcomp_s2.derivWithin (uniqueDiffOn_Icc hts t₀ ⟨le_rfl, hts.le⟩)).symm,
        hcomp_t2.derivWithin (uniqueDiffOn_Icc hts t₀ ⟨le_rfl, hts.le⟩)]
    have hr_c : HasDerivWithinAt (fun y : ℝ ↦ (t₀, y, p)) (0, 1, 0) (Icc r₁ r₂) r :=
      (hasDerivWithinAt_const r (Icc r₁ r₂) t₀).prodMk
        ((hasDerivWithinAt_id r (Icc r₁ r₂)).prodMk (hasDerivWithinAt_const r (Icc r₁ r₂) p))
    have hr_eq1 : fderivWithin ℝ F₁ D₁ z₀ (0, 1, 0) =
        derivWithin (fun y ↦ f₁ t₀ y p) (Icc r₁ r₂) r :=
      ((hdF₁.comp_hasDerivWithinAt r hr_c
        (fun y (hy : y ∈ Icc r₁ r₂) ↦ (⟨⟨ht₀.le, le_rfl⟩, hy, mem_univ _⟩ :
          (t₀, y, p) ∈ Icc 0 t₀ ×ˢ Icc r₁ r₂ ×ˢ univ))).derivWithin
        (uniqueDiffOn_Icc hr r hr_m)).symm
    have hr_eq2 : fderivWithin ℝ F₂ D₂ z₀ (0, 1, 0) =
        derivWithin (fun y ↦ f₂ 0 y p) (Icc r₁ r₂) r := by
      have hc := (hdF₂.comp_hasDerivWithinAt r hr_c
        (fun y (hy : y ∈ Icc r₁ r₂) ↦ (⟨⟨le_rfl, hts.le⟩, hy, mem_univ _⟩ :
          (t₀, y, p) ∈ Icc t₀ (t₀ + s) ×ˢ Icc r₁ r₂ ×ˢ univ))).derivWithin
        (uniqueDiffOn_Icc hr r hr_m)
      change derivWithin (fun y ↦ f₂ (t₀ - t₀) y p) (Icc r₁ r₂) r =
        fderivWithin ℝ F₂ D₂ z₀ (0, 1, 0) at hc
      rw [sub_self] at hc
      exact hc.symm
    have hp_eq : ∀ w : Vec2,
        fderivWithin ℝ F₁ D₁ z₀ (0, 0, w) = fderivWithin ℝ F₂ D₂ z₀ (0, 0, w) := fun w ↦ by
      let cp : Vec2 → ℝ × ℝ × Vec2 := fun q ↦ (t₀, r, q)
      let Lp : Vec2 →L[ℝ] ℝ × ℝ × Vec2 :=
        ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Vec2))
      have hcp : HasFDerivWithinAt cp Lp univ p :=
        ((hasFDerivAt_const t₀ p).prodMk
          ((hasFDerivAt_const r p).prodMk (hasFDerivAt_id p))).hasFDerivWithinAt
      have h1p : HasFDerivWithinAt (fun q ↦ f₁ t₀ r q)
          ((fderivWithin ℝ F₁ D₁ z₀).comp Lp) univ p := by
        change HasFDerivWithinAt (F₁ ∘ cp) ((fderivWithin ℝ F₁ D₁ z₀).comp Lp) univ p
        exact hdF₁.comp p hcp fun q _ ↦ (⟨⟨ht₀.le, le_rfl⟩, hr_m, mem_univ _⟩ :
          (t₀, r, q) ∈ Icc 0 t₀ ×ˢ Icc r₁ r₂ ×ˢ univ)
      have h2p : HasFDerivWithinAt (fun q ↦ f₂ 0 r q)
          ((fderivWithin ℝ F₂ D₂ z₀).comp Lp) univ p := by
        have h : HasFDerivWithinAt (F₂ ∘ cp) ((fderivWithin ℝ F₂ D₂ z₀).comp Lp) univ p :=
          hdF₂.comp p hcp fun q _ ↦ (⟨⟨le_rfl, hts.le⟩, hr_m, mem_univ _⟩ :
            (t₀, r, q) ∈ Icc t₀ (t₀ + s) ×ˢ Icc r₁ r₂ ×ˢ univ)
        change HasFDerivWithinAt (fun q ↦ f₂ (t₀ - t₀) r q)
          ((fderivWithin ℝ F₂ D₂ z₀).comp Lp) univ p at h
        rwa [sub_self] at h
      have hfun_eq : (fun q ↦ f₂ 0 r q) = (fun q ↦ f₁ t₀ r q) := funext fun q ↦ hval r hr_m q
      rw [hfun_eq] at h2p
      have heq1 := h1p.fderivWithin (uniqueDiffOn_univ p trivial)
      have heq2 := h2p.fderivWithin (uniqueDiffOn_univ p trivial)
      exact congrArg (fun M : Vec2 →L[ℝ] ℝ ↦ M w) (heq1.symm.trans heq2)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv_split : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : Vec2)) +
        (v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : Vec2)) + ((0 : ℝ), (0 : ℝ), v.2.2)) := by
      ext <;> simp
    rw [hv_split, map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
      ht_eq1, ht_eq2, hderiv r hr_m p, hr_eq1, hr_eq2,
      derivWithin_congr (fun y hy ↦ (hval y hy p).symm) (hval r hr_m p).symm, hp_eq v.2.2]
  let L : ℝ × ℝ × Vec2 → (ℝ × ℝ × Vec2 →L[ℝ] ℝ) := fun z ↦
    if z.1 ≤ t₀ then fderivWithin ℝ F₁ D₁ z else fderivWithin ℝ F₂ D₂ z
  have hL_cont : ContinuousOn L D := by
    have hcov : D = D₁ ∪ D₂ := by
      ext z
      simp only [D, D₁, D₂, mem_prod, mem_Icc, mem_union, mem_univ, and_true]
      constructor
      · rintro ⟨⟨h0, hts⟩, hr_m⟩
        rcases le_or_gt z.1 t₀ with hle | hgt
        · exact Or.inl ⟨⟨h0, hle⟩, hr_m⟩
        · exact Or.inr ⟨⟨hgt.le, hts⟩, hr_m⟩
      · rintro (⟨⟨h0, hle⟩, hr_m⟩ | ⟨⟨hle, hts⟩, hr_m⟩)
        · exact ⟨⟨h0, hle.trans (by linarith)⟩, hr_m⟩
        · exact ⟨⟨ht₀.le.trans hle, hts⟩, hr_m⟩
    rw [hcov]
    refine ContinuousOn.union_of_isClosed (hF₁_c.congr fun z hz ↦ ite_eq_left hz.1.2)
      (hF₂_c.congr fun z hz ↦ ?_)
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ))
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ))
    dsimp only [L]; split_ifs with hle
    · obtain rfl : z.1 = t₀ := le_antisymm hle hz.1.1
      exact hfd_match z.2.1 hz.2.1 z.2.2
    · rfl
  have hF_left : EqOn F F₁ D₁ := fun z hz ↦ ite_eq_left hz.1.2
  have hF_right : EqOn F F₂ D₂ := fun z hz ↦ by
    dsimp only [F, f]; split_ifs with hle
    · obtain rfl : z.1 = t₀ := le_antisymm hle hz.1.1
      dsimp only [F₁, F₂]; rw [sub_self, hval z.2.1 hz.2.1 z.2.2]
    · rfl
  have hfd_all : ∀ z ∈ D, HasFDerivWithinAt F (L z) D z := by
    intro z hz
    rcases lt_trichotomy z.1 t₀ with hlt | heq | hgt
    · have hz₁ : z ∈ D₁ := ⟨⟨hz.1.1, hlt.le⟩, hz.2⟩
      have h1 := ((hiff₁.1 z hz₁).hasFDerivWithinAt).congr hF_left (hF_left hz₁)
      have hop : IsOpen {w : ℝ × ℝ × Vec2 | w.1 < t₀} := isOpen_lt continuous_fst continuous_const
      have hsub : D ∩ {w : ℝ × ℝ × Vec2 | w.1 < t₀} = D₁ ∩ {w : ℝ × ℝ × Vec2 | w.1 < t₀} := by
        ext w; simp only [D, D₁, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq, mem_univ,
          and_true]; grind
      rw [← hasFDerivWithinAt_inter (hop.mem_nhds hlt), ← hsub,
        hasFDerivWithinAt_inter (hop.mem_nhds hlt)] at h1
      simpa only [L, ite_eq_left hlt.le] using h1
    · have hz₁ : z ∈ D₁ := ⟨⟨hz.1.1, heq.le⟩, hz.2⟩
      have hz₂ : z ∈ D₂ := ⟨⟨heq.ge, hz.1.2⟩, hz.2⟩
      have h1 := ((hiff₁.1 z hz₁).hasFDerivWithinAt).congr hF_left (hF_left hz₁)
      have h2 := ((hiff₂.1 z hz₂).hasFDerivWithinAt).congr hF_right (hF_right hz₂)
      have hmt : fderivWithin ℝ F₂ D₂ z = fderivWithin ℝ F₁ D₁ z := by
        rcases z with ⟨t, r, p⟩
        dsimp only at heq; subst heq
        exact (hfd_match r hz.2.1 p).symm
      rw [hmt] at h2
      have hun : D₁ ∪ D₂ = D := by
        ext w; simp only [D, D₁, D₂, mem_union, mem_prod, mem_Icc, mem_univ, and_true]; grind
      rw [← hun]
      simpa only [L, ite_eq_left heq.le] using h1.union h2
    · have hz₂ : z ∈ D₂ := ⟨⟨hgt.le, hz.1.2⟩, hz.2⟩
      have h2 := ((hiff₂.1 z hz₂).hasFDerivWithinAt).congr hF_right (hF_right hz₂)
      have hop : IsOpen {w : ℝ × ℝ × Vec2 | t₀ < w.1} := isOpen_lt continuous_const continuous_fst
      have hsub : D ∩ {w : ℝ × ℝ × Vec2 | t₀ < w.1} = D₂ ∩ {w : ℝ × ℝ × Vec2 | t₀ < w.1} := by
        ext w; simp only [D, D₂, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq, mem_univ,
          and_true]; grind
      rw [← hasFDerivWithinAt_inter (hop.mem_nhds hgt), ← hsub,
        hasFDerivWithinAt_inter (hop.mem_nhds hgt)] at h2
      simpa only [L, ite_eq_right (not_le.mpr hgt)] using h2
  have hf_c1 : ContDiffOn ℝ 1 F D := contDiffOn_succ_of_fderivWithin (n := (0 : ℕ∞ω))
    (fun z hz ↦ (hfd_all z hz).differentiableWithinAt) (by simp)
    (contDiffOn_zero.mpr (hL_cont.congr fun z hz ↦ (hfd_all z hz).fderivWithin (hD_u z hz)))
  refine ⟨hf_c1, fun t ht r hr_m p ↦ ?_, fun t ht r hr_m p ↦ ?_⟩
  · have htD : t ∈ Icc 0 (t₀ + s) := ⟨ht.1, ht.2.trans (by linarith)⟩
    have hst : ContDiffOn ℝ 1 (fun τ ↦ f τ r p) (Icc 0 (t₀ + s)) :=
      hf_c1.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk contDiffOn_const))
        fun τ hτ ↦ ⟨hτ, hr_m, mem_univ _⟩
    have hdt_eq : derivWithin (fun τ ↦ f τ r p) (Icc 0 (t₀ + s)) t =
        derivWithin (fun τ ↦ f₁ τ r p) (Icc 0 t₀) t := by
      have hd : HasDerivWithinAt (fun τ ↦ f₁ τ r p)
          (derivWithin (fun τ ↦ f τ r p) (Icc 0 (t₀ + s)) t) (Icc 0 t₀) t :=
        ((hst.differentiableOn one_ne_zero t htD).hasDerivWithinAt.mono
          (Icc_subset_Icc_right (by linarith))).congr
          (fun τ hτ ↦ (ite_eq_left hτ.2 : f τ r p = f₁ τ r p).symm)
          (ite_eq_left ht.2 : f t r p = f₁ t r p).symm
      exact (hd.derivWithin (uniqueDiffOn_Icc ht₀ t ht)).symm
    exact ⟨hdt_eq, derivWithin_congr (fun y _ ↦ ite_eq_left ht.2) (ite_eq_left ht.2)⟩
  · have htD : t ∈ Icc 0 (t₀ + s) := ⟨ht₀.le.trans ht.1, ht.2⟩
    have hst : ContDiffOn ℝ 1 (fun τ ↦ f τ r p) (Icc 0 (t₀ + s)) :=
      hf_c1.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk contDiffOn_const))
        fun τ hτ ↦ ⟨hτ, hr_m, mem_univ _⟩
    have hd_all := (hst.differentiableOn one_ne_zero t htD).hasDerivWithinAt
    have hd_shift := hd_all.mono (Icc_subset_Icc_left ht₀.le)
    have heq_f2 : EqOn (fun τ ↦ f τ r p) (fun τ ↦ f₂ (τ - t₀) r p) (Icc t₀ (t₀ + s)) :=
      fun τ hτ ↦ by
        dsimp only [f]; split_ifs with hle
        · obtain rfl : τ = t₀ := le_antisymm hle hτ.1
          rw [sub_self, hval r hr_m p]
        · rfl
    have hd_sub := (hd_shift.congr (fun τ hτ ↦ (heq_f2 hτ).symm)
      (heq_f2 ht).symm).derivWithin (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + s) t ht)
    have hslice₂ : ContDiffOn ℝ 1 (fun τ ↦ f₂ τ r p) (Icc 0 s) :=
      hf₂.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk contDiffOn_const))
        fun τ hτ ↦ ⟨hτ, hr_m, mem_univ _⟩
    have hd_s2 := (hslice₂.differentiableOn one_ne_zero (t - t₀)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt
    have hin : HasDerivWithinAt (fun τ : ℝ ↦ τ - t₀) 1 (Icc t₀ (t₀ + s)) t := by
      simpa using (hasDerivWithinAt_id t (Icc t₀ (t₀ + s))).sub_const t₀
    have hd_comp : derivWithin (fun τ ↦ f₂ (τ - t₀) r p) (Icc t₀ (t₀ + s)) t =
        derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 s) (t - t₀) :=
      ((hd_s2.comp (h := fun τ : ℝ ↦ τ - t₀) t hin
        fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).congr_deriv
        (mul_one _)).derivWithin (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + s) t ht)
    have hdt_eq : derivWithin (fun τ ↦ f τ r p) (Icc 0 (t₀ + s)) t =
        derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 s) (t - t₀) :=
      hd_sub.symm.trans hd_comp
    have hdr_eq : derivWithin (fun y ↦ f t y p) (Icc r₁ r₂) r =
        derivWithin (fun y ↦ f₂ (t - t₀) y p) (Icc r₁ r₂) r := by
      refine derivWithin_congr (fun y hy ↦ ?_) ?_
      · dsimp only [f]; split_ifs with hle
        · obtain rfl : t = t₀ := le_antisymm hle ht.1
          rw [sub_self, hval y hy p]
        · rfl
      · dsimp only [f]; split_ifs with hle
        · obtain rfl : t = t₀ := le_antisymm hle ht.1
          rw [sub_self, hval r hr_m p]
        · rfl
    exact ⟨hdt_eq, hdr_eq⟩

/-- Time-gluing of two consecutive classical IBVP solutions across the interface $t = t_0$. -/
theorem ibvp_glue {r₁ r₂ t₀ s lam : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (ht₀ : 0 < t₀) (hs : 0 < s)
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ} {Er₁ Eθ₁ B₁ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (h₁ : IsVlasovMaxwellIBVPOn r₁ r₂ t₀ lam f₀ Eθ₀ B₀ Eb Bext f₁ Er₁ Eθ₁ B₁)
    (h₂ : IsVlasovMaxwellIBVPOn r₁ r₂ s (Er₁ t₀ r₁) (f₁ t₀) (Eθ₁ t₀) (B₁ t₀)
      (fun τ r ↦ Eb (t₀ + τ) r) (fun τ r ↦ Bext (t₀ + τ) r) f₂ Er₂ Eθ₂ B₂) :
    let f := fun t r p ↦ if t ≤ t₀ then f₁ t r p else f₂ (t - t₀) r p
    let Er := fun t r ↦ if t ≤ t₀ then Er₁ t r else Er₂ (t - t₀) r
    let Eθ := fun t r ↦ if t ≤ t₀ then Eθ₁ t r else Eθ₂ (t - t₀) r
    let B := fun t r ↦ if t ≤ t₀ then B₁ t r else B₂ (t - t₀) r
    IsVlasovMaxwellIBVPOn r₁ r₂ (t₀ + s) lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B ∧
    (∀ t ∈ Icc 0 t₀, ∀ r ∈ Icc r₁ r₂,
      (∀ p : Vec2, f t r p = f₁ t r p) ∧
        Er t r = Er₁ t r ∧ Eθ t r = Eθ₁ t r ∧ B t r = B₁ t r) := by
  intro f Er Eθ B
  have hEr_match : ∀ r ∈ Icc r₁ r₂, Er₂ 0 r = Er₁ t₀ r := by
    have hG₁ := h₁.2.1.2.2.2.1 t₀ (right_mem_Icc.mpr ht₀.le)
    have hG₂ := h₂.2.1.2.2.2.1 0 (left_mem_Icc.mpr hs.le)
    have hd_zero : ∀ y ∈ Icc r₁ r₂,
        HasDerivWithinAt (fun y ↦ y * (Er₂ 0 y - Er₁ t₀ y)) 0 (Icc r₁ r₂) y := fun y hy ↦ by
      have h1 := hasDerivWithinAt_snd_of_contDiffOn_prod
        (u := fun τ y ↦ y * Er₂ τ y) hs hr (contDiffOn_snd.mul h₂.2.1.1)
        (left_mem_Icc.mpr hs.le) hy
      have h2 := hasDerivWithinAt_snd_of_contDiffOn_prod
        (u := fun τ y ↦ y * Er₁ τ y) ht₀ hr (contDiffOn_snd.mul h₁.2.1.1)
        (right_mem_Icc.mpr ht₀.le) hy
      refine ((h1.sub h2).congr (fun w _ ↦ by dsimp only [Pi.sub_apply]; ring)
        (by dsimp only [Pi.sub_apply]; ring)).congr_deriv ?_
      have hg2 := congrArg (y * ·) (hG₂ y hy)
      have hg1 := congrArg (y * ·) (hG₁ y hy)
      have hrho : chargeDensity f₂ 0 y = chargeDensity f₁ t₀ y := by
        rw [chargeDensity_apply, chargeDensity_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ h₂.2.2.1 y hy p)
      field_simp [(hr₁.trans_le hy.1).ne'] at hg2 hg1
      rw [hrho] at hg2; linarith [hg2, hg1]
    intro r hr_m
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd_zero
      (fun _ _ ↦ by simp) (convex_Icc r₁ r₂) (left_mem_Icc.mpr hr.le) hr_m
    rw [zero_mul, h₂.2.2.2.2.2.1, sub_self, mul_zero, sub_zero, norm_eq_abs,
      abs_nonpos_iff] at hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (hr₁.trans_le hr_m.1).ne')
  have hdt_Er : ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ Er₁ τ r) (Icc 0 t₀) t₀ =
        derivWithin (fun τ ↦ Er₂ τ r) (Icc 0 s) 0 := fun r hr_m ↦ by
    rw [h₁.2.1.2.2.2.2.1 t₀ (right_mem_Icc.mpr ht₀.le) r hr_m,
      h₂.2.1.2.2.2.2.1 0 (left_mem_Icc.mpr hs.le) r hr_m]
    congr 1; rw [radialCurrent_apply, radialCurrent_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      congrArg (relVelR p * ·) (h₂.2.2.1 r hr_m p).symm)
  have hdt_Eθ : ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ Eθ₁ τ r) (Icc 0 t₀) t₀ =
        derivWithin (fun τ ↦ Eθ₂ τ r) (Icc 0 s) 0 := fun r hr_m ↦ by
    rw [h₁.2.1.2.2.2.2.2.1 t₀ (right_mem_Icc.mpr ht₀.le) r hr_m,
      h₂.2.1.2.2.2.2.2.1 0 (left_mem_Icc.mpr hs.le) r hr_m]
    have hdr_eq : derivWithin (B₁ t₀) (Icc r₁ r₂) r = derivWithin (B₂ 0) (Icc r₁ r₂) r :=
      derivWithin_congr (fun y hy ↦ (h₂.2.2.2.2.1 y hy).symm) (h₂.2.2.2.2.1 r hr_m).symm
    have hj_eq : angularCurrent f₁ t₀ r = angularCurrent f₂ 0 r := by
      rw [angularCurrent_apply, angularCurrent_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
        congrArg (relVelTheta p * ·) (h₂.2.2.1 r hr_m p).symm)
    rw [hdr_eq, hj_eq]
  have hdt_B : ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ B₁ τ r) (Icc 0 t₀) t₀ =
        derivWithin (fun τ ↦ B₂ τ r) (Icc 0 s) 0 := fun r hr_m ↦ by
    rw [h₁.2.1.2.2.2.2.2.2 t₀ (right_mem_Icc.mpr ht₀.le) r hr_m,
      h₂.2.1.2.2.2.2.2.2 0 (left_mem_Icc.mpr hs.le) r hr_m]
    rw [derivWithin_congr (fun y hy ↦ congrArg (y * ·) (h₂.2.2.2.1 y hy).symm)
      (congrArg (r * ·) (h₂.2.2.2.1 r hr_m).symm)]
  have hdt_f : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      derivWithin (fun τ ↦ f₁ τ r p) (Icc 0 t₀) t₀ =
        derivWithin (fun τ ↦ f₂ τ r p) (Icc 0 s) 0 := fun r hr_m p ↦ by
    have hv₁ := h₁.1.2 t₀ (right_mem_Icc.mpr ht₀.le) r hr_m p
    have hv₂ := h₂.1.2 0 (left_mem_Icc.mpr hs.le) r hr_m p
    simp only [add_zero] at hv₂
    have hdr : derivWithin (fun y ↦ f₂ 0 y p) (Icc r₁ r₂) r =
        derivWithin (fun y ↦ f₁ t₀ y p) (Icc r₁ r₂) r :=
      derivWithin_congr (fun y hy ↦ h₂.2.2.1 y hy p) (h₂.2.2.1 r hr_m p)
    have hdp : fderiv ℝ (fun q ↦ f₂ 0 r q) p = fderiv ℝ (fun q ↦ f₁ t₀ r q) p := by
      congr 1; exact funext fun q ↦ h₂.2.2.1 r hr_m q
    rw [hEr_match r hr_m, h₂.2.2.2.1 r hr_m, h₂.2.2.2.2.1 r hr_m, hdr, hdp] at hv₂
    linarith
  obtain ⟨hEr_c1, hEr_d1, hEr_d2⟩ :=
    contDiffOn_glue_rect ht₀ hs hr h₁.2.1.1 h₂.2.1.1 hEr_match hdt_Er
  obtain ⟨hEθ_c1, hEθ_d1, hEθ_d2⟩ :=
    contDiffOn_glue_rect ht₀ hs hr h₁.2.1.2.1 h₂.2.1.2.1 h₂.2.2.2.1 hdt_Eθ
  obtain ⟨hB_c1, hB_d1, hB_d2⟩ :=
    contDiffOn_glue_rect ht₀ hs hr h₁.2.1.2.2.1 h₂.2.1.2.2.1 h₂.2.2.2.2.1 hdt_B
  obtain ⟨hf_c1, hf_d1, hf_d2⟩ :=
    contDiffOn_glue_vlasov ht₀ hs hr h₁.1.1 h₂.1.1 h₂.2.2.1 hdt_f
  refine ⟨⟨⟨hf_c1, fun t ht r hr_m p ↦ ?_⟩,
      ⟨hEr_c1, hEθ_c1, hB_c1, ?_, ?_, ?_, ?_⟩,
      fun r hr_m p ↦ (ite_eq_left ht₀.le : f 0 r p = f₁ 0 r p).trans (h₁.2.2.1 r hr_m p),
      fun r hr_m ↦ (ite_eq_left ht₀.le : Eθ 0 r = Eθ₁ 0 r).trans (h₁.2.2.2.1 r hr_m),
      fun r hr_m ↦ (ite_eq_left ht₀.le : B 0 r = B₁ 0 r).trans (h₁.2.2.2.2.1 r hr_m),
      (ite_eq_left ht₀.le : Er 0 r₁ = Er₁ 0 r₁).trans h₁.2.2.2.2.2.1,
      fun t ht ↦ ?_, fun t ht p ↦ ?_⟩,
    fun t ht r hr_m ↦ ⟨fun _ ↦ ite_eq_left ht.2, ite_eq_left ht.2, ite_eq_left ht.2,
      ite_eq_left ht.2⟩⟩
  · rcases le_or_gt t t₀ with hle | hgt
    · have ht₁ : t ∈ Icc 0 t₀ := ⟨ht.1, hle⟩
      have hfdp : fderiv ℝ (fun q ↦ f t r q) p = fderiv ℝ (fun q ↦ f₁ t r q) p := by
        congr 1; exact funext fun q ↦ ite_eq_left hle
      rw [(hf_d1 t ht₁ r hr_m p).1, (hf_d1 t ht₁ r hr_m p).2, hfdp]
      simpa only [Er, Eθ, B, ite_eq_left hle] using h₁.1.2 t ht₁ r hr_m p
    · have ht₂ : t ∈ Icc t₀ (t₀ + s) := ⟨hgt.le, ht.2⟩
      have ht₂' : t - t₀ ∈ Icc 0 s := ⟨by linarith, by linarith [ht.2]⟩
      have hfdp : fderiv ℝ (fun q ↦ f t r q) p = fderiv ℝ (fun q ↦ f₂ (t - t₀) r q) p := by
        congr 1; exact funext fun q ↦ ite_eq_right (not_le.mpr hgt)
      rw [(hf_d2 t ht₂ r hr_m p).1, (hf_d2 t ht₂ r hr_m p).2, hfdp]
      have hv := h₂.1.2 (t - t₀) ht₂' r hr_m p
      dsimp only at hv
      rw [add_sub_cancel] at hv
      simpa only [Er, Eθ, B, ite_eq_right (not_le.mpr hgt)] using hv
  · intro t ht r hr_m
    rcases le_or_gt t t₀ with hle | hgt
    · have ht₁ : t ∈ Icc 0 t₀ := ⟨ht.1, hle⟩
      have hdr : derivWithin (fun y ↦ y * Er t y) (Icc r₁ r₂) r =
          derivWithin (fun y ↦ y * Er₁ t y) (Icc r₁ r₂) r :=
        derivWithin_congr (fun y _ ↦ by dsimp only [Er]; rw [ite_eq_left hle])
          (by dsimp only [Er]; rw [ite_eq_left hle])
      have hrho : chargeDensity f t r = chargeDensity f₁ t r := by
        rw [chargeDensity_apply, chargeDensity_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ite_eq_left hle)
      rw [hdr, hrho]; exact h₁.2.1.2.2.2.1 t ht₁ r hr_m
    · have ht₂' : t - t₀ ∈ Icc 0 s := ⟨by linarith, by linarith [ht.2]⟩
      have hdr : derivWithin (fun y ↦ y * Er t y) (Icc r₁ r₂) r =
          derivWithin (fun y ↦ y * Er₂ (t - t₀) y) (Icc r₁ r₂) r :=
        derivWithin_congr (fun y _ ↦ by dsimp only [Er]; rw [ite_eq_right (not_le.mpr hgt)])
          (by dsimp only [Er]; rw [ite_eq_right (not_le.mpr hgt)])
      have hrho : chargeDensity f t r = chargeDensity f₂ (t - t₀) r := by
        rw [chargeDensity_apply, chargeDensity_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ite_eq_right (not_le.mpr hgt))
      rw [hdr, hrho]; exact h₂.2.1.2.2.2.1 (t - t₀) ht₂' r hr_m
  · intro t ht r hr_m
    rcases le_or_gt t t₀ with hle | hgt
    · have ht₁ : t ∈ Icc 0 t₀ := ⟨ht.1, hle⟩
      have hj : radialCurrent f t r = radialCurrent f₁ t r := by
        rw [radialCurrent_apply, radialCurrent_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
          congrArg (relVelR p * ·) (ite_eq_left hle))
      rw [(hEr_d1 t ht₁ r hr_m).1, hj]; exact h₁.2.1.2.2.2.2.1 t ht₁ r hr_m
    · have ht₂ : t ∈ Icc t₀ (t₀ + s) := ⟨hgt.le, ht.2⟩
      have ht₂' : t - t₀ ∈ Icc 0 s := ⟨by linarith, by linarith [ht.2]⟩
      have hj : radialCurrent f t r = radialCurrent f₂ (t - t₀) r := by
        rw [radialCurrent_apply, radialCurrent_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
          congrArg (relVelR p * ·) (ite_eq_right (not_le.mpr hgt)))
      rw [(hEr_d2 t ht₂ r hr_m).1, hj]; exact h₂.2.1.2.2.2.2.1 (t - t₀) ht₂' r hr_m
  · intro t ht r hr_m
    rcases le_or_gt t t₀ with hle | hgt
    · have ht₁ : t ∈ Icc 0 t₀ := ⟨ht.1, hle⟩
      have hj : angularCurrent f t r = angularCurrent f₁ t r := by
        rw [angularCurrent_apply, angularCurrent_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
          congrArg (relVelTheta p * ·) (ite_eq_left hle))
      rw [(hEθ_d1 t ht₁ r hr_m).1, (hB_d1 t ht₁ r hr_m).2, hj]
      exact h₁.2.1.2.2.2.2.2.1 t ht₁ r hr_m
    · have ht₂ : t ∈ Icc t₀ (t₀ + s) := ⟨hgt.le, ht.2⟩
      have ht₂' : t - t₀ ∈ Icc 0 s := ⟨by linarith, by linarith [ht.2]⟩
      have hj : angularCurrent f t r = angularCurrent f₂ (t - t₀) r := by
        rw [angularCurrent_apply, angularCurrent_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
          congrArg (relVelTheta p * ·) (ite_eq_right (not_le.mpr hgt)))
      rw [(hEθ_d2 t ht₂ r hr_m).1, (hB_d2 t ht₂ r hr_m).2, hj]
      exact h₂.2.1.2.2.2.2.2.1 (t - t₀) ht₂' r hr_m
  · intro t ht r hr_m
    rcases le_or_gt t t₀ with hle | hgt
    · have ht₁ : t ∈ Icc 0 t₀ := ⟨ht.1, hle⟩
      have hdr : derivWithin (fun y ↦ y * Eθ t y) (Icc r₁ r₂) r =
          derivWithin (fun y ↦ y * Eθ₁ t y) (Icc r₁ r₂) r :=
        derivWithin_congr (fun y _ ↦ by dsimp only [Eθ]; rw [ite_eq_left hle])
          (by dsimp only [Eθ]; rw [ite_eq_left hle])
      rw [(hB_d1 t ht₁ r hr_m).1, hdr]; exact h₁.2.1.2.2.2.2.2.2 t ht₁ r hr_m
    · have ht₂ : t ∈ Icc t₀ (t₀ + s) := ⟨hgt.le, ht.2⟩
      have ht₂' : t - t₀ ∈ Icc 0 s := ⟨by linarith, by linarith [ht.2]⟩
      have hdr : derivWithin (fun y ↦ y * Eθ t y) (Icc r₁ r₂) r =
          derivWithin (fun y ↦ y * Eθ₂ (t - t₀) y) (Icc r₁ r₂) r :=
        derivWithin_congr (fun y _ ↦ by dsimp only [Eθ]; rw [ite_eq_right (not_le.mpr hgt)])
          (by dsimp only [Eθ]; rw [ite_eq_right (not_le.mpr hgt)])
      rw [(hB_d2 t ht₂ r hr_m).1, hdr]; exact h₂.2.1.2.2.2.2.2.2 (t - t₀) ht₂' r hr_m
  · rcases le_or_gt t t₀ with hle | hgt
    · simpa only [Eθ, ite_eq_left hle] using h₁.2.2.2.2.2.2.1 t ⟨ht.1, hle⟩
    · have h := h₂.2.2.2.2.2.2.1 (t - t₀) ⟨by linarith, by linarith [ht.2]⟩
      dsimp only at h
      rw [add_sub_cancel] at h
      simpa only [Eθ, ite_eq_right (not_le.mpr hgt)] using h
  · rcases le_or_gt t t₀ with hle | hgt
    · simpa only [f, ite_eq_left hle] using h₁.2.2.2.2.2.2.2 t ⟨ht.1, hle⟩ p
    · simpa only [f, ite_eq_right (not_le.mpr hgt)] using
        h₂.2.2.2.2.2.2.2 (t - t₀) ⟨by linarith, by linarith [ht.2]⟩ p

end Papers.arxiv_2111_04583
