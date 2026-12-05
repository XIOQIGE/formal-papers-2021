module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Non-Existence and
   Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model", arXiv:2103.16661,
   https://arxiv.org/abs/2103.16661, DOI: https://doi.org/10.1103/PhysRevD.103.124045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16661.RankineHugoniot
public import Papers.arxiv_2103_16661.CausalityAppendix
public import Papers.arxiv_2103_16661.SmallAmplitudeCoord
public import PaperLib.Dynamics.CenterManifoldReduction.Localization

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-Amplitude Existence of BDN Shock Profiles (Theorem 1(i))

Formalization of the small-amplitude shock-profile existence theorem (Section 3 L501–585,
Theorem 1(i)) of Heinrich Freistühler, *"Non-Existence and Existence of Shock Profiles in the
Bemfica-Disconzi-Noronha Model"* (`arXiv:2103.16661`, Phys. Rev. D 103, 124045 (2021)).

Using the localized `C¹` center manifold from `SmallAmplitudeCoord`, the 1D reduced vector field
along each shock fiber `q̃ = 3 / 4 + σ` (`0 < σ < σ₀`) vanishes exclusively at the end-state
coordinates `x_+(q̃) < 0 < x_-(q̃)` and is strictly negative on `(x_+(q̃), x_-(q̃))`. Solving the
scalar ODE forward and backward inside the compact trap `[x_+(q̃), x_-(q̃)]`, gluing at `t = 0`,
lifting to the center manifold, and pulling back via `coordEquiv` yields a `C¹` dissipation profile
for every sufficiently weak Lax shock (for any `η, μ, ν > 0`).

## Main declarations

* `theorem1_part_i_rightMoving2`: every right-moving `(ψ_-(q̃), ψ_+(q̃))` shock with sufficiently
  small `q̃ - 3 / 4 > 0` admits a 1+1D `C¹` dissipation profile.
* `theorem1_part_i_2`: every standing 1+1D Lax shock (`IsStandingLaxShock2`, right- or left-moving)
  of sufficiently small amplitude admits a 1+1D `C¹` dissipation profile.
* `theorem1_part_i_4`: **Theorem 1(i)** — for any `η, μ, ν > 0`, every 3+1D Lax shock
  `IsLaxShock4 ξ ψ_- ψ_+` of sufficiently small amplitude `shockVelocityJumpSq ψ_- ψ_+ < δ`
  admits a 3+1D `C¹` dissipation profile `IsDissipationProfile4`.

## Source correspondence

`TWRFD_v270321.tex` (§1 L175–178 Theorem 1(i), §3 L501–585).

## Formalization Notes

None (uses the corrected `a ^ (-5 : ℝ)` homothety scaling `isDissipationProfile2_smul` from
`Defs.lean`).
-/

public section

namespace Papers.arxiv_2103_16661

open Filter Matrix Set Topology
open scoped NNReal

/-! ### 1. One-Dimensional Heteroclinic Orbit on a Compact Trap Interval -/

section Heteroclinic1D

private lemma exists_forward_tendsto_left_endpoint
    {g : ℝ → ℝ} {Lg : ℝ≥0} (hg_lip : LipschitzWith Lg g)
    {a : ℝ} (ha : a < 0) (hga : g a = 0) (hg_neg : ∀ x ∈ Ioc a 0, g x < 0) :
    ∃ xf : ℝ → ℝ, xf 0 = 0 ∧ (∀ t ≥ 0, xf t ∈ Ioc a 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt xf (g (xf t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt xf (g (xf t)) t) ∧
      Tendsto xf atTop (𝓝 a) := by
  have hloc : LocallyLipschitzOn univ g := hg_lip.locallyLipschitz.locallyLipschitzOn
  have hloc_neg : LocallyLipschitzOn univ (fun y ↦ -g y) :=
    hg_lip.neg.locallyLipschitz.locallyLipschitzOn
  have hgt_a : ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → ℝ, ODE.IsLocalForwardODESol g univ 0 T x →
      ∀ t ∈ Icc 0 T, a < x t := by
    intro T _ x hx t ht
    by_contra hnot
    push Not at hnot
    have hcont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono (Icc_subset_Icc_right ht.2)
    have ha_mem : a ∈ Icc (x t) (x 0) := ⟨hnot, by rw [hx.apply_zero]; exact ha.le⟩
    obtain ⟨t₀, ht₀, hxt₀⟩ := intermediate_value_Icc' ht.1 hcont ha_mem
    let y : ℝ → ℝ := fun s ↦ x (t₀ - s)
    have hy_sol : ODE.IsLocalForwardODESol (fun z ↦ -g z) univ a t₀ y := by
      refine ⟨ht₀.1, by simp [y, hxt₀], fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
      have hmaps : MapsTo (fun u : ℝ ↦ t₀ - u) (Icc 0 t₀) (Icc 0 T) :=
        fun u hu ↦ ⟨sub_nonneg.mpr hu.2, (sub_le_self t₀ hu.1).trans (ht₀.2.trans ht.2)⟩
      have hd_sub : HasDerivWithinAt (fun u : ℝ ↦ t₀ - u) (-1) (Icc 0 t₀) s :=
        ((hasDerivAt_id s).const_sub t₀).hasDerivWithinAt
      have hc := (hx.hasDerivWithinAt (hmaps hs)).scomp s hd_sub hmaps
      simpa only [y, Function.comp_def, smul_eq_mul, neg_one_mul] using hc
    have hconst_sol : ODE.IsLocalForwardODESol (fun z ↦ -g z) univ a t₀ (fun _ ↦ a) :=
      ⟨ht₀.1, rfl, fun _ _ ↦ trivial, fun s _ ↦ by
        simpa [hga] using (hasDerivAt_const s a).hasDerivWithinAt⟩
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hloc_neg hy_sol hconst_sol
    have h0 : y t₀ = a := heq ⟨ht₀.1, le_rfl⟩
    simp only [y, sub_self, hx.apply_zero] at h0
    linarith
  have hle_0 : ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → ℝ, ODE.IsLocalForwardODESol g univ 0 T x →
      ∀ t ∈ Icc 0 T, x t ≤ 0 := by
    intro T _ x hx t ht
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Icc 0 t | x s ≤ 0}
    have hcont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono (Icc_subset_Icc_right ht.2)
    have hS_closed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h0S : 0 ∈ S := ⟨⟨le_rfl, ht.1⟩, by rw [hx.apply_zero]⟩
    have hmem : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
    set tstar := sSup S
    have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hmem.2]
    have hpos : ∀ s ∈ Ioc tstar t, 0 < x s := fun s hs ↦ by
      by_contra hle
      exact (not_le_of_gt hs.1) (le_csSup ⟨t, fun _ h ↦ h.1.2⟩
        ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
    have hge : 0 ≤ x tstar := by
      have hc : ContinuousWithinAt x (Ioc tstar t) tstar :=
        (hcont tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
      have : (𝓝[Ioc tstar t] tstar).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
      exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos s hs).le)
    have hxtstar : x tstar = 0 := le_antisymm hmem.2 hge
    have hd : HasDerivWithinAt x (g 0) (Ici tstar) tstar := by
      simpa only [hxtstar] using hx.hasDerivWithinAt_Ici ⟨hmem.1.1, hlt.trans_le ht.2⟩
    have hslope : Tendsto (slope x tstar) (𝓝[>] tstar) (𝓝 (g 0)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono tstar fun _ (hs : tstar < _) ↦ ⟨hs.le, hs.ne'⟩)
    have hg0 : g 0 < 0 := hg_neg 0 ⟨ha, le_rfl⟩
    obtain ⟨s, hs_neg, hs_mem⟩ :=
      ((hslope.eventually (Iio_mem_nhds hg0)).and (Ioo_mem_nhdsGT hlt)).exists
    have hs0 : (x s - x tstar) / (s - tstar) < 0 := by simpa [slope_def_field] using hs_neg
    have hxs_neg : x s < 0 := by
      have := (div_neg_iff.mp hs0).elim (fun h ↦ by linarith [hs_mem.1, h.2]) (·.1)
      linarith
    linarith [hpos s ⟨hs_mem.1, hs_mem.2.le⟩]
  obtain ⟨xf, hxf, hxfK⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    isOpen_univ hloc isCompact_Icc (subset_univ _) ⟨ha.le, le_rfl⟩
    fun T hT x hx t ht ↦ ⟨(hgt_a T hT x hx t ht).le, hle_0 T hT x hx t ht⟩
  have hxf_mem : ∀ t ≥ 0, xf t ∈ Ioc a 0 := fun t ht ↦
    ⟨hgt_a t ht xf (hxf.restrict_Icc ht) t ⟨ht, le_rfl⟩,
     hle_0 t ht xf (hxf.restrict_Icc ht) t ⟨ht, le_rfl⟩⟩
  have hanti : AntitoneOn xf (Ici 0) :=
    (ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier (V := xf)
      (V' := fun t ↦ g (xf t)) (a := 0) (B := 1) hxf.continuousOn
      (fun s hs ↦ hxf.hasDerivWithinAt_Ici hs) (by rw [hxf.apply_zero]; norm_num)
      fun s hs _ ↦ (hg_neg (xf s) (hxf_mem s hs)).le).2
  let L : ℝ := sInf (xf '' Ici 0)
  have hbdd : BddBelow (xf '' Ici 0) :=
    ⟨a, fun _ ⟨t, ht, h⟩ ↦ h ▸ (hxf_mem t ht).1.le⟩
  have hxf_lim : Tendsto xf atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (xf '' Ici (0 : ℝ)).Nonempty := ⟨xf 0, 0, le_rfl, rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT0 hs0 ((le_max_left T 0).trans hs)]
  have hL_ge : a ≤ L := le_csInf ⟨xf 0, 0, le_rfl, rfl⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ (hxf_mem t ht).1.le
  have hL_le : L ≤ 0 := (csInf_le hbdd ⟨0, le_rfl, rfl⟩).trans_eq hxf.apply_zero
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hg_lip.continuous).isBounded.exists_norm_le
  have hxf_lip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖xf t - xf s‖ ≤ M * |t - s| :=
    fun s hs t ht ↦ by
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ hxf.hasDerivWithinAt hr)
          (fun r hr ↦ hM (g (xf r)) ⟨xf r, hxfK r hr, rfl⟩) hs ht
  let Mnn : ℝ≥0 := Real.toNNReal (max M 0)
  have hg_uc : UniformContinuousOn (fun t ↦ g (xf t)) (Ici 0) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Lg * Mnn) fun t ht s hs ↦ ?_).uniformContinuousOn
    calc dist (g (xf t)) (g (xf s)) ≤ (Lg : ℝ) * dist (xf t) (xf s) :=
          hg_lip.dist_le_mul (xf t) (xf s)
      _ ≤ (Lg : ℝ) * (M * |t - s|) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hxf_lip s hs t ht) Lg.coe_nonneg
      _ ≤ (Lg : ℝ) * ((Mnn : ℝ) * dist t s) := by
          rw [Real.dist_eq, Real.coe_toNNReal _ (le_max_right M 0)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left M 0) (abs_nonneg _)) Lg.coe_nonneg
      _ = ((Lg * Mnn : ℝ≥0) : ℝ) * dist t s := by push_cast; ring
  have hg_lim0 : Tendsto (fun t ↦ g (xf t)) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      hxf.continuousOn hxf_lim (fun t ht ↦ hxf.hasDerivWithinAt_Ici ht) hg_uc
  have hg_limL : Tendsto (fun t ↦ g (xf t)) atTop (𝓝 (g L)) :=
    (hg_lip.continuous.tendsto L).comp hxf_lim
  have hgL : g L = 0 := tendsto_nhds_unique hg_limL hg_lim0
  have hLa : L = a := le_antisymm
    (by_contra fun hnot ↦ (hg_neg L ⟨not_le.mp hnot, hL_le⟩).ne hgL) hL_ge
  exact ⟨xf, hxf.apply_zero, hxf_mem, fun t ht ↦ hxf.hasDerivWithinAt ht,
    fun t ht ↦ hxf.hasDerivAt ht, hLa ▸ hxf_lim⟩

private lemma exists_heteroclinic_of_neg_on_Ioo
    {g : ℝ → ℝ} {Lg : ℝ≥0} (hg_lip : LipschitzWith Lg g)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hga : g a = 0) (hgb : g b = 0)
    (hg_neg : ∀ x ∈ Ioo a b, g x < 0) :
    ∃ xHat : ℝ → ℝ, ContDiff ℝ 1 xHat ∧ xHat 0 = 0 ∧
      (∀ t : ℝ, xHat t ∈ Ioo a b) ∧
      (∀ t : ℝ, HasDerivAt xHat (g (xHat t)) t) ∧
      Tendsto xHat atBot (𝓝 b) ∧ Tendsto xHat atTop (𝓝 a) := by
  obtain ⟨xf, hxf0, hxf_mem, hxf_dIci, hxf_d, hxf_lim⟩ :=
    exists_forward_tendsto_left_endpoint hg_lip ha hga
      fun x hx ↦ hg_neg x ⟨hx.1, hx.2.trans_lt hb⟩
  let gRev : ℝ → ℝ := fun y ↦ g (-y)
  have hgRev_lip : LipschitzWith Lg gRev :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [gRev, dist_neg_neg] using hg_lip.dist_le_mul (-x) (-y)
  obtain ⟨yf, hyf0, hyf_mem, hyf_dIci, hyf_d, hyf_lim⟩ :=
    exists_forward_tendsto_left_endpoint hgRev_lip (neg_lt_zero.mpr hb)
      (by simpa [gRev] using hgb)
      fun y hy ↦ hg_neg (-y) ⟨ha.trans_le (neg_nonneg.mpr hy.2), neg_lt.mp hy.1⟩
  let xHat : ℝ → ℝ := fun t ↦ if 0 ≤ t then xf t else -yf (-t)
  have hx0 : xHat 0 = 0 := by simp [xHat, hxf0]
  have hx_Ici : EqOn xHat xf (Ici 0) := fun t ht ↦ ite_eq_left ht
  have hx_Iic : EqOn xHat (fun t ↦ -yf (-t)) (Iic 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [hx0, hyf0]
    · exact ite_eq_right (not_le.mpr hlt)
  have hx_mem : ∀ t : ℝ, xHat t ∈ Ioo a b := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · rw [hx_Ici ht]; exact ⟨(hxf_mem t ht).1, (hxf_mem t ht).2.trans_lt hb⟩
    · rw [hx_Iic ht.le]
      have hy := hyf_mem (-t) (by linarith)
      exact ⟨ha.trans_le (neg_nonneg.mpr hy.2), neg_lt.mp hy.1⟩
  have hx_deriv : ∀ t : ℝ, HasDerivAt xHat (g (xHat t)) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hcomp := ((hyf_d (-t) (neg_pos.mpr ht)).comp t (hasDerivAt_neg t)).neg
      have hd_eq : -((-1 : ℝ) * gRev (yf (-t))) = g (xHat t) := by
        rw [hx_Iic ht.le]; dsimp [gRev]; ring
      rw [mul_comm, hd_eq] at hcomp
      exact hcomp.congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ hx_Iic hs.le)
    · have hright : HasDerivWithinAt xHat (g (xHat 0)) (Ici 0) 0 := by
        simpa only [hx_Ici le_rfl] using (hxf_dIci 0 le_rfl).congr hx_Ici (hx_Ici le_rfl)
      have hmaps : MapsTo (fun s : ℝ ↦ -s) (Iic (0 : ℝ)) (Ici (0 : ℝ)) :=
        fun _ hs ↦ neg_nonneg.mpr hs
      have h0d : HasDerivWithinAt yf (gRev (yf (-0))) (Ici 0) (-0) := by
        simpa only [neg_zero] using hyf_dIci 0 le_rfl
      have hcomp := (h0d.scomp 0 (hasDerivAt_neg 0).hasDerivWithinAt hmaps).neg
      have hd_eq : -(gRev (yf (-0)) * (-1 : ℝ)) = g (xHat 0) := by
        rw [hx0, neg_zero, hyf0]; dsimp [gRev]; simp
      have hleft : HasDerivWithinAt xHat (g (xHat 0)) (Iic 0) 0 := by
        simpa only [Function.comp_def, smul_eq_mul, mul_comm (-1 : ℝ), hd_eq] using
          hcomp.congr hx_Iic (hx_Iic le_rfl)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · exact ((hxf_d t ht).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ hx_Ici hs.le)).congr_deriv
        (by rw [hx_Ici ht.le])
  have hx_cont : Continuous xHat := continuous_iff_continuousAt.2 fun t ↦ (hx_deriv t).continuousAt
  have hx_cd : ContDiff ℝ 1 xHat := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hx_deriv t).differentiableAt, ?_⟩
    rw [show deriv xHat = fun t ↦ g (xHat t) from funext fun t ↦ (hx_deriv t).deriv]
    exact hg_lip.continuous.comp hx_cont
  have hx_bot : Tendsto xHat atBot (𝓝 b) := by
    have hlim : Tendsto (fun t ↦ -yf (-t)) atBot (𝓝 b) := by
      simpa only [Function.comp_def, neg_neg] using (hyf_lim.neg).comp tendsto_neg_atBot_atTop
    exact hlim.congr' (Eventually.mono (eventually_le_atBot 0) fun t ht ↦ (hx_Iic ht).symm)
  have hx_top : Tendsto xHat atTop (𝓝 a) :=
    hxf_lim.congr' (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦ (hx_Ici ht).symm)
  exact ⟨xHat, hx_cd, hx0, hx_mem, hx_deriv, hx_bot, hx_top⟩

end Heteroclinic1D

/-! ### 2. Small-Amplitude Existence Theorems (Section 3 L501–585 & Theorem 1(i)) -/

section SmallAmplitudeExistence

private lemma shockVelocityJumpSq_reflect2 {φm φp : ℝ × ℝ}
    (hm : φm ∈ TauCeti.futureCone ℝ) (hp : φp ∈ TauCeti.futureCone ℝ) :
    shockVelocityJumpSq ![(reflect2 φp).1, (reflect2 φp).2, 0, 0]
        ![(reflect2 φm).1, (reflect2 φm).2, 0, 0] =
      shockVelocityJumpSq ![φm.1, φm.2, 0, 0] ![φp.1, φp.2, 0, 0] := by
  have hm' := reflect2_mem_futureCone_iff.mpr hm
  have hp' := reflect2_mem_futureCone_iff.mpr hp
  rw [shockVelocityJumpSq_embed hp' hm', shockVelocityJumpSq_embed hm hp,
    velUV_reflect2, velUV_reflect2]
  dsimp only
  rw [show (-(velUV φp).2 - -(velUV φm).2) ^ 2 = ((velUV φm).2 - (velUV φp).2) ^ 2 by ring,
    show (velUV φp).1 * (velUV φm).1 + -(velUV φp).2 * -(velUV φm).2 + 1 =
      (velUV φm).1 * (velUV φp).1 + (velUV φm).2 * (velUV φp).2 + 1 by ring]

/-- **Theorem 1(i) along the right-moving Rankine–Hugoniot branch**: for any `η, μ, ν > 0`,
every `(ψ_-(q̃), ψ_+(q̃))` with sufficiently small `q̃ - 3 / 4 > 0` admits a 1+1D `C¹` dissipation
profile `ψhat` connecting `ψ_-(q̃)` at `-∞` to `ψ_+(q̃)` at `+∞`. -/
theorem theorem1_part_i_rightMoving2 {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    ∃ ε > (0 : ℝ), ∀ qt ∈ Ioo (3 / 4 : ℝ) 1, qt - 3 / 4 < ε →
      ∃ ψhat : ℝ → ℝ × ℝ, IsDissipationProfile2 η μ ν (psiMinus qt) (psiPlus qt) ψhat := by
  obtain ⟨σ₀, _, L, Lh, fcTilde, fhTilde, h, U, hσ₀_pos, hσ₀_le, _, _, _, _, _, hfcTilde_lip,
      hh_lip, hh_c1, _, _, _, _, hU_prop, hσ_prop⟩ :=
    exists_smallAmplitude_centerManifold hη hμ hν
  refine ⟨σ₀, hσ₀_pos, fun qt hqt hqt_lt ↦ ?_⟩
  let σ : ℝ := qt - 3 / 4
  have hσ : σ ∈ Ioo 0 σ₀ := ⟨sub_pos.mpr hqt.1, hqt_lt⟩
  have hqt_eq : 3 / 4 + σ = qt := by dsimp [σ]; ring
  obtain ⟨hxP_neg, hxM_pos, hU_interval, hgraph_M, hgraph_P, hg0_neg⟩ := hσ_prop σ hσ
  rw [hqt_eq] at hxP_neg hxM_pos hU_interval hgraph_M hgraph_P
  let xM : ℝ := ellR (psiMinus qt)
  let xP : ℝ := ellR (psiPlus qt)
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Dynamics.reducedVectorField (bdnCenterAc η) fcTilde h
  let g : ℝ → ℝ := fun x ↦ R (WithLp.toLp 2 ![x, σ]) 0
  have hR_lip := Dynamics.lipschitzWith_reducedVectorField (bdnCenterAc η) hfcTilde_lip hh_lip
  have hg_lip : LipschitzWith (‖bdnCenterAc η‖₊ + L * max 1 Lh) g := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    have hdx : dist (WithLp.toLp 2 ![x₁, σ]) (WithLp.toLp 2 ![x₂, σ]) = dist x₁ x₂ := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : WithLp.toLp 2 ![x₁, σ] - WithLp.toLp 2 ![x₂, σ] =
          WithLp.toLp 2 ![x₁ - x₂, 0] := by
        ext i; fin_cases i
        · simp [Fin.zero_eta]
        · simp [Fin.mk_one]
      rw [hsub]
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hdR : dist (g x₁) (g x₂) ≤ dist (R (WithLp.toLp 2 ![x₁, σ]))
        (R (WithLp.toLp 2 ![x₂, σ])) := by
      rw [Real.dist_eq, dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (R (WithLp.toLp 2 ![x₁, σ]) - R (WithLp.toLp 2 ![x₂, σ])) 0
    exact hdR.trans ((hR_lip.dist_le_mul _ _).trans_eq (by rw [hdx]))
  have hR1 : ∀ zc ∈ U, R zc 1 = 0 := fun zc hzc ↦ by
    dsimp only [R]
    rw [Dynamics.reducedVectorField_apply, PiLp.add_apply, bdnCenterAc_apply, PiLp.toLp_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, zero_add, (hU_prop zc hzc).2.2.1,
      bdnCenterFc_apply_one]
  have hzero_eq : ∀ x ∈ Icc xP xM, g x = 0 → x = xM ∨ x = xP := fun x hx hgx ↦ by
    let zc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, σ]
    have hzcU : zc ∈ U := hU_interval x hx
    obtain ⟨_, hdom, hfc_eq, hfh_eq, hdef⟩ := hU_prop zc hzcU
    have hR0 : R zc = 0 := by
      ext i; fin_cases i
      · simpa only [Fin.zero_eta, PiLp.zero_apply] using hgx
      · simpa only [Fin.mk_one, PiLp.zero_apply] using hR1 zc hzcU
    have hR_eq : Dynamics.reducedVectorField (bdnCenterAc η) (bdnCenterFc η μ ν) h zc = R zc := by
      dsimp only [R]
      rw [Dynamics.reducedVectorField_apply, Dynamics.reducedVectorField_apply, hfc_eq]
    have hinv := Dynamics.eq_of_invarianceDefect_eq_zero hdef
    rw [hR_eq, hR0, map_zero] at hinv
    have hcf0 : bdnCenterField η μ ν (zc, h zc) = 0 := by
      rw [← coupledVectorField_bdnCenter η μ ν, Dynamics.coupledVectorField_apply]
      ext1
      · rw [← Dynamics.reducedVectorField_apply, hR_eq, hR0]; rfl
      · exact hinv.symm
    have hraw0 : bdnRawField η μ ν (coordEquiv μ ν (zc, h zc)) = 0 := by
      have h0 := congrArg (coordEquiv μ ν) hcf0
      simpa only [bdnCenterField_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero] using h0
    let p : (ℝ × ℝ) × ℝ := coordEquiv μ ν (zc, h zc)
    have hp : psiStar + p.1 ∈ TauCeti.futureCone ℝ ∧
        (B2 η μ ν (psiStar + p.1)).det < 0 ∧ 0 < 3 / 4 + p.2 :=
      mem_bdnRawDomain_iff.mp (mem_bdnCenterDomain_iff.mp hdom)
    let ψ : ℝ × ℝ := psiStar + p.1
    have hp2 : p.2 = σ := by simp [p, coordEquiv_apply, zc]
    have hvec0 : (B2 η μ ν ψ)⁻¹ *ᵥ
        ![(F2Qtilde ψ qt).1, (F2Qtilde ψ qt).2] = 0 := by
      have hv := bdnRawField_fst_vec η μ ν p
      rw [hraw0] at hv
      have hv0 : ![(0 : (ℝ × ℝ) × ℝ).1.1, (0 : (ℝ × ℝ) × ℝ).1.2] = (0 : Fin 2 → ℝ) := by
        ext i; fin_cases i <;> rfl
      rw [hv0] at hv
      simpa only [ψ, hp2, hqt_eq] using hv.symm
    have hF0 : ![(F2Qtilde ψ qt).1, (F2Qtilde ψ qt).2] = 0 := by
      have hmul := congrArg (B2 η μ ν ψ *ᵥ ·) hvec0
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          ((Matrix.isUnit_iff_isUnit_det _).mpr hp.2.1.ne.isUnit)),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    have hflux : stressFlux2 ψ = ((Real.sqrt qt)⁻¹, 1) := by
      have h0 := congrFun hF0 0
      have h1 := congrFun hF0 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
        F2Qtilde_fst, F2Qtilde_snd, neg_eq_zero, sub_eq_zero] at h0 h1
      exact Prod.ext h0 h1
    have hqt_pos : 0 < qt := by linarith [hqt.1]
    have hqt_eq' : qtilde ((Real.sqrt qt)⁻¹) 1 = qt := by
      rw [qtilde_apply, one_div, inv_inv, Real.sq_sqrt hqt_pos.le]
    have hsol := (stressFlux2_eq_iff_of_qtilde (inv_pos.mpr (Real.sqrt_pos.mpr hqt_pos))
      one_pos (by rwa [hqt_eq']) (ψ := ψ)).mp ⟨hp.1, hflux⟩
    simp only [Real.one_rpow, one_smul, hqt_eq'] at hsol
    have hx_eq : x = ellR ψ := by
      have hsym : ((coordEquiv μ ν).symm p).1 = zc := by
        simp only [p, ContinuousLinearEquiv.symm_apply_apply]
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hsym
      simp only [coordEquiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero, zc] at h0
      rw [← h0, show p.1 = ψ - psiStar by dsimp [ψ]; ring, ellR_sub, ellR_psiStar, sub_zero]
    rcases hsol with hψ_eq | hψ_eq
    · left; rwa [hψ_eq] at hx_eq
    · right; rwa [hψ_eq] at hx_eq
  have hg_end : ∀ (ψeq : ℝ × ℝ), stressFlux2 ψeq = ((Real.sqrt qt)⁻¹, 1) →
      WithLp.toLp 2 ![ellR ψeq, σ] ∈ U →
      coordEquiv μ ν (WithLp.toLp 2 ![ellR ψeq, σ], h (WithLp.toLp 2 ![ellR ψeq, σ])) =
        (ψeq - psiStar, σ) →
      g (ellR ψeq) = 0 := fun ψeq hflux hU hce ↦ by
    let zc := WithLp.toLp 2 ![ellR ψeq, σ]
    have hraw0 : bdnRawField η μ ν (coordEquiv μ ν (zc, h zc)) = 0 := by
      rw [hce]
      have hvec : ![(bdnRawField η μ ν (ψeq - psiStar, σ)).1.1,
          (bdnRawField η μ ν (ψeq - psiStar, σ)).1.2] = 0 := by
        rw [bdnRawField_fst_vec, show psiStar + (ψeq - psiStar) = ψeq by ring, hqt_eq]
        simp only [F2Qtilde_def, F2_def, hflux, sub_self, neg_zero]
        rw [show ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) from by ext i; fin_cases i <;> rfl,
          Matrix.mulVec_zero]
      ext
      · exact congrFun hvec 0
      · exact congrFun hvec 1
      · exact bdnRawField_snd η μ ν _
    have hcf0 : (bdnCenterField η μ ν (zc, h zc)).1 = 0 := by
      rw [bdnCenterField_apply, hraw0, map_zero]; rfl
    have hR0 : R zc = 0 := by
      rw [← hcf0, ← coupledVectorField_bdnCenter η μ ν, Dynamics.coupledVectorField_apply]
      simp [R, Dynamics.reducedVectorField_apply, (hU_prop zc hU).2.2.1]
    dsimp only [g]; change (R zc).ofLp 0 = 0; rw [hR0]; rfl
  have hg_M : g xM = 0 :=
    hg_end (psiMinus qt) (stressFlux2_psiMinus hqt)
      (hU_interval xM ⟨hxP_neg.le.trans hxM_pos.le, le_rfl⟩) hgraph_M
  have hg_P : g xP = 0 :=
    hg_end (psiPlus qt) (stressFlux2_psiPlus hqt)
      (hU_interval xP ⟨le_rfl, hxP_neg.le.trans hxM_pos.le⟩) hgraph_P
  have hg_neg : ∀ x ∈ Ioo xP xM, g x < 0 := fun x hx ↦ by
    by_contra hnot
    push Not at hnot
    have hne : g x ≠ 0 := fun h0 ↦ by
      rcases hzero_eq x (Ioo_subset_Icc_self hx) h0 with rfl | rfl <;> linarith [hx.1, hx.2]
    have hgx_pos : 0 < g x := lt_of_le_of_ne hnot hne.symm
    rcases le_or_gt x 0 with hx0 | hx0
    · obtain ⟨x₀, hx₀, hg₀⟩ := intermediate_value_Icc' hx0 hg_lip.continuous.continuousOn
        ⟨hg0_neg.le, hgx_pos.le⟩
      have hx₀_oo : x₀ ∈ Ioo xP xM := ⟨hx.1.trans_le hx₀.1, hx₀.2.trans_lt hxM_pos⟩
      rcases hzero_eq x₀ (Ioo_subset_Icc_self hx₀_oo) hg₀ with rfl | rfl <;>
        linarith [hx₀_oo.1, hx₀_oo.2]
    · obtain ⟨x₀, hx₀, hg₀⟩ := intermediate_value_Icc hx0.le hg_lip.continuous.continuousOn
        ⟨hg0_neg.le, hgx_pos.le⟩
      have hx₀_oo : x₀ ∈ Ioo xP xM := ⟨hxP_neg.trans_le hx₀.1, hx₀.2.trans_lt hx.2⟩
      rcases hzero_eq x₀ (Ioo_subset_Icc_self hx₀_oo) hg₀ with rfl | rfl <;>
        linarith [hx₀_oo.1, hx₀_oo.2]
  obtain ⟨xHat, hx_cd, _, hx_mem, hx_deriv, hx_bot, hx_top⟩ :=
    exists_heteroclinic_of_neg_on_Ioo hg_lip hxP_neg hxM_pos hg_P hg_M hg_neg
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![xHat t, σ]
  have hu_eq : ∀ t : ℝ, u t = xHat t • e₀ + σ • e₁ := fun t ↦ by
    ext i; fin_cases i
    · simp [Fin.zero_eta, u, e₀, e₁]
    · simp [Fin.mk_one, u, e₀, e₁]
  have huU : ∀ t : ℝ, u t ∈ U := fun t ↦ hU_interval (xHat t) (Ioo_subset_Icc_self (hx_mem t))
  have hu_int : IsIntegralCurve u (fun _ ↦ R) := fun t ↦ by
    have hd0 := ((hx_deriv t).smul_const e₀).add_const (σ • e₁)
    have hRu : R (u t) = g (xHat t) • e₀ := by
      ext i; fin_cases i
      · simp [Fin.zero_eta, g, u, e₀]
      · simp [Fin.mk_one, hR1 (u t) (huU t), e₀]
    dsimp only; rw [hRu]
    exact hd0.congr_of_eventuallyEq (Eventually.of_forall hu_eq)
  have hdef : ∀ zc ∈ U, Dynamics.invarianceDefect (bdnCenterAc η) (bdnCenterAh μ ν)
      fcTilde fhTilde h (fderiv ℝ h zc) zc = 0 := fun zc hzc ↦ by
    obtain ⟨_, _, hfc_eq, hfh_eq, hd⟩ := hU_prop zc hzc
    simpa only [Dynamics.invarianceDefect_apply, hfc_eq, hfh_eq] using hd
  have hz_int := Dynamics.isIntegralCurve_coupledVectorField_of_invarianceDefect_eq_zero
    hu_int huU (fun zc _ ↦ (hh_c1.differentiable one_ne_zero zc).hasFDerivAt) hdef
  let z : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t ↦ (u t, h (u t))
  let ψhat : ℝ → ℝ × ℝ := fun t ↦ psiStar + (coordEquiv μ ν (z t)).1
  have huc_cd : ContDiff ℝ 1 u := by
    rw [show u = fun t ↦ xHat t • e₀ + σ • e₁ from funext hu_eq]
    exact (hx_cd.smul contDiff_const).add contDiff_const
  have hz_cd : ContDiff ℝ 1 z := huc_cd.prodMk (hh_c1.comp huc_cd)
  have hψ_cd : ContDiff ℝ 1 ψhat := contDiff_const.add
    (contDiff_fst.comp ((coordEquiv μ ν).toContinuousLinearMap.contDiff.comp hz_cd))
  have hz_dom : ∀ t : ℝ, ψhat t ∈ TauCeti.futureCone ℝ ∧
      (B2 η μ ν (ψhat t)).det < 0 ∧ 0 < 3 / 4 + (coordEquiv μ ν (z t)).2 := fun t ↦
    mem_bdnRawDomain_iff.mp (mem_bdnCenterDomain_iff.mp (hU_prop (u t) (huU t)).2.1)
  have hψ_cone : ∀ t : ℝ, ψhat t ∈ TauCeti.futureCone ℝ := fun t ↦ (hz_dom t).1
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψhat
      ((bdnRawField η μ ν (coordEquiv μ ν (z t))).1) t := fun t ↦ by
    have hz_d : HasDerivAt z (bdnCenterField η μ ν (z t)) t := by
      have hzc := hz_int t
      obtain ⟨_, _, hfc_eq, hfh_eq, _⟩ := hU_prop (u t) (huU t)
      have heq_f : Dynamics.coupledVectorField (bdnCenterAc η) (bdnCenterAh μ ν)
          fcTilde fhTilde (z t) = bdnCenterField η μ ν (z t) := by
        rw [← coupledVectorField_bdnCenter η μ ν, Dynamics.coupledVectorField_apply,
          Dynamics.coupledVectorField_apply, hfc_eq, hfh_eq]
      change HasDerivAt z
        (Dynamics.coupledVectorField (bdnCenterAc η) (bdnCenterAh μ ν) fcTilde fhTilde (z t))
        t at hzc
      rwa [heq_f] at hzc
    let Lfst : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (coordEquiv μ ν).toContinuousLinearMap
    have hcomp := (Lfst.hasFDerivAt.comp_hasDerivAt t hz_d).const_add psiStar
    simpa only [Lfst, ψhat, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe, bdnCenterField_apply,
      ContinuousLinearEquiv.apply_symm_apply] using hcomp
  have hψ_ode : ∀ t : ℝ, B2 η μ ν (ψhat t) *ᵥ
      ![deriv (fun s ↦ (ψhat s).1) t, deriv (fun s ↦ (ψhat s).2) t] =
      ![(F2 (ψhat t) (stressFlux2 (psiMinus qt)).1 (stressFlux2 (psiMinus qt)).2).1,
        (F2 (ψhat t) (stressFlux2 (psiMinus qt)).1 (stressFlux2 (psiMinus qt)).2).2] := by
    intro t
    have hd1 : deriv (fun s ↦ (ψhat s).1) t = (bdnRawField η μ ν (coordEquiv μ ν (z t))).1.1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hψ_deriv t)).deriv
    have hd2 : deriv (fun s ↦ (ψhat s).2) t = (bdnRawField η μ ν (coordEquiv μ ν (z t))).1.2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hψ_deriv t)).deriv
    have hp2 : (coordEquiv μ ν (z t)).2 = σ := by simp [coordEquiv_apply, z, u]
    have hvec : ![deriv (fun s ↦ (ψhat s).1) t, deriv (fun s ↦ (ψhat s).2) t] =
        (B2 η μ ν (ψhat t))⁻¹ *ᵥ ![(F2Qtilde (ψhat t) qt).1, (F2Qtilde (ψhat t) qt).2] := by
      rw [hd1, hd2, bdnRawField_fst_vec]
      change (B2 η μ ν (ψhat t))⁻¹ *ᵥ
          ![(F2Qtilde (ψhat t) (3 / 4 + (coordEquiv μ ν (z t)).2)).1,
            (F2Qtilde (ψhat t) (3 / 4 + (coordEquiv μ ν (z t)).2)).2] = _
      rw [hp2, hqt_eq]
    rw [hvec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_iff_isUnit_det _).mpr (hz_dom t).2.1.ne.isUnit)),
      Matrix.one_mulVec, stressFlux2_psiMinus hqt, F2Qtilde_def]
  have hz_cont : Continuous (fun x : ℝ ↦ (WithLp.toLp 2 ![x, σ], h (WithLp.toLp 2 ![x, σ]))) :=
    by
      have hu_map : Continuous (fun x : ℝ ↦ (WithLp.toLp 2 ![x, σ] : EuclideanSpace ℝ (Fin 2))) :=
        by
          rw [show (fun x : ℝ ↦ (WithLp.toLp 2 ![x, σ] : EuclideanSpace ℝ (Fin 2))) =
              fun x ↦ x • e₀ + σ • e₁ from funext fun x ↦ by
                ext i; fin_cases i
                · simp [Fin.zero_eta, e₀, e₁]
                · simp [Fin.mk_one, e₀, e₁]]
          exact (continuous_id.smul continuous_const).add continuous_const
      exact hu_map.prodMk (hh_c1.continuous.comp hu_map)
  have hlift_cont : Continuous (fun x : ℝ ↦
      psiStar + (coordEquiv μ ν (WithLp.toLp 2 ![x, σ], h (WithLp.toLp 2 ![x, σ]))).1) :=
    continuous_const.add (continuous_fst.comp ((coordEquiv μ ν).continuous.comp hz_cont))
  have hbot : Tendsto ψhat atBot (𝓝 (psiMinus qt)) := by
    have hlim_eq : psiStar + (coordEquiv μ ν (WithLp.toLp 2 ![xM, σ],
        h (WithLp.toLp 2 ![xM, σ]))).1 = psiMinus qt := by
      dsimp only [xM]; rw [hgraph_M, add_sub_cancel]
    simpa only [Function.comp_def, hlim_eq] using (hlift_cont.tendsto xM).comp hx_bot
  have htop : Tendsto ψhat atTop (𝓝 (psiPlus qt)) := by
    have hlim_eq : psiStar + (coordEquiv μ ν (WithLp.toLp 2 ![xP, σ],
        h (WithLp.toLp 2 ![xP, σ]))).1 = psiPlus qt := by
      dsimp only [xP]; rw [hgraph_P, add_sub_cancel]
    simpa only [Function.comp_def, hlim_eq] using (hlift_cont.tendsto xP).comp hx_top
  exact ⟨ψhat, isDissipationProfile2_def _ _ _ _ _ _ |>.mpr
    ⟨hψ_cd, hψ_cone, hψ_ode, hbot, htop⟩⟩

/-- **1+1D Theorem 1(i)**: for any `η, μ, ν > 0`, every standing 1+1D Lax shock `(ψ_-, ψ_+)`
(right- or left-moving) of sufficiently small amplitude `shockVelocityJumpSq < δ` admits a 1+1D `C¹`
dissipation profile `IsDissipationProfile2`. -/
theorem theorem1_part_i_2 {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    ∃ δ > (0 : ℝ), ∀ ψm ψp : ℝ × ℝ, IsStandingLaxShock2 ψm ψp →
      shockVelocityJumpSq ![ψm.1, ψm.2, 0, 0] ![ψp.1, ψp.2, 0, 0] < δ →
        ∃ ψhat : ℝ → ℝ × ℝ, IsDissipationProfile2 η μ ν ψm ψp ψhat := by
  obtain ⟨ε, hε, hex_rm⟩ := theorem1_part_i_rightMoving2 hη hμ hν
  obtain ⟨δ, hδ, hqt_bd⟩ := exists_qtilde_sub_lt_of_shockVelocityJumpSq_lt ε hε
  refine ⟨δ, hδ, fun ψm ψp hshock hamp ↦ ?_⟩
  rcases isStandingLaxShock2_iff.mp hshock with hright | hleft
  · obtain ⟨qt, a, hqt, ha, rfl, rfl, hj⟩ := exists_qtilde_of_isRightMovingLaxShock2 hright
    have hj' : shockVelocityJumpSq ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
        ![(psiPlus qt).1, (psiPlus qt).2, 0, 0] < δ := by
      rw [shockVelocityJumpSq_psiMinus_psiPlus hqt, ← hj]; exact hamp
    obtain ⟨ψhat, hprof⟩ := hex_rm qt hqt (hqt_bd qt hqt hj')
    exact ⟨_, isDissipationProfile2_smul ha hprof⟩
  · have hr : IsRightMovingLaxShock2 (reflect2 ψp) (reflect2 ψm) := by
      rw [reflect2_def, reflect2_def]; exact isLeftMovingLaxShock2_iff.mp hleft
    have hrc := isRightMovingLaxShock2_iff.mp hr
    have hm_cone := reflect2_mem_futureCone_iff.mp hrc.2.1
    have hp_cone := reflect2_mem_futureCone_iff.mp hrc.1
    have hamp' : shockVelocityJumpSq ![(reflect2 ψp).1, (reflect2 ψp).2, 0, 0]
        ![(reflect2 ψm).1, (reflect2 ψm).2, 0, 0] < δ := by
      rw [shockVelocityJumpSq_reflect2 hm_cone hp_cone]; exact hamp
    obtain ⟨qt, a, hqt, ha, hp_eq, hm_eq, hj⟩ := exists_qtilde_of_isRightMovingLaxShock2 hr
    have hj' : shockVelocityJumpSq ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
        ![(psiPlus qt).1, (psiPlus qt).2, 0, 0] < δ := by
      rw [shockVelocityJumpSq_psiMinus_psiPlus hqt, ← hj]; exact hamp'
    obtain ⟨ψhat, hprof⟩ := hex_rm qt hqt (hqt_bd qt hqt hj')
    have hprof_sm := isDissipationProfile2_smul ha hprof
    rw [← hp_eq, ← hm_eq] at hprof_sm
    have hprof_ref := isDissipationProfile2_leftMoving_of_rightMoving hprof_sm hrc.2.2.1
    rw [reflect2_reflect2, reflect2_reflect2] at hprof_ref
    exact ⟨_, hprof_ref⟩

/-- **Theorem 1(i) (3+1D)**: for any choice of coefficients `η, μ, ν > 0`, every 3+1D Lax shock
`IsLaxShock4 ξ ψ_- ψ_+` of sufficiently small amplitude `shockVelocityJumpSq ψ_- ψ_+ < δ` admits a
`C¹` dissipation profile `IsDissipationProfile4 η μ ν ξ ψ_- ψ_+ ψhat`. -/
theorem theorem1_part_i_4 {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    ∃ δ > (0 : ℝ), ∀ ξ ψm ψp : Fin 4 → ℝ, IsLaxShock4 ξ ψm ψp →
      shockVelocityJumpSq ψm ψp < δ →
        ∃ ψhat : ℝ → Fin 4 → ℝ, IsDissipationProfile4 η μ ν ξ ψm ψp ψhat := by
  obtain ⟨δ, hδ, hex2⟩ := theorem1_part_i_2 hη hμ hν
  refine ⟨δ, hδ, fun ξ ψm ψp hshock hamp ↦ ?_⟩
  rcases isLaxShock4_def _ _ _ |>.mp hshock with
    ⟨Λ, c, φm, φp, hΛ, hc, hξ, rfl, rfl, hrlax⟩
  have hamp2 : shockVelocityJumpSq ![φm.1, φm.2, 0, 0] ![φp.1, φp.2, 0, 0] < δ := by
    rwa [shockVelocityJumpSq_lorentz hΛ] at hamp
  obtain ⟨φhat, hprof2⟩ := hex2 φm φp (isStandingLaxShock2_iff.mpr (Or.inl hrlax)) hamp2
  exact ⟨_, isDissipationProfile4_of_isDissipationProfile2 hΛ hc hξ hprof2⟩

end SmallAmplitudeExistence

end Papers.arxiv_2103_16661
