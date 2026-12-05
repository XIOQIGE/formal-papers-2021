module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15001.SaddleCharts
public import Papers.arxiv_2111_15001.SlopeBarriers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separatrix Dichotomies, Parameter Continuity, and Local Monotonicity (Proposition 2 C)

Formalizes Proposition 2 C (`\label{prop_half_trajectories}` C in `04-Dyn-system.tex` lines
354--359 and `06-Appendix.tex` lines 74--92 of `arXiv:2111.15001v1`): exit dichotomies and
supremum/infimum characterizations, joint continuity in `(κ, v)`, and local positive slope and
strict monotonicity in `(κ, v)` for `sStable` and `sUnstable`.
-/

open Filter Metric Set Topology

noncomputable section

namespace Papers.arxiv_2111_15001

private lemma exists_last_crossing_le {S : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a ≤ L) (hb : L < S b) :
    ∃ c₁ ∈ Ico a b, S c₁ = L ∧ ∀ c ∈ Ioc c₁ b, L < S c := by
  let E : Set ℝ := Icc a b ∩ S ⁻¹' Iic L
  have hE : BddAbove E := bddAbove_Icc.mono inter_subset_left
  have hc₁ : sSup E ∈ E := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
    ⟨a, left_mem_Icc.mpr hab.le, ha⟩ hE
  have hlt : sSup E < b := lt_of_le_of_ne hc₁.1.2 fun h ↦ hb.not_ge (h ▸ hc₁.2)
  have hgt : ∀ c ∈ Ioc (sSup E) b, L < S c := fun c hc ↦
    lt_of_not_ge fun hle ↦ hc.1.not_ge (le_csSup hE ⟨⟨hc₁.1.1.trans hc.1.le, hc.2⟩, hle⟩)
  refine ⟨sSup E, ⟨hc₁.1.1, hlt⟩, le_antisymm hc₁.2 (le_of_not_gt fun h ↦ ?_), hgt⟩
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hlt.le (hcont.mono (Icc_subset_Icc_left hc₁.1.1))
    ⟨h.le, hb.le⟩
  exact (hgt x ⟨lt_of_le_of_ne hx.1 fun e ↦ (e ▸ heq).not_lt h, hx.2⟩).ne' heq

private lemma exists_first_crossing_ge {S : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a < L) (hb : L ≤ S b) :
    ∃ c₁ ∈ Ioc a b, S c₁ = L ∧ ∀ c ∈ Ico a c₁, S c < L := by
  let R : ℝ → ℝ := fun x ↦ -S (a + b - x)
  have hR : ContinuousOn R (Icc a b) := (hcont.comp (continuous_const.sub
    continuous_id).continuousOn fun x hx ↦ ⟨by change a ≤ a + b - x; linarith [hx.2],
      by change a + b - x ≤ b; linarith [hx.1]⟩).neg
  obtain ⟨x₁, hx₁, heq, hgt⟩ := exists_last_crossing_le (L := -L) hab hR
    (by dsimp only [R]; rw [show a + b - a = b by ring]; linarith)
    (by dsimp only [R]; rw [show a + b - b = a by ring]; linarith)
  refine ⟨a + b - x₁, ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩,
    by dsimp only [R] at heq; linarith, fun c hc ↦ ?_⟩
  have h1 := hgt (a + b - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
  dsimp only [R] at h1; rw [show a + b - (a + b - c) = c by ring] at h1; linarith

private lemma nhds_sign_of_hasDerivAt_pos {g : ℝ → ℝ} {x₀ d : ℝ} (hx₀ : g x₀ = 0)
    (hd : HasDerivAt g d x₀) (hpos : 0 < d) :
    (∀ᶠ x in 𝓝[<] x₀, g x < 0) ∧ (∀ᶠ x in 𝓝[>] x₀, 0 < g x) := by
  refine ⟨mem_nhdsLT_iff_exists_Ioo_subset.mpr ?_, mem_nhdsGT_iff_exists_Ioo_subset.mpr ?_⟩
  · obtain ⟨a, ha0, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hd.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hpos))
    exact ⟨x₀ + a, add_lt_iff_neg_left x₀ |>.mpr ha0, fun x hx ↦ neg_of_mul_pos_right
      (by simpa [smul_eq_mul, hx₀] using ha ⟨by linarith [hx.1], sub_neg.mpr hx.2⟩)
      (inv_lt_zero.mpr (sub_neg.mpr hx.2)).le⟩
  · obtain ⟨b, hb0, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos))
    exact ⟨x₀ + b, lt_add_of_pos_right x₀ hb0, fun x hx ↦ pos_of_mul_pos_right
      (by simpa [smul_eq_mul, hx₀] using hb ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩)
      (inv_pos.mpr (sub_pos.mpr hx.1)).le⟩

private lemma graph_cont_and_deriv (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v c₁ a₀ b₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hc₁ : c₁ ∈ Ioo cPlus cMinus) (hsub : Icc a₀ b₀ ⊆ Ioo cPlus cMinus) (S : ℝ → ℝ)
    (hS_eq : ∀ c ∈ Ioo cPlus cMinus, S c = orbitS sys hf ha hA cMinus cPlus κ v (S c₁) c₁ c) :
    ContinuousOn S (Icc a₀ b₀) ∧ ∀ c ∈ Ioo a₀ b₀, S c ∈ Icc (0 : ℝ) 1 →
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S c, c)) c := by
  have harg : ContinuousOn (fun x : ℝ ↦ ((κ, v), (S c₁, (c₁, x)))) (Ioo cPlus cMinus) :=
    continuousOn_const.prodMk
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
  refine ⟨(((continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).comp harg
    fun _ hx ↦ ⟨⟨hκ, hv⟩, trivial, hc₁, hx⟩).mono hsub).congr fun c hc ↦ hS_eq c (hsub hc),
    fun c hc _ ↦ ?_⟩
  have hcm := hsub (Ioo_subset_Icc_self hc)
  have hd := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv (S c₁) hc₁ hcm
    (by rwa [← hS_eq c hcm]); rw [← hS_eq c hcm] at hd
  exact hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hc.1 hc.2)
    fun x hx ↦ hS_eq x (hsub (Ioo_subset_Icc_self hx)))

private lemma barrier_lower_Ioc (sys : SystemKind) {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {A : ℝ × ℝ → ℝ}
    {cMinus cPlus κ v c_lo c_hi s_bar : ℝ} (hs_bar : s_bar ∈ Ioo (0 : ℝ) 1) (hc_lohi : c_lo < c_hi)
    (hslope : ∀ c ∈ Ioc c_lo c_hi, sSlope sys f a A cMinus cPlus κ v (s_bar, c) < 0)
    (S : ℝ → ℝ) (hS_cont : ContinuousOn S (Icc c_lo c_hi))
    (hS_der : ∀ c ∈ Ioo c_lo c_hi, S c ∈ Icc (0 : ℝ) 1 →
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S c, c)) c)
    (hS_lo : S c_lo < s_bar) : S c_hi ≤ s_bar := by
  by_contra hgt; push Not at hgt
  obtain ⟨x, hx, hSx, hgt_after⟩ := exists_last_crossing_le hc_lohi hS_cont hS_lo.le hgt
  have hx_lt : c_lo < x := lt_of_le_of_ne hx.1 fun heq ↦ hS_lo.ne (heq ▸ hSx)
  have hnonneg : 0 ≤ sSlope sys f a A cMinus cPlus κ v (S x, x) := by
    refine ge_of_tendsto (hS_der x ⟨hx_lt, hx.2⟩
      (hSx ▸ Ioo_subset_Icc_self hs_bar)).tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht; rw [smul_eq_mul, hSx]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le)
      (sub_nonneg.mpr (hgt_after (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le)
  rw [hSx] at hnonneg; exact (hslope x ⟨hx_lt, hx.2.le⟩).not_ge hnonneg

private lemma barrier_upper_Ico (sys : SystemKind) {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {A : ℝ × ℝ → ℝ}
    {cMinus cPlus κ v c_lo c_hi s_bar : ℝ} (hs_bar : s_bar ∈ Ioo (0 : ℝ) 1) (hc_lohi : c_lo < c_hi)
    (hslope : ∀ c ∈ Ico c_lo c_hi, sSlope sys f a A cMinus cPlus κ v (s_bar, c) < 0)
    (S : ℝ → ℝ) (hS_cont : ContinuousOn S (Icc c_lo c_hi))
    (hS_der : ∀ c ∈ Ioo c_lo c_hi, S c ∈ Icc (0 : ℝ) 1 →
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S c, c)) c)
    (hS_hi : s_bar < S c_hi) : s_bar ≤ S c_lo := by
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, hSx, hlt_before⟩ := exists_first_crossing_ge hc_lohi hS_cont hlt hS_hi.le
  have hx_lt : x < c_hi := lt_of_le_of_ne hx.2 fun heq ↦ hS_hi.ne' (heq ▸ hSx)
  have hnonneg : 0 ≤ sSlope sys f a A cMinus cPlus κ v (S x, x) := by
    refine ge_of_tendsto (hS_der x ⟨hx.1, hx_lt⟩
      (hSx ▸ Ioo_subset_Icc_self hs_bar)).tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hx.1)] with t ht; rw [smul_eq_mul, hSx]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
      (sub_nonpos.mpr (hlt_before (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le)
  rw [hSx] at hnonneg; exact (hslope x ⟨hx.1.le, hx_lt⟩).not_ge hnonneg

private lemma tendsto_traj_fst_of_orbitS (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v θ c₀ L : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    (Tendsto (orbitS sys hf ha hA cMinus cPlus κ v θ c₀) (𝓝[>] cPlus) (𝓝 L) →
      Tendsto (fun ξ ↦ (traj sys hf ha hA cMinus cPlus κ v (θ, c₀) ξ).1) atTop (𝓝 L)) ∧
    (Tendsto (orbitS sys hf ha hA cMinus cPlus κ v θ c₀) (𝓝[<] cMinus) (𝓝 L) →
      Tendsto (fun ξ ↦ (traj sys hf ha hA cMinus cPlus κ v (θ, c₀) ξ).1) atBot (𝓝 L)) := by
  have hcξ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v (p₀ := (θ, c₀)) hc₀
  refine ⟨fun hT ↦ (hT.comp (tendsto_nhdsWithin_iff.mpr ⟨traj_snd_tendsto_atTop sys hf ha hA hcP0
      hcM1 hκ hv (p₀ := (θ, c₀)) hc₀, Eventually.of_forall fun ξ ↦ (hcξ ξ).1⟩)).congr
    fun ξ ↦ (orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (θ, c₀)) hc₀ (hcξ ξ) rfl).symm,
    fun hB ↦ (hB.comp (tendsto_nhdsWithin_iff.mpr ⟨traj_snd_tendsto_atBot sys hf ha hA hcP0
      hcM1 hκ hv (p₀ := (θ, c₀)) hc₀, Eventually.of_forall fun ξ ↦ (hcξ ξ).2⟩)).congr
    fun ξ ↦ (orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (θ, c₀)) hc₀
      (hcξ ξ) rfl).symm⟩

private lemma hasDerivAt_flux_zero_deriv {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {S : ℝ → ℝ} {c₂ : ℝ} (hs₀ : S c₂ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    (hS : HasDerivAt S 0 c₂) : HasDerivAt (fun c ↦ f (S c, c)) (partialC f (S c₂) c₂) c₂ := by
  have hfd : HasFDerivAt f (fderivWithin ℝ f (Icc 0 1 ×ˢ Icc 0 1) (S c₂, c₂)) (S c₂, c₂) :=
    ((hf.1.differentiableOn (by decide) (S c₂, c₂) ⟨Ioo_subset_Icc_self hs₀,
      Ioo_subset_Icc_self hc₂⟩).hasFDerivWithinAt).hasFDerivAt
      (prod_mem_nhds (Icc_mem_nhds hs₀.1 hs₀.2) (Icc_mem_nhds hc₂.1 hc₂.2))
  have h1 := hfd.comp_hasDerivAt (f := fun x ↦ (S x, x)) c₂ (hS.prodMk (hasDerivAt_id c₂))
  have h2 := hfd.comp_hasDerivAt (f := fun x ↦ (S c₂, x)) c₂
    ((hasDerivAt_const c₂ (S c₂)).prodMk (hasDerivAt_id c₂))
  change HasDerivAt (fun c ↦ f (S c, c)) _ c₂ at h1
  change HasDerivAt (fun c ↦ f (S c₂, c)) _ c₂ at h2
  have hL : (fderivWithin ℝ f (Icc 0 1 ×ˢ Icc 0 1) (S c₂, c₂)) (0, 1) = partialC f (S c₂) c₂ := by
    rw [partialC_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hc₂.1 hc₂.2), h2.deriv]
  exact hL ▸ h1

section DichotomyAndExtremal
variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
public section

/-- Exit dichotomy for `sStable`: on `Ioo 0 (min 1 (sStable ... c₀))`, orbits hit `{s = 0}`
inside `(c⁺, c₀)`; on `Ioo (sStable ... c₀) 1`, orbits stay in `Ω` down to `c⁺` and converge to
the sink `u⁺₂(v) = (sUpper f d₁ c⁺ v, c⁺)`. -/
theorem sStable_threshold_dichotomy {cPlus cMinus κ v c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    (∀ θ ∈ Ioo (0 : ℝ) (min 1 (sStable sys hf ha hA cMinus cPlus κ v c₀)),
      ∃ c₁ ∈ Ioo cPlus c₀, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c₁ = 0 ∧
        ∀ c ∈ Ioc c₁ c₀, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
    (∀ θ ∈ Ioo (sStable sys hf ha hA cMinus cPlus κ v c₀) 1,
      (∀ c ∈ Ioc cPlus c₀, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto (orbitS sys hf ha hA cMinus cPlus κ v θ c₀) (𝓝[>] cPlus)
          (𝓝 (sUpper f (adsorptionChordSlope a cMinus cPlus) cPlus v))) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv1
  have hcP_01 : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have huniq := (prop2_B sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt).2
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hθ_lt := hθ.2.trans_le (min_le_right _ _)
    rcases prop1_C_orbitS_forward sys hf ha hA hcP0 hcPM hcM1 hκ hv1
      ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩ hc₀ with hex | ⟨_, sPlus, hsP_01, hsP_eq, hStend⟩
    · exact hex
    · have hle : sPlus ≤ sLower f d₁ cPlus v := le_of_tendsto_of_tendsto hStend
        (tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt)
        (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun c hc ↦ by
          rw [← sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt hc₀ hc]
          exact (orbitS_strictMono_init sys hf ha hA cMinus cPlus κ v hθ_lt c₀ c).le)
      have hLU := ((sLower_spec hf hd1 hcP_01 hv hv_lt.le).2.2.2.2.1 hv_lt).1.trans
        ((sUpper_spec hf hd1 hcP_01 hv1 hv_lt.le).2.2.2.2.2.1 hv_lt).1
      have hsP_L : sPlus = sLower f d₁ cPlus v := by
        rcases nullcline_slice_dichotomy hf hd1 hcP_01 hv hsP_01 hsP_eq with
          ⟨hveq, _⟩ | ⟨_, _, rfl | rfl⟩ | ⟨hvlt, _⟩ <;> linarith [hv_lt.ne]
      exact False.elim (hθ_lt.ne (huniq (θ, c₀) hc₀ (((tendsto_traj_fst_of_orbitS sys hf ha hA
        hcP0 hcM1 hκ hv hc₀ (θ := θ) (L := sLower f d₁ cPlus v)).1 (hsP_L ▸ hStend)).prodMk_nhds
        (traj_snd_tendsto_atTop sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (θ, c₀)) hc₀))).1)
  · have hs_pos := sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt c₀ hc₀
    rcases prop1_C_orbitS_forward sys hf ha hA hcP0 hcPM hcM1 hκ hv1 ⟨hs_pos.trans hθ.1, hθ.2⟩
      hc₀ with ⟨c₁, hc₁, hSc₁, _⟩ | ⟨hIoo, sPlus, hsP_01, hsP_eq, hStend⟩
    · exfalso; have hc₁_om : c₁ ∈ Ioo cPlus cMinus := ⟨hc₁.1, hc₁.2.trans hc₀.2⟩
      have hlt := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ v hθ.1 c₀ c₁
      rw [sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt hc₀ hc₁_om, hSc₁] at hlt
      exact (sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt c₁ hc₁_om).not_gt hlt
    · refine ⟨hIoo, ?_⟩
      have hne_L : sPlus ≠ sLower f d₁ cPlus v := fun heq ↦ hθ.1.ne' (huniq (θ, c₀) hc₀
        (((tendsto_traj_fst_of_orbitS sys hf ha hA hcP0 hcM1 hκ hv hc₀ (θ := θ)
          (L := sLower f d₁ cPlus v)).1 (heq ▸ hStend)).prodMk_nhds
          (traj_snd_tendsto_atTop sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (θ, c₀)) hc₀))).1
      rcases nullcline_slice_dichotomy hf hd1 hcP_01 hv hsP_01 hsP_eq with
        ⟨hveq, _⟩ | ⟨_, _, rfl | rfl⟩ | ⟨hvlt, _⟩ <;>
        [exact absurd hveq hv_lt.ne; exact absurd rfl hne_L; exact hStend; linarith]

/-- Extremal characterization `\eqref{s_1_as_supremum}`: whenever `sStable ... c₀ ≤ 1`,
`sStable ... c₀` is the supremum of initial values `θ ∈ (0, 1)` hitting `{s = 0}`. -/
theorem sStable_eq_sSup_exitZero {cPlus cMinus κ v c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) (hc₀ : c₀ ∈ Ioo cPlus cMinus)
    (hs_le : sStable sys hf ha hA cMinus cPlus κ v c₀ ≤ 1) :
    sStable sys hf ha hA cMinus cPlus κ v c₀ =
      sSup {θ ∈ Ioo (0 : ℝ) 1 | ∃ c₁ ∈ Ioo cPlus c₀,
        orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c₁ = 0 ∧
        ∀ c ∈ Ioc c₁ c₀, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c ∈ Ioo (0 : ℝ) 1} := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv1
  have hs_pos := sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt c₀ hc₀
  obtain ⟨hdichL, hdichR⟩ :=
    sStable_threshold_dichotomy sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₀
  let E : Set ℝ := {θ ∈ Ioo (0 : ℝ) 1 | ∃ c₁ ∈ Ioo cPlus c₀,
    orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c₁ = 0 ∧
    ∀ c ∈ Ioc c₁ c₀, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c ∈ Ioo (0 : ℝ) 1}
  have hE_ne : E.Nonempty := ⟨sStable sys hf ha hA cMinus cPlus κ v c₀ / 2,
    ⟨half_pos hs_pos, (half_lt_self hs_pos).trans_le hs_le⟩,
    hdichL _ ⟨half_pos hs_pos, lt_min ((half_lt_self hs_pos).trans_le hs_le) (half_lt_self hs_pos)⟩⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (csSup_le hE_ne fun θ hθ ↦ ?_)
  · let θ := max (sStable sys hf ha hA cMinus cPlus κ v c₀ - ε / 2)
      (sStable sys hf ha hA cMinus cPlus κ v c₀ / 2)
    have hθ_pos : 0 < θ := lt_of_lt_of_le (half_pos hs_pos) (le_max_right _ _)
    have hθ_lt_s : θ < sStable sys hf ha hA cMinus cPlus κ v c₀ :=
      max_lt (by linarith) (by linarith)
    linarith [le_csSup (⟨1, fun (_ : ℝ) h ↦ h.1.2.le⟩ : BddAbove E)
      (⟨⟨hθ_pos, hθ_lt_s.trans_le hs_le⟩,
        hdichL θ ⟨hθ_pos, lt_min (hθ_lt_s.trans_le hs_le) hθ_lt_s⟩⟩ : θ ∈ E),
      le_max_left (sStable sys hf ha hA cMinus cPlus κ v c₀ - ε / 2)
        (sStable sys hf ha hA cMinus cPlus κ v c₀ / 2)]
  · by_contra hgt; push Not at hgt; obtain ⟨c₁, hc₁, hSc₁, _⟩ := hθ.2
    have hc₁_om : c₁ ∈ Ioo cPlus cMinus := ⟨hc₁.1, hc₁.2.trans hc₀.2⟩
    have hlt := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ v hgt c₀ c₁
    rw [sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt hc₀ hc₁_om, hSc₁] at hlt
    exact (sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt c₁ hc₁_om).not_gt hlt

/-- Exit dichotomy for `sUnstable`: on `Ioo (max 0 (sUnstable ... c₀)) 1`, orbits hit `{s = 1}`
inside `(c₀, c⁻)`; on `Ioo 0 (sUnstable ... c₀)`, orbits stay in `Ω` up to `c⁻` and converge to
the source `u⁻₁(v) = (sLower f d₁ c⁻ v, c⁻)`. -/
theorem sUnstable_threshold_dichotomy {cPlus cMinus κ v c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    (∀ θ ∈ Ioo (max 0 (sUnstable sys hf ha hA cMinus cPlus κ v c₀)) 1,
      ∃ c₁ ∈ Ioo c₀ cMinus, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c₁ = 1 ∧
        ∀ c ∈ Ico c₀ c₁, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
    (∀ θ ∈ Ioo (0 : ℝ) (sUnstable sys hf ha hA cMinus cPlus κ v c₀),
      (∀ c ∈ Ico c₀ cMinus, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto (orbitS sys hf ha hA cMinus cPlus κ v θ c₀) (𝓝[<] cMinus)
          (𝓝 (sLower f (adsorptionChordSlope a cMinus cPlus) cMinus v))) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_trans (by positivity) hv1
  have hcM_01 : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  have huniq := (prop2_A sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt).2
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hs_lt_θ := (le_max_right _ _).trans_lt hθ.1
    rcases prop1_C_orbitS_backward sys hf ha hA hcP0 hcPM hcM1 hκ hv
      ⟨(le_max_left _ _).trans_lt hθ.1, hθ.2⟩ hc₀ with hex | ⟨_, sMinus, hsM_01, hsM_eq, hStend⟩
    · exact hex
    · have hle : sUpper f d₁ cMinus v ≤ sMinus := le_of_tendsto_of_tendsto
        (tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt) hStend
        (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun c hc ↦ by
          rw [← sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₀ hc]
          exact (orbitS_strictMono_init sys hf ha hA cMinus cPlus κ v hs_lt_θ c₀ c).le)
      have hLU := ((sLower_spec hf hd1 hcM_01 hv hv_lt.le).2.2.2.2.1 hv_lt).1.trans
        ((sUpper_spec hf hd1 hcM_01 hv1.le hv_lt.le).2.2.2.2.2.1 hv_lt).1
      have hsM_U : sMinus = sUpper f d₁ cMinus v := by
        rcases nullcline_slice_dichotomy hf hd1 hcM_01 hv hsM_01 hsM_eq with
          ⟨hveq, _⟩ | ⟨_, _, rfl | rfl⟩ | ⟨hvlt, _⟩ <;> linarith [hv_lt.ne, hv1]
      exact False.elim (hs_lt_θ.ne' (huniq (θ, c₀) hc₀ (((tendsto_traj_fst_of_orbitS sys hf ha hA
        hcP0 hcM1 hκ hv hc₀ (θ := θ) (L := sUpper f d₁ cMinus v)).2 (hsM_U ▸ hStend)).prodMk_nhds
        (traj_snd_tendsto_atBot sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (θ, c₀)) hc₀))).1)
  · have hs_lt1 := sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt c₀ hc₀
    rcases prop1_C_orbitS_backward sys hf ha hA hcP0 hcPM hcM1 hκ hv ⟨hθ.1, hθ.2.trans hs_lt1⟩
      hc₀ with ⟨c₁, hc₁, hSc₁, _⟩ | ⟨hIoo, sMinus, hsM_01, hsM_eq, hStend⟩
    · exfalso; have hc₁_om : c₁ ∈ Ioo cPlus cMinus := ⟨hc₀.1.trans hc₁.1, hc₁.2⟩
      have hlt := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ v hθ.2 c₀ c₁
      rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₀ hc₁_om, hSc₁] at hlt
      exact (sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt c₁ hc₁_om).not_gt hlt
    · refine ⟨hIoo, ?_⟩
      have hne_U : sMinus ≠ sUpper f d₁ cMinus v := fun heq ↦ hθ.2.ne (huniq (θ, c₀) hc₀
        (((tendsto_traj_fst_of_orbitS sys hf ha hA hcP0 hcM1 hκ hv hc₀ (θ := θ)
          (L := sUpper f d₁ cMinus v)).2 (heq ▸ hStend)).prodMk_nhds
          (traj_snd_tendsto_atBot sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (θ, c₀)) hc₀))).1
      rcases nullcline_slice_dichotomy hf hd1 hcM_01 hv hsM_01 hsM_eq with
        ⟨hveq, _⟩ | ⟨_, _, rfl | rfl⟩ | ⟨hvlt, _⟩ <;>
        [exact absurd hveq hv_lt.ne; exact hStend; exact absurd rfl hne_U; linarith [hv1]]

/-- Infimum characterization of `sUnstable`: whenever `0 ≤ sUnstable ... c₀`, `sUnstable ... c₀`
is the infimum of initial values `θ ∈ (0, 1)` hitting `{s = 1}`. -/
theorem sUnstable_eq_sInf_exitOne {cPlus cMinus κ v c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus) (hc₀ : c₀ ∈ Ioo cPlus cMinus)
    (hs_nonneg : 0 ≤ sUnstable sys hf ha hA cMinus cPlus κ v c₀) :
    sUnstable sys hf ha hA cMinus cPlus κ v c₀ =
      sInf {θ ∈ Ioo (0 : ℝ) 1 | ∃ c₁ ∈ Ioo c₀ cMinus,
        orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c₁ = 1 ∧
        ∀ c ∈ Ico c₀ c₁, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c ∈ Ioo (0 : ℝ) 1} := by
  have hs_lt1 := sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt c₀ hc₀
  obtain ⟨hdichR, hdichL⟩ :=
    sUnstable_threshold_dichotomy sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₀
  let E : Set ℝ := {θ ∈ Ioo (0 : ℝ) 1 | ∃ c₁ ∈ Ioo c₀ cMinus,
    orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c₁ = 1 ∧
    ∀ c ∈ Ico c₀ c₁, orbitS sys hf ha hA cMinus cPlus κ v θ c₀ c ∈ Ioo (0 : ℝ) 1}
  have hE_ne : E.Nonempty := by
    let θ₀ := (sUnstable sys hf ha hA cMinus cPlus κ v c₀ + 1) / 2
    have hθ₀ : θ₀ ∈ Ioo (max 0 (sUnstable sys hf ha hA cMinus cPlus κ v c₀)) 1 :=
      ⟨max_lt (by dsimp [θ₀]; linarith) (by dsimp [θ₀]; linarith), by dsimp [θ₀]; linarith⟩
    exact ⟨θ₀, ⟨(le_max_left _ _).trans_lt hθ₀.1, hθ₀.2⟩, hdichR θ₀ hθ₀⟩
  refine le_antisymm (le_csInf hE_ne fun θ hθ ↦ ?_) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  · by_contra hlt; push Not at hlt; obtain ⟨c₁, hc₁, hSc₁, _⟩ := hθ.2
    have hc₁_om : c₁ ∈ Ioo cPlus cMinus := ⟨hc₀.1.trans hc₁.1, hc₁.2⟩
    rcases eq_or_lt_of_le hlt.le with rfl | hlt'
    · rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₀ hc₁_om] at hSc₁
      exact (sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt c₁ hc₁_om).ne hSc₁
    · exact (hdichL θ ⟨hθ.1.1, hlt'⟩).1 c₁ ⟨hc₁.1.le, hc₁.2⟩ |>.2.ne hSc₁
  · let θ := min (sUnstable sys hf ha hA cMinus cPlus κ v c₀ + ε / 2)
      ((sUnstable sys hf ha hA cMinus cPlus κ v c₀ + 1) / 2)
    have hθ_lt1 : θ < 1 := (min_le_right _ _).trans_lt (by linarith)
    have hθ_gt : max 0 (sUnstable sys hf ha hA cMinus cPlus κ v c₀) < θ :=
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    linarith [(csInf_le (⟨0, fun (_ : ℝ) h ↦ h.1.1.le⟩ : BddBelow E)
      (⟨⟨(le_max_left _ _).trans_lt hθ_gt, hθ_lt1⟩, hdichR θ ⟨hθ_gt, hθ_lt1⟩⟩ : θ ∈ E)).trans
      (min_le_left _ _)]
end
end DichotomyAndExtremal

section ContinuityInParam
variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)

private lemma sTan_barrier_slope_neg (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus d₁ cEnd v₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hd1 : 0 < d₁)
    (hcEnd : cEnd ∈ Icc (0 : ℝ) 1) (hv₀ : v₀ < vTan f d₁ cEnd)
    (hd1_eq : d₁ = adsorptionChordSlope a cMinus cPlus) :
    let s_bar := sTan f d₁ cEnd
    s_bar ∈ Ioo (0 : ℝ) 1 ∧ ∃ η > 0, ∀ ⦃κ v c : ℝ⦄, 0 < κ → 0 < v →
      c ∈ Ioo cPlus cMinus → dist v v₀ < η → dist c cEnd < η →
      sSlope sys f a A cMinus cPlus κ v (s_bar, c) < 0 := by
  set s_bar := sTan f d₁ cEnd; have hs_bar := (raySlope_unimodal hf hd1 hcEnd).1
  have hbar_lt : v₀ * (s_bar + d₁) < f (s_bar, cEnd) := by
    have h := hv₀; rwa [(raySlope_unimodal hf hd1 hcEnd).2.2.2.2.2.2, raySlope_apply,
      lt_div_iff₀ (by linarith [hs_bar.1])] at h
  let G : ℝ × ℝ → ℝ := fun q ↦ f (s_bar, q.2) - q.1 * (s_bar + d₁)
  have hG_cont : ContinuousOn G (univ ×ˢ Icc (0 : ℝ) 1) := (hf.1.continuousOn.comp
    (continuousOn_const.prodMk continuous_snd.continuousOn)
    fun (q : ℝ × ℝ) (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) ↦ ⟨Ioo_subset_Icc_self hs_bar, hq.2⟩).sub
    (continuous_fst.continuousOn.mul continuousOn_const)
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hG_cont.continuousWithinAt (⟨trivial, hcEnd⟩ : (v₀, cEnd) ∈ univ ×ˢ Icc (0 : ℝ) 1))
    (G (v₀, cEnd) / 2) (half_pos (sub_pos.mpr hbar_lt))
  refine ⟨hs_bar, η, hη, fun κ v c hκ hv hc hdv hdc ↦ ?_⟩
  have hG := hη_ball ⟨trivial, hcP0.trans hc.1.le, hc.2.le.trans hcM1⟩
    (Prod.dist_eq (x := (v, c)) (y := (v₀, cEnd)) ▸ max_lt hdv hdc)
  rw [Real.dist_eq, abs_lt] at hG; dsimp [G] at hG
  exact (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 hκ hv (Ioo_subset_Icc_self hs_bar) hc).mpr
    (by rw [← hd1_eq]; linarith [hG.1])

private lemma cwa_orbitS_semigroup_and_const (sys : SystemKind)
    {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus c_mid c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hc_mid : c_mid ∈ Ioo cPlus cMinus) (hc₀ : c₀ ∈ Ioo cPlus cMinus) (D : Set (ℝ × ℝ))
    (hD_pos : ∀ p ∈ D, 0 < p.1 ∧ 0 < p.2) (S : ℝ → ℝ → ℝ → ℝ)
    (hS_eq : ∀ p ∈ D,
      S p.1 p.2 c₀ = orbitS sys hf ha hA cMinus cPlus p.1 p.2 (S p.1 p.2 c_mid) c_mid c₀)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ S p.1 p.2 c_mid) D p₀) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ S p.1 p.2 c₀) D p₀ := by
  let h : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun p ↦ ((p.1, p.2), (S p.1 p.2 c_mid, c_mid, c₀))
  exact (((continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).continuousWithinAt
    (⟨hD_pos p₀ hp₀, trivial, hc_mid, hc₀⟩ :
      h p₀ ∈ (Ioi 0 ×ˢ Ioi 0) ×ˢ (univ ×ˢ (Ioo cPlus cMinus ×ˢ Ioo cPlus cMinus)))).comp
    ((continuousWithinAt_fst.prodMk continuousWithinAt_snd).prodMk
      (hcont.prodMk (continuousWithinAt_const.prodMk continuousWithinAt_const)))
    (f := h) fun p hp ↦ ⟨hD_pos p hp, trivial, hc_mid, hc₀⟩).congr
    (fun p hp ↦ hS_eq p hp) (hS_eq p₀ hp₀)

private lemma cwa_orbitS_fixed_init (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus c_mid : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hc_mid : c_mid ∈ Ioo cPlus cMinus)
    (D : Set (ℝ × ℝ)) (hD_pos : ∀ p ∈ D, 0 < p.1 ∧ 0 < p.2) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    {s₀ c₂ : ℝ} (hc₂ : c₂ ∈ Ioo cPlus cMinus) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ orbitS sys hf ha hA cMinus cPlus p.1 p.2 s₀ c_mid c₂)
      D p₀ :=
  ((continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).comp ((continuous_fst.prodMk
    continuous_snd).prodMk (continuous_const.prodMk (continuous_const.prodMk
    continuous_const))).continuousOn fun p hp ↦
    ⟨hD_pos p hp, trivial, hc_mid, hc₂⟩).continuousWithinAt hp₀

public section

/-- **Proposition 2 C (Bullet 1, `sStable`)**: for every fixed `c₀ ∈ (c⁺, c⁻)`, `(κ, v) ↦
sStable ... κ v c₀` is jointly continuous on `(0, ∞) × [1 / (1 + d₁), vTan c⁺)`. -/
theorem continuousOn_sStable_param {cPlus cMinus c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sStable sys hf ha hA cMinus cPlus p.1 p.2 c₀)
      (Ioi 0 ×ˢ Ico (1 / (1 + adsorptionChordSlope a cMinus cPlus))
        (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcP_01 : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ico (1 / (1 + d₁)) (vTan f d₁ cPlus)
  have hD_pos : ∀ p ∈ D, 0 < p.1 ∧ 0 < p.2 :=
    fun p hp ↦ ⟨hp.1, lt_of_lt_of_le (by positivity) hp.2.1⟩
  intro p₀ hp₀
  obtain ⟨c₁, hc₁, hIoo⟩ :=
    exists_sStable_mem_Ioo_near_cPlus sys hf ha hA hcP0 hcPM hcM1 hp₀.1 (hD_pos p₀ hp₀).2 hp₀.2.2
  set c_mid := (cPlus + c₁) / 2
  have hc_mid_Ioo : c_mid ∈ Ioo cPlus c₁ := ⟨by dsimp [c_mid]; linarith [hc₁.1],
    by dsimp [c_mid]; linarith [hc₁.1]⟩
  have hc_mid : c_mid ∈ Ioo cPlus cMinus := ⟨hc_mid_Ioo.1, hc_mid_Ioo.2.trans hc₁.2⟩
  refine cwa_orbitS_semigroup_and_const sys hf ha hA hcP0 hcPM hcM1 hc_mid hc₀ D hD_pos
    (sStable sys hf ha hA cMinus cPlus) (fun p hp ↦ (sStable_orbitS sys hf ha hA hcP0 hcPM hcM1
      (hD_pos p hp).1 (hD_pos p hp).2 hp.2.2 hc_mid hc₀).symm) hp₀ ?_
  have hθ₀ := hIoo c_mid hc_mid_Ioo
  set κ₀ := p₀.1; set v₀ := p₀.2; set θ₀ := sStable sys hf ha hA cMinus cPlus κ₀ v₀ c_mid
  have hκ₀ : 0 < κ₀ := hp₀.1; have hv₀ : 0 < v₀ := (hD_pos p₀ hp₀).2
  obtain ⟨hdichL, hdichR⟩ :=
    sStable_threshold_dichotomy sys hf ha hA hcP0 hcPM hcM1 hκ₀ hp₀.2.1 hp₀.2.2 hc_mid
  rw [ContinuousWithinAt, tendsto_order]; constructor
  · intro l hl; let a_lo := max l (θ₀ / 2)
    have ha_Ioo : a_lo ∈ Ioo (0 : ℝ) θ₀ :=
      ⟨lt_of_lt_of_le (half_pos hθ₀.1) (le_max_right _ _), max_lt hl (half_lt_self hθ₀.1)⟩
    obtain ⟨c_hit, hc_hit, hSc_hit, _⟩ :=
      hdichL a_lo ⟨ha_Ioo.1, lt_min (ha_Ioo.2.trans hθ₀.2) ha_Ioo.2⟩
    have hc_hit_om : c_hit ∈ Ioo cPlus cMinus := ⟨hc_hit.1, hc_hit.2.trans hc_mid.2⟩
    have hder_hit : HasDerivAt (orbitS sys hf ha hA cMinus cPlus κ₀ v₀ a_lo c_mid)
        (sSlope sys f a A cMinus cPlus κ₀ v₀ (0, c_hit)) c_hit := by
      have h := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ₀ hv₀ a_lo hc_mid
        hc_hit_om (by rw [hSc_hit]; exact left_mem_Icc.mpr zero_le_one); rwa [hSc_hit] at h
    have hsl_pos : 0 < sSlope sys f a A cMinus cPlus κ₀ v₀ (0, c_hit) :=
      (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ₀ hv₀ (left_mem_Icc.mpr zero_le_one)
        hc_hit_om).mpr (by rw [(hf.2.1 c_hit ⟨hcP0.trans hc_hit_om.1.le,
        hc_hit_om.2.le.trans hcM1⟩).1, zero_add]; exact mul_pos hv₀ hd1)
    obtain ⟨c_neg, hc_neg_lt, hc_neg_Ioo⟩ := ((nhds_sign_of_hasDerivAt_pos hSc_hit hder_hit
      hsl_pos).1.and (Ioo_mem_nhdsLT hc_hit.1)).exists
    have hc_neg_om : c_neg ∈ Ioo cPlus cMinus := ⟨hc_neg_Ioo.1, hc_neg_Ioo.2.trans hc_hit_om.2⟩
    filter_upwards [(cwa_orbitS_fixed_init sys hf ha hA hcP0 hcPM hcM1 hc_mid D hD_pos hp₀
      hc_neg_om).eventually (Iio_mem_nhds hc_neg_lt), self_mem_nhdsWithin] with p hneg hp
    have hp_pos := hD_pos p hp
    refine lt_of_le_of_lt (le_max_left l (θ₀ / 2)) (not_le.mp fun (hle : sStable sys hf ha hA
      cMinus cPlus p.1 p.2 c_mid ≤ a_lo) ↦ ?_)
    have hs_pos := sStable_pos sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2 hp.2.2 c_neg hc_neg_om
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2 hp.2.2 hc_mid
        hc_neg_om] at hneg; exact hs_pos.not_gt hneg
    · have h2 := orbitS_strictMono_init sys hf ha hA cMinus cPlus p.1 p.2 hlt c_mid c_neg
      rw [sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2 hp.2.2 hc_mid
        hc_neg_om] at h2; exact (hs_pos.trans h2).not_gt hneg
  · intro u hu; let b_hi := min u ((θ₀ + 1) / 2)
    have hb_Ioo : b_hi ∈ Ioo θ₀ 1 :=
      ⟨lt_min hu (by linarith [hθ₀.2]), (min_le_right _ _).trans_lt (by linarith [hθ₀.2])⟩
    obtain ⟨hs_bar_Ioo, η, hη, hslope_η⟩ :=
      sTan_barrier_slope_neg sys hf ha hA hcP0 hcPM hcM1 hd1 hcP_01 hp₀.2.2 rfl
    set s_bar := sTan f d₁ cPlus
    have hbar_lt_U : s_bar < sUpper f d₁ cPlus v₀ :=
      ((sUpper_spec hf hd1 hcP_01 hp₀.2.1 hp₀.2.2.le).2.2.2.2.2.1 hp₀.2.2).1
    obtain ⟨c_low, hbar_lt_orb, hc_low_Ioo⟩ :=
      (((hdichR b_hi hb_Ioo).2.eventually (Ioi_mem_nhds hbar_lt_U)).and
        (Ioo_mem_nhdsGT (lt_min hc_mid.1 (by linarith) : cPlus < min c_mid (cPlus + η / 2)))).exists
    have hc_low_om : c_low ∈ Ioo cPlus cMinus :=
      ⟨hc_low_Ioo.1, hc_low_Ioo.2.trans ((min_le_left _ _).trans_lt hc_mid.2)⟩
    filter_upwards [(cwa_orbitS_fixed_init sys hf ha hA hcP0 hcPM hcM1 hc_mid D hD_pos hp₀
      hc_low_om).eventually (Ioi_mem_nhds hbar_lt_orb),
      continuousWithinAt_snd.eventually (Metric.ball_mem_nhds v₀ hη),
      self_mem_nhdsWithin] with p hgt hv_ball hp
    have hp_pos := hD_pos p hp
    refine lt_of_lt_of_le (not_le.mp fun (hge : b_hi ≤ sStable sys hf ha hA cMinus cPlus
      p.1 p.2 c_mid) ↦ ?_) (min_le_left u ((θ₀ + 1) / 2))
    have hb_le_low : s_bar < sStable sys hf ha hA cMinus cPlus p.1 p.2 c_low := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rwa [heq, sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2 hp.2.2 hc_mid
          hc_low_om] at hgt
      · have h2 := orbitS_strictMono_init sys hf ha hA cMinus cPlus p.1 p.2 hlt c_mid c_low
        rw [sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2 hp.2.2 hc_mid
          hc_low_om] at h2; exact hgt.trans h2
    have hs_lt_bar : sLower f d₁ cPlus p.2 < s_bar :=
      ((sLower_spec hf hd1 hcP_01 hp_pos.2 hp.2.2.le).2.2.2.2.1 hp.2.2).1
    obtain ⟨c_tiny, hS_tiny_lt, hc_tiny_Ioo⟩ :=
      (((tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2 hp.2.2).eventually
        (Iio_mem_nhds hs_lt_bar)).and (Ioo_mem_nhdsGT hc_low_Ioo.1)).exists
    have hsub_om : Icc c_tiny c_low ⊆ Ioo cPlus cMinus := fun _ hc ↦
      ⟨hc_tiny_Ioo.1.trans_le hc.1, hc.2.trans_lt hc_low_om.2⟩
    obtain ⟨hS_cont, hS_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2
      hc_mid hsub_om (sStable sys hf ha hA cMinus cPlus p.1 p.2) fun c hc ↦
      (sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2 hp.2.2 hc_mid hc).symm
    exact hb_le_low.not_ge (barrier_lower_Ioc sys hs_bar_Ioo hc_tiny_Ioo.2 (fun c hc ↦
      hslope_η hp_pos.1 hp_pos.2 (hsub_om (Ioc_subset_Icc_self hc)) hv_ball (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hsub_om (Ioc_subset_Icc_self hc)).1)]
        linarith [hc.2.trans_lt hc_low_Ioo.2, min_le_right c_mid (cPlus + η / 2)]))
      _ hS_cont hS_der hS_tiny_lt)

/-- **Proposition 2 C (Bullet 1, `sUnstable`)**: for every fixed `c₀ ∈ (c⁺, c⁻)`, `(κ, v) ↦
sUnstable ... κ v c₀` is jointly continuous on `(0, ∞) × (1 / (1 + d₁), vTan c⁻)`. -/
theorem continuousOn_sUnstable_param {cPlus cMinus c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sUnstable sys hf ha hA cMinus cPlus p.1 p.2 c₀)
      (Ioi 0 ×ˢ Ioo (1 / (1 + adsorptionChordSlope a cMinus cPlus))
        (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcM_01 : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (1 / (1 + d₁)) (vTan f d₁ cMinus)
  have hD_pos : ∀ p ∈ D, 0 < p.1 ∧ 0 < p.2 :=
    fun p hp ↦ ⟨hp.1, lt_trans (by positivity) hp.2.1⟩
  intro p₀ hp₀
  obtain ⟨c₁, hc₁, hIoo⟩ :=
    exists_sUnstable_mem_Ioo_near_cMinus sys hf ha hA hcP0 hcPM hcM1 hp₀.1 hp₀.2.1 hp₀.2.2
  set c_mid := (c₁ + cMinus) / 2
  have hc_mid_Ioo : c_mid ∈ Ioo c₁ cMinus := ⟨by dsimp [c_mid]; linarith [hc₁.2],
    by dsimp [c_mid]; linarith [hc₁.2]⟩
  have hc_mid : c_mid ∈ Ioo cPlus cMinus := ⟨hc₁.1.trans hc_mid_Ioo.1, hc_mid_Ioo.2⟩
  refine cwa_orbitS_semigroup_and_const sys hf ha hA hcP0 hcPM hcM1 hc_mid hc₀ D hD_pos
    (sUnstable sys hf ha hA cMinus cPlus) (fun p hp ↦ (sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1
      (hD_pos p hp).1 hp.2.1 hp.2.2 hc_mid hc₀).symm) hp₀ ?_
  have hθ₀ := hIoo c_mid hc_mid_Ioo
  set κ₀ := p₀.1; set v₀ := p₀.2; set θ₀ := sUnstable sys hf ha hA cMinus cPlus κ₀ v₀ c_mid
  have hκ₀ : 0 < κ₀ := hp₀.1; have hv₀ : 0 < v₀ := (hD_pos p₀ hp₀).2
  obtain ⟨hdichR, hdichL⟩ :=
    sUnstable_threshold_dichotomy sys hf ha hA hcP0 hcPM hcM1 hκ₀ hp₀.2.1 hp₀.2.2 hc_mid
  rw [ContinuousWithinAt, tendsto_order]; constructor
  · intro l hl; let a_lo := max l (θ₀ / 2)
    have ha_Ioo : a_lo ∈ Ioo (0 : ℝ) θ₀ :=
      ⟨lt_of_lt_of_le (half_pos hθ₀.1) (le_max_right _ _), max_lt hl (half_lt_self hθ₀.1)⟩
    obtain ⟨hs_bar_Ioo, η, hη, hslope_η⟩ :=
      sTan_barrier_slope_neg sys hf ha hA hcP0 hcPM hcM1 hd1 hcM_01 hp₀.2.2 rfl
    set s_bar := sTan f d₁ cMinus
    have hL_lt_bar : sLower f d₁ cMinus v₀ < s_bar :=
      ((sLower_spec hf hd1 hcM_01 hv₀ hp₀.2.2.le).2.2.2.2.1 hp₀.2.2).1
    obtain ⟨c_hi, horb_lt_bar, hc_hi_Ioo⟩ :=
      (((hdichL a_lo ha_Ioo).2.eventually (Iio_mem_nhds hL_lt_bar)).and (Ioo_mem_nhdsLT
        (max_lt hc_mid.2 (by linarith) : max c_mid (cMinus - η / 2) < cMinus))).exists
    have hc_hi_om : c_hi ∈ Ioo cPlus cMinus :=
      ⟨(hc_mid.1.trans_le (le_max_left _ _)).trans hc_hi_Ioo.1, hc_hi_Ioo.2⟩
    filter_upwards [(cwa_orbitS_fixed_init sys hf ha hA hcP0 hcPM hcM1 hc_mid D hD_pos hp₀
      hc_hi_om).eventually (Iio_mem_nhds horb_lt_bar),
      continuousWithinAt_snd.eventually (Metric.ball_mem_nhds v₀ hη),
      self_mem_nhdsWithin] with p hlt hv_ball hp
    have hp_pos := hD_pos p hp
    refine lt_of_le_of_lt (le_max_left l (θ₀ / 2)) (not_le.mp fun (hle : sUnstable sys hf ha hA
      cMinus cPlus p.1 p.2 c_mid ≤ a_lo) ↦ ?_)
    have hhi_lt_bar : sUnstable sys hf ha hA cMinus cPlus p.1 p.2 c_hi < s_bar := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rwa [← heq, sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp.2.1 hp.2.2 hc_mid
          hc_hi_om] at hlt
      · have h2 := orbitS_strictMono_init sys hf ha hA cMinus cPlus p.1 p.2 hlt' c_mid c_hi
        rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp.2.1 hp.2.2 hc_mid
          hc_hi_om] at h2; exact h2.trans hlt
    have hbar_lt_U : s_bar < sUpper f d₁ cMinus p.2 :=
      ((sUpper_spec hf hd1 hcM_01 hp.2.1.le hp.2.2.le).2.2.2.2.2.1 hp.2.2).1
    obtain ⟨c_big, hc_big_gt, hc_big_Ioo⟩ :=
      (((tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp.2.1 hp.2.2).eventually
        (Ioi_mem_nhds hbar_lt_U)).and (Ioo_mem_nhdsLT hc_hi_Ioo.2)).exists
    have hsub_om : Icc c_hi c_big ⊆ Ioo cPlus cMinus := fun _ hc ↦
      ⟨hc_hi_om.1.trans_le hc.1, hc.2.trans_lt hc_big_Ioo.2⟩
    obtain ⟨hS_cont, hS_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp_pos.2
      hc_mid hsub_om (sUnstable sys hf ha hA cMinus cPlus p.1 p.2) fun c hc ↦
      (sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp.2.1 hp.2.2 hc_mid hc).symm
    exact hhi_lt_bar.not_ge (barrier_upper_Ico sys hs_bar_Ioo hc_big_Ioo.1 (fun c hc ↦
      hslope_η hp_pos.1 hp_pos.2 (hsub_om (Ico_subset_Icc_self hc)) hv_ball (by
        rw [Real.dist_eq, abs_sub_comm,
          abs_of_pos (sub_pos.mpr (hsub_om (Ico_subset_Icc_self hc)).2)]
        linarith [hc_hi_Ioo.1.trans_le hc.1, le_max_right c_mid (cMinus - η / 2)]))
      _ hS_cont hS_der hc_big_gt)
  · intro u hu; let b_hi := min u ((θ₀ + 1) / 2)
    have hb_Ioo : b_hi ∈ Ioo θ₀ 1 :=
      ⟨lt_min hu (by linarith [hθ₀.2]), (min_le_right _ _).trans_lt (by linarith [hθ₀.2])⟩
    obtain ⟨c_hit, hc_hit, hSc_hit, _⟩ :=
      hdichR b_hi ⟨max_lt (hθ₀.1.trans hb_Ioo.1) hb_Ioo.1, hb_Ioo.2⟩
    have hc_hit_om : c_hit ∈ Ioo cPlus cMinus := ⟨hc_mid.1.trans hc_hit.1, hc_hit.2⟩
    have hder_hit : HasDerivAt (fun x ↦ orbitS sys hf ha hA cMinus cPlus κ₀ v₀ b_hi c_mid x - 1)
        (sSlope sys f a A cMinus cPlus κ₀ v₀ (1, c_hit)) c_hit := by
      have h := (hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ₀ hv₀ b_hi hc_mid
        hc_hit_om (by rw [hSc_hit]; exact right_mem_Icc.mpr zero_le_one)).sub_const 1
      rwa [hSc_hit] at h
    have hsl_pos : 0 < sSlope sys f a A cMinus cPlus κ₀ v₀ (1, c_hit) :=
      (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ₀ hv₀ (right_mem_Icc.mpr zero_le_one)
        hc_hit_om).mpr (by rw [(hf.2.1 c_hit ⟨hcP0.trans hc_hit_om.1.le,
        hc_hit_om.2.le.trans hcM1⟩).2]; exact (div_lt_iff₀ (by linarith)).mp hp₀.2.1)
    obtain ⟨c_gt, hc_gt_gt, hc_gt_Ioo⟩ := ((nhds_sign_of_hasDerivAt_pos (g := fun x ↦ orbitS sys hf
      ha hA cMinus cPlus κ₀ v₀ b_hi c_mid x - 1) (sub_eq_zero.mpr hSc_hit) hder_hit hsl_pos).2.and
      (Ioo_mem_nhdsGT hc_hit.2)).exists
    have hc_gt_om : c_gt ∈ Ioo cPlus cMinus := ⟨hc_hit_om.1.trans hc_gt_Ioo.1, hc_gt_Ioo.2⟩
    filter_upwards [(cwa_orbitS_fixed_init sys hf ha hA hcP0 hcPM hcM1 hc_mid D hD_pos hp₀
      hc_gt_om).eventually (Ioi_mem_nhds (by linarith :
        1 < orbitS sys hf ha hA cMinus cPlus κ₀ v₀ b_hi c_mid c_gt)), self_mem_nhdsWithin]
      with p hgt hp
    have hp_pos := hD_pos p hp
    refine lt_of_lt_of_le (not_le.mp fun (hge : b_hi ≤ sUnstable sys hf ha hA cMinus cPlus
      p.1 p.2 c_mid) ↦ ?_) (min_le_left u ((θ₀ + 1) / 2))
    have hs_lt1 := sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp.2.1 hp.2.2 c_gt hc_gt_om
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp.2.1 hp.2.2 hc_mid
        hc_gt_om] at hgt; exact hs_lt1.not_gt hgt
    · have h2 := orbitS_strictMono_init sys hf ha hA cMinus cPlus p.1 p.2 hlt c_mid c_gt
      rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hp_pos.1 hp.2.1 hp.2.2 hc_mid
        hc_gt_om] at h2; exact (h2.trans hs_lt1).not_gt hgt
end
end ContinuityInParam
section LocalSlopeAndMonotonicity
variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
private lemma cSlice_hasDerivAt {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s c : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ f (s, y)) (partialC f s c) c := by
  have hcd : ContDiffOn ℝ 2 (fun y ↦ f (s, y)) (Icc 0 1) :=
    hf.1.comp (contDiffOn_const.prodMk (contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)))
      fun _ hy ↦ ⟨Ioo_subset_Icc_self hs, hy⟩
  rw [partialC_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)]
  exact ((hcd.differentiableOn (by decide) c (Ioo_subset_Icc_self hc)).differentiableAt
    (Icc_mem_nhds hc.1 hc.2)).hasDerivAt
private lemma cSlice_strictAntiOn_of_neg {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s c₁ c₂ c_neg : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ c_neg)
    (hc_neg : c_neg ∈ Ioo (0 : ℝ) 1) (hneg : partialC f s c_neg < 0) :
    StrictAntiOn (fun c ↦ f (s, c)) (Icc c₁ c₂) := by
  obtain ⟨cₛ, _, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 s hs
  have hc_neg_le : c_neg ≤ cₛ := not_lt.mp fun hgt ↦ (hcₛ_pos c_neg ⟨hgt, hc_neg.2⟩).not_gt hneg
  refine strictAntiOn_of_deriv_neg (convex_Icc c₁ c₂) (hf.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) fun c hc ↦
      ⟨Ioo_subset_Icc_self hs, hc₁.trans hc.1, hc.2.trans (hc₂.trans hc_neg.2.le)⟩) fun c hc ↦ ?_
  rw [interior_Icc] at hc
  have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc₁.trans_lt hc.1, (hc.2.trans_le hc₂).trans hc_neg.2⟩
  rw [(cSlice_hasDerivAt hf hs hc_Ioo).deriv]
  exact hcₛ_neg c ⟨hc_Ioo.1, hc.2.trans_le (hc₂.trans hc_neg_le)⟩
private lemma cSlice_strictMonoOn_of_pos {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s c₁ c₂ c_pos : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hc₁ : c_pos ≤ c₁) (hc₂ : c₂ ≤ 1)
    (hc_pos : c_pos ∈ Ioo (0 : ℝ) 1) (hpos : 0 < partialC f s c_pos) :
    StrictMonoOn (fun c ↦ f (s, c)) (Icc c₁ c₂) := by
  obtain ⟨cₛ, _, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 s hs
  have hcₛ_le : cₛ ≤ c_pos := not_lt.mp fun hlt ↦ (hcₛ_neg c_pos ⟨hc_pos.1, hlt⟩).not_gt hpos
  refine strictMonoOn_of_deriv_pos (convex_Icc c₁ c₂) (hf.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) fun c hc ↦
      ⟨Ioo_subset_Icc_self hs, (hc_pos.1.le.trans hc₁).trans hc.1, hc.2.trans hc₂⟩) fun c hc ↦ ?_
  rw [interior_Icc] at hc
  have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc_pos.1.trans_le (hc₁.trans hc.1.le), hc.2.trans_le hc₂⟩
  rw [(cSlice_hasDerivAt hf hs hc_Ioo).deriv]
  exact hcₛ_pos c ⟨(hcₛ_le.trans hc₁).trans_lt hc.1, hc_Ioo.2⟩

private lemma sLower_between_of_raySlope {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ c v s_lo s_hi : ℝ} (hd1 : 0 < d₁) (hc : c ∈ Icc (0 : ℝ) 1) (hv0 : 0 < v)
    (hv_lt : v < vTan f d₁ c) (hlo_01 : s_lo ∈ Ioo (0 : ℝ) 1) (hhi_01 : s_hi ∈ Ioo (0 : ℝ) 1)
    (hlohi : s_lo < s_hi) (hR_lo : raySlope f d₁ s_lo c < v) (hR_hi : v < raySlope f d₁ s_hi c) :
    sLower f d₁ c v ∈ Ioo s_lo s_hi := by
  obtain ⟨_, _, _, _, hmono, hanti, _⟩ := raySlope_unimodal hf hd1 hc
  have hL := sLower_spec hf hd1 hc hv0 hv_lt.le
  have hRL : raySlope f d₁ (sLower f d₁ c v) c = v := by
    rw [raySlope_apply, hL.2.1, mul_div_cancel_right₀ _ (by linarith [hL.1.1])]
  have htan_gt : s_lo < sTan f d₁ c := by
    by_contra hle; push Not at hle
    exact (hR_lo.trans hR_hi).not_ge (hanti.antitoneOn ⟨hle, hlo_01.2.le⟩
      ⟨hle.trans hlohi.le, hhi_01.2.le⟩ hlohi.le)
  refine ⟨not_le.mp fun hle ↦ hR_lo.not_ge ?_, not_le.mp fun hle ↦ hR_hi.not_ge ?_⟩
  · exact hRL ▸ hmono.monotoneOn ⟨hL.1.1.le, hL.1.2⟩ ⟨hlo_01.1.le, htan_gt.le⟩ hle
  · exact hRL ▸ hmono.monotoneOn ⟨hhi_01.1.le, hle.trans hL.1.2⟩ ⟨hL.1.1.le, hL.1.2⟩ hle

private lemma sUpper_between_of_raySlope {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ c v s_lo s_hi : ℝ} (hd1 : 0 < d₁) (hc : c ∈ Icc (0 : ℝ) 1) (hv1 : 1 / (1 + d₁) ≤ v)
    (hv_lt : v < vTan f d₁ c) (hlo_01 : s_lo ∈ Ioo (0 : ℝ) 1) (hhi_01 : s_hi ∈ Ioo (0 : ℝ) 1)
    (hlohi : s_lo < s_hi) (hR_lo : v < raySlope f d₁ s_lo c) (hR_hi : raySlope f d₁ s_hi c < v) :
    sUpper f d₁ c v ∈ Ioo s_lo s_hi := by
  obtain ⟨hst, _, _, _, hmono, hanti, _⟩ := raySlope_unimodal hf hd1 hc
  have hU := sUpper_spec hf hd1 hc hv1 hv_lt.le
  have hRU : raySlope f d₁ (sUpper f d₁ c v) c = v := by
    rw [raySlope_apply, hU.2.1, mul_div_cancel_right₀ _ (by linarith [hU.1.1, hst.1])]
  have htan_lt : sTan f d₁ c < s_hi := by
    by_contra hle; push Not at hle
    exact (hR_hi.trans hR_lo).not_ge (hmono.monotoneOn ⟨hlo_01.1.le, hlohi.le.trans hle⟩
      ⟨hhi_01.1.le, hle⟩ hlohi.le)
  refine ⟨not_le.mp fun hle ↦ hR_lo.not_ge ?_, not_le.mp fun hle ↦ hR_hi.not_ge ?_⟩
  · exact hRU ▸ hanti.antitoneOn hU.1 ⟨hU.1.1.trans hle, hlo_01.2.le⟩ hle
  · exact hRU ▸ hanti.antitoneOn ⟨htan_lt.le, hhi_01.2.le⟩ hU.1 hle

private lemma strict_lt_of_barrier_le_left (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v c_tiny c₂ c_hi s_low : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hs_low : s_low ∈ Ioo (0 : ℝ) 1) (hc₂_01 : c₂ ∈ Ioo (0 : ℝ) 1)
    (hc₂_mem : c₂ ∈ Ioo c_tiny c_hi) (hsub : Icc c_tiny c_hi ⊆ Ioo cPlus cMinus)
    (hf_eq : f (s_low, c₂) = v * (s_low + adsorptionChordSlope a cMinus cPlus))
    (hpc_neg : partialC f s_low c₂ < 0) (S : ℝ → ℝ)
    (hS_pos : ∀ c ∈ Icc c_tiny c_hi, 0 < S c) (hS_cont : ContinuousOn S (Icc c_tiny c_hi))
    (hS_der : ∀ c ∈ Ioo c_tiny c_hi, S c ∈ Icc (0 : ℝ) 1 →
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S c, c)) c)
    (hbar : ∀ c ∈ Ioo c_tiny c₂, S c ≤ s_low) (hS_le : S c₂ ≤ s_low) : S c₂ < s_low := by
  refine lt_of_le_of_ne hS_le fun hSeq ↦ ?_
  have hS0 : HasDerivAt S 0 c₂ := by
    have hd := hS_der c₂ hc₂_mem (Ioo_subset_Icc_self (hSeq ▸ hs_low))
    rwa [hSeq, sSlope_def, hf_eq, sub_self, zero_div, mul_zero] at hd
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let g : ℝ → ℝ := fun c ↦ f (S c, c) - v * (S c + d₁)
  have hg_der : HasDerivAt g (partialC f s_low c₂) c₂ := by
    have h1 := (hasDerivAt_flux_zero_deriv hf (hSeq ▸ hs_low) hc₂_01 hS0).sub
      (((hS0.add_const d₁).const_mul v) : HasDerivAt (fun c ↦ v * (S c + d₁)) (v * 0) c₂)
    rw [hSeq] at h1; exact h1.congr_deriv (by ring)
  obtain ⟨c_l, hc_l_lt, hc_l_pos⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((nhds_sign_of_hasDerivAt_pos (g := fun c ↦ -g c)
      (by dsimp [g]; rw [hSeq, hf_eq, sub_self, neg_zero]) hg_der.neg (neg_pos.mpr hpc_neg)).1)
  have hc_l_lt' : c_l < c₂ := hc_l_lt
  have hmx : max c_l c_tiny < c₂ := max_lt hc_l_lt' hc₂_mem.1
  set c_m := (max c_l c_tiny + c₂) / 2
  have hc_m_lt : c_tiny < c_m := by dsimp [c_m]; linarith [le_max_right c_l c_tiny]
  have hc_m_gt : c_m < c₂ := by dsimp [c_m]; linarith
  have hc_m_Ioo : c_m ∈ Ioo c_tiny c₂ := ⟨hc_m_lt, hc_m_gt⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope S
    (fun x ↦ sSlope sys f a A cMinus cPlus κ v (S x, x)) hc_m_Ioo.2
    (hS_cont.mono fun x hx ↦ ⟨hc_m_Ioo.1.le.trans hx.1, hx.2.trans hc₂_mem.2.le⟩)
    fun x hx ↦ hS_der x ⟨hc_m_Ioo.1.trans hx.1, hx.2.trans hc₂_mem.2⟩
      ⟨(hS_pos x ⟨hc_m_Ioo.1.le.trans hx.1.le, (hx.2.trans hc₂_mem.2).le⟩).le,
        (hbar x ⟨hc_m_Ioo.1.trans hx.1, hx.2⟩).trans hs_low.2.le⟩
  have hξ_tiny : ξ ∈ Ioo c_tiny c₂ := ⟨hc_m_Ioo.1.trans hξ.1, hξ.2⟩
  have hξ_Ioo : S ξ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hS_pos ξ ⟨hξ_tiny.1.le, (hξ_tiny.2.trans hc₂_mem.2).le⟩, (hbar ξ hξ_tiny).trans_lt hs_low.2⟩
  have hξ_neg := (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 hκ hv (Ioo_subset_Icc_self hξ_Ioo)
    (hsub ⟨hξ_tiny.1.le, (hξ_tiny.2.trans hc₂_mem.2).le⟩)).mpr (by
      have h := hc_l_pos ⟨by dsimp [c_m] at hξ; linarith [le_max_left c_l c_tiny, hξ.1], hξ.2⟩
      dsimp [g] at h; linarith)
  have hnonneg : 0 ≤ (S c₂ - S c_m) / (c₂ - c_m) := div_nonneg (sub_nonneg.mpr
    ((hbar c_m hc_m_Ioo).trans_eq hSeq.symm)) (sub_pos.mpr hc_m_Ioo.2).le
  linarith

private lemma strict_gt_of_barrier_ge_right (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v c_lo c₂ c_big s_hi : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hs_hi : s_hi ∈ Ioo (0 : ℝ) 1) (hc₂_01 : c₂ ∈ Ioo (0 : ℝ) 1)
    (hc₂_mem : c₂ ∈ Ioo c_lo c_big) (hsub : Icc c_lo c_big ⊆ Ioo cPlus cMinus)
    (hf_eq : f (s_hi, c₂) = v * (s_hi + adsorptionChordSlope a cMinus cPlus))
    (hpc_pos : 0 < partialC f s_hi c₂) (S : ℝ → ℝ)
    (hS_lt1 : ∀ c ∈ Icc c_lo c_big, S c < 1) (hS_cont : ContinuousOn S (Icc c_lo c_big))
    (hS_der : ∀ c ∈ Ioo c_lo c_big, S c ∈ Icc (0 : ℝ) 1 →
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S c, c)) c)
    (hbar : ∀ c ∈ Ioo c₂ c_big, s_hi ≤ S c) (hS_ge : s_hi ≤ S c₂) : s_hi < S c₂ := by
  refine lt_of_le_of_ne hS_ge fun hSeq ↦ ?_
  have hS0 : HasDerivAt S 0 c₂ := by
    have hd := hS_der c₂ hc₂_mem (Ioo_subset_Icc_self (hSeq ▸ hs_hi))
    rwa [← hSeq, sSlope_def, hf_eq, sub_self, zero_div, mul_zero] at hd
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let g : ℝ → ℝ := fun c ↦ f (S c, c) - v * (S c + d₁)
  have hg_der : HasDerivAt g (partialC f s_hi c₂) c₂ := by
    have h1 := (hasDerivAt_flux_zero_deriv hf (hSeq ▸ hs_hi) hc₂_01 hS0).sub
      (((hS0.add_const d₁).const_mul v) : HasDerivAt (fun c ↦ v * (S c + d₁)) (v * 0) c₂)
    rw [← hSeq] at h1; exact h1.congr_deriv (by ring)
  obtain ⟨c_r, hc_r_gt, hc_r_pos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((nhds_sign_of_hasDerivAt_pos (g := g) (by dsimp [g]; rw [← hSeq, hf_eq, sub_self])
      hg_der hpc_pos).2)
  have hc_r_gt' : c₂ < c_r := hc_r_gt
  set c_m := (c₂ + min c_r c_big) / 2
  have hc_m_Ioo : c_m ∈ Ioo c₂ c_big := ⟨by dsimp [c_m]; linarith [lt_min hc_r_gt' hc₂_mem.2],
    by dsimp [c_m]; linarith [lt_min hc_r_gt' hc₂_mem.2, min_le_right c_r c_big]⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope S
    (fun x ↦ sSlope sys f a A cMinus cPlus κ v (S x, x)) hc_m_Ioo.1
    (hS_cont.mono fun x hx ↦ ⟨hc₂_mem.1.le.trans hx.1, hx.2.trans hc_m_Ioo.2.le⟩)
    fun x hx ↦ hS_der x ⟨hc₂_mem.1.trans hx.1, hx.2.trans hc_m_Ioo.2⟩
      ⟨hs_hi.1.le.trans (hbar x ⟨hx.1, hx.2.trans hc_m_Ioo.2⟩),
        (hS_lt1 x ⟨hc₂_mem.1.le.trans hx.1.le, (hx.2.trans hc_m_Ioo.2).le⟩).le⟩
  have hξ_big : ξ ∈ Ioo c₂ c_big := ⟨hξ.1, hξ.2.trans hc_m_Ioo.2⟩
  have hξ_Ioo : S ξ ∈ Ioo (0 : ℝ) 1 := ⟨hs_hi.1.trans_le (hbar ξ hξ_big),
    hS_lt1 ξ ⟨(hc₂_mem.1.trans hξ_big.1).le, hξ_big.2.le⟩⟩
  have hξ_neg := (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 hκ hv (Ioo_subset_Icc_self hξ_Ioo)
    (hsub ⟨(hc₂_mem.1.trans hξ_big.1).le, hξ_big.2.le⟩)).mpr (by
      have h := hc_r_pos ⟨hξ.1, by dsimp [c_m] at hξ; linarith [min_le_left c_r c_big, hξ.2]⟩
      dsimp [g] at h; linarith)
  have hnonneg : 0 ≤ (S c_m - S c₂) / (c_m - c₂) := div_nonneg (sub_nonneg.mpr
    (hSeq.symm ▸ hbar c_m hc_m_Ioo)) (sub_pos.mpr hc_m_Ioo.1).le
  linarith

private lemma not_cross_of_lt_sSlope (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ₁ κ₂ v₁ v₂ a₀ b₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ₁ : 0 < κ₁) (hκ_le : κ₁ ≤ κ₂) (hv₁ : 0 < v₁)
    (hv_le : v₁ ≤ v₂) (hne : κ₁ < κ₂ ∨ v₁ < v₂) (hsub : Ioo a₀ b₀ ⊆ Ioo cPlus cMinus)
    (S₁ S₂ : ℝ → ℝ) (hS₁_cont : ContinuousOn S₁ (Icc a₀ b₀))
    (hS₂_cont : ContinuousOn S₂ (Icc a₀ b₀))
    (hS₁_der : ∀ c ∈ Ioo a₀ b₀, HasDerivAt S₁ (sSlope sys f a A cMinus cPlus κ₁ v₁ (S₁ c, c)) c)
    (hS₂_der : ∀ c ∈ Ioo a₀ b₀, S₂ c ∈ Icc (0 : ℝ) 1 →
      HasDerivAt S₂ (sSlope sys f a A cMinus cPlus κ₂ v₂ (S₂ c, c)) c)
    (hS₁_Ioo : ∀ c ∈ Ioo a₀ b₀, S₁ c ∈ Ioo (0 : ℝ) 1)
    (hS₁_pos : ∀ c ∈ Ioo a₀ b₀, 0 < sSlope sys f a A cMinus cPlus κ₁ v₁ (S₁ c, c)) :
    (S₂ b₀ < S₁ b₀ → ∀ c ∈ Ioc a₀ b₀, S₂ c < S₁ c) ∧
    (S₁ a₀ < S₂ a₀ → ∀ c ∈ Ico a₀ b₀, S₁ c < S₂ c) := by
  refine ⟨fun hS_end c hc ↦ ?_, fun hS_start c hc ↦ ?_⟩
  · by_contra hge; push Not at hge
    have hcb : c < b₀ := lt_of_le_of_ne hc.2 fun heq ↦ hS_end.not_ge (heq ▸ hge)
    obtain ⟨x, hx, heq, hgt⟩ := exists_last_crossing_le hcb
      ((hS₁_cont.sub hS₂_cont).mono (Icc_subset_Icc_left hc.1.le)) (sub_nonpos.mpr hge)
      (sub_pos.mpr hS_end)
    have hx_eq : S₁ x = S₂ x := sub_eq_zero.mp heq
    have hx_Ioo : x ∈ Ioo a₀ b₀ := ⟨hc.1.trans_le hx.1, hx.2⟩
    have hle0 : 0 ≤ sSlope sys f a A cMinus cPlus κ₁ v₁ (S₁ x, x) -
        sSlope sys f a A cMinus cPlus κ₂ v₂ (S₂ x, x) := by
      refine ge_of_tendsto ((hS₁_der x hx_Ioo).sub (hS₂_der x hx_Ioo
        (Ioo_subset_Icc_self (hx_eq ▸ hS₁_Ioo x hx_Ioo)))).tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht
      rw [smul_eq_mul]; change 0 ≤ t⁻¹ * ((S₁ - S₂) (x + t) - (S₁ - S₂) x); rw [heq, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le)
        (hgt (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
    have hlt := prop1_E sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁ hv_le hne
      ⟨hS₁_Ioo x hx_Ioo, hsub hx_Ioo⟩ (hS₁_pos x hx_Ioo)
    rw [← hx_eq] at hle0; linarith
  · by_contra hge; push Not at hge
    have hac : a₀ < c := lt_of_le_of_ne hc.1 fun heq ↦ hS_start.not_ge (heq ▸ hge)
    obtain ⟨x, hx, heq, hlt⟩ := exists_first_crossing_ge hac
      ((hS₁_cont.sub hS₂_cont).mono (Icc_subset_Icc_right hc.2.le)) (sub_neg.mpr hS_start)
      (sub_nonneg.mpr hge)
    have hx_eq : S₁ x = S₂ x := sub_eq_zero.mp heq
    have hx_Ioo : x ∈ Ioo a₀ b₀ := ⟨hx.1, hx.2.trans_lt hc.2⟩
    have hge0 : 0 ≤ sSlope sys f a A cMinus cPlus κ₁ v₁ (S₁ x, x) -
        sSlope sys f a A cMinus cPlus κ₂ v₂ (S₂ x, x) := by
      refine ge_of_tendsto ((hS₁_der x hx_Ioo).sub (hS₂_der x hx_Ioo
        (Ioo_subset_Icc_self (hx_eq ▸ hS₁_Ioo x hx_Ioo)))).tendsto_slope_zero_left ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hx.1)] with t ht
      rw [smul_eq_mul]; change 0 ≤ t⁻¹ * ((S₁ - S₂) (x + t) - (S₁ - S₂) x); rw [heq, sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
        (hlt (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
    have hlt_sl := prop1_E sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁ hv_le hne
      ⟨hS₁_Ioo x hx_Ioo, hsub hx_Ioo⟩ (hS₁_pos x hx_Ioo)
    rw [← hx_eq] at hge0; linarith

private lemma strictMonoOn_of_sSlope_pos (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v a₀ b₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hsub : Ioo a₀ b₀ ⊆ Ioo cPlus cMinus) (S : ℝ → ℝ)
    (hS_eq : ∀ c₁ ∈ Ioo cPlus cMinus, ∀ c ∈ Ioo cPlus cMinus,
      S c = orbitS sys hf ha hA cMinus cPlus κ v (S c₁) c₁ c)
    (hS_Icc : ∀ c ∈ Ioo a₀ b₀, S c ∈ Icc (0 : ℝ) 1)
    (hS_pos : ∀ c ∈ Ioo a₀ b₀, 0 < sSlope sys f a A cMinus cPlus κ v (S c, c)) :
    StrictMonoOn S (Ioo a₀ b₀) := by
  intro x hx y hy hxy
  obtain ⟨hS_cont, hS_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ hv
    (hsub hx) (fun _ hc ↦ hsub ⟨hx.1.trans_le hc.1, hc.2.trans_lt hy.2⟩) S (hS_eq x (hsub hx))
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope S
    (fun c ↦ sSlope sys f a A cMinus cPlus κ v (S c, c)) hxy hS_cont fun c hc ↦
    hS_der c hc (hS_Icc c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩)
  have hpos := hS_pos ξ ⟨hx.1.trans hξ.1, hξ.2.trans hy.2⟩
  rw [hξ_eq, lt_div_iff₀ (sub_pos.mpr hxy), zero_mul] at hpos; linarith

public section

/-- Automatic negative `f_c` witness near `c⁺ = 0` for any `s ∈ (0, 1)`. -/
theorem exists_partialC_neg_of_cPlus_eq_zero {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {cMinus s : ℝ} (hcM0 : 0 < cMinus) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ c_neg ∈ Ioo (0 : ℝ) cMinus, partialC f s c_neg < 0 := by
  obtain ⟨cStar, hcStar, hneg, _⟩ := hf.2.2.2.2.2 s hs
  exact ⟨min cStar cMinus / 2, ⟨half_pos (lt_min hcStar.1 hcM0),
    (half_lt_self (lt_min hcStar.1 hcM0)).trans_le (min_le_right _ _)⟩,
    hneg _ ⟨half_pos (lt_min hcStar.1 hcM0),
      (half_lt_self (lt_min hcStar.1 hcM0)).trans_le (min_le_left _ _)⟩⟩

/-- Automatic positive `f_c` witness near `c⁻ = 1` for any `s ∈ (0, 1)`. -/
theorem exists_partialC_pos_of_cMinus_eq_one {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {cPlus s : ℝ} (hcP1 : cPlus < 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ c_pos ∈ Ioo cPlus 1, 0 < partialC f s c_pos := by
  obtain ⟨cStar, hcStar, _, hpos⟩ := hf.2.2.2.2.2 s hs
  exact ⟨(max cStar cPlus + 1) / 2, ⟨by linarith [le_max_right cStar cPlus, max_lt hcStar.2 hcP1],
    by linarith [max_lt hcStar.2 hcP1]⟩,
    hpos _ ⟨by linarith [le_max_left cStar cPlus, hcStar.2], by linarith [max_lt hcStar.2 hcP1]⟩⟩

/-- **Proposition 2 C (Bullet 2, `sStable`)**: near `u⁺₁(v)` (assuming `f_c < 0` at some
`c_neg ∈ (c⁺, c⁻)`), `sStable ... c ∈ (0, sLower f d₁ c v)`, `0 < sSlope ... (sStable ... c, c)`,
and `sStable` is strictly increasing on `(c⁺, c_vic)`. -/
theorem prop2_C_sStable_pos_slope_near_cPlus {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
    (hcP_turn : ∃ c_neg ∈ Ioo cPlus cMinus,
      partialC f (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v) c_neg < 0) :
    ∃ c_vic ∈ Ioo cPlus cMinus,
      (∀ c ∈ Ioo cPlus c_vic,
        sStable sys hf ha hA cMinus cPlus κ v c ∈
          Ioo (0 : ℝ) (sLower f (adsorptionChordSlope a cMinus cPlus) c v) ∧
        0 < sSlope sys f a A cMinus cPlus κ v (sStable sys hf ha hA cMinus cPlus κ v c, c)) ∧
      StrictMonoOn (sStable sys hf ha hA cMinus cPlus κ v) (Ioo cPlus c_vic) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus; set S := sStable sys hf ha hA cMinus cPlus κ v
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (div_pos zero_lt_one (by linarith)) hv1
  have hcP_01 : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  set s₁ := sLower f d₁ cPlus v; have hLP := sLower_spec hf hd1 hcP_01 hv hv_lt.le
  have hs₁_lt_tan : s₁ < sTan f d₁ cPlus := (hLP.2.2.2.2.1 hv_lt).1
  have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hLP.1.1, hs₁_lt_tan.trans (raySlope_unimodal hf hd1 hcP_01).1.2⟩
  obtain ⟨c_neg, hc_neg_om, hpc_neg⟩ := hcP_turn
  have hc_neg_Ioo : c_neg ∈ Ioo (0 : ℝ) 1 := ⟨hcP0.trans_lt hc_neg_om.1, hc_neg_om.2.trans_le hcM1⟩
  have hanti_s₁ := cSlice_strictAntiOn_of_neg hf hs₁_Ioo hcP0 le_rfl hc_neg_Ioo hpc_neg
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.continuousWithinAt_iff.mp
    (((continuousOn_partialS_and_partialC hf).2.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, hc_neg_Ioo⟩).continuousWithinAt hs₁_Ioo) (-partialC f s₁ c_neg / 2)
    (by linarith)
  set s_mid := s₁ + min (r₀ / 2) ((sTan f d₁ cPlus - s₁) / 2)
  have hs_mid_Ioo : s_mid ∈ Ioo s₁ (sTan f d₁ cPlus) :=
    ⟨by linarith [lt_min (half_pos hr₀) (half_pos (sub_pos.mpr hs₁_lt_tan))],
      by linarith [min_le_right (r₀ / 2) ((sTan f d₁ cPlus - s₁) / 2)]⟩
  have hs_mid_01 : s_mid ∈ Ioo (0 : ℝ) 1 :=
    ⟨hs₁_Ioo.1.trans hs_mid_Ioo.1, hs_mid_Ioo.2.trans (raySlope_unimodal hf hd1 hcP_01).1.2⟩
  have hmid_gt : v * (s_mid + d₁) < f (s_mid, cPlus) := by
    have hR := (raySlope_unimodal hf hd1 hcP_01).2.2.2.2.1 ⟨hs₁_Ioo.1.le, hs₁_lt_tan.le⟩
      ⟨hs_mid_01.1.le, hs_mid_Ioo.2.le⟩ hs_mid_Ioo.1
    change raySlope f d₁ s₁ cPlus < raySlope f d₁ s_mid cPlus at hR
    rwa [raySlope_apply, raySlope_apply, hLP.2.1, mul_div_cancel_right₀ _ (by linarith [hs₁_Ioo.1]),
      lt_div_iff₀ (by linarith [hs_mid_01.1])] at hR
  have hle_Icc : 𝓝[>] cPlus ≤ 𝓝[Icc (0 : ℝ) 1] cPlus := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun _ hx ↦
      ⟨hcP0.trans hx.1.le, hx.2.le.trans hcM1⟩))
  obtain ⟨c_vic, hc_vic_gt, hc_vic_prop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((((((continuousOn_vTan hf hd1).continuousWithinAt hcP_01).mono_left hle_Icc).eventually
      (Ioi_mem_nhds hv_lt)).and (((hf.1.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hc ↦
        ⟨Ioo_subset_Icc_self hs_mid_01, hc⟩).continuousWithinAt hcP_01).mono_left
      hle_Icc |>.eventually (Ioi_mem_nhds hmid_gt))).and (Ioo_mem_nhdsGT hc_neg_om.1))
  have hc_vic_le : c_vic ≤ c_neg := not_lt.mp fun hlt ↦ (hc_vic_prop ⟨hc_neg_om.1, hlt⟩).2.2.ne rfl
  have hc_vic_om : c_vic ∈ Ioo cPlus cMinus := ⟨hc_vic_gt, hc_vic_le.trans_lt hc_neg_om.2⟩
  have hprop : ∀ c₂ ∈ Ioo cPlus c_vic,
      S c₂ ∈ Ioo (0 : ℝ) (sLower f d₁ c₂ v) ∧ 0 < sSlope sys f a A cMinus cPlus κ v (S c₂, c₂) := by
    intro c₂ hc₂; have hc₂_om : c₂ ∈ Ioo cPlus cMinus := ⟨hc₂.1, hc₂.2.trans hc_vic_om.2⟩
    have hc₂_01 : c₂ ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc₂.1.le, hc₂_om.2.le.trans hcM1⟩
    obtain ⟨⟨hv_lt_c₂, hf_mid_c₂⟩, ⟨_, hc₂_lt_neg⟩⟩ := hc_vic_prop hc₂
    have hR1 : raySlope f d₁ s₁ c₂ < v := by
      rw [raySlope_apply, div_lt_iff₀ (by linarith [hs₁_Ioo.1]), ← hLP.2.1]
      exact hanti_s₁ (left_mem_Icc.mpr hc_neg_om.1.le) ⟨hc₂.1.le, hc₂_lt_neg.le⟩ hc₂.1
    have hR_mid : v < raySlope f d₁ s_mid c₂ := by
      rw [raySlope_apply, lt_div_iff₀ (by linarith [hs_mid_01.1])]; exact hf_mid_c₂
    set s_low := sLower f d₁ c₂ v
    have hs_low_bet := sLower_between_of_raySlope hf hd1 hc₂_01 hv hv_lt_c₂ hs₁_Ioo hs_mid_01
      hs_mid_Ioo.1 hR1 hR_mid
    have hs_low_Ioo : s_low ∈ Ioo (0 : ℝ) 1 :=
      ⟨hs₁_Ioo.1.trans hs_low_bet.1, hs_low_bet.2.trans hs_mid_01.2⟩
    have hpc_low_neg : partialC f s_low c_neg < 0 := by
      have hdist : dist s_low s₁ < r₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_low_bet.1)]
        linarith [hs_low_bet.2, min_le_left (r₀ / 2) ((sTan f d₁ cPlus - s₁) / 2)]
      have hb := hr₀_ball hs_low_Ioo hdist; rw [Real.dist_eq, abs_lt] at hb
      dsimp only [Function.comp_def, id_eq] at hb; linarith [hb.2]
    have hanti_low := cSlice_strictAntiOn_of_neg hf hs_low_Ioo hcP0 le_rfl hc_neg_Ioo hpc_low_neg
    have hL₂ := sLower_spec hf hd1 hc₂_01 hv hv_lt_c₂.le
    obtain ⟨c_tiny, hS_tiny_lt, hc_tiny_Ioo⟩ :=
      (((tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt).eventually
        (Iio_mem_nhds hs_low_bet.1)).and (Ioo_mem_nhdsGT hc₂.1)).exists
    set c_hi₂ := (c₂ + cMinus) / 2
    have hc₂_lt_hi₂ : c₂ < c_hi₂ := by dsimp [c_hi₂]; linarith [hc₂_om.2]
    have hsub_om : Icc c_tiny c_hi₂ ⊆ Ioo cPlus cMinus := fun _ hc ↦
      ⟨hc_tiny_Ioo.1.trans_le hc.1, hc.2.trans_lt (by dsimp [c_hi₂]; linarith [hc₂_om.2])⟩
    obtain ⟨hS_cont, hS_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ hv hc₂_om
      hsub_om S fun c hc ↦ (sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt hc₂_om hc).symm
    have hbar_hi : ∀ c_hi ∈ Ioo c_tiny c₂, S c_hi ≤ s_low := fun c_hi hc_hi ↦
      barrier_lower_Ioc sys hs_low_Ioo hc_hi.1 (fun x hx ↦ (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1
        hκ hv (Ioo_subset_Icc_self hs_low_Ioo) (hsub_om ⟨hx.1.le, hx.2.trans (hc_hi.2.trans
          hc₂_lt_hi₂).le⟩)).mpr (hL₂.2.1 ▸ hanti_low
            ⟨(hsub_om ⟨hx.1.le, hx.2.trans (hc_hi.2.trans hc₂_lt_hi₂).le⟩).1.le,
              (hx.2.trans_lt hc_hi.2).le.trans hc₂_lt_neg.le⟩
            ⟨hc₂.1.le, hc₂_lt_neg.le⟩ (hx.2.trans_lt hc_hi.2))) S
        (hS_cont.mono (Icc_subset_Icc_right (hc_hi.2.trans hc₂_lt_hi₂).le))
        (fun x hx ↦ hS_der x ⟨hx.1, hx.2.trans (hc_hi.2.trans hc₂_lt_hi₂)⟩) hS_tiny_lt
    have hc₂_mem : c₂ ∈ Ioo c_tiny c_hi₂ := ⟨hc_tiny_Ioo.2, hc₂_lt_hi₂⟩
    have hS_le : S c₂ ≤ s_low := le_of_tendsto ((hS_cont.continuousWithinAt
      (Ioo_subset_Icc_self hc₂_mem)).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Eventually.mono (Ioo_mem_nhdsLT hc_tiny_Ioo.2) fun _ hx ↦
          ⟨hx.1.le, hx.2.le.trans hc₂_mem.2.le⟩))))
      (Eventually.mono (Ioo_mem_nhdsLT hc_tiny_Ioo.2) fun x hx ↦ hbar_hi x hx)
    obtain ⟨cₛ, _, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 s_low hs_low_Ioo
    have hc₂_neg : partialC f s_low c₂ < 0 := hcₛ_neg c₂ ⟨hcP0.trans_lt hc₂.1, hc₂_lt_neg.trans_le
      (not_lt.mp fun hgt ↦ (hcₛ_pos c_neg ⟨hgt, hc_neg_Ioo.2⟩).not_gt hpc_low_neg)⟩
    have hS_lt := strict_lt_of_barrier_le_left sys hf ha hA hcP0 hcPM hcM1 hκ hv hs_low_Ioo
      ⟨hcP0.trans_lt hc₂.1, hc₂_om.2.trans_le hcM1⟩ hc₂_mem hsub_om hL₂.2.1 hc₂_neg S
      (fun c hc ↦ sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt c (hsub_om hc))
      hS_cont hS_der hbar_hi hS_le
    have hS_pos := sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt c₂ hc₂_om
    exact ⟨⟨hS_pos, hS_lt⟩, (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv
      ⟨hS_pos.le, hS_lt.le.trans hs_low_Ioo.2.le⟩ hc₂_om).mpr
        (hL₂.2.2.2.1 (S c₂) ⟨hS_pos.le, hS_lt⟩)⟩
  refine ⟨c_vic, hc_vic_om, hprop, strictMonoOn_of_sSlope_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv
    (fun _ hc ↦ ⟨hc.1, hc.2.trans hc_vic_om.2⟩) S
    (fun c₁ hc₁ c hc ↦ (sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt hc₁ hc).symm)
    (fun c hc ↦ by
      have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc.1.le, (hc.2.trans hc_vic_om.2).le.trans hcM1⟩
      have hlow_lt1 : sLower f d₁ c v < 1 := (sLower_spec hf hd1 hc01 hv
        (hc_vic_prop hc).1.1.le).1.2.trans_lt (raySlope_unimodal hf hd1 hc01).1.2
      exact ⟨(hprop c hc).1.1.le, ((hprop c hc).1.2.trans hlow_lt1).le⟩)
    (fun c hc ↦ (hprop c hc).2)⟩

/-- **Proposition 2 C (Bullet 2, `sUnstable`)**: near `u⁻₂(v)` (assuming `0 < f_c` at some
`c_pos ∈ (c⁺, c⁻)`), `sUnstable ... c ∈ (sUpper f d₁ c v, 1)`, `0 < sSlope ...` at
`(sUnstable ... c, c)`, and `sUnstable` is strictly increasing on `(c_vic, c⁻)`. -/
theorem prop2_C_sUnstable_pos_slope_near_cMinus {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)
    (hcM_turn : ∃ c_pos ∈ Ioo cPlus cMinus,
      0 < partialC f (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v) c_pos) :
    ∃ c_vic ∈ Ioo cPlus cMinus,
      (∀ c ∈ Ioo c_vic cMinus,
        sUnstable sys hf ha hA cMinus cPlus κ v c ∈
          Ioo (sUpper f (adsorptionChordSlope a cMinus cPlus) c v) 1 ∧
        0 < sSlope sys f a A cMinus cPlus κ v (sUnstable sys hf ha hA cMinus cPlus κ v c, c)) ∧
      StrictMonoOn (sUnstable sys hf ha hA cMinus cPlus κ v) (Ioo c_vic cMinus) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus; set S := sUnstable sys hf ha hA cMinus cPlus κ v
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_trans (div_pos zero_lt_one (by linarith)) hv1
  have hcM_01 : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  set s₂ := sUpper f d₁ cMinus v; have hUM := sUpper_spec hf hd1 hcM_01 hv1.le hv_lt.le
  have hs₂_gt_tan : sTan f d₁ cMinus < s₂ := (hUM.2.2.2.2.2.1 hv_lt).1
  have hs₂_Ioo : s₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨(raySlope_unimodal hf hd1 hcM_01).1.1.trans hs₂_gt_tan, hUM.2.2.2.2.1 hv1⟩
  obtain ⟨c_pos, hc_pos_om, hpc_pos⟩ := hcM_turn
  have hc_pos_Ioo : c_pos ∈ Ioo (0 : ℝ) 1 := ⟨hcP0.trans_lt hc_pos_om.1, hc_pos_om.2.trans_le hcM1⟩
  have hmono_s₂ := cSlice_strictMonoOn_of_pos hf hs₂_Ioo le_rfl hcM1 hc_pos_Ioo hpc_pos
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.continuousWithinAt_iff.mp
    (((continuousOn_partialS_and_partialC hf).2.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, hc_pos_Ioo⟩).continuousWithinAt hs₂_Ioo) (partialC f s₂ c_pos / 2)
    (half_pos hpc_pos)
  set s_mid := s₂ - min (r₀ / 2) ((s₂ - sTan f d₁ cMinus) / 2)
  have hs_mid_Ioo : s_mid ∈ Ioo (sTan f d₁ cMinus) s₂ :=
    ⟨by linarith [min_le_right (r₀ / 2) ((s₂ - sTan f d₁ cMinus) / 2)],
      by linarith [lt_min (half_pos hr₀) (half_pos (sub_pos.mpr hs₂_gt_tan))]⟩
  have hs_mid_01 : s_mid ∈ Ioo (0 : ℝ) 1 :=
    ⟨(raySlope_unimodal hf hd1 hcM_01).1.1.trans hs_mid_Ioo.1, hs_mid_Ioo.2.trans hs₂_Ioo.2⟩
  have hmid_gt : v * (s_mid + d₁) < f (s_mid, cMinus) := by
    have hR := (raySlope_unimodal hf hd1 hcM_01).2.2.2.2.2.1 ⟨hs_mid_Ioo.1.le, hs_mid_01.2.le⟩
      ⟨hs₂_gt_tan.le, hs₂_Ioo.2.le⟩ hs_mid_Ioo.2
    change raySlope f d₁ s₂ cMinus < raySlope f d₁ s_mid cMinus at hR
    rwa [raySlope_apply, raySlope_apply, hUM.2.1, mul_div_cancel_right₀ _ (by linarith [hs₂_Ioo.1]),
      lt_div_iff₀ (by linarith [hs_mid_01.1])] at hR
  have hle_Icc : 𝓝[<] cMinus ≤ 𝓝[Icc (0 : ℝ) 1] cMinus := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun _ hx ↦
      ⟨hcP0.trans hx.1.le, hx.2.le.trans hcM1⟩))
  obtain ⟨c_vic, hc_vic_lt, hc_vic_prop⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((((((continuousOn_vTan hf hd1).continuousWithinAt hcM_01).mono_left hle_Icc).eventually
      (Ioi_mem_nhds hv_lt)).and (((hf.1.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hc ↦
        ⟨Ioo_subset_Icc_self hs_mid_01, hc⟩).continuousWithinAt hcM_01).mono_left
      hle_Icc |>.eventually (Ioi_mem_nhds hmid_gt))).and (Ioo_mem_nhdsLT hc_pos_om.2))
  have hc_pos_le : c_pos ≤ c_vic := not_lt.mp fun hlt ↦ (hc_vic_prop ⟨hlt, hc_pos_om.2⟩).2.1.ne rfl
  have hc_vic_om : c_vic ∈ Ioo cPlus cMinus := ⟨hc_pos_om.1.trans_le hc_pos_le, hc_vic_lt⟩
  have hprop : ∀ c₂ ∈ Ioo c_vic cMinus,
      S c₂ ∈ Ioo (sUpper f d₁ c₂ v) 1 ∧ 0 < sSlope sys f a A cMinus cPlus κ v (S c₂, c₂) := by
    intro c₂ hc₂; have hc₂_om : c₂ ∈ Ioo cPlus cMinus := ⟨hc_vic_om.1.trans hc₂.1, hc₂.2⟩
    have hc₂_01 : c₂ ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc₂_om.1.le, hc₂.2.le.trans hcM1⟩
    obtain ⟨⟨hv_lt_c₂, hf_mid_c₂⟩, ⟨hc_pos_lt_c₂, _⟩⟩ := hc_vic_prop hc₂
    have hR2 : raySlope f d₁ s₂ c₂ < v := by
      rw [raySlope_apply, div_lt_iff₀ (by linarith [hs₂_Ioo.1]), ← hUM.2.1]
      exact hmono_s₂ ⟨hc_pos_lt_c₂.le, hc₂.2.le⟩ (right_mem_Icc.mpr hc_pos_om.2.le) hc₂.2
    have hR_mid : v < raySlope f d₁ s_mid c₂ := by
      rw [raySlope_apply, lt_div_iff₀ (by linarith [hs_mid_01.1])]; exact hf_mid_c₂
    set s_hi := sUpper f d₁ c₂ v
    have hs_hi_bet := sUpper_between_of_raySlope hf hd1 hc₂_01 hv1.le hv_lt_c₂ hs_mid_01 hs₂_Ioo
      hs_mid_Ioo.2 hR_mid hR2
    have hs_hi_Ioo : s_hi ∈ Ioo (0 : ℝ) 1 :=
      ⟨hs_mid_01.1.trans hs_hi_bet.1, hs_hi_bet.2.trans hs₂_Ioo.2⟩
    have hpc_hi_pos : 0 < partialC f s_hi c_pos := by
      have hdist : dist s_hi s₂ < r₀ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs_hi_bet.2)]
        linarith [hs_hi_bet.1, min_le_left (r₀ / 2) ((s₂ - sTan f d₁ cMinus) / 2)]
      have hb := hr₀_ball hs_hi_Ioo hdist; rw [Real.dist_eq, abs_lt] at hb
      dsimp only [Function.comp_def, id_eq] at hb; linarith [hb.1]
    have hmono_hi := cSlice_strictMonoOn_of_pos hf hs_hi_Ioo le_rfl hcM1 hc_pos_Ioo hpc_hi_pos
    have hU₂ := sUpper_spec hf hd1 hc₂_01 hv1.le hv_lt_c₂.le
    obtain ⟨c_big, hS_big_gt, hc_big_Ioo⟩ :=
      (((tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt).eventually
        (Ioi_mem_nhds hs_hi_bet.2)).and (Ioo_mem_nhdsLT hc₂.2)).exists
    set c_lo₂ := (cPlus + c₂) / 2
    have hlo₂_lt_c₂ : c_lo₂ < c₂ := by dsimp [c_lo₂]; linarith [hc₂_om.1]
    have hlo₂_gt_cP : cPlus < c_lo₂ := by dsimp [c_lo₂]; linarith [hc₂_om.1]
    have hsub_om : Icc c_lo₂ c_big ⊆ Ioo cPlus cMinus := fun _ hc ↦
      ⟨hlo₂_gt_cP.trans_le hc.1, hc.2.trans_lt hc_big_Ioo.2⟩
    obtain ⟨hS_cont, hS_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ hv hc₂_om
      hsub_om S fun c hc ↦
        (sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₂_om hc).symm
    have hbar_lo : ∀ c_lo ∈ Ioo c₂ c_big, s_hi ≤ S c_lo := fun c_lo hc_lo ↦
      barrier_upper_Ico sys hs_hi_Ioo hc_lo.2 (fun x hx ↦ (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1
        hκ hv (Ioo_subset_Icc_self hs_hi_Ioo) (hsub_om ⟨(hlo₂_lt_c₂.trans hc_lo.1).le.trans
          hx.1, hx.2.le⟩)).mpr (hU₂.2.1 ▸ hmono_hi ⟨hc_pos_lt_c₂.le, hc₂.2.le⟩
          ⟨hc_pos_lt_c₂.le.trans (hc_lo.1.trans_le hx.1).le, (hx.2.trans hc_big_Ioo.2).le⟩
          (hc_lo.1.trans_le hx.1))) S
        (hS_cont.mono (Icc_subset_Icc_left (hlo₂_lt_c₂.trans hc_lo.1).le))
        (fun x hx ↦ hS_der x ⟨(hlo₂_lt_c₂.trans hc_lo.1).trans hx.1, hx.2⟩) hS_big_gt
    have hc₂_mem : c₂ ∈ Ioo c_lo₂ c_big := ⟨hlo₂_lt_c₂, hc_big_Ioo.1⟩
    have hS_ge : s_hi ≤ S c₂ := ge_of_tendsto ((hS_cont.continuousWithinAt
      (Ioo_subset_Icc_self hc₂_mem)).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Eventually.mono (Ioo_mem_nhdsGT hc_big_Ioo.1) fun _ hx ↦
          ⟨hc₂_mem.1.le.trans hx.1.le, hx.2.le⟩))))
      (Eventually.mono (Ioo_mem_nhdsGT hc_big_Ioo.1) fun x hx ↦ hbar_lo x hx)
    obtain ⟨cₛ, _, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 s_hi hs_hi_Ioo
    have hc₂_pos : 0 < partialC f s_hi c₂ := hcₛ_pos c₂ ⟨(not_lt.mp fun hlt ↦
      (hcₛ_neg c_pos ⟨hc_pos_Ioo.1, hlt⟩).not_gt hpc_hi_pos).trans_lt hc_pos_lt_c₂,
      hc₂_om.2.trans_le hcM1⟩
    have hS_gt := strict_gt_of_barrier_ge_right sys hf ha hA hcP0 hcPM hcM1 hκ hv hs_hi_Ioo
      ⟨hcP0.trans_lt hc₂_om.1, hc₂.2.trans_le hcM1⟩ hc₂_mem hsub_om hU₂.2.1 hc₂_pos S
      (fun c hc ↦ sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt c (hsub_om hc))
      hS_cont hS_der hbar_lo hS_ge
    have hS_lt1 := sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt c₂ hc₂_om
    exact ⟨⟨hS_gt, hS_lt1⟩, (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv
      ⟨hs_hi_Ioo.1.le.trans hS_gt.le, hS_lt1.le⟩ hc₂_om).mpr
        (hU₂.2.2.2.1 (S c₂) ⟨hS_gt, hS_lt1.le⟩)⟩
  refine ⟨c_vic, hc_vic_om, hprop, strictMonoOn_of_sSlope_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv
    (fun _ hc ↦ ⟨hc_vic_om.1.trans hc.1, hc.2⟩) S
    (fun c₁ hc₁ c hc ↦ (sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₁ hc).symm)
    (fun c hc ↦ by
      have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans (hc_vic_om.1.trans hc.1).le, hc.2.le.trans hcM1⟩
      have hU_gt0 : 0 < sUpper f d₁ c v := (raySlope_unimodal hf hd1 hc01).1.1.trans_le
        (sUpper_spec hf hd1 hc01 hv1.le (hc_vic_prop hc).1.1.le).1.1
      exact ⟨(hU_gt0.trans (hprop c hc).1.1).le, (hprop c hc).1.2.le⟩)
    (fun c hc ↦ (hprop c hc).2)⟩

/-- **Proposition 2 C (Bullet 3, `sStable`)**: near `(u⁺₁(v₁), c⁺)` (assuming `f_c < 0` at some
`c_neg ∈ (c⁺, c⁻)`), `sStable` strictly increases when either `κ` or `v` strictly increases. -/
theorem prop2_C_sStable_strictMono_param {cPlus cMinus κ₁ κ₂ v₁ v₂ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ₁ : 0 < κ₁) (hκ_le : κ₁ ≤ κ₂)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v₁) (hv_le : v₁ ≤ v₂)
    (hv_lt : v₂ < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) (hne : κ₁ < κ₂ ∨ v₁ < v₂)
    (hcP_turn : ∃ c_neg ∈ Ioo cPlus cMinus,
      partialC f (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v₁) c_neg < 0) :
    ∃ c_vic ∈ Ioo cPlus cMinus, ∀ c ∈ Ioo cPlus c_vic,
      sStable sys hf ha hA cMinus cPlus κ₁ v₁ c <
        sStable sys hf ha hA cMinus cPlus κ₂ v₂ c := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set S₁ := sStable sys hf ha hA cMinus cPlus κ₁ v₁
  set S₂ := sStable sys hf ha hA cMinus cPlus κ₂ v₂
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv₁ : 0 < v₁ := lt_of_lt_of_le (div_pos zero_lt_one (by linarith)) hv1
  have hv₂ := hv₁.trans_le hv_le; have hκ₂ := hκ₁.trans_le hκ_le
  have hv₁_lt : v₁ < vTan f d₁ cPlus := hv_le.trans_lt hv_lt
  obtain ⟨c_vic0, hc_vic0, hprop, _⟩ :=
    prop2_C_sStable_pos_slope_near_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv1 hv₁_lt hcP_turn
  have hle_Icc : 𝓝[>] cPlus ≤ 𝓝[Icc (0 : ℝ) 1] cPlus := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun _ hx ↦
      ⟨hcP0.trans hx.1.le, hx.2.le.trans hcM1⟩))
  obtain ⟨c_v, hc_v_gt, hc_v_prop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((((continuousOn_vTan hf hd1).continuousWithinAt ⟨hcP0, hcPM.le.trans hcM1⟩).mono_left
      hle_Icc).eventually (Ioi_mem_nhds hv₁_lt) |>.and (Ioo_mem_nhdsGT hc_vic0.1))
  set c_vic := min c_v c_vic0
  have hc_vic : c_vic ∈ Ioo cPlus cMinus :=
    ⟨lt_min hc_v_gt hc_vic0.1, (min_le_right _ _).trans_lt hc_vic0.2⟩
  have hS_lt1 : ∀ c ∈ Ioo cPlus c_vic, S₁ c < 1 := fun c hc ↦ by
    have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc.1.le, (hc.2.trans hc_vic.2).le.trans hcM1⟩
    have hc_0 : c ∈ Ioo cPlus c_vic0 := ⟨hc.1, hc.2.trans_le (min_le_right _ _)⟩
    have hL := sLower_spec hf hd1 hc01 hv₁ (hc_v_prop ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩).1.le
    exact ((hprop c hc_0).1.2.trans_le hL.1.2).le.trans_lt (raySlope_unimodal hf hd1 hc01).1.2
  have hsl_pos : ∀ c ∈ Ioo cPlus c_vic, ∀ s ∈ Ioo (0 : ℝ) (S₁ c),
      0 < sSlope sys f a A cMinus cPlus κ₁ v₁ (s, c) := fun c hc s hs ↦ by
    have hc_0 : c ∈ Ioo cPlus c_vic0 := ⟨hc.1, hc.2.trans_le (min_le_right _ _)⟩
    have hcom : c ∈ Ioo cPlus cMinus := ⟨hc.1, hc.2.trans hc_vic.2⟩
    have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc.1.le, hcom.2.le.trans hcM1⟩
    have hlt_tan : S₁ c ≤ sTan f d₁ c := (hprop c hc_0).1.2.le.trans
      (sLower_spec hf hd1 hc01 hv₁ (hc_v_prop ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩).1.le).1.2
    have hR := (raySlope_unimodal hf hd1 hc01).2.2.2.2.1 ⟨hs.1.le, hs.2.le.trans hlt_tan⟩
      ⟨(hprop c hc_0).1.1.le, hlt_tan⟩ hs.2
    have hRS₁ := (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ₁ hv₁
      ⟨(hprop c hc_0).1.1.le, (hS_lt1 c hc).le⟩ hcom).mp (hprop c hc_0).2
    have hRS₁' : raySlope f d₁ (S₁ c) c < v₁ := by
      change f (S₁ c, c) < v₁ * (S₁ c + d₁) at hRS₁
      rw [raySlope_apply, div_lt_iff₀ (by linarith [(hprop c hc_0).1.1])]; exact hRS₁
    refine (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ₁ hv₁
      ⟨hs.1.le, (hs.2.trans (hS_lt1 c hc)).le⟩ hcom).mpr ?_
    have hlt := hR.trans hRS₁'
    change raySlope f d₁ s c < v₁ at hlt
    rw [raySlope_apply, div_lt_iff₀ (by linarith [hs.1])] at hlt; exact hlt
  have hle : ∀ c₀ ∈ Ioo cPlus c_vic, S₁ c₀ ≤ S₂ c₀ := fun c₀ hc₀ ↦ by
    have hc₀_0 : c₀ ∈ Ioo cPlus c_vic0 := ⟨hc₀.1, hc₀.2.trans_le (min_le_right _ _)⟩
    have hc₀_om : c₀ ∈ Ioo cPlus cMinus := ⟨hc₀.1, hc₀.2.trans hc_vic.2⟩
    by_contra hlt; push Not at hlt
    let θ := (S₂ c₀ + S₁ c₀) / 2
    have hθ : θ ∈ Ioo (0 : ℝ) (S₁ c₀) := ⟨half_pos (add_pos (sStable_pos sys hf ha hA hcP0 hcPM
      hcM1 hκ₂ hv₂ hv_lt c₀ hc₀_om) (hprop c₀ hc₀_0).1.1), by dsimp [θ]; linarith⟩
    have hθ_01 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, (hθ.2.trans (hS_lt1 c₀ hc₀)).le⟩
    obtain ⟨c_hit, hc_hit, hU₁_hit, hU₁_Ioo⟩ := (sStable_threshold_dichotomy sys hf ha hA hcP0 hcPM
      hcM1 hκ₁ hv1 hv₁_lt hc₀_om).1 θ ⟨hθ.1, lt_min (hθ.2.trans (hS_lt1 c₀ hc₀)) hθ.2⟩
    have hc_hit_om : c_hit ∈ Ioo cPlus cMinus := ⟨hc_hit.1, hc_hit.2.trans hc₀_om.2⟩
    let U₁ := orbitS sys hf ha hA cMinus cPlus κ₁ v₁ θ c₀
    let U₂ := orbitS sys hf ha hA cMinus cPlus κ₂ v₂ θ c₀
    have hsub : Icc c_hit c₀ ⊆ Ioo cPlus cMinus :=
      fun _ hc ↦ ⟨hc_hit.1.trans_le hc.1, hc.2.trans_lt hc₀_om.2⟩
    have hU₁_0 : U₁ c₀ = θ := orbitS_self sys hf ha hA hcP0 hcM1 κ₁ v₁ θ hc₀_om
    have hU₂_0 : U₂ c₀ = θ := orbitS_self sys hf ha hA hcP0 hcM1 κ₂ v₂ θ hc₀_om
    obtain ⟨hU₁_cont, hU₁_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁ hc₀_om
      hsub U₁ fun _ _ ↦ by
        dsimp only [U₁]; rw [orbitS_self sys hf ha hA hcP0 hcM1 κ₁ v₁ θ hc₀_om]
    obtain ⟨hU₂_cont, hU₂_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ hc₀_om
      hsub U₂ fun _ _ ↦ by
        dsimp only [U₂]; rw [orbitS_self sys hf ha hA hcP0 hcM1 κ₂ v₂ θ hc₀_om]
    have hder₁ : HasDerivAt U₁ (sSlope sys f a A cMinus cPlus κ₁ v₁ (θ, c₀)) c₀ := by
      have h := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁ θ hc₀_om hc₀_om
        (by change U₁ c₀ ∈ _; rwa [hU₁_0])
      change HasDerivAt U₁ (sSlope sys f a A cMinus cPlus κ₁ v₁ (U₁ c₀, c₀)) c₀ at h
      rwa [hU₁_0] at h
    have hder₂ : HasDerivAt U₂ (sSlope sys f a A cMinus cPlus κ₂ v₂ (θ, c₀)) c₀ := by
      have h := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ θ hc₀_om hc₀_om
        (by change U₂ c₀ ∈ _; rwa [hU₂_0])
      change HasDerivAt U₂ (sSlope sys f a A cMinus cPlus κ₂ v₂ (U₂ c₀, c₀)) c₀ at h
      rwa [hU₂_0] at h
    have hsl_lt := prop1_E sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁ hv_le hne
      ⟨⟨hθ.1, hθ.2.trans (hS_lt1 c₀ hc₀)⟩, hc₀_om⟩ (hsl_pos c₀ hc₀ θ hθ)
    obtain ⟨c_r, hc_r_lt, hc_r_Ioo⟩ := ((nhds_sign_of_hasDerivAt_pos (g := fun c ↦ U₂ c - U₁ c)
      (by simp [hU₁_0, hU₂_0]) (hder₂.sub hder₁) (sub_pos.mpr hsl_lt)).1.and
      (Ioo_mem_nhdsLT hc_hit.2)).exists
    have hU₁_lt_S₁ : ∀ c ∈ Ioo c_hit c_r, U₁ c ∈ Ioo (0 : ℝ) (S₁ c) := fun c hc ↦ by
      have h := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ₁ v₁ hθ.2 c₀ c
      rw [sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁ hv₁_lt hc₀_om
        (hsub ⟨hc.1.le, (hc.2.trans hc_r_Ioo.2).le⟩)] at h
      exact ⟨(hU₁_Ioo c ⟨hc.1, (hc.2.trans hc_r_Ioo.2).le⟩).1, h⟩
    have hno := (not_cross_of_lt_sSlope sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁ hv_le hne
      (fun _ hc ↦ hsub ⟨hc.1.le, hc.2.le.trans hc_r_Ioo.2.le⟩) U₁ U₂
      (hU₁_cont.mono (Icc_subset_Icc_right hc_r_Ioo.2.le))
      (hU₂_cont.mono (Icc_subset_Icc_right hc_r_Ioo.2.le))
      (fun c hc ↦ hU₁_der c ⟨hc.1, hc.2.trans hc_r_Ioo.2⟩
        (Ioo_subset_Icc_self (hU₁_Ioo c ⟨hc.1, (hc.2.trans hc_r_Ioo.2).le⟩)))
      (fun c hc hmem ↦ hU₂_der c ⟨hc.1, hc.2.trans hc_r_Ioo.2⟩ hmem)
      (fun c hc ↦ hU₁_Ioo c ⟨hc.1, (hc.2.trans hc_r_Ioo.2).le⟩)
      (fun c hc ↦ hsl_pos c ⟨hc_hit.1.trans hc.1, (hc.2.trans hc_r_Ioo.2).trans hc₀.2⟩
        (U₁ c) (hU₁_lt_S₁ c hc))).1 (sub_neg.mp hc_r_lt)
    have hU₂_hit : U₂ c_hit ≤ U₁ c_hit := le_of_tendsto_of_tendsto
      ((hU₂_cont.continuousWithinAt ⟨le_rfl, hc_hit.2.le⟩).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsGT hc_r_Ioo.1)
          fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hc_r_Ioo.2.le⟩))))
      ((hU₁_cont.continuousWithinAt ⟨le_rfl, hc_hit.2.le⟩).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsGT hc_r_Ioo.1)
          fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hc_r_Ioo.2.le⟩))))
      (Eventually.mono (Ioo_mem_nhdsGT hc_r_Ioo.1) fun c hc ↦ (hno c ⟨hc.1, hc.2.le⟩).le)
    have hlt_hit : U₂ c_hit < S₂ c_hit := hU₂_hit.trans_lt (by
      change U₁ c_hit < _; rw [show U₁ c_hit = 0 from hU₁_hit]
      exact sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ hv_lt c_hit hc_hit_om)
    have hord := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ₂ v₂ hlt_hit c_hit c₀
    change orbitS sys hf ha hA cMinus cPlus κ₂ v₂
      (orbitS sys hf ha hA cMinus cPlus κ₂ v₂ θ c₀ c_hit) c_hit c₀ < _ at hord
    rw [orbitS_semigroup sys hf ha hA hcP0 hcM1 hκ₂ hv₂ θ hc₀_om hc_hit_om hc₀_om,
      orbitS_self sys hf ha hA hcP0 hcM1 κ₂ v₂ θ hc₀_om,
      sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ hv_lt hc_hit_om hc₀_om] at hord
    exact (hord.trans (by dsimp [θ]; linarith)).false
  refine ⟨c_vic, hc_vic, fun c₀ hc₀ ↦ lt_of_le_of_ne (hle c₀ hc₀) fun heq ↦ ?_⟩
  have hc₀_0 : c₀ ∈ Ioo cPlus c_vic0 := ⟨hc₀.1, hc₀.2.trans_le (min_le_right _ _)⟩
  have hc₀_om : c₀ ∈ Ioo cPlus cMinus := ⟨hc₀.1, hc₀.2.trans hc_vic.2⟩
  set c_l := (cPlus + c₀) / 2; set c_r := (c₀ + cMinus) / 2
  have hc_l_lt : c_l < c₀ := by dsimp [c_l]; linarith [hc₀.1]
  have hc_r_gt : c₀ < c_r := by dsimp [c_r]; linarith [hc₀_om.2]
  have hc_l_gt : cPlus < c_l := by dsimp [c_l]; linarith [hc₀.1]
  have hc_r_lt : c_r < cMinus := by dsimp [c_r]; linarith [hc₀_om.2]
  have hsub : Icc c_l c_r ⊆ Ioo cPlus cMinus :=
    fun _ hc ↦ ⟨hc_l_gt.trans_le hc.1, hc.2.trans_lt hc_r_lt⟩
  have hS₁_01 : S₁ c₀ ∈ Icc (0 : ℝ) 1 := ⟨(hprop c₀ hc₀_0).1.1.le, (hS_lt1 c₀ hc₀).le⟩
  have hder₁ := (graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁ hc₀_om hsub S₁
    fun c hc ↦ (sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁ hv₁_lt hc₀_om hc).symm).2
    c₀ ⟨hc_l_lt, hc_r_gt⟩ hS₁_01
  have hder₂ := (graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ hc₀_om hsub S₂
    fun c hc ↦ (sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ hv_lt hc₀_om hc).symm).2
    c₀ ⟨hc_l_lt, hc_r_gt⟩ (heq ▸ hS₁_01)
  have hsl_lt := prop1_E sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁ hv_le hne
    ⟨⟨(hprop c₀ hc₀_0).1.1, hS_lt1 c₀ hc₀⟩, hc₀_om⟩ (hprop c₀ hc₀_0).2
  obtain ⟨c_neg, hneg, hc_neg_Ioo⟩ := ((nhds_sign_of_hasDerivAt_pos (g := fun c ↦ S₂ c - S₁ c)
    (sub_eq_zero.mpr heq.symm) (hder₂.sub hder₁)
    (by rw [← heq]; exact sub_pos.mpr hsl_lt)).1.and (Ioo_mem_nhdsLT hc₀.1)).exists
  exact (hle c_neg ⟨hc_neg_Ioo.1, hc_neg_Ioo.2.trans hc₀.2⟩).not_gt (sub_neg.mp hneg)
/-- **Proposition 2 C (Bullet 3, `sUnstable`)**: near `(u⁻₂(v₁), c⁻)` (assuming `0 < f_c` at some
`c_pos ∈ (c⁺, c⁻)`), `sUnstable` strictly decreases when either `κ` or `v` strictly increases. -/
theorem prop2_C_sUnstable_strictAnti_param {cPlus cMinus κ₁ κ₂ v₁ v₂ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ₁ : 0 < κ₁) (hκ_le : κ₁ ≤ κ₂)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v₁) (hv_le : v₁ ≤ v₂)
    (hv_lt : v₂ < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus) (hne : κ₁ < κ₂ ∨ v₁ < v₂)
    (hcM_turn : ∃ c_pos ∈ Ioo cPlus cMinus,
      0 < partialC f (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v₁) c_pos) :
    ∃ c_vic ∈ Ioo cPlus cMinus, ∀ c ∈ Ioo c_vic cMinus,
      sUnstable sys hf ha hA cMinus cPlus κ₂ v₂ c <
        sUnstable sys hf ha hA cMinus cPlus κ₁ v₁ c := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set S₁ := sUnstable sys hf ha hA cMinus cPlus κ₁ v₁
  set S₂ := sUnstable sys hf ha hA cMinus cPlus κ₂ v₂
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv₁ : 0 < v₁ := lt_trans (div_pos zero_lt_one (by linarith)) hv1
  have hv₂ := hv₁.trans_le hv_le; have hv₂_1 : 1 / (1 + d₁) < v₂ := hv1.trans_le hv_le
  have hκ₂ := hκ₁.trans_le hκ_le; have hv₁_lt : v₁ < vTan f d₁ cMinus := hv_le.trans_lt hv_lt
  obtain ⟨c_vic0, hc_vic0, hprop, _⟩ :=
    prop2_C_sUnstable_pos_slope_near_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv1 hv₁_lt hcM_turn
  have hle_Icc : 𝓝[<] cMinus ≤ 𝓝[Icc (0 : ℝ) 1] cMinus := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun _ hx ↦
      ⟨hcP0.trans hx.1.le, hx.2.le.trans hcM1⟩))
  obtain ⟨c_v, hc_v_lt, hc_v_prop⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((((continuousOn_vTan hf hd1).continuousWithinAt ⟨hcP0.trans hcPM.le, hcM1⟩).mono_left
      hle_Icc).eventually (Ioi_mem_nhds hv₁_lt) |>.and (Ioo_mem_nhdsLT hc_vic0.2))
  set c_vic := max c_v c_vic0
  have hc_vic : c_vic ∈ Ioo cPlus cMinus :=
    ⟨hc_vic0.1.trans_le (le_max_right _ _), max_lt hc_v_lt hc_vic0.2⟩
  have hS_tan : ∀ c ∈ Ioo c_vic cMinus, sTan f d₁ c < S₁ c := fun c hc ↦ by
    have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans (hc_vic.1.trans hc.1).le, hc.2.le.trans hcM1⟩
    have hc_0 : c ∈ Ioo c_vic0 cMinus := ⟨(le_max_right _ _).trans_lt hc.1, hc.2⟩
    exact (sUpper_spec hf hd1 hc01 hv1.le
      (hc_v_prop ⟨(le_max_left _ _).trans_lt hc.1, hc.2⟩).1.le).1.1.trans_lt (hprop c hc_0).1.1
  have hS_pos : ∀ c ∈ Ioo c_vic cMinus, 0 < S₁ c := fun c hc ↦
    (raySlope_unimodal hf hd1 ⟨hcP0.trans (hc_vic.1.trans hc.1).le, hc.2.le.trans hcM1⟩).1.1.trans
      (hS_tan c hc)
  have hsl_pos : ∀ c ∈ Ioo c_vic cMinus, ∀ s ∈ Ioo (S₁ c) 1,
      0 < sSlope sys f a A cMinus cPlus κ₁ v₁ (s, c) := fun c hc s hs ↦ by
    have hc_0 : c ∈ Ioo c_vic0 cMinus := ⟨(le_max_right _ _).trans_lt hc.1, hc.2⟩
    have hcom : c ∈ Ioo cPlus cMinus := ⟨hc_vic.1.trans hc.1, hc.2⟩
    have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcom.1.le, hc.2.le.trans hcM1⟩
    have hR := (raySlope_unimodal hf hd1 hc01).2.2.2.2.2.1
      ⟨(hS_tan c hc).le, (hprop c hc_0).1.2.le⟩ ⟨(hS_tan c hc).le.trans hs.1.le, hs.2.le⟩ hs.1
    have hRS₁ := (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ₁ hv₁
      ⟨(hS_pos c hc).le, (hprop c hc_0).1.2.le⟩ hcom).mp (hprop c hc_0).2
    have hRS₁' : raySlope f d₁ (S₁ c) c < v₁ := by
      change f (S₁ c, c) < v₁ * (S₁ c + d₁) at hRS₁
      rw [raySlope_apply, div_lt_iff₀ (by linarith [hS_pos c hc])]; exact hRS₁
    refine (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ₁ hv₁
      ⟨(hS_pos c hc).le.trans hs.1.le, hs.2.le⟩ hcom).mpr ?_
    have hlt := hR.trans hRS₁'
    change raySlope f d₁ s c < v₁ at hlt
    rw [raySlope_apply, div_lt_iff₀ (by linarith [hS_pos c hc, hs.1])] at hlt; exact hlt
  have hle : ∀ c₀ ∈ Ioo c_vic cMinus, S₂ c₀ ≤ S₁ c₀ := fun c₀ hc₀ ↦ by
    have hc₀_0 : c₀ ∈ Ioo c_vic0 cMinus := ⟨(le_max_right _ _).trans_lt hc₀.1, hc₀.2⟩
    have hc₀_om : c₀ ∈ Ioo cPlus cMinus := ⟨hc_vic.1.trans hc₀.1, hc₀.2⟩
    by_contra hlt; push Not at hlt
    let θ := (S₁ c₀ + S₂ c₀) / 2
    have hS₂_lt1 := sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂_1 hv_lt c₀ hc₀_om
    have hθ : θ ∈ Ioo (S₁ c₀) 1 := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
    have hθ_01 : θ ∈ Icc (0 : ℝ) 1 := ⟨((hS_pos c₀ hc₀).trans hθ.1).le, hθ.2.le⟩
    obtain ⟨c_hit, hc_hit, hU₁_hit, hU₁_Ioo⟩ := (sUnstable_threshold_dichotomy sys hf ha hA hcP0
      hcPM hcM1 hκ₁ hv1 hv₁_lt hc₀_om).1 θ ⟨max_lt ((hS_pos c₀ hc₀).trans hθ.1) hθ.1, hθ.2⟩
    have hc_hit_om : c_hit ∈ Ioo cPlus cMinus := ⟨hc₀_om.1.trans hc_hit.1, hc_hit.2⟩
    let U₁ := orbitS sys hf ha hA cMinus cPlus κ₁ v₁ θ c₀
    let U₂ := orbitS sys hf ha hA cMinus cPlus κ₂ v₂ θ c₀
    have hsub : Icc c₀ c_hit ⊆ Ioo cPlus cMinus :=
      fun _ hc ↦ ⟨hc₀_om.1.trans_le hc.1, hc.2.trans_lt hc_hit.2⟩
    have hU₁_0 : U₁ c₀ = θ := orbitS_self sys hf ha hA hcP0 hcM1 κ₁ v₁ θ hc₀_om
    have hU₂_0 : U₂ c₀ = θ := orbitS_self sys hf ha hA hcP0 hcM1 κ₂ v₂ θ hc₀_om
    obtain ⟨hU₁_cont, hU₁_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁ hc₀_om
      hsub U₁ fun _ _ ↦ by
        dsimp only [U₁]; rw [orbitS_self sys hf ha hA hcP0 hcM1 κ₁ v₁ θ hc₀_om]
    obtain ⟨hU₂_cont, hU₂_der⟩ := graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ hc₀_om
      hsub U₂ fun _ _ ↦ by
        dsimp only [U₂]; rw [orbitS_self sys hf ha hA hcP0 hcM1 κ₂ v₂ θ hc₀_om]
    have hder₁ : HasDerivAt U₁ (sSlope sys f a A cMinus cPlus κ₁ v₁ (θ, c₀)) c₀ := by
      have h := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁ θ hc₀_om hc₀_om
        (by change U₁ c₀ ∈ _; rwa [hU₁_0])
      change HasDerivAt U₁ (sSlope sys f a A cMinus cPlus κ₁ v₁ (U₁ c₀, c₀)) c₀ at h
      rwa [hU₁_0] at h
    have hder₂ : HasDerivAt U₂ (sSlope sys f a A cMinus cPlus κ₂ v₂ (θ, c₀)) c₀ := by
      have h := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ θ hc₀_om hc₀_om
        (by change U₂ c₀ ∈ _; rwa [hU₂_0])
      change HasDerivAt U₂ (sSlope sys f a A cMinus cPlus κ₂ v₂ (U₂ c₀, c₀)) c₀ at h
      rwa [hU₂_0] at h
    have hsl_lt := prop1_E sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁ hv_le hne
      ⟨⟨(hS_pos c₀ hc₀).trans hθ.1, hθ.2⟩, hc₀_om⟩ (hsl_pos c₀ hc₀ θ hθ)
    obtain ⟨c_l, hc_l_pos, hc_l_Ioo⟩ := ((nhds_sign_of_hasDerivAt_pos (g := fun c ↦ U₂ c - U₁ c)
      (by simp [hU₁_0, hU₂_0]) (hder₂.sub hder₁) (sub_pos.mpr hsl_lt)).2.and
      (Ioo_mem_nhdsGT hc_hit.1)).exists
    have hS₁_lt_U₁ : ∀ c ∈ Ioo c_l c_hit, U₁ c ∈ Ioo (S₁ c) 1 := fun c hc ↦ by
      have h := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ₁ v₁ hθ.1 c₀ c
      rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv1 hv₁_lt hc₀_om
        (hsub ⟨hc_l_Ioo.1.le.trans hc.1.le, hc.2.le⟩)] at h
      exact ⟨h, (hU₁_Ioo c ⟨hc_l_Ioo.1.le.trans hc.1.le, hc.2⟩).2⟩
    have hno := (not_cross_of_lt_sSlope sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁ hv_le hne
      (fun _ hc ↦ hsub ⟨hc_l_Ioo.1.le.trans hc.1.le, hc.2.le⟩) U₁ U₂
      (hU₁_cont.mono (Icc_subset_Icc_left hc_l_Ioo.1.le))
      (hU₂_cont.mono (Icc_subset_Icc_left hc_l_Ioo.1.le))
      (fun c hc ↦ hU₁_der c ⟨hc_l_Ioo.1.trans hc.1, hc.2⟩
        (Ioo_subset_Icc_self (hU₁_Ioo c ⟨hc_l_Ioo.1.le.trans hc.1.le, hc.2⟩)))
      (fun c hc hmem ↦ hU₂_der c ⟨hc_l_Ioo.1.trans hc.1, hc.2⟩ hmem)
      (fun c hc ↦ hU₁_Ioo c ⟨hc_l_Ioo.1.le.trans hc.1.le, hc.2⟩)
      (fun c hc ↦ hsl_pos c ⟨hc₀.1.trans (hc_l_Ioo.1.trans hc.1), hc.2.trans hc_hit.2⟩
        (U₁ c) (hS₁_lt_U₁ c hc))).2 (sub_pos.mp hc_l_pos)
    have hU₁_hit_le : U₁ c_hit ≤ U₂ c_hit := le_of_tendsto_of_tendsto
      ((hU₁_cont.continuousWithinAt ⟨hc_hit.1.le, le_rfl⟩).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsLT hc_l_Ioo.2)
          fun _ hx ↦ ⟨hc_l_Ioo.1.le.trans hx.1.le, hx.2.le⟩))))
      ((hU₂_cont.continuousWithinAt ⟨hc_hit.1.le, le_rfl⟩).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsLT hc_l_Ioo.2)
          fun _ hx ↦ ⟨hc_l_Ioo.1.le.trans hx.1.le, hx.2.le⟩))))
      (Eventually.mono (Ioo_mem_nhdsLT hc_l_Ioo.2) fun c hc ↦ (hno c ⟨hc.1.le, hc.2⟩).le)
    have hlt_hit : S₂ c_hit < U₂ c_hit := (sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂_1
      hv_lt c_hit hc_hit_om).trans_le (by
      change 1 ≤ U₂ c_hit; rw [← show U₁ c_hit = 1 from hU₁_hit]; exact hU₁_hit_le)
    have hord := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ₂ v₂ hlt_hit c_hit c₀
    change _ < orbitS sys hf ha hA cMinus cPlus κ₂ v₂
      (orbitS sys hf ha hA cMinus cPlus κ₂ v₂ θ c₀ c_hit) c_hit c₀ at hord
    rw [orbitS_semigroup sys hf ha hA hcP0 hcM1 hκ₂ hv₂ θ hc₀_om hc_hit_om hc₀_om,
      orbitS_self sys hf ha hA hcP0 hcM1 κ₂ v₂ θ hc₀_om,
      sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂_1 hv_lt hc_hit_om hc₀_om] at hord
    exact (hord.trans (by dsimp [θ]; linarith)).false
  refine ⟨c_vic, hc_vic, fun c₀ hc₀ ↦ lt_of_le_of_ne (hle c₀ hc₀) fun heq ↦ ?_⟩
  have hc₀_0 : c₀ ∈ Ioo c_vic0 cMinus := ⟨(le_max_right _ _).trans_lt hc₀.1, hc₀.2⟩
  have hc₀_om : c₀ ∈ Ioo cPlus cMinus := ⟨hc_vic.1.trans hc₀.1, hc₀.2⟩
  set c_l := (cPlus + c₀) / 2; set c_r := (c₀ + cMinus) / 2
  have hc_l_lt : c_l < c₀ := by dsimp [c_l]; linarith [hc₀_om.1]
  have hc_r_gt : c₀ < c_r := by dsimp [c_r]; linarith [hc₀.2]
  have hc_l_gt : cPlus < c_l := by dsimp [c_l]; linarith [hc₀_om.1]
  have hc_r_lt : c_r < cMinus := by dsimp [c_r]; linarith [hc₀.2]
  have hsub : Icc c_l c_r ⊆ Ioo cPlus cMinus :=
    fun _ hc ↦ ⟨hc_l_gt.trans_le hc.1, hc.2.trans_lt hc_r_lt⟩
  have hS₁_01 : S₁ c₀ ∈ Icc (0 : ℝ) 1 := ⟨(hS_pos c₀ hc₀).le, (hprop c₀ hc₀_0).1.2.le⟩
  have hder₁ := (graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁ hc₀_om hsub S₁
    fun c hc ↦ (sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv1 hv₁_lt hc₀_om hc).symm).2
    c₀ ⟨hc_l_lt, hc_r_gt⟩ hS₁_01
  have hder₂ := (graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂ hc₀_om hsub S₂
    fun c hc ↦ (sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂_1 hv_lt hc₀_om hc).symm).2
    c₀ ⟨hc_l_lt, hc_r_gt⟩ (heq.symm ▸ hS₁_01)
  have hsl_lt := prop1_E sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁ hv_le hne
    ⟨⟨hS_pos c₀ hc₀, (hprop c₀ hc₀_0).1.2⟩, hc₀_om⟩ (hprop c₀ hc₀_0).2
  obtain ⟨c_pos, hpos, hc_pos_Ioo⟩ := ((nhds_sign_of_hasDerivAt_pos (g := fun c ↦ S₂ c - S₁ c)
    (sub_eq_zero.mpr heq) (hder₂.sub hder₁)
    (by rw [heq]; exact sub_pos.mpr hsl_lt)).2.and (Ioo_mem_nhdsGT hc₀.2)).exists
  exact (hle c_pos ⟨hc₀.1.trans hc_pos_Ioo.1, hc_pos_Ioo.2⟩).not_gt (sub_pos.mp hpos)
end
end LocalSlopeAndMonotonicity
end Papers.arxiv_2111_15001
end
