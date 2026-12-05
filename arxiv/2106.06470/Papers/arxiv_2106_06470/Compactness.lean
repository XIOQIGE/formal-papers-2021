module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.Defs

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Compactness for Bounded Displacements (`K < ∞`) and Minimal Energies (`arXiv:2106.06470v2`)

Precompactness in `L^q(a, b) × W^{-1,q}(a, b)` (and in `L¹(a, b)` paired with the flat norm on
signed Radon measures) for sequences `(u_n, γ_n)` with uniformly bounded approximate cohesive
fracture energy `E_{ε_n}(u_n, γ_n) ≤ C₀` under the `L^∞` constraint `|u_n| ≤ K < ∞`, together
with the deduced `L¹(a, b)` compactness for sequences with bounded minimal approximate energy
`Ẽ_{ε_n}(u_n) ≤ C₀`. Verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».bvDeriv_sub`: linearity of `bvDeriv a b` under subtraction of
  `BV(a, b)` functions.
- `Papers.«arxiv-2106.06470».exists_continuous_rep_of_memW11Ioo`: continuous global representative
  of a `W^{1,1}(a, b)` function with interval-integral increment bound and `L^∞` preservation.
- `Papers.«arxiv-2106.06470».tendsto_negSobolev_and_flat_of_bvDeriv_sub_weakL2`: convergence in
  `W^{-1,q}(a, b)` (`1 < q < ∞`) and in `FlatMeasureIoo a b` for `Du_k - ξ_k ℒ¹` from strong
  `L^q(a, b)` convergence of `u_k` and weak `L²(a, b)` convergence of `ξ_k`.
- `Papers.«arxiv-2106.06470».exists_subseq_compactness`: sequential compactness of `(u_n, γ_n)`
  under `approxEnergy a b c₀ K (ε n) (u_n) (γ_n) ≤ C₀`.
- `Papers.«arxiv-2106.06470».exists_subseq_compactness_minApproxEnergy`: sequential compactness of
  `u_n` in `L¹(a, b)` under `minApproxEnergy a b c₀ K (ε n) (u_n) ≤ C₀`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: compactness1d`, Theorem `com` (lines 664–706);
  Section `sec: minimal energies 1d`, Corollary `comME` (lines 1563–1573).

## Formalization notes

None.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology Distributions

namespace Papers.arxiv_2106_06470

/-! ### 1. Distributional derivative subtraction and continuous `W^{1,1}` representatives -/

/-- Linearity of `bvDeriv a b` under subtraction of two `BV(a, b)` functions. -/
theorem bvDeriv_sub {a b : ℝ} {u v : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hv : MemBV volume (iooOpens a b) v) :
    bvDeriv a b (u - v) = bvDeriv a b u - bvDeriv a b v := by
  have huv : MemBV volume (iooOpens a b) (u - v) := hu.sub hv
  rw [bvDeriv_def, bvDeriv_def, bvDeriv_def]
  refine signedMeasure_ext_of_testFunction_Ioo fun ψ ↦ ?_
  obtain ⟨Cψ, hCψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hψ_int (ρ : Measure (Ioo a b)) [IsFiniteMeasure ρ] :
      Integrable (fun x : Ioo a b ↦ ψ x.1) ρ :=
    integrable_of_continuousOn_bounded ψ.continuous.continuousOn fun x _ ↦ hCψ x
  have hs_uv := signedIntegralIoo_eq_integral_mul (μ := derivSignedMeasure a b (u - v)) (hψ_int _)
  have hs_u := signedIntegralIoo_eq_integral_mul (μ := derivSignedMeasure a b u) (hψ_int _)
  have hs_v := signedIntegralIoo_eq_integral_mul (μ := derivSignedMeasure a b v) (hψ_int _)
  have hs_sub := signedIntegralIoo_eq_integral_mul
    (μ := derivSignedMeasure a b u - derivSignedMeasure a b v) (hψ_int _)
  have hmsub := signedIntegralIoo_measure_sub
    (μ := derivSignedMeasure a b u) (ν := derivSignedMeasure a b v) (hψ_int _) (hψ_int _)
  have hdψ_cont : Continuous (deriv ψ) := (ψ.contDiff.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨Cd, hCd⟩ := ψ.hasCompactSupport.deriv.exists_bound_of_continuous hdψ_cont
  have hint_prod {w : ℝ → ℝ} (hw : MemBV volume (iooOpens a b) w) :
      Integrable (fun x ↦ deriv ψ x * w x) volume := by
    rw [← integrableOn_iff_integrable_of_support_subset fun x hx ↦ by_contra fun hni ↦ hx <| by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦
        hni (ψ.tsupport_subset (tsupport_deriv_subset hm)), zero_mul]]
    exact hw.integrableOn.bdd_mul hdψ_cont.aestronglyMeasurable (Eventually.of_forall hCd)
  have hsub_int : ∫ x, deriv ψ x * (u - v) x =
      (∫ x, deriv ψ x * u x) - ∫ x, deriv ψ x * v x := by
    rw [show (fun x ↦ deriv ψ x * (u - v) x) = fun x ↦ deriv ψ x * u x - deriv ψ x * v x by
      ext x; simp [Pi.sub_apply, mul_sub], integral_sub (hint_prod hu) (hint_prod hv)]
  linarith [integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure huv ψ,
    integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hu ψ,
    integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hv ψ]

/-- Every `W^{1,1}(a, b)` function admits a continuous global representative on `ℝ` clamped to
`[a, b]` whose increments are controlled by the integral of `|bvACDeriv a b u|` and preserving
any essential `L^∞(a, b)` bound everywhere on `ℝ`. -/
theorem exists_continuous_rep_of_memW11Ioo {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemW11Ioo a b u) :
    ∃ v : ℝ → ℝ, Continuous v ∧ v =ᵐ[volume.restrict (Ioo a b)] u ∧
      (∀ x ≤ a, v x = v a) ∧ (∀ x ≥ b, v x = v b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        |v t - v s| ≤ ∫ r in Ioo s t, |bvACDeriv a b u r|) ∧
      ∀ K : ℝ, MemLinftyLe a b K u → 0 ≤ K ∧ ∀ x : ℝ, |v x| ≤ K := by
  obtain ⟨U, hU⟩ := (memW11Ioo_iff a b u).mp hu
  let U' : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1 := U
  let v : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab U' (projIcc a b hab.le x)
  have hv_cont : Continuous v :=
    (W1p.intervalRepresentativeL hab U').continuous.comp continuous_projIcc
  have hv_ae : v =ᵐ[volume.restrict (Ioo a b)] u :=
    (W1p.value_ae_eq_intervalRepresentativeL hab U').symm.trans hU
  have hgrad_ae : (W1p.gradient U' : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] bvACDeriv a b u :=
    MemW11Ioo.gradient_ae_eq_bvACDeriv U hU
  have hv_inc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      |v t - v s| ≤ ∫ r in Ioo s t, |bvACDeriv a b u r| := fun s hs t ht hst ↦ by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab U' ⟨s, hs⟩ ⟨t, ht⟩
    have hvt : v t = W1p.intervalRepresentativeL hab U' ⟨t, ht⟩ := by
      dsimp only [v]; rw [projIcc_of_mem hab.le ht]
    have hvs : v s = W1p.intervalRepresentativeL hab U' ⟨s, hs⟩ := by
      dsimp only [v]; rw [projIcc_of_mem hab.le hs]
    have hcongr : ∫ r in s..t, W1p.gradient U' r = ∫ r in Ioo s t, bvACDeriv a b u r := by
      rw [intervalIntegral.integral_of_le hst, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs.1 ht.2) hgrad_ae)
    rw [hvt, hvs, ← hftc, hcongr, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq <|
      setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ Real.norm_eq_abs _
  refine ⟨v, hv_cont, hv_ae,
    fun x hx ↦ by dsimp only [v]; rw [projIcc_of_le_left hab.le hx, projIcc_left hab.le],
    fun x hx ↦ by dsimp only [v]; rw [projIcc_of_right_le hab.le hx, projIcc_right hab.le],
    hv_inc, fun K hK ↦ ?_⟩
  have hv_ae_K : ∀ᵐ y ∂volume.restrict (Ioo a b), |v y| ≤ K := by
    filter_upwards [hv_ae, (memLinftyLe_iff u).mp hK] with y hy hyK; rwa [hy]
  have hioo_K : ∀ y ∈ Ioo a b, |v y| ≤ K := fun y hy ↦ by
    by_contra hgt; push Not at hgt
    have hO_pos : 0 < volume (Ioo a b ∩ {z | K < |v z|}) :=
      (isOpen_Ioo.inter (isOpen_lt continuous_const hv_cont.abs)).measure_pos volume ⟨y, hy, hgt⟩
    have hae' := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hv_ae_K)
    refine hO_pos.ne' (measure_mono_null (fun z hz ↦ ?_) hae')
    simp only [mem_ofPred_eq, not_imp]; exact ⟨hz.1, not_le.mpr hz.2⟩
  have hicc_K : ∀ y ∈ Icc a b, |v y| ≤ K := fun y hy ↦
    closure_minimal (show Ioo a b ⊆ {z | |v z| ≤ K} from hioo_K)
      (isClosed_le hv_cont.abs continuous_const) ((closure_Ioo hab.ne).symm ▸ hy)
  have hall_K : ∀ x : ℝ, |v x| ≤ K := fun x ↦ by
    have hp : v (projIcc a b hab.le x : ℝ) = v x := by
      dsimp only [v]; rw [projIcc_of_mem hab.le (projIcc a b hab.le x).2]
    exact hp ▸ hicc_K _ (projIcc a b hab.le x).2
  exact ⟨(abs_nonneg (v a)).trans (hall_K a), hall_K⟩

/-! ### 2. Grid truncation variation bound and `W^{-1,q}` / flat-norm convergence helper -/

private lemma card_grid_right_boundary_le {a b ε x₀ : ℝ} (hε : 0 < ε)
    {G' : Finset ℝ} (hG' : G' ⊆ gridPts a b ε x₀) :
    ((G'.filter fun y ↦ y + 2 * ε ∉ G').image (fun y ↦ y + ε)).card ≤
      (gridPts a b ε x₀ \ G').card + 1 := by
  refine Finset.card_image_le.trans ?_
  rw [← Finset.card_filter_add_card_filter_not (p := fun y ↦ y + 2 * ε < b - ε)]
  refine add_le_add (Finset.card_le_card_of_injOn (fun y ↦ y + 2 * ε) (fun y hy ↦ ?_)
      fun y₁ _ y₂ _ h ↦ by dsimp only at h; linarith)
    (Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter] at hy
    obtain ⟨⟨hyG', hynot⟩, hylt⟩ := hy
    obtain ⟨_, hy_in, α, rfl⟩ := mem_gridPts_iff.mp (hG' hyG')
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨mem_gridPts_iff.mpr ⟨hε, ⟨by linarith [hy_in.1], hylt⟩, α + 1, by push_cast; ring⟩, hynot⟩)
  · simp only [Finset.mem_filter, not_lt] at hy₁ hy₂
    obtain ⟨_, hy₁_in, α₁, rfl⟩ := mem_gridPts_iff.mp (hG' hy₁.1.1)
    obtain ⟨_, hy₂_in, α₂, rfl⟩ := mem_gridPts_iff.mp (hG' hy₂.1.1)
    suffices hα : α₁ = α₂ by rw [hα]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [hy₁.2, hy₂_in.2,
        (by exact_mod_cast Int.add_one_le_iff.mpr hlt : (α₁ : ℝ) + 1 ≤ α₂)]
    · nlinarith [hy₂.2, hy₁_in.2,
        (by exact_mod_cast Int.add_one_le_iff.mpr hgt : (α₂ : ℝ) + 1 ≤ α₁)]

private lemma card_grid_left_boundary_le {a b ε x₀ : ℝ} (hε : 0 < ε)
    {G' : Finset ℝ} (hG' : G' ⊆ gridPts a b ε x₀) :
    ((G'.filter fun y ↦ y - 2 * ε ∉ G').image (fun y ↦ y - ε)).card ≤
      (gridPts a b ε x₀ \ G').card + 1 := by
  refine Finset.card_image_le.trans ?_
  rw [← Finset.card_filter_add_card_filter_not (p := fun y ↦ a + ε < y - 2 * ε)]
  refine add_le_add (Finset.card_le_card_of_injOn (fun y ↦ y - 2 * ε) (fun y hy ↦ ?_)
      fun y₁ _ y₂ _ h ↦ by dsimp only at h; linarith)
    (Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter] at hy
    obtain ⟨⟨hyG', hynot⟩, hygt⟩ := hy
    obtain ⟨_, hy_in, α, rfl⟩ := mem_gridPts_iff.mp (hG' hyG')
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨mem_gridPts_iff.mpr ⟨hε, ⟨hygt, by linarith [hy_in.2]⟩, α - 1, by push_cast; ring⟩, hynot⟩)
  · simp only [Finset.mem_filter, not_lt] at hy₁ hy₂
    obtain ⟨_, hy₁_in, α₁, rfl⟩ := mem_gridPts_iff.mp (hG' hy₁.1.1)
    obtain ⟨_, hy₂_in, α₂, rfl⟩ := mem_gridPts_iff.mp (hG' hy₂.1.1)
    suffices hα : α₁ = α₂ by rw [hα]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [hy₂.2, hy₁_in.1,
        (by exact_mod_cast Int.add_one_le_iff.mpr hlt : (α₁ : ℝ) + 1 ≤ α₂)]
    · nlinarith [hy₁.2, hy₂_in.1,
        (by exact_mod_cast Int.add_one_le_iff.mpr hgt : (α₂ : ℝ) + 1 ≤ α₁)]

private lemma exists_boundary_mem_of_not_subset_biUnion_Icc {ε : ℝ} (hε : 0 < ε)
    {G' : Finset ℝ} {f : ℝ → ℝ} {p q : ℝ}
    (hnot : ¬Icc p q ⊆ ⋃ y ∈ G', Icc (y - ε) (y + ε))
    (hne : (⋃ y ∈ G', Icc (y - ε) (y + ε)).indicator f q ≠
      (⋃ y ∈ G', Icc (y - ε) (y + ε)).indicator f p) :
    (∃ r ∈ (G'.filter fun y ↦ y + 2 * ε ∉ G').image (fun y ↦ y + ε), r ∈ Ico p q) ∨
      ∃ l ∈ (G'.filter fun y ↦ y - 2 * ε ∉ G').image (fun y ↦ y - ε), l ∈ Ioc p q := by
  let W : Set ℝ := ⋃ y ∈ G', Icc (y - ε) (y + ε)
  obtain ⟨w, hw_pq, hw_notW⟩ := not_subset.mp hnot
  have hmem_or : p ∈ W ∨ q ∈ W := by
    by_contra hnor; push Not at hnor
    exact hne (by rw [indicator_of_notMem hnor.2, indicator_of_notMem hnor.1])
  rcases hmem_or with hpW | hqW
  · obtain ⟨y₀, hy₀G', hy₀_mem⟩ := mem_iUnion₂.mp hpW
    let A := G'.filter fun y ↦ p ≤ y + ε ∧ y + ε < w
    have hA_ne : A.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀G', hy₀_mem.2,
      by_contra fun hge ↦ hw_notW (mem_biUnion hy₀G' ⟨hy₀_mem.1.trans hw_pq.1, not_lt.mp hge⟩)⟩⟩
    let ym := A.max' hA_ne
    have hym := Finset.mem_filter.mp (Finset.max'_mem A hA_ne)
    have hym_next : ym + 2 * ε ∉ G' := fun hmem ↦ by
      linarith [Finset.le_max' A (ym + 2 * ε) (Finset.mem_filter.mpr ⟨hmem, by linarith [hym.2.1],
        by_contra fun hge ↦ hw_notW (mem_biUnion hmem ⟨by linarith [hym.2.2], not_lt.mp hge⟩)⟩)]
    exact Or.inl ⟨ym + ε, Finset.mem_image.mpr ⟨ym, Finset.mem_filter.mpr ⟨hym.1, hym_next⟩, rfl⟩,
      hym.2.1, hym.2.2.trans_le hw_pq.2⟩
  · obtain ⟨y₀, hy₀G', hy₀_mem⟩ := mem_iUnion₂.mp hqW
    let B := G'.filter fun y ↦ w < y - ε ∧ y - ε ≤ q
    have hB_ne : B.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀G',
      by_contra fun hle ↦ hw_notW (mem_biUnion hy₀G' ⟨not_lt.mp hle, hw_pq.2.trans hy₀_mem.2⟩),
      hy₀_mem.1⟩⟩
    let ym := B.min' hB_ne
    have hym := Finset.mem_filter.mp (Finset.min'_mem B hB_ne)
    have hym_prev : ym - 2 * ε ∉ G' := fun hmem ↦ by
      linarith [Finset.min'_le B (ym - 2 * ε) (Finset.mem_filter.mpr ⟨hmem,
        by_contra fun hle ↦ hw_notW (mem_biUnion hmem ⟨not_lt.mp hle, by linarith [hym.2.1]⟩),
        by linarith [hym.2.2]⟩)]
    exact Or.inr ⟨ym - ε, Finset.mem_image.mpr ⟨ym, Finset.mem_filter.mpr ⟨hym.1, hym_prev⟩, rfl⟩,
      hw_pq.1.trans_lt hym.2.1, hym.2.2⟩

private lemma card_filter_exists_disjoint_le {m : ℕ} (S : Finset ℝ) (J : ℕ → Set ℝ)
    {P : ℕ → Prop} [DecidablePred P] (hP : ∀ i, P i → ∃ x ∈ S, x ∈ J i)
    (hdisj : Pairwise fun i j ↦ Disjoint (J i) (J j)) :
    ((Finset.range m).filter P).card ≤ S.card := by
  classical
  let sel : ℕ → ℝ := fun i ↦ if h : ∃ x ∈ S, x ∈ J i then h.choose else 0
  refine Finset.card_le_card_of_injOn sel (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
  · have hex := hP i (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    dsimp only [sel]; rw [dite_eq_left hex]; exact Finset.mem_coe.mpr hex.choose_spec.1
  · have hex₁ := hP i₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
    have hex₂ := hP i₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
    dsimp only [sel] at heq; rw [dite_eq_left hex₁, dite_eq_left hex₂] at heq
    have hm₁ := hex₁.choose_spec.2; rw [heq] at hm₁
    exact by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hm₁ hex₂.choose_spec.2

private lemma eVariationOn_indicator_biUnion_Icc_le {a b ε x₀ K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    {G' : Finset ℝ} (hG' : G' ⊆ gridPts a b ε x₀) {f h : ℝ → ℝ}
    (hfK : ∀ x ∈ Icc a b, |f x| ≤ K)
    (hh_int : IntegrableOn h (Ioo a b) volume) (hh_nn : ∀ r, 0 ≤ h r)
    (hf_inc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → |f t - f s| ≤ ∫ r in Ioo s t, h r) :
    eVariationOn ((⋃ y ∈ G', Icc (y - ε) (y + ε)).indicator f) (Icc a b) ≤
      ENNReal.ofReal ((∫ r in ⋃ y ∈ G', Ioo (y - ε) (y + ε), h r) +
        2 * K * (2 * ((gridPts a b ε x₀ \ G').card : ℝ) + 2)) := by
  classical
  let W : Set ℝ := ⋃ y ∈ G', Icc (y - ε) (y + ε)
  let U : Set ℝ := ⋃ y ∈ G', Ioo (y - ε) (y + ε)
  let v : ℝ → ℝ := W.indicator f
  have hW_sub : W ⊆ Ioo a b := iUnion₂_subset fun y hy ↦ Icc_subset_Ioo_of_mem_gridPts (hG' hy)
  have hv_le_K : ∀ x ∈ Icc a b, |v x| ≤ K := fun x hx ↦ by
    dsimp only [v]; by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW]; exact hfK x hx
    · rw [indicator_of_notMem hxW, abs_zero]; exact hK
  have hint_WU : ∫ r in W, h r = ∫ r in U, h r := by
    refine setIntegral_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · let E_pts : Finset ℝ := G'.image (fun y ↦ y - ε) ∪ G'.image (fun y ↦ y + ε)
      refine measure_mono_null (fun z ⟨hzW, hzU⟩ ↦ ?_)
        (E_pts.finite_toSet.countable.measure_zero volume)
      obtain ⟨y, hyG', hy_icc⟩ := mem_iUnion₂.mp hzW
      rcases eq_or_lt_of_le hy_icc.1 with rfl | hgt
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hyG'))
      · have hge : z = y + ε := le_antisymm hy_icc.2
          (not_lt.mp fun hlt ↦ hzU (mem_biUnion hyG' ⟨hgt, hlt⟩))
        exact hge ▸ Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyG'))
    · rw [sdiff_eq_empty.mpr (iUnion₂_mono fun _ _ ↦ Ioo_subset_Icc_self), measure_empty]
  let R := (G'.filter fun y ↦ y + 2 * ε ∉ G').image (fun y ↦ y + ε)
  let L := (G'.filter fun y ↦ y - 2 * ε ∉ G').image (fun y ↦ y - ε)
  rw [eVariationOn]; refine iSup_le ?_
  rintro ⟨m, p, hp_mono, hp_mem⟩
  have hdisj_Ico : Pairwise fun i j ↦ Disjoint (Ico (p i) (p (i + 1))) (Ico (p j) (p (j + 1))) :=
    fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hz₁.2, hz₂.1, hp_mono (Nat.succ_le_of_lt hlt)]
      · linarith [hz₂.2, hz₁.1, hp_mono (Nat.succ_le_of_lt hgt)]
  have hdisj_Ioc : Pairwise fun i j ↦ Disjoint (Ioc (p i) (p (i + 1))) (Ioc (p j) (p (j + 1))) :=
    fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hz₁.2, hz₂.1, hp_mono (Nat.succ_le_of_lt hlt)]
      · linarith [hz₂.2, hz₁.1, hp_mono (Nat.succ_le_of_lt hgt)]
  rw [Finset.sum_congr rfl fun i _ ↦ show edist (v (p (i + 1))) (v (p i)) =
      ENNReal.ofReal |v (p (i + 1)) - v (p i)| by rw [edist_dist, Real.dist_eq],
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  let I_good := (Finset.range m).filter fun i ↦ Icc (p i) (p (i + 1)) ⊆ W
  let I_not := (Finset.range m).filter fun i ↦ ¬Icc (p i) (p (i + 1)) ⊆ W
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun i ↦ Icc (p i) (p (i + 1)) ⊆ W)]
  change (∑ i ∈ I_good, |v (p (i + 1)) - v (p i)|) + ∑ i ∈ I_not, |v (p (i + 1)) - v (p i)| ≤ _
  have hgood_le : (∑ i ∈ I_good, |v (p (i + 1)) - v (p i)|) ≤ ∫ r in U, h r := by
    have hstep : ∀ i ∈ I_good, |v (p (i + 1)) - v (p i)| ≤ ∫ r in Ioo (p i) (p (i + 1)), h r := by
      intro i hi
      have hsub : Icc (p i) (p (i + 1)) ⊆ W := (Finset.mem_filter.mp hi).2
      have hpi : p i ≤ p (i + 1) := hp_mono (Nat.le_succ i)
      dsimp only [v]
      rw [indicator_of_mem (hsub ⟨hpi, le_rfl⟩), indicator_of_mem (hsub ⟨le_rfl, hpi⟩)]
      exact hf_inc (p i) (hp_mem i) (p (i + 1)) (hp_mem (i + 1)) hpi
    have hdisj : (I_good : Set ℕ).PairwiseDisjoint (fun i ↦ Ioo (p i) (p (i + 1))) :=
      fun _ _ _ _ hne ↦ (hdisj_Ico hne).mono Ioo_subset_Ico_self Ioo_subset_Ico_self
    calc ∑ i ∈ I_good, |v (p (i + 1)) - v (p i)|
        ≤ ∑ i ∈ I_good, ∫ r in Ioo (p i) (p (i + 1)), h r := Finset.sum_le_sum hstep
      _ = ∫ r in ⋃ i ∈ I_good, Ioo (p i) (p (i + 1)), h r :=
          (integral_biUnion_finset I_good (fun _ _ ↦ measurableSet_Ioo) hdisj fun i hi ↦
            hh_int.mono_set (Ioo_subset_Icc_self.trans
              (((Finset.mem_filter.mp hi).2).trans hW_sub))).symm
      _ ≤ ∫ r in W, h r :=
          setIntegral_mono_set (hh_int.mono_set hW_sub) (Eventually.of_forall hh_nn)
            (Eventually.of_forall <| iUnion₂_subset fun i hi ↦
              Ioo_subset_Icc_self.trans (Finset.mem_filter.mp hi).2)
      _ = ∫ r in U, h r := hint_WU
  have hbad_le : (∑ i ∈ I_not, |v (p (i + 1)) - v (p i)|) ≤
      2 * K * (2 * ((gridPts a b ε x₀ \ G').card : ℝ) + 2) := by
    let I_bad := I_not.filter fun i ↦ v (p (i + 1)) ≠ v (p i)
    have hsum_eq : (∑ i ∈ I_not, |v (p (i + 1)) - v (p i)|) =
        ∑ i ∈ I_bad, |v (p (i + 1)) - v (p i)| := by
      have hzero : (∑ i ∈ I_not.filter (fun i ↦ ¬v (p (i + 1)) ≠ v (p i)),
          |v (p (i + 1)) - v (p i)|) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [not_not.mp (Finset.mem_filter.mp hi).2, sub_self, abs_zero]
      rw [← Finset.sum_filter_add_sum_filter_not I_not (fun i ↦ v (p (i + 1)) ≠ v (p i)),
        hzero, add_zero]
    rw [hsum_eq]
    let BR := (Finset.range m).filter fun i ↦ ∃ r ∈ R, r ∈ Ico (p i) (p (i + 1))
    let BL := (Finset.range m).filter fun i ↦ ∃ l ∈ L, l ∈ Ioc (p i) (p (i + 1))
    have hsub_bad : I_bad ⊆ BR ∪ BL := fun i hi ↦ by
      obtain ⟨hi_not, hne⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi_rng, hnot_sub⟩ := Finset.mem_filter.mp hi_not
      rcases exists_boundary_mem_of_not_subset_biUnion_Icc hε hnot_sub hne with hR | hL
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi_rng, hR⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi_rng, hL⟩)
    have hBR_card := card_filter_exists_disjoint_le (m := m) R _ (fun _ h ↦ h) hdisj_Ico
    have hBL_card := card_filter_exists_disjoint_le (m := m) L _ (fun _ h ↦ h) hdisj_Ioc
    have hcard_nat : I_bad.card ≤ 2 * (gridPts a b ε x₀ \ G').card + 2 := by
      have h1 := (Finset.card_le_card hsub_bad).trans (Finset.card_union_le BR BL)
      have h2 := card_grid_right_boundary_le hε hG'
      have h3 := card_grid_left_boundary_le hε hG'
      dsimp only [R, L, BR, BL] at h1 hBR_card hBL_card; omega
    have hcard_real : (I_bad.card : ℝ) ≤ 2 * ((gridPts a b ε x₀ \ G').card : ℝ) + 2 := by
      exact_mod_cast hcard_nat
    calc ∑ i ∈ I_bad, |v (p (i + 1)) - v (p i)|
        ≤ ∑ _ ∈ I_bad, (2 * K) := Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans
          (by linarith [hv_le_K (p (i + 1)) (hp_mem (i + 1)), hv_le_K (p i) (hp_mem i)])
      _ = (I_bad.card : ℝ) * (2 * K) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((gridPts a b ε x₀ \ G').card : ℝ) + 2) * (2 * K) :=
          mul_le_mul_of_nonneg_right hcard_real (by linarith)
      _ = 2 * K * (2 * ((gridPts a b ε x₀ \ G').card : ℝ) + 2) := mul_comm _ _
  exact add_le_add hgood_le hbad_le

/-- Convergence of `bvDeriv a b (u_k) - lebesgueDensityMeasure a b (ξ_k)` in `W^{-1,q}(a, b)` for
all `1 < q < ∞` and in `FlatMeasureIoo a b` whenever `u_k → u` strongly in `L^q(a, b)` for all
`1 ≤ q < ∞` and `ξ_k ⇀ ξ` weakly in `L²(a, b)`. -/
theorem tendsto_negSobolev_and_flat_of_bvDeriv_sub_weakL2 {a b : ℝ} (hab : a < b)
    {uSeq : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (huSeq_bv : ∀ k, MemBV volume (iooOpens a b) (uSeq k))
    (hu_bv : MemBV volume (iooOpens a b) u)
    (hu_lq : ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
      Tendsto (fun k ↦ eLpNorm (uSeq k - u) q (volume.restrict (Ioo a b))) atTop (𝓝 0))
    {ξSeq : ℕ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {ξ : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hξ_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (ξSeq k)) atTop (𝓝 (toWeakSpace ℝ _ ξ)))
    {γSeq : ℕ → SignedMeasure (Ioo a b)} {γ : SignedMeasure (Ioo a b)}
    (hγSeq : ∀ k, γSeq k = bvDeriv a b (uSeq k) - lebesgueDensityMeasure a b (ξSeq k))
    (hγ : γ = bvDeriv a b u - lebesgueDensityMeasure a b ξ) :
    (∀ (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'], q ≠ ⊤ →
      Tendsto (fun k ↦ (NegSobolevMeasureIoo.ofSignedMeasure (γSeq k) :
        NegSobolevMeasureIoo hab q')) atTop (𝓝 (NegSobolevMeasureIoo.ofSignedMeasure γ))) ∧
    Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γSeq k)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hneg : ∀ (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'], q ≠ ⊤ →
      Tendsto (fun k ↦ (NegSobolevMeasureIoo.ofSignedMeasure (γSeq k) :
        NegSobolevMeasureIoo hab q')) atTop (𝓝 (NegSobolevMeasureIoo.ofSignedMeasure γ)) := by
    intro q q' _ _ _ hq_top
    rw [tendsto_negSobolevMeasureIoo_iff]
    have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q q'
    have hdiff_eq (k : ℕ) : γSeq k - γ =
        bvDeriv a b (uSeq k - u) -
          (volume.comap (Subtype.val : Ioo a b → ℝ)).withDensityᵥ
            (fun x ↦ (ξSeq k - ξ) x.1) := by
      have hξk_int : IntegrableOn (ξSeq k) (Ioo a b) volume :=
        (Lp.memLp (ξSeq k)).integrable one_le_two
      have hξ_int : IntegrableOn ξ (Ioo a b) volume := (Lp.memLp ξ).integrable one_le_two
      have hdens : lebesgueDensityMeasure a b (ξSeq k) - lebesgueDensityMeasure a b ξ =
          (volume.comap (Subtype.val : Ioo a b → ℝ)).withDensityᵥ
            (fun x ↦ (ξSeq k - ξ) x.1) := by
        rw [← lebesgueDensityMeasure_sub hξk_int hξ_int]
        change lebesgueDensityMeasure a b (⇑(ξSeq k) - ⇑ξ) = _
        rw [← lebesgueDensityMeasure_congr_ae (Lp.coeFn_sub (ξSeq k) ξ),
          lebesgueDensityMeasure_def, lebesgueIoo_def]
      have halg : γSeq k - γ = (bvDeriv a b (uSeq k) - bvDeriv a b u) -
          (lebesgueDensityMeasure a b (ξSeq k) - lebesgueDensityMeasure a b ξ) := by
        rw [hγSeq k, hγ]; abel
      rw [halg, ← bvDeriv_sub (huSeq_bv k) hu_bv, hdens]
    have hbv_tend : Tendsto (fun k ↦ negSobolevNormIoo hab q' (bvDeriv a b (uSeq k - u)))
        atTop (𝓝 0) := by
      have htoReal : Tendsto (fun k ↦
          (eLpNorm (uSeq k - u) q (volume.restrict (Ioo a b))).toReal) atTop (𝓝 0) := by
        rw [← ENNReal.toReal_zero]
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu_lq q hq1 hq_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htoReal
        (Filter.Eventually.of_forall fun _ ↦ negSobolevNormIoo_nonneg hab q' _) ?_
      filter_upwards [(hu_lq q hq1 hq_top).eventually (gt_mem_nhds ENNReal.zero_lt_top)]
        with k hk_lt
      rw [bvDeriv_def, derivSignedMeasure_def]
      exact negSobolevNormIoo_bvDeriv_le_eLpNorm hab ((huSeq_bv k).sub hu_bv) hk_lt
    have hw_tend := tendsto_negSobolevNormIoo_of_tendsto_toWeakSpace_L2 hab (q := q) (q' := q')
      hq_top hξ_weak
    have hsum_tend : Tendsto (fun k ↦
        negSobolevNormIoo hab q' (bvDeriv a b (uSeq k - u)) +
          negSobolevNormIoo hab q'
            ((volume.comap (Subtype.val : Ioo a b → ℝ)).withDensityᵥ
              (fun x ↦ (ξSeq k - ξ) x.1))) atTop (𝓝 0) := by
      simpa using hbv_tend.add hw_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ negSobolevNormIoo_nonneg hab q' _) fun k ↦ ?_
    rw [hdiff_eq k]
    exact negSobolevNormIoo_sub_le hab q' _ _
  have hflat : Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γSeq k)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := by
    let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    let : Fact ((2 : ℝ≥0∞) < ⊤) := ⟨by simp⟩
    exact (measure_convergence_relations hab γSeq γ).1 2 (hneg 2 2 (by simp))
  exact ⟨hneg, hflat⟩

/-! ### 3. Compactness for `K < ∞` and for minimal approximate energies -/

/-- Sequential compactness for uniformly bounded approximate fracture energies under `K < ∞`:
if `approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n) ≤ C₀` along `0 < ε n → 0`, there exist a
strictly increasing subsequence `φ`, a bounded-variation displacement `u ∈ BV(a, b)` with
`|u| ≤ K` a.e., a Radon measure `γ = D^s u + g ℒ¹` with `u' - g ∈ L²(a, b)`, strong convergence
`uSeq (φ k) → u` in `L^q(a, b)` for all `1 ≤ q < ∞`, and strong convergence `γSeq (φ k) → γ` in
`W^{-1,q}(a, b)` for all `1 < q < ∞` as well as in the flat norm on `(a, b)`. -/
theorem exists_subseq_compactness {a b c₀ K C₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (hE : ∀ n, approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n) ≤ (C₀ : EReal)) :
    ∃ (φ : ℕ → ℕ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) (g : ℝ → ℝ),
      StrictMono φ ∧
      (MemBV volume (iooOpens a b) u ∧ MemLinftyLe a b K u) ∧
      (IntegrableOn g (Ioo a b) volume ∧
        γ = bvSingularPart a b u + lebesgueDensityMeasure a b g ∧
        MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) ∧
      IsLimitAdmissible a b K u γ ∧
      Tendsto (uSeq ∘ φ) atTop (𝓝 u) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ (uSeq (φ k) : ℝ → ℝ) x - (u : ℝ → ℝ) x) q
          (volume.restrict (Ioo a b))) atTop (𝓝 0)) ∧
      (∀ (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'], q ≠ ⊤ →
        Tendsto (fun k ↦ (NegSobolevMeasureIoo.ofSignedMeasure (γSeq (φ k)) :
          NegSobolevMeasureIoo hab q')) atTop (𝓝 (NegSobolevMeasureIoo.ofSignedMeasure γ))) ∧
      Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γSeq (φ k))) atTop
        (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) ∧
      TendstoL1Flat a b (uSeq ∘ φ) (γSeq ∘ φ) u γ := by
  classical
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hadm (n : ℕ) : IsApproxAdmissible a b K (uSeq n) (γSeq n) := by_contra fun hnot ↦
    not_le_of_gt (EReal.coe_lt_top C₀) (approxEnergy_of_not_admissible hnot ▸ hE n)
  have hw (n : ℕ) : MemW11Ioo a b (uSeq n) := ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm n)).1
  have hK_bd (n : ℕ) : MemLinftyLe a b K (uSeq n) :=
    ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm n)).2.1
  choose gSeq hgSeq_int hγSeq_eq hl2Seq using
    fun n ↦ ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm n)).2.2
  have hE_real (n : ℕ) :
      (∫ x in Ioo a b, (bvACDeriv a b (uSeq n) x - gSeq n x) ^ 2) +
        (ε n)⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε n * nonlocalAvg a b (ε n) (gSeq n) x) ≤ C₀ := by
    have h := hE n
    rwa [hγSeq_eq n, approxEnergy_eq_of_admissible hc₀.le (hε_pos n) (hw n) (hK_bd n)
      (hgSeq_int n) (hl2Seq n), EReal.coe_le_coe_iff] at h
  have hsq_nn (n : ℕ) : 0 ≤ ∫ x in Ioo a b, (bvACDeriv a b (uSeq n) x - gSeq n x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnl_nn (n : ℕ) :
      0 ≤ (ε n)⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε n * nonlocalAvg a b (ε n) (gSeq n) x) :=
    mul_nonneg (inv_nonneg.mpr (hε_pos n).le) (integral_nonneg fun x ↦
      cohesiveF_nonneg hc₀.le (mul_nonneg (hε_pos n).le (nonlocalAvg_nonneg _ _ _ _ _)))
  have hC₀_nn : 0 ≤ C₀ := (add_nonneg (hsq_nn 0) (hnl_nn 0)).trans (hE_real 0)
  choose uRep huRep_cont huRep_ae _ _ huRep_inc huRep_K using
    fun n ↦ exists_continuous_rep_of_memW11Ioo hab (hw n)
  have hK_nn : 0 ≤ K := (huRep_K 0 K (hK_bd 0)).1
  have huRep_le (n : ℕ) (x : ℝ) : |uRep n x| ≤ K := (huRep_K n K (hK_bd n)).2 x
  choose x₀ hG'_sub hG'_est using
    fun n ↦ exists_grid_selection_le_nonlocal hab hc₀ (hε_pos n) (hgSeq_int n)
  let G : ℕ → Finset ℝ := fun n ↦ gridPts a b (ε n) (x₀ n)
  let G' : ℕ → Finset ℝ := fun n ↦ smallGridPts a b (ε n) (x₀ n) (gSeq n)
  let W : ℕ → Set ℝ := fun n ↦ ⋃ y ∈ G' n, Icc (y - ε n) (y + ε n)
  let U : ℕ → Set ℝ := fun n ↦ ⋃ y ∈ G' n, Ioo (y - ε n) (y + ε n)
  let v : ℕ → ℝ → ℝ := fun n ↦ (W n).indicator (uRep n)
  let ξLp : ℕ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun n ↦
    (hl2Seq n).toLp (fun x ↦ bvACDeriv a b (uSeq n) x - gSeq n x)
  have hξ_norm (n : ℕ) : ‖ξLp n‖ ≤ Real.sqrt C₀ := (Real.le_sqrt (norm_nonneg _) hC₀_nn).mpr <| by
    dsimp only [ξLp]; rw [(hl2Seq n).norm_toLp_sq]
    simpa only [Real.norm_eq_abs, sq_abs] using (le_add_of_nonneg_right (hnl_nn n)).trans
      (hE_real n)
  have hgrid_sum_le (n : ℕ) :
      (∫ t in U n, |gSeq n t|) + 2 * (((G n \ G' n).card : ℝ)) ≤ C₀ / c₀ := by
    refine (hG'_est n).trans ?_
    rw [mul_inv, mul_assoc, inv_mul_le_iff₀ hc₀, mul_div_cancel₀ _ hc₀.ne']
    exact (le_add_of_nonneg_left (hsq_nn n)).trans (hE_real n)
  have h2card_le (n : ℕ) : 2 * (((G n \ G' n).card : ℝ)) ≤ C₀ / c₀ :=
    (le_add_of_nonneg_left (setIntegral_nonneg
      ((G' n).measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo) fun _ _ ↦ abs_nonneg _)).trans
      (hgrid_sum_le n)
  have hcard_le (n : ℕ) : ((G n \ G' n).card : ℝ) ≤ C₀ / (2 * c₀) := by
    rw [le_div_iff₀ (mul_pos zero_lt_two hc₀), ← mul_assoc, mul_comm _ 2]
    exact (le_div_iff₀ hc₀).mp (h2card_le n)
  have hderiv_U_le (n : ℕ) :
      ∫ t in U n, |bvACDeriv a b (uSeq n) t| ≤ Real.sqrt (b - a) * Real.sqrt C₀ + C₀ / c₀ := by
    have hU_sub : U n ⊆ Ioo a b :=
      (iUnion₂_mono fun _ _ ↦ Ioo_subset_Icc_self).trans <|
        iUnion₂_subset fun _ hy ↦ Icc_subset_Ioo_of_mem_gridPts (hG'_sub n hy)
    have h1 : IntegrableOn (fun t ↦ |bvACDeriv a b (uSeq n) t - gSeq n t|) (U n) volume :=
      (IntegrableOn.mono_set ((hl2Seq n).integrable one_le_two) hU_sub).norm
    have h2 : IntegrableOn (fun t ↦ |gSeq n t|) (U n) volume :=
      ((hgSeq_int n).mono_set hU_sub).norm
    have htri : ∫ t in U n, |bvACDeriv a b (uSeq n) t| ≤
        (∫ t in U n, |bvACDeriv a b (uSeq n) t - gSeq n t|) + ∫ t in U n, |gSeq n t| := by
      rw [← integral_add h1 h2]
      exact setIntegral_mono_on (((integrableOn_bvACDeriv a b (uSeq n)).mono_set hU_sub).norm)
        (h1.add h2) ((G' n).measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo) fun t _ ↦ by
          simpa using abs_add_le (bvACDeriv a b (uSeq n) t - gSeq n t) (gSeq n t)
    have hcs : ∫ t in U n, |bvACDeriv a b (uSeq n) t - gSeq n t| ≤
        Real.sqrt (b - a) * Real.sqrt C₀ := by
      have hsub_ioo : ∫ t in U n, |bvACDeriv a b (uSeq n) t - gSeq n t| ≤
          ∫ t in Ioo a b, ‖ξLp n t‖ :=
        (setIntegral_mono_set ((hl2Seq n).integrable one_le_two).norm
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hU_sub)).trans_eq <|
          integral_congr_ae ((hl2Seq n).coeFn_toLp.symm.mono fun t ht ↦ by
            dsimp only at ht; change |bvACDeriv a b (uSeq n) t - gSeq n t| = ‖ξLp n t‖
            rw [ht, Real.norm_eq_abs])
      have hlp := Lp.integral_norm_le_mul_norm (ξLp n)
      simp only [Measure.restrict_apply_univ, Real.volume_Ioo] at hlp
      rw [show (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
          Real.sqrt (b - a) by
        norm_num
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
          Real.sqrt_eq_rpow]] at hlp
      exact hsub_ioo.trans (hlp.trans (mul_le_mul_of_nonneg_left (hξ_norm n)
        (Real.sqrt_nonneg _)))
    linarith [(le_add_of_nonneg_right (by positivity)).trans (hgrid_sum_le n)]
  let V_nn : ℝ≥0 := ⟨(Real.sqrt (b - a) * Real.sqrt C₀ + C₀ / c₀) + 2 * K * (C₀ / c₀ + 2),
    by positivity⟩
  have hv_le_K (n : ℕ) (x : ℝ) : |v n x| ≤ K := by
    dsimp only [v]; by_cases hx : x ∈ W n
    · rw [indicator_of_mem hx]; exact huRep_le n x
    · rw [indicator_of_notMem hx, abs_zero]; exact hK_nn
  have hv_var (n : ℕ) : eVariationOn (v n) (Icc a b) ≤ V_nn := by
    refine (eVariationOn_indicator_biUnion_Icc_le (hε_pos n) hK_nn (hG'_sub n)
      (fun x _ ↦ huRep_le n x) (integrableOn_bvACDeriv a b (uSeq n)).norm
      (fun _ ↦ abs_nonneg _) (huRep_inc n)).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (add_le_add (hderiv_U_le n)
      (mul_le_mul_of_nonneg_left (by linarith [h2card_le n]) (by positivity)))
  obtain ⟨φ₁, u_lim, hφ₁, hu_lim_bv_icc, hu_lim_pt, -, -⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc (a := a) (b := b) (M := K) (V := V_nn)
      (f := v) (fun n ↦ by simpa [Real.norm_eq_abs] using hv_le_K n a) hv_var
  have hu_lim_K : ∀ x ∈ Icc a b, |u_lim x| ≤ K := fun x hx ↦
    le_of_tendsto' ((continuous_abs.tendsto _).comp (hu_lim_pt x hx)) fun k ↦ hv_le_K (φ₁ k) x
  have hu_lim_memBV : MemBV volume (iooOpens a b) u_lim := by
    let u_ext := IccExtend hab.le (fun x : Icc a b ↦ u_lim x.1)
    have hext_bv : BoundedVariationOn u_ext univ :=
      BoundedVariationOn.IccExtend hu_lim_bv_icc hab.le
    have hae_ext : u_ext =ᵐ[volume.restrict (Ioo a b)] u_lim :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦
        IccExtend_of_mem hab.le (fun y : Icc a b ↦ u_lim y.1) (Ioo_subset_Icc_self hx)
    exact (memBV_congr_ae hae_ext).mp <| memBV_iff.mpr
      ⟨((hext_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
        isCompact_Icc).mono_set Ioo_subset_Icc_self, hext_bv.totalVariationOn_lt_top _⟩
  let u : L1Ioo a b := (memLp_one_iff_integrable.mpr hu_lim_memBV.integrableOn).toLp u_lim
  have hu_ae : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u_lim :=
    (memLp_one_iff_integrable.mpr hu_lim_memBV.integrableOn).coeFn_toLp
  have hu_bv : MemBV volume (iooOpens a b) u := (memBV_congr_ae hu_ae.symm).mp hu_lim_memBV
  have hu_K : MemLinftyLe a b K u := by
    rw [memLinftyLe_iff]
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hx hx_ioo
    rw [hx]; exact hu_lim_K x (Ioo_subset_Icc_self hx_ioo)
  obtain ⟨ξ₀, -, φ₂, hφ₂, hξ_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (u := fun k ↦ ξLp (φ₁ k))
      (fun k ↦ hξ_norm (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hu_lq : ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
      Tendsto (fun k ↦ eLpNorm (fun x ↦ (uSeq (φ k) : ℝ → ℝ) x - (u : ℝ → ℝ) x) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
    intro q hq1 hq_top
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    let C_bd : ℝ≥0 := ⟨2 * K, by positivity⟩
    have hv_tend : Tendsto (fun k ↦ eLpNorm (fun x ↦ v (φ k) x - u_lim x) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hq_top ?_
        (memLp_const (1 : ℝ)) (C := C_bd) ?_ ?_
      · exact Eventually.of_forall fun k ↦ ((huRep_cont (φ k)).measurable.indicator
          ((G' (φ k)).measurableSet_biUnion fun _ _ ↦ measurableSet_Icc)).aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp only [eNorm_one, mul_one, Real.eNorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal ((abs_sub (v (φ k) x) (u_lim x)).trans
          (by change _ ≤ 2 * K; linarith [hv_le_K (φ k) x, hu_lim_K x (Ioo_subset_Icc_self hx)]))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (hu_lim_pt x (Ioo_subset_Icc_self hx)).comp hφ₂.tendsto_atTop
    have hrem_tend : Tendsto (fun k ↦ eLpNorm (fun x ↦ uRep (φ k) x - v (φ k) x) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
      let S : ℕ → Set ℝ := fun k ↦ Ioo a b \ W (φ k)
      have hS_meas (k : ℕ) : MeasurableSet (S k) :=
        measurableSet_Ioo.diff ((G' (φ k)).measurableSet_biUnion fun _ _ ↦ measurableSet_Icc)
      have hvol_real : Tendsto (fun k ↦ volume.real (S k)) atTop (𝓝 0) := by
        have hupper : Tendsto (fun k ↦ 2 * ε (φ k) * (C₀ / (2 * c₀) + 2)) atTop (𝓝 0) := by
          simpa using ((hε_lim.comp hφ.tendsto_atTop).const_mul 2).mul_const (C₀ / (2 * c₀) + 2)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
          (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
        have hcard_k := hcard_le (φ k)
        exact (volume_real_sdiff_biUnion_Icc_le hab (hε_pos (φ k)) (hG'_sub (φ k))).trans
          (mul_le_mul_of_nonneg_left (by dsimp only [G, G'] at hcard_k; linarith)
            (mul_nonneg zero_le_two (hε_pos (φ k)).le))
      have hvol_enn : Tendsto (fun k ↦ (volume.restrict (Ioo a b)) (S k)) atTop (𝓝 0) := by
        have hconv (k : ℕ) :
            (volume.restrict (Ioo a b)) (S k) = ENNReal.ofReal (volume.real (S k)) := by
          rw [Measure.restrict_apply (hS_meas k), inter_eq_left.mpr sdiff_subset,
            Measure.real, ENNReal.ofReal_toReal
              (measure_ne_top_of_subset sdiff_subset (by simp [Real.volume_Ioo]))]
        simp_rw [hconv]; rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp hvol_real
      have hpow_tend : Tendsto (fun k ↦ ENNReal.ofReal K *
          ((volume.restrict (Ioo a b)) (S k)) ^ (1 / q.toReal)) atTop (𝓝 0) := by
        have hexp : 0 < 1 / q.toReal := div_pos zero_lt_one (ENNReal.toReal_pos hq0 hq_top)
        have hrpow :=
          ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto (0 : ℝ≥0∞)).comp hvol_enn
        rw [ENNReal.zero_rpow_of_pos hexp] at hrpow
        simpa using ENNReal.Tendsto.const_mul hrpow (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tend
        (fun _ ↦ zero_le) fun k ↦ ?_
      refine (eLpNorm_mono_ae (f := fun x ↦ uRep (φ k) x - v (φ k) x)
          (g := (S k).indicator fun _ ↦ K)
          ((huRep_cont (φ k)).aestronglyMeasurable.sub ((huRep_cont (φ k)).measurable.indicator
            ((G' (φ k)).measurableSet_biUnion fun _ _ ↦ measurableSet_Icc)).aestronglyMeasurable)
          ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [v]
        by_cases hxW : x ∈ W (φ k)
        · rw [indicator_of_mem hxW, sub_self, abs_zero,
            indicator_of_notMem (fun hm : x ∈ S k ↦ hm.2 hxW), abs_zero]
        · rw [indicator_of_notMem hxW, sub_zero, indicator_of_mem (⟨hx, hxW⟩ : x ∈ S k),
            abs_of_nonneg hK_nn]
          exact huRep_le (φ k) x
      · rw [eLpNorm_indicator_const (hS_meas k).nullMeasurableSet hq0 hq_top,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg hK_nn]
    have hsum := hrem_tend.add hv_tend
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun k ↦ ?_
    have hae_eq : (fun x ↦ (uSeq (φ k) : ℝ → ℝ) x - (u : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ uRep (φ k) x - v (φ k) x) + (fun x ↦ v (φ k) x - u_lim x) := by
      filter_upwards [huRep_ae (φ k), hu_ae] with x hx1 hx2
      dsimp only [Pi.add_apply]; rw [← hx1, hx2]; ring
    rw [eLpNorm_congr_ae hae_eq]; exact eLpNorm_add_le hq1
  have hu_l1 : Tendsto (uSeq ∘ φ) atTop (𝓝 u) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']; exact hu_lq 1 le_rfl ENNReal.one_ne_top
  let g : ℝ → ℝ := fun x ↦ bvACDeriv a b u x - (ξ₀ : ℝ → ℝ) x
  let γ : SignedMeasure (Ioo a b) := bvSingularPart a b u + lebesgueDensityMeasure a b g
  have hg_int : IntegrableOn g (Ioo a b) volume :=
    (integrableOn_bvACDeriv a b u).sub ((Lp.memLp ξ₀).integrable one_le_two)
  have hl2_lim : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp ξ₀).ae_eq (Eventually.of_forall fun x ↦ by dsimp only [g]; ring)
  have hadm_lim : IsLimitAdmissible a b K u γ :=
    (isLimitAdmissible_iff a b K u γ).mpr ⟨hu_bv, hu_K, g, hg_int, rfl, hl2_lim⟩
  have hγSeq_repr (k : ℕ) :
      γSeq (φ k) = bvDeriv a b (uSeq (φ k)) - lebesgueDensityMeasure a b (ξLp (φ k)) := by
    rw [hγSeq_eq (φ k)]
    nth_rw 1 [show gSeq (φ k) = fun x ↦ bvACDeriv a b (uSeq (φ k)) x -
        (bvACDeriv a b (uSeq (φ k)) x - gSeq (φ k) x) by ext x; ring]
    rw [lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b (uSeq (φ k)))
        ((hl2Seq (φ k)).integrable one_le_two),
      ← lebesgueDensityMeasure_congr_ae (hl2Seq (φ k)).coeFn_toLp,
      bvDeriv_eq_add_singularPart (uSeq (φ k)), (hw (φ k)).bvSingularPart_eq_zero, add_zero]
  have hγ_repr : γ = bvDeriv a b u - lebesgueDensityMeasure a b ξ₀ := by
    dsimp only [γ, g]
    rw [lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u)
      ((Lp.memLp ξ₀).integrable one_le_two), bvDeriv_eq_add_singularPart u]
    abel
  obtain ⟨hneg, hflat⟩ := tendsto_negSobolev_and_flat_of_bvDeriv_sub_weakL2 hab
    (fun k ↦ (hw (φ k)).memBV) hu_bv hu_lq hξ_weak hγSeq_repr hγ_repr
  exact ⟨φ, u, γ, g, hφ, ⟨hu_bv, hu_K⟩, ⟨hg_int, rfl, hl2_lim⟩, hadm_lim, hu_l1, hu_lq,
    hneg, hflat, (tendstoL1Flat_iff _ _ _ _ _ _).mpr ⟨hu_l1, hflat⟩⟩

/-- Sequential compactness in `L¹(a, b)` for uniformly bounded minimal approximate fracture
energies under `K < ∞`: if `minApproxEnergy a b c₀ K (ε n) (uSeq n) ≤ C₀` along `0 < ε n → 0`,
there exist a strictly increasing subsequence `φ` and `u ∈ BV(a, b)` with `|u| ≤ K` a.e. such
that `uSeq (φ k) → u` in `L¹(a, b)`. -/
theorem exists_subseq_compactness_minApproxEnergy {a b c₀ K C₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (uSeq : ℕ → L1Ioo a b)
    (hE : ∀ n, minApproxEnergy a b c₀ K (ε n) (uSeq n) ≤ (C₀ : EReal)) :
    ∃ (φ : ℕ → ℕ) (u : L1Ioo a b),
      StrictMono φ ∧ MemBV volume (iooOpens a b) u ∧ MemLinftyLe a b K u ∧
        Tendsto (uSeq ∘ φ) atTop (𝓝 u) := by
  have hex (n : ℕ) : ∃ γ : SignedMeasure (Ioo a b),
      approxEnergy a b c₀ K (ε n) (uSeq n) γ ≤ ((C₀ + 1 : ℝ) : EReal) := by
    have hlt := (hE n).trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one C₀))
    rw [minApproxEnergy_def, iInf_lt_iff] at hlt
    exact ⟨hlt.choose, hlt.choose_spec.le⟩
  choose γSeq hγSeq using hex
  obtain ⟨φ, u, -, -, hφ, ⟨hu_bv, hu_K⟩, -, -, hu_l1, -⟩ :=
    exists_subseq_compactness hab hc₀ hε_pos hε_lim uSeq γSeq hγSeq
  exact ⟨φ, u, hφ, hu_bv, hu_K, hu_l1⟩

end Papers.arxiv_2106_06470
