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

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `SBV²` Recovery Construction and `Γ`-Limsup Bound (`arXiv:2106.06470v2`)

Explicit linear-ramp recovery family `(u_ε, γ_ε)` around the finitely many jump points of
`u ∈ SBV²(a, b) ∩ L^∞(a, b)` for `K < ∞`, proving `L¹(a, b)` convergence of `u_ε → u`,
flat-norm convergence of `γ_ε → γ`, and the asymptotic energy upper bound as `ε → 0⁺` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».exists_nhdsGT_recovery_of_memSBV2`: continuous-parameter `𝓝[>] 0`
  recovery family `(uFam, γFam)` for admissible `(u, γ)` with `u ∈ SBV²(a, b)`.
- `Papers.«arxiv-2106.06470».seqGammaLimsup_le_limitEnergy_of_memSBV2`: sequential `Γ`-upper
  limit estimate `seqGammaLimsup a b c₀ K ε u γ ≤ limitEnergy a b c₀ K u γ` for `u ∈ SBV²(a, b)`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, Proposition `SBVupperbpundestimate`
  (`main.tex:1221–1380`) and inline recovery-sequence figure (`main.tex:1251–1339`).

## Formalization notes

None.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology Distributions

namespace Papers.arxiv_2106_06470

/-! ### 1. Pointwise `L^∞` bound and `SBV²` integral-plus-jump structure -/

private lemma tendsto_sum_finset {α : Type*} (s : Finset α) {l : Filter ℝ} {f : α → ℝ → ℝ}
    {L : α → ℝ} (hf : ∀ y ∈ s, Tendsto (f y) l (𝓝 (L y))) :
    Tendsto (fun ε ↦ ∑ y ∈ s, f y ε) l (𝓝 (∑ y ∈ s, L y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma integrable_sum_finset {α : Type*} (s : Finset α) {μ : Measure ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ y ∈ s, Integrable (f y) μ) :
    Integrable (fun x ↦ ∑ y ∈ s, f y x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y₀ s hy₀ ih =>
    simp only [Finset.sum_insert hy₀]
    exact (hf y₀ (Finset.mem_insert_self y₀ s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma setIntegral_sum_finset {α : Type*} (s : Finset α) {A : Set ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ y ∈ s, IntegrableOn (f y) A volume) :
    ∫ x in A, (∑ y ∈ s, f y x) = ∑ y ∈ s, ∫ x in A, f y x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y₀ s hy₀ ih =>
    simp only [Finset.sum_insert hy₀]
    rw [integral_add (hf y₀ (Finset.mem_insert_self y₀ s))
      (integrable_sum_finset s fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

private lemma integrable_indicator_Ioo_const (p q c : ℝ) :
    Integrable ((Ioo p q).indicator (fun _ ↦ c)) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))

private lemma integrableOn_Ioo_of_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) (p q : ℝ) :
    IntegrableOn φ (Ioo p q) volume :=
  (hφ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma nonneg_and_abs_le_of_memLinftyLe_rightContinuous {a b K : ℝ} (hab : a < b)
    {u uR : ℝ → ℝ} (hK : MemLinftyLe a b K u) (huR_rc : ∀ x, ContinuousWithinAt uR (Ici x) x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) :
    0 ≤ K ∧ ∀ x ∈ Ioo a b, |uR x| ≤ K := by
  have hKR : ∀ᵐ x ∂volume.restrict (Ioo a b), |uR x| ≤ K := by
    filter_upwards [(memLinftyLe_iff u).mp hK, huR_ae] with x hx hxu; rwa [hxu]
  have hne : (ae (volume.restrict (Ioo a b))).NeBot := by
    rw [ae_neBot]; intro hzero
    have hvol := congrArg (fun μ : Measure ℝ ↦ μ (Ioo a b)) hzero
    simp only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] at hvol
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol; linarith
  obtain ⟨x₀, hx₀⟩ := hKR.exists
  refine ⟨(abs_nonneg _).trans hx₀, fun x hx ↦ ?_⟩
  by_contra hgt; push Not at hgt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (continuous_abs.continuousAt.comp_continuousWithinAt (huR_rc x))
    (|uR x| - K) (sub_pos.mpr hgt)
  let r := min (x + δ) b
  have hxr : x < r := lt_min (lt_add_of_pos_right x hδ) hx.2
  have hsub : Ioo x r ⊆ Ioo a b := fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans_le (min_le_right _ _)⟩
  have hpos : volume (Ioo x r) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxr)).ne'
  have hgt_sub : ∀ᵐ z ∂volume.restrict (Ioo x r), K < |uR z| :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ by
      have hd : dist z x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
        linarith [hz.2.trans_le (min_le_left _ _)]
      have hb := hball hz.1.le hd
      dsimp only [Function.comp_apply] at hb
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).1]
  have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo x r), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hKR, hgt_sub] with z hle hlt
      using hlt.not_ge hle
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  have hm0 := congrArg (fun μ : Measure ℝ ↦ μ (Ioo x r)) hfalse
  simp only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] at hm0
  exact hpos hm0

private lemma signedIntegralIoo_finset_sum_dirac {a b : ℝ} (F : Finset ℝ)
    (hF : ∀ y ∈ F, y ∈ Ioo a b) (c : ℝ → ℝ) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Ioo a b))
    {M : ℝ} (hM : ∀ x ∈ Ioo a b, |φ x| ≤ M) :
    signedIntegralIoo
      (∑ y ∈ F.attach, c y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) φ =
      ∑ y ∈ F, c y * φ y := by
  classical
  have hsub : ∀ S : Finset (Ioo a b),
      signedIntegralIoo (∑ y ∈ S, c y.1 • (Measure.dirac y).toSignedMeasure) φ =
        ∑ y ∈ S, c y.1 * φ y.1 := fun S ↦ by
    refine Finset.induction_on S (by simp [signedIntegralIoo_zero_measure]) fun y₀ s hy₀ ih ↦ ?_
    rw [Finset.sum_insert hy₀, Finset.sum_insert hy₀,
      signedIntegralIoo_measure_add (integrable_of_continuousOn_bounded hφc hM)
        (integrable_of_continuousOn_bounded hφc hM),
      signedIntegralIoo_measure_smul (c y₀.1) (integrable_of_continuousOn_bounded hφc hM),
      signedIntegralIoo_dirac, ih]
  let emb : {y : ℝ // y ∈ F} ↪ Ioo a b :=
    ⟨fun y ↦ ⟨y.1, hF y.1 y.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : Ioo a b ↦ z.1) h)⟩
  have hmap : (∑ y ∈ F.attach, c y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) =
      ∑ z ∈ F.attach.map emb, c z.1 • (Measure.dirac z).toSignedMeasure := by
    rw [Finset.sum_map]; rfl
  rw [hmap, hsub, Finset.sum_map]; exact Finset.sum_attach F (fun y ↦ c y * φ y)

private lemma sbv2_rep_and_singularPart {a b : ℝ} (hab : a < b) {u uR : ℝ → ℝ}
    (hu_bv : MemBV volume (iooOpens a b) u) (hu_cantor : bvCantorPart a b u = 0)
    (hJ_fin : (approxJumpSet a b u).Finite)
    (huR_bv : BoundedVariationOn uR univ) (huR_rlim : ∀ x, uR.rightLim x = uR x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) :
    let F := hJ_fin.toFinset
    (∀ x ∈ Ioo a b, uR x = uR a + (∫ t in a..x, bvACDeriv a b u t) +
        ∑ y ∈ F, if y ≤ x then approxJump u y else 0) ∧
      bvSingularPart a b u =
        ∑ y ∈ F.attach,
          approxJump u y.1 •
            (Measure.dirac ⟨y.1, (hJ_fin.mem_toFinset.mp y.2).1⟩).toSignedMeasure := by
  classical
  let F := hJ_fin.toFinset
  have hF_ioo : ∀ y ∈ F, y ∈ Ioo a b := fun y hy ↦ (hJ_fin.mem_toFinset.mp hy).1
  obtain ⟨u_a, u_j, u_c, -, hsum_uR, hua_ac, -, -, -, hua_rn, huj_def, huj_bv, huj_dsm,
    huc_cont, huc_bv, huc_dsm⟩ :=
    exists_three_part_decomposition_Ioo hab hu_bv huR_bv (fun x _ ↦ huR_rlim x) huR_ae
  have huc_const : ∃ C : ℝ, ∀ x ∈ Ioo a b, u_c x = C := by
    obtain ⟨vR, -, -, -, -, -, hvR_ae, hvR_var, -⟩ :=
      exists_rightContinuous_univ_bv_rep_Ioo hab huc_bv
    have htv_zero : (totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u_c).toReal = 0 := by
      rw [← radonNorm_derivSignedMeasure huc_bv, huc_dsm, ← bvCantorPart_def, hu_cantor,
        SignedMeasure.radonNorm_zero]
    let x₀ := (a + b) / 2
    have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    have hvR_eq : ∀ x ∈ Ioo a b, vR x = vR x₀ := fun x hx ↦ by
      have hle := (memLp_top_Ioo_of_memBV huc_bv).2 vR hvR_var x hx x₀ hx₀
      rw [htv_zero] at hle; exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    have huc_ae : u_c =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ vR x₀ :=
      hvR_ae.symm.trans (ae_restrict_of_forall_mem measurableSet_Ioo hvR_eq)
    refine ⟨vR x₀, fun x hx ↦ ?_⟩
    by_contra hne
    have hc_at : ContinuousWithinAt (fun z ↦ |u_c z - vR x₀|) (Ioo a b) x :=
      (continuous_abs.comp_continuousOn
        ((huc_cont.mono Ioo_subset_Icc_self).sub continuousOn_const)) x hx
    have hev : ∀ᶠ z in 𝓝[Ioo a b] x, 0 < |u_c z - vR x₀| :=
      (tendsto_order.mp hc_at).1 0 (abs_pos.mpr (sub_ne_zero.mpr hne))
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx), Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let l := max a (x - δ); let r := min b (x + δ)
    have hlr : l < r := by
      dsimp [l, r]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hx.1.trans hx.2, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
    have hsub : Ioo l r ⊆ Ioo a b := fun z hz ↦
      ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
    have hne_sub : ∀ᵐ z ∂volume.restrict (Ioo l r), u_c z ≠ vR x₀ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ sub_ne_zero.mp <| abs_pos.mp <|
        hball <| by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right a (x - δ)).trans_lt hz.1],
            by linarith [hz.2.trans_le (min_le_right b (x + δ))]⟩
    have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo l r), False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huc_ae, hne_sub] with z h1 h2
        using h2 h1
    rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
    have hm0 := congrArg (fun μ : Measure ℝ ↦ μ (Ioo l r)) hfalse
    simp only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] at hm0
    rw [Real.volume_Ioo] at hm0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)).ne' hm0
  obtain ⟨C, hC⟩ := huc_const
  have hua_deriv_ae : deriv u_a =ᵐ[volume.restrict (Ioo a b)] bvACDeriv a b u := by
    have hua_rn' : ∀ᵐ x : Ioo a b ∂lebesgueIoo a b, deriv u_a x.1 = bvACDeriv a b u x.1 :=
      hua_rn.mono fun x hx ↦ by
        rw [bvACDeriv_apply, bvDeriv_def, measureACDensity_apply, dite_eq_left x.2, hx]
    exact ae_lebesgueIoo_iff.mp hua_rn'
  have huj_fin : ∀ x : ℝ, u_j x = ∑ y ∈ F, if y ≤ x then approxJump u y else 0 := fun x ↦ by
    rw [huj_def x]
    let S := F.filter (· ≤ x)
    let e : {y : ℝ // y ∈ approxJumpSet a b u ∧ y ≤ x} ≃ {y : ℝ // y ∈ S} :=
      { toFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨hJ_fin.mem_toFinset.mpr y.2.1, y.2.2⟩⟩
        invFun := fun y ↦
          ⟨y.1, hJ_fin.mem_toFinset.mp (Finset.mem_filter.mp y.2).1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    calc (∑' y : {y : ℝ // y ∈ approxJumpSet a b u ∧ y ≤ x}, approxJump u y.1)
        = ∑' y : {y : ℝ // y ∈ S}, approxJump u y.1 :=
          e.tsum_eq (fun y : {y : ℝ // y ∈ S} ↦ approxJump u y.1)
      _ = ∑ y ∈ S, approxJump u y := Finset.tsum_subtype' S (approxJump u)
      _ = ∑ y ∈ F, if y ≤ x then approxJump u y else 0 := Finset.sum_filter _ _
  have hua_int_eq : ∀ x ∈ Ioo a b, u_a x = u_a a + ∫ t in a..x, bvACDeriv a b u t := fun x hx ↦ by
    have hac_ax : AbsolutelyContinuousOnInterval u_a a x :=
      hua_ac.mono
        (by rw [uIcc_of_le hx.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hx.2.le)
    have hcongr : ∫ t in a..x, deriv u_a t = ∫ t in a..x, bvACDeriv a b u t := by
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le) hua_deriv_ae)
    linarith [hac_ax.integral_deriv_eq_sub, hcongr]
  have huR_a_eq : uR a = u_a a + C := by
    have hne : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
    have ht1 : Tendsto uR (𝓝[>] a) (𝓝 (uR a)) := by
      simpa [huR_rlim a] using huR_bv.tendsto_rightLim a
    have hev_F : ∀ᶠ x in 𝓝[>] a, ∀ y ∈ F, x < y := by
      rw [Filter.eventually_all_finset]; intro y hy
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT (hF_ioo y hy).1) fun _ hx ↦ hx.2
    have hle_nhds : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    have hcont_ua : ContinuousOn u_a (Icc a b) := by
      simpa [uIcc_of_le hab.le] using hua_ac.continuousOn
    have ht2 : Tendsto uR (𝓝[>] a) (𝓝 (u_a a + C)) := by
      refine (((hcont_ua a (left_mem_Icc.mpr hab.le)).tendsto.mono_left hle_nhds).add
        tendsto_const_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab, hev_F] with x hx hxF
      have hj0 : u_j x = 0 := by
        rw [huj_fin x]
        exact Finset.sum_eq_zero fun y hy ↦
          ite_eq_right_iff.mpr fun hyx ↦ ((hxF y hy).not_ge hyx).elim
      rw [hsum_uR x hx, hj0, hC x hx]; ring
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨fun x hx ↦ by rw [hsum_uR x hx, hua_int_eq x hx, huj_fin x, hC x hx]; linarith, ?_⟩
  rw [bvSingularPart_eq_jump_add_cantor, hu_cantor, add_zero, bvJumpPart_def, ← huj_dsm]
  refine signedMeasure_ext_of_testFunction_Ioo fun ψ ↦ ?_
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hRHS : ∫ᵛ z : Ioo a b, ψ z.1 ∂[mul ℝ ℝ; ∑ y ∈ F.attach, approxJump u y.1 •
      (Measure.dirac ⟨y.1, (hJ_fin.mem_toFinset.mp y.2).1⟩).toSignedMeasure] =
      ∑ y ∈ F, approxJump u y * ψ y := by
    rw [← signedIntegralIoo_eq_integral_mul
      (integrable_of_continuousOn_bounded ψ.continuous.continuousOn fun x _ ↦ hMψ x)]
    exact signedIntegralIoo_finset_sum_dirac F hF_ioo (approxJump u) ψ.continuous.continuousOn
      fun x _ ↦ hMψ x
  have h₁ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure huj_bv ψ
  have hdψ_compl : ∀ x ∉ Ioo a b, deriv (ψ : ℝ → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset (tsupport_deriv_subset hm))
  have hdψ_int : Integrable (deriv (ψ : ℝ → ℝ)) volume :=
    ((ψ.contDiff.of_le (by simp)).continuous_deriv le_rfl).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.deriv)
  have hLHS_int : ∫ x, deriv ψ x * u_j x = -∑ y ∈ F, approxJump u y * ψ y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) fun x hx ↦ by
      rw [hdψ_compl x hx, zero_mul]]
    have hcongr : ∀ x ∈ Ioo a b, deriv ψ x * u_j x =
        ∑ y ∈ F, (Ici y).indicator (fun t ↦ approxJump u y * deriv ψ t) x := fun x _ ↦ by
      rw [huj_fin x, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hyx
      · rw [indicator_of_mem hyx]; ring
      · rw [indicator_of_notMem hyx, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_sum_finset F fun y _ ↦
        ((hdψ_int.const_mul (approxJump u y)).indicator measurableSet_Ici).integrableOn]
    have hsum_neg : (∑ y ∈ F, ∫ x in Ioo a b,
        (Ici y).indicator (fun t ↦ approxJump u y * deriv ψ t) x) =
        ∑ y ∈ F, -(approxJump u y * ψ y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_ioo := hF_ioo y hy
      rw [setIntegral_indicator measurableSet_Ici]
      have hinter : Ioo a b ∩ Ici y = Ico y b := by
        ext z; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun ⟨⟨_, hzb⟩, hyz⟩ ↦ ⟨hyz, hzb⟩,
          fun ⟨hyz, hzb⟩ ↦ ⟨⟨hy_ioo.1.trans_le hyz, hzb⟩, hyz⟩⟩
      rw [hinter, integral_const_mul, setIntegral_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hy_ioo.2.le]
      have hψ1 : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff.of_le (by simp)
      have hftc := intervalIntegral.integral_deriv_eq_sub' (a := y) (b := b) (ψ : ℝ → ℝ) rfl
        (fun x _ ↦ hψ1.differentiable one_ne_zero x)
        (hψ1.continuous_deriv le_rfl).continuousOn
      have hψb : ψ b = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ (ψ.tsupport_subset hm).2.ne rfl
      rw [hftc, hψb, zero_sub, mul_neg]
    rw [hsum_neg, Finset.sum_neg_distrib]
  rw [hRHS]; linarith [h₁, hLHS_int]

/-! ### 2. Separated jump windows and explicit linear-ramp recovery family -/

private abbrev outerWin (ε y : ℝ) : Set ℝ := Ioo (y - ε ^ 2 - 2 * ε) (y + ε ^ 2 + 2 * ε)
private abbrev midWin (ε y : ℝ) : Set ℝ := Ioo (y - ε ^ 2 - ε) (y + ε ^ 2 + ε)
private abbrev innerWin (ε y : ℝ) : Set ℝ := Ioo (y - ε ^ 2) (y + ε ^ 2)
private def sbvJumpUnion (F : Finset ℝ) (ε : ℝ) : Set ℝ := ⋃ y ∈ F, outerWin ε y

private noncomputable def rampSlope (uR : ℝ → ℝ) (ε y : ℝ) : ℝ :=
  (uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)) / (2 * ε ^ 2)

private def IsJumpSeparated (F : Finset ℝ) (a b ε : ℝ) : Prop :=
  0 < ε ∧ (∀ y ∈ F, a < y - ε ^ 2 - 2 * ε ∧ y + ε ^ 2 + 2 * ε < b) ∧
    ∀ y₁ ∈ F, ∀ y₂ ∈ F, y₁ ≠ y₂ → 2 * ε ^ 2 + 4 * ε < |y₁ - y₂|

private lemma eventually_isJumpSeparated (F : Finset ℝ) {a b : ℝ}
    (hF : ∀ y ∈ F, y ∈ Ioo a b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsJumpSeparated F a b ε := by
  classical
  have ht1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 + 2 * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 + 2 * ε) :=
      (continuous_pow 2).add (continuous_const.mul continuous_id)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2 + 4 * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ 2 * ε ^ 2 + 4 * ε) :=
      (continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ y ∈ F, a < y - ε ^ 2 - 2 * ε ∧ y + ε ^ 2 + 2 * ε < b := by
    rw [Filter.eventually_all_finset]; intro y hy
    have hpos : 0 < min (y - a) (b - y) :=
      lt_min (sub_pos.mpr (hF y hy).1) (sub_pos.mpr (hF y hy).2)
    filter_upwards [(tendsto_order.mp ht1).2 _ hpos] with ε hε
    exact ⟨by linarith [lt_min_iff.mp hε], by linarith [lt_min_iff.mp hε]⟩
  have hev_sep : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ p ∈ F.offDiag, 2 * ε ^ 2 + 4 * ε < |p.1 - p.2| := by
    rw [Filter.eventually_all_finset]; intro p hp
    exact (tendsto_order.mp ht2).2 _
      (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2))
  filter_upwards [self_mem_nhdsWithin, hev_bd, hev_sep] with ε hε hbd hsep
  exact ⟨hε, hbd, fun y₁ hy₁ y₂ hy₂ hne ↦ hsep (y₁, y₂) (Finset.mem_offDiag.mpr ⟨hy₁, hy₂, hne⟩)⟩

private lemma IsJumpSeparated.pairwiseDisjoint_Icc {F : Finset ℝ} {a b ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) :
    (F : Set ℝ).PairwiseDisjoint (fun y ↦ Icc (y - ε ^ 2 - 2 * ε) (y + ε ^ 2 + 2 * ε)) := by
  intro y₁ hy₁ y₂ hy₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
  have hd := hsep.2.2 y₁ hy₁ y₂ hy₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hd; linarith [hz₁.2, hz₂.1]
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hd; linarith [hz₁.1, hz₂.2]

private lemma IsJumpSeparated.pairwiseDisjoint_outerWin {F : Finset ℝ} {a b ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) : (F : Set ℝ).PairwiseDisjoint (outerWin ε) :=
  hsep.pairwiseDisjoint_Icc.mono fun _ ↦ Ioo_subset_Icc_self

private lemma IsJumpSeparated.pairwiseDisjoint_midWin {F : Finset ℝ} {a b ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) : (F : Set ℝ).PairwiseDisjoint (midWin ε) :=
  hsep.pairwiseDisjoint_outerWin.mono fun _ _ hz ↦
    ⟨by linarith [hz.1, hsep.1], by linarith [hz.2, hsep.1]⟩

private noncomputable def sbvDerivDensity (F : Finset ℝ) (a b : ℝ) (u uR : ℝ → ℝ)
    (ε x : ℝ) : ℝ :=
  (Ioo a b \ sbvJumpUnion F ε).indicator (bvACDeriv a b u) x +
    ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) x

private noncomputable def sbvEigDensity (F : Finset ℝ) (a b : ℝ) (g uR : ℝ → ℝ)
    (ε x : ℝ) : ℝ :=
  (Ioo a b \ sbvJumpUnion F ε).indicator g x +
    ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) x

private noncomputable def sbvRecoveryFun (F : Finset ℝ) (a b : ℝ) (u uR : ℝ → ℝ)
    (ε x : ℝ) : ℝ :=
  uR a + ∫ t in a..x, sbvDerivDensity F a b u uR ε t

private lemma measurableSet_sbvJumpUnion (F : Finset ℝ) (ε : ℝ) :
    MeasurableSet (sbvJumpUnion F ε) :=
  Finset.measurableSet_biUnion F fun _ _ ↦ measurableSet_Ioo

private lemma integrable_sbvDerivDensity (F : Finset ℝ) (a b : ℝ) (u uR : ℝ → ℝ) (ε : ℝ) :
    Integrable (sbvDerivDensity F a b u uR ε) volume :=
  ((integrable_indicator_iff (measurableSet_Ioo.diff (measurableSet_sbvJumpUnion F ε))).mpr
    ((integrableOn_bvACDeriv a b u).mono_set sdiff_subset)).add
    (integrable_sum_finset F fun y _ ↦
      integrable_indicator_Ioo_const (y - ε ^ 2) (y + ε ^ 2) (rampSlope uR ε y))

private lemma integrableOn_sbvEigDensity (F : Finset ℝ) {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) (uR : ℝ → ℝ) (ε : ℝ) :
    IntegrableOn (sbvEigDensity F a b g uR ε) (Ioo a b) volume :=
  (((integrable_indicator_iff (measurableSet_Ioo.diff (measurableSet_sbvJumpUnion F ε))).mpr
    (hg.mono_set sdiff_subset)).add
    (integrable_sum_finset F fun y _ ↦
      integrable_indicator_Ioo_const (y - ε ^ 2) (y + ε ^ 2) (rampSlope uR ε y))).integrableOn

private lemma ac_and_integrableOn_sbvRecoveryFun {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (u uR : ℝ → ℝ) (ε : ℝ) :
    AbsolutelyContinuousOnInterval (sbvRecoveryFun F a b u uR ε) a b ∧
      IntegrableOn (sbvRecoveryFun F a b u uR ε) (Ioo a b) volume := by
  have hw := integrable_sbvDerivDensity F a b u uR ε
  have hac : AbsolutelyContinuousOnInterval (sbvRecoveryFun F a b u uR ε) a b :=
    ((LipschitzWith.const (uR a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hw.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hcont : ContinuousOn (sbvRecoveryFun F a b u uR ε) (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hac.continuousOn
  exact ⟨hac, (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self⟩

private noncomputable def sbvRecoveryLp {a b : ℝ} (hab : a < b) (F : Finset ℝ) (u uR : ℝ → ℝ)
    (ε : ℝ) : L1Ioo a b :=
  (memLp_one_iff_integrable.mpr (ac_and_integrableOn_sbvRecoveryFun hab F u uR ε).2).toLp
    (sbvRecoveryFun F a b u uR ε)

private lemma sbvDensity_sub_eq_sum {F : Finset ℝ} {a b ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) (h uR : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    ((Ioo a b \ sbvJumpUnion F ε).indicator h t +
        ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t) - h t =
      ∑ y ∈ F, ((innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t -
        (outerWin ε y).indicator h t) := by
  have hε := hsep.1
  by_cases htU : t ∈ sbvJumpUnion F ε
  · rw [indicator_of_notMem (show t ∉ Ioo a b \ sbvJumpUnion F ε from fun hm ↦ hm.2 htU),
      zero_add]
    rw [sbvJumpUnion, mem_iUnion₂] at htU; obtain ⟨y₀, hy₀, hty₀⟩ := htU
    have hsum_h : ∑ y ∈ F, (outerWin ε y).indicator h t = h t := by
      rw [Finset.sum_eq_single y₀
        (fun y hy hne ↦ indicator_of_notMem
          (Set.disjoint_left.mp (hsep.pairwiseDisjoint_outerWin hy₀ hy (Ne.symm hne)) hty₀) _)
        (fun hm ↦ (hm hy₀).elim), indicator_of_mem hty₀]
    rw [Finset.sum_sub_distrib, hsum_h]
  · rw [indicator_of_mem (show t ∈ Ioo a b \ sbvJumpUnion F ε from ⟨ht, htU⟩)]
    have h0a : ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t = 0 :=
      Finset.sum_eq_zero fun y hy ↦ indicator_of_notMem
        (fun hm ↦ htU (mem_biUnion hy ⟨by linarith [hm.1], by linarith [hm.2]⟩)) _
    have h0b : ∑ y ∈ F, (outerWin ε y).indicator h t = 0 :=
      Finset.sum_eq_zero fun y hy ↦ indicator_of_notMem (fun hm ↦ htU (mem_biUnion hy hm)) _
    rw [h0a, Finset.sum_sub_distrib, h0a, h0b]; ring

private lemma sbvRecoveryFun_w11_and_piecewise {a b K : ℝ} (hab : a < b) {u uR : ℝ → ℝ}
    (hJ_fin : (approxJumpSet a b u).Finite) (huR_bound : ∀ x ∈ Ioo a b, |uR x| ≤ K)
    (huR_rep : ∀ x ∈ Ioo a b, uR x = uR a + (∫ t in a..x, bvACDeriv a b u t) +
      ∑ y ∈ hJ_fin.toFinset, if y ≤ x then approxJump u y else 0)
    {ε : ℝ} (hsep : IsJumpSeparated hJ_fin.toFinset a b ε) :
    let F := hJ_fin.toFinset
    let u_ε := sbvRecoveryFun F a b u uR ε
    MemW11Ioo a b u_ε ∧
      bvACDeriv a b u_ε =ᵐ[volume.restrict (Ioo a b)] sbvDerivDensity F a b u uR ε ∧
      (∀ x ∈ Ioo a b \ sbvJumpUnion F ε, u_ε x = uR x) ∧
      (∀ x ∈ Ioo a b, |u_ε x| ≤ K) := by
  classical
  let F := hJ_fin.toFinset
  let w_ε := sbvDerivDensity F a b u uR ε
  let u_ε := sbvRecoveryFun F a b u uR ε
  have hε : 0 < ε := hsep.1
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hw_int : Integrable w_ε volume := integrable_sbvDerivDensity F a b u uR ε
  have hu_ac := (ac_and_integrableOn_sbvRecoveryFun hab F u uR ε).1
  have hderiv_ae : deriv u_ε =ᵐ[volume.restrict (Ioo a b)] w_ε := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hw_int.locallyIntegrable]
      with x hx _
    have hd : HasDerivAt u_ε (0 + w_ε x) x := (hasDerivAt_const x (uR a)).add (hx a)
    rw [zero_add] at hd; exact hd.deriv
  have hu_w11 : MemW11Ioo a b u_ε :=
    (memW11Ioo_iff_exists_absolutelyContinuous hab).mpr
      ⟨u_ε, hu_ac, hw_int.integrableOn.congr_fun_ae hderiv_ae.symm, Filter.EventuallyEq.rfl⟩
  have hbv_deriv_ae : bvACDeriv a b u_ε =ᵐ[volume.restrict (Ioo a b)] w_ε :=
    (MemW11Ioo.deriv_ae_eq_bvACDeriv hab hu_ac Filter.EventuallyEq.rfl).symm.trans hderiv_ae
  have hjump_int : ∀ y ∈ F,
      ∫ t in outerWin ε y, ((innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t -
        (outerWin ε y).indicator (bvACDeriv a b u) t) = approxJump u y := fun y hy ↦ by
    let l_y := y - ε ^ 2 - 2 * ε; let r_y := y + ε ^ 2 + 2 * ε
    have hly_ioo : l_y ∈ Ioo a b :=
      ⟨(hsep.2.1 y hy).1, by dsimp [l_y]; linarith [(hsep.2.1 y hy).2]⟩
    have hry_ioo : r_y ∈ Ioo a b :=
      ⟨by dsimp [r_y]; linarith [(hsep.2.1 y hy).1], (hsep.2.1 y hy).2⟩
    have hlry : l_y ≤ r_y := by dsimp [l_y, r_y]; linarith
    have hin_sub : innerWin ε y ⊆ outerWin ε y := fun z hz ↦
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hint2 : IntegrableOn ((outerWin ε y).indicator (bvACDeriv a b u))
        (outerWin ε y) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr ((integrableOn_bvACDeriv a b u).mono_set
        (fun z hz ↦ ⟨hly_ioo.1.trans hz.1, hz.2.trans hry_ioo.2⟩))).integrableOn
    rw [integral_sub (integrable_indicator_Ioo_const _ _ _).integrableOn hint2,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hin_sub, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
      show y + ε ^ 2 - (y - ε ^ 2) = 2 * ε ^ 2 by ring, rampSlope,
      mul_div_cancel₀ _ (by positivity), setIntegral_indicator measurableSet_Ioo, inter_self]
    have hu'_ii_a : IntervalIntegrable (bvACDeriv a b u) volume a l_y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hly_ioo.1.le).mpr
        ((integrableOn_bvACDeriv a b u).mono_set (fun z hz ↦ ⟨hz.1, hz.2.trans_lt hly_ioo.2⟩))
    have hu'_ii_b : IntervalIntegrable (bvACDeriv a b u) volume l_y r_y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlry).mpr
        ((integrableOn_bvACDeriv a b u).mono_set
          (fun z hz ↦ ⟨hly_ioo.1.trans hz.1, hz.2.trans_lt hry_ioo.2⟩))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hu'_ii_a hu'_ii_b
    have h_u'_int : ∫ t in outerWin ε y, bvACDeriv a b u t =
        (∫ t in a..r_y, bvACDeriv a b u t) - ∫ t in a..l_y, bvACDeriv a b u t := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlry]; linarith
    have hsum_diff : (∑ z ∈ F, if z ≤ r_y then approxJump u z else 0) -
        (∑ z ∈ F, if z ≤ l_y then approxJump u z else 0) = approxJump u y := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y]
      · split_ifs <;> linarith
      · intro z hz hne
        have hd := hsep.2.2 z hz y hy hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hd; split_ifs <;> linarith
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hd; split_ifs <;> linarith
      · exact fun h ↦ (h hy).elim
    have hrep_r := huR_rep r_y hry_ioo; have hrep_l := huR_rep l_y hly_ioo
    linarith
  have heq_outside : ∀ x ∈ Ioo a b \ sbvJumpUnion F ε, u_ε x = uR x := fun x ⟨hx, hxU⟩ ↦ by
    have hu'_int_ax : IntegrableOn (bvACDeriv a b u) (Ioo a x) volume :=
      (integrableOn_bvACDeriv a b u).mono_set (Ioo_subset_Ioo_right hx.2.le)
    have hsub_int : ∫ t in a..x, w_ε t =
        (∫ t in a..x, bvACDeriv a b u t) + ∫ t in Ioo a x, (w_ε t - bvACDeriv a b u t) := by
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        integral_sub hw_int.integrableOn hu'_int_ax]; ring
    have hpiece_int (y : ℝ) (hy : y ∈ F) :
        IntegrableOn (fun t ↦ (innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t -
          (outerWin ε y).indicator (bvACDeriv a b u) t) (Ioo a x) volume :=
      ((integrable_indicator_Ioo_const (y - ε ^ 2) (y + ε ^ 2) (rampSlope uR ε y)).sub
        ((integrable_indicator_iff measurableSet_Ioo).mpr
          ((integrableOn_bvACDeriv a b u).mono_set fun z hz ↦
            ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans (hsep.2.1 y hy).2⟩))).integrableOn
    have hcongr_ax : ∫ t in Ioo a x, (w_ε t - bvACDeriv a b u t) =
        ∑ y ∈ F, ∫ t in Ioo a x,
          ((innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t -
            (outerWin ε y).indicator (bvACDeriv a b u) t) := by
      dsimp only [w_ε, sbvDerivDensity]
      rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        sbvDensity_sub_eq_sum hsep (bvACDeriv a b u) uR ⟨ht.1, ht.2.trans_le hx.2.le⟩,
        setIntegral_sum_finset F hpiece_int]
    have hterm_ax : ∀ y ∈ F,
        ∫ t in Ioo a x, ((innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t -
          (outerWin ε y).indicator (bvACDeriv a b u) t) =
          if y ≤ x then approxJump u y else 0 := fun y hy ↦ by
      have hx_not_y : x ∉ outerWin ε y := fun hm ↦ hxU (mem_biUnion hy hm)
      split_ifs with hyx
      · have hry_le : y + ε ^ 2 + 2 * ε ≤ x := by
          by_contra hlt; push Not at hlt; exact hx_not_y ⟨by linarith, hlt⟩
        have hout_sub : outerWin ε y ⊆ Ioo a x := fun z hz ↦
          ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans_le hry_le⟩
        let f : ℝ → ℝ := fun t ↦ (innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t -
          (outerWin ε y).indicator (bvACDeriv a b u) t
        have hrestrict : ∫ t in Ioo a x, f t = ∫ t in outerWin ε y, f t := by
          rw [← integral_indicator measurableSet_Ioo,
            ← integral_indicator (s := outerWin ε y) measurableSet_Ioo]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          by_cases hto : t ∈ outerWin ε y
          · exact (indicator_of_mem (hout_sub hto) f).trans (indicator_of_mem hto f).symm
          · have hti : t ∉ innerWin ε y := fun hm ↦ hto ⟨by linarith [hm.1], by linarith [hm.2]⟩
            rw [indicator_of_notMem hto]
            by_cases hta : t ∈ Ioo a x
            · rw [indicator_of_mem hta]; dsimp only [f]
              rw [indicator_of_notMem hti, indicator_of_notMem hto, sub_self]
            · rw [indicator_of_notMem hta]
        rw [hrestrict, hjump_int y hy]
      · push Not at hyx
        have hx_le : x ≤ y - ε ^ 2 - 2 * ε := by
          by_contra hgt; push Not at hgt; exact hx_not_y ⟨hgt, by linarith⟩
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have ht_out : t ∉ outerWin ε y := fun hm ↦ (ht.2.trans_le hx_le).not_gt hm.1
        have ht_in : t ∉ innerWin ε y := fun hm ↦ ht_out ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [indicator_of_notMem ht_in, indicator_of_notMem ht_out, sub_self]
    dsimp [u_ε, sbvRecoveryFun]
    rw [hsub_int, hcongr_ax, Finset.sum_congr rfl hterm_ax, huR_rep x hx]; ring
  have hbound : ∀ x ∈ Ioo a b, |u_ε x| ≤ K := fun x hx ↦ by
    by_cases hxU : x ∈ sbvJumpUnion F ε
    · rw [sbvJumpUnion, mem_iUnion₂] at hxU; obtain ⟨y, hy, hxy⟩ := hxU
      let l_y := y - ε ^ 2 - 2 * ε; let r_y := y + ε ^ 2 + 2 * ε
      have hly_ioo : l_y ∈ Ioo a b := ⟨(hsep.2.1 y hy).1, by linarith [(hsep.2.1 y hy).2]⟩
      have hry_ioo : r_y ∈ Ioo a b := ⟨by linarith [(hsep.2.1 y hy).1], (hsep.2.1 y hy).2⟩
      have hly_notU : l_y ∉ sbvJumpUnion F ε := by
        intro hm; rw [sbvJumpUnion, mem_iUnion₂] at hm; obtain ⟨z, hz, hlz⟩ := hm
        by_cases hzy : z = y
        · subst hzy; exact hlz.1.ne rfl
        · exact Set.disjoint_left.mp (hsep.pairwiseDisjoint_Icc hy hz (Ne.symm hzy))
            ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hlz)
      have hul_eq : u_ε l_y = uR l_y := heq_outside l_y ⟨hly_ioo, hly_notU⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (a := a) (b := l_y) (c := x) hw_int.intervalIntegrable hw_int.intervalIntegrable
      have hu_step : u_ε x = uR l_y + ∫ t in l_y..x, w_ε t := by
        dsimp [u_ε, sbvRecoveryFun] at hul_eq ⊢; linarith
      have hw_on_lx : ∀ t ∈ Ioo l_y x,
          w_ε t = (innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t := fun t ht ↦ by
        have hty : t ∈ outerWin ε y := ⟨ht.1, ht.2.trans hxy.2⟩
        have htU : t ∈ sbvJumpUnion F ε := mem_biUnion hy hty
        change (Ioo a b \ sbvJumpUnion F ε).indicator (bvACDeriv a b u) t +
          ∑ z ∈ F, (innerWin ε z).indicator (fun _ ↦ rampSlope uR ε z) t = _
        rw [indicator_of_notMem (fun h : t ∈ Ioo a b \ sbvJumpUnion F ε ↦ h.2 htU), zero_add,
          Finset.sum_eq_single y (fun z hz hne ↦ indicator_of_notMem (fun hm ↦
            Set.disjoint_left.mp (hsep.pairwiseDisjoint_outerWin hy hz (Ne.symm hne)) hty
              ⟨by linarith [hm.1], by linarith [hm.2]⟩) _) (fun h ↦ (h hy).elim)]
      have hint_lx : ∫ t in l_y..x, w_ε t =
          volume.real (Ioo l_y x ∩ innerWin ε y) * rampSlope uR ε y := by
        rw [intervalIntegral.integral_of_le hxy.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          setIntegral_congr_fun measurableSet_Ioo hw_on_lx,
          setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
      let θ := volume.real (Ioo l_y x ∩ innerWin ε y) / (2 * ε ^ 2)
      have hθ0 : 0 ≤ θ := div_nonneg measureReal_nonneg (by positivity)
      have hθ1 : θ ≤ 1 := by
        refine (div_le_one (by positivity)).mpr ?_
        have hm := measureReal_mono (inter_subset_right (s := Ioo l_y x) (t := innerWin ε y))
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        rwa [Real.volume_real_Ioo_of_le (by linarith),
          show y + ε ^ 2 - (y - ε ^ 2) = 2 * ε ^ 2 by ring] at hm
      have hconv : u_ε x = (1 - θ) * uR l_y + θ * uR r_y := by
        rw [hu_step, hint_lx]; dsimp [θ, rampSlope, l_y, r_y]
        have hne2 : (2 * ε ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hne2]; ring
      rw [hconv]
      calc |(1 - θ) * uR l_y + θ * uR r_y|
          ≤ |(1 - θ) * uR l_y| + |θ * uR r_y| := abs_add_le _ _
        _ = (1 - θ) * |uR l_y| + θ * |uR r_y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * K + θ * K :=
            add_le_add (mul_le_mul_of_nonneg_left (huR_bound l_y hly_ioo) (by linarith))
              (mul_le_mul_of_nonneg_left (huR_bound r_y hry_ioo) hθ0)
        _ = K := by ring
    · rw [heq_outside x ⟨hx, hxU⟩]; exact huR_bound x hx
  exact ⟨hu_w11, hbv_deriv_ae, heq_outside, hbound⟩

/-! ### 3. Flat-norm and nonlocal cohesive energy bounds on separated jump windows -/

private lemma flatNormIoo_sbvRecovery_le {a b K : ℝ} {u uR g : ℝ → ℝ}
    {γ : SignedMeasure (Ioo a b)} (hu_bv : MemBV volume (iooOpens a b) u)
    (hJ_fin : (approxJumpSet a b u).Finite)
    (huR_bv : BoundedVariationOn uR univ) (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u)
    (huR_bound : ∀ x ∈ Ioo a b, |uR x| ≤ K) (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hsing : bvSingularPart a b u =
      ∑ y ∈ hJ_fin.toFinset.attach,
        approxJump u y.1 •
          (Measure.dirac ⟨y.1, (hJ_fin.mem_toFinset.mp y.2).1⟩).toSignedMeasure)
    {ε : ℝ} (hsep : IsJumpSeparated hJ_fin.toFinset a b ε) :
    let F := hJ_fin.toFinset
    flatNormIoo a b (lebesgueDensityMeasure a b (sbvEigDensity F a b g uR ε) - γ) ≤
      ∑ y ∈ F, (2 * K * ε ^ 2 +
        (|uR (y + ε ^ 2 + 2 * ε) - uR.rightLim y| +
          |uR (y - ε ^ 2 - 2 * ε) - uR.leftLim y|) +
        ∫ t in outerWin ε y, |g t|) := by
  classical
  let F := hJ_fin.toFinset
  let g_ε := sbvEigDensity F a b g uR ε
  have hε : 0 < ε := hsep.1
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hF_ioo : ∀ y ∈ F, y ∈ Ioo a b := fun y hy ↦ (hJ_fin.mem_toFinset.mp hy).1
  have hg_ε_int : IntegrableOn g_ε (Ioo a b) volume := integrableOn_sbvEigDensity F hg uR ε
  have hjump_eq := (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hu_bv huR_bv huR_ae).2.2
  refine flatNormIoo_le_iff.mpr fun φ hφ ↦ ?_
  obtain ⟨hφ_lip, hφ_le1, _⟩ := (isFlatTestFunIoo_iff a b φ).mp hφ
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ_int_m (μ : SignedMeasure (Ioo a b)) :
      Integrable (fun x : Ioo a b ↦ φ x.1) μ.totalVariation :=
    integrable_of_continuousOn_bounded hφ_cont.continuousOn fun x _ ↦ hφ_le1 x
  have hsub_meas : lebesgueDensityMeasure a b g_ε - γ =
      lebesgueDensityMeasure a b (fun x ↦ g_ε x - g x) - bvSingularPart a b u := by
    rw [hγ, lebesgueDensityMeasure_sub hg_ε_int hg]; abel
  rw [hsub_meas, signedIntegralIoo_measure_sub (hφ_int_m _) (hφ_int_m _)]
  have hdens : signedIntegralIoo (lebesgueDensityMeasure a b (fun x ↦ g_ε x - g x)) φ =
      ∫ x in Ioo a b, φ x * (g_ε x - g x) := by
    rw [lebesgueDensityMeasure_def]
    exact signedIntegralIoo_withDensityᵥ_volume (hg_ε_int.sub hg)
      (hφ_cont.comp continuous_subtype_val).aestronglyMeasurable fun x _ ↦ hφ_le1 x
  have hdirac : signedIntegralIoo (bvSingularPart a b u) φ =
      ∑ y ∈ F, approxJump u y * φ y := by
    rw [hsing]
    exact signedIntegralIoo_finset_sum_dirac F hF_ioo (approxJump u) hφ_cont.continuousOn
      fun x _ ↦ hφ_le1 x
  have hterm_int (y : ℝ) (hy : y ∈ F) :
      IntegrableOn (fun x ↦ φ x * ((innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) x -
        (outerWin ε y).indicator g x)) (Ioo a b) volume := by
    have hdiff := (integrable_indicator_Ioo_const (y - ε ^ 2) (y + ε ^ 2) (rampSlope uR ε y)).sub
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hg.mono_set (fun z hz ↦ ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans (hsep.2.1 y hy).2⟩)))
    exact (hdiff.norm.mono' (hφ_cont.aestronglyMeasurable.mul hdiff.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφ_le1 x))).integrableOn
  have hdens_sum : ∫ x in Ioo a b, φ x * (g_ε x - g x) =
      ∑ y ∈ F, ∫ x in Ioo a b, φ x * ((innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) x -
        (outerWin ε y).indicator g x) := by
    dsimp only [g_ε, sbvEigDensity]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ by
      rw [sbvDensity_sub_eq_sum hsep g uR hx, Finset.mul_sum]),
      setIntegral_sum_finset F hterm_int]
  rw [hdens, hdens_sum, hdirac, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
  have hin_sub : innerWin ε y ⊆ Ioo a b := fun z hz ↦
    ⟨(hsep.2.1 y hy).1.trans (by linarith [hz.1]),
      (by linarith [hz.2] : z < _).trans (hsep.2.1 y hy).2⟩
  have hout_sub : outerWin ε y ⊆ Ioo a b := fun z hz ↦
    ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans (hsep.2.1 y hy).2⟩
  have hi1 : IntegrableOn (fun x ↦ (innerWin ε y).indicator (fun z ↦ φ z * rampSlope uR ε y) x)
      (Ioo a b) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      ((integrableOn_Ioo_of_continuous hφ_cont _ _).mul_const _)).integrableOn
  have hi2 : IntegrableOn (fun x ↦ (outerWin ε y).indicator (fun z ↦ φ z * g z) x)
      (Ioo a b) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      ((hg.mono_set hout_sub).norm.mono'
        (hφ_cont.aestronglyMeasurable.restrict.mul (hg.mono_set hout_sub).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hφ_le1 x)))).integrableOn
  have hsplit_int : ∫ x in Ioo a b, φ x *
      ((innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) x - (outerWin ε y).indicator g x) =
      (∫ x in innerWin ε y, φ x * rampSlope uR ε y) - ∫ x in outerWin ε y, φ x * g x := by
    have hpt : ∀ x, φ x * ((innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) x -
        (outerWin ε y).indicator g x) =
        (innerWin ε y).indicator (fun z ↦ φ z * rampSlope uR ε y) x -
          (outerWin ε y).indicator (fun z ↦ φ z * g z) x := fun x ↦ by
      rw [mul_sub]; congr 1
      · by_cases h : x ∈ innerWin ε y <;> simp [h]
      · by_cases h : x ∈ outerWin ε y <;> simp [h]
    simp_rw [hpt]
    rw [integral_sub hi1 hi2, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hin_sub, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hout_sub]
  rw [hsplit_int]
  let l_y := y - ε ^ 2 - 2 * ε; let r_y := y + ε ^ 2 + 2 * ε
  have hly_ioo : l_y ∈ Ioo a b :=
    ⟨(hsep.2.1 y hy).1, by dsimp [l_y]; linarith [(hsep.2.1 y hy).2]⟩
  have hry_ioo : r_y ∈ Ioo a b :=
    ⟨by dsimp [r_y]; linarith [(hsep.2.1 y hy).1], (hsep.2.1 y hy).2⟩
  have hramp_const : ∫ x in innerWin ε y, φ y * rampSlope uR ε y =
      (uR r_y - uR l_y) * φ y := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
      show y + ε ^ 2 - (y - ε ^ 2) = 2 * ε ^ 2 by ring, rampSlope]
    have hne2 : (2 * ε ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hne2]; ring
  have hdecomp :
      ((∫ x in innerWin ε y, φ x * rampSlope uR ε y) - ∫ x in outerWin ε y, φ x * g x) -
        approxJump u y * φ y =
      (∫ x in innerWin ε y, (φ x - φ y) * rampSlope uR ε y) +
        ((uR r_y - uR l_y) - approxJump u y) * φ y -
        ∫ x in outerWin ε y, φ x * g x := by
    have hsub_in : ∫ x in innerWin ε y, (φ x - φ y) * rampSlope uR ε y =
        (∫ x in innerWin ε y, φ x * rampSlope uR ε y) -
          ∫ x in innerWin ε y, φ y * rampSlope uR ε y := by
      simp_rw [sub_mul]
      exact integral_sub ((integrableOn_Ioo_of_continuous hφ_cont _ _).mul_const _)
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    rw [hsub_in, hramp_const]; ring
  rw [hdecomp]
  have hb1 : |∫ x in innerWin ε y, (φ x - φ y) * rampSlope uR ε y| ≤ 2 * K * ε ^ 2 := by
    have hramp_le : |rampSlope uR ε y| ≤ K / ε ^ 2 := by
      rw [rampSlope, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ε ^ 2)]
      have hdu : |uR r_y - uR l_y| ≤ 2 * K :=
        (abs_sub _ _).trans
          ((add_le_add (huR_bound r_y hry_ioo) (huR_bound l_y hly_ioo)).trans_eq (by ring))
      calc |uR r_y - uR l_y| / (2 * ε ^ 2) ≤ (2 * K) / (2 * ε ^ 2) :=
            div_le_div_of_nonneg_right hdu (by positivity)
        _ = K / ε ^ 2 := by field_simp
    have hlip_in : ∀ x ∈ innerWin ε y, |φ x - φ y| ≤ ε ^ 2 := fun x hx ↦ by
      have hd := hφ_lip.dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hd
      exact hd.trans (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    calc |∫ x in innerWin ε y, (φ x - φ y) * rampSlope uR ε y|
        ≤ ∫ x in innerWin ε y, ‖(φ x - φ y) * rampSlope uR ε y‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ _ in innerWin ε y, (K : ℝ) := by
          refine setIntegral_mono_on
            (((integrableOn_Ioo_of_continuous (hφ_cont.sub continuous_const) _ _).mul_const _
              ).norm)
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo fun x hx ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          calc |φ x - φ y| * |rampSlope uR ε y|
              ≤ ε ^ 2 * (K / ε ^ 2) :=
                mul_le_mul (hlip_in x hx) hramp_le (abs_nonneg _) (by positivity)
            _ = K := mul_div_cancel₀ K hε2.ne'
      _ = 2 * K * ε ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
  have hb2 : |((uR r_y - uR l_y) - approxJump u y) * φ y| ≤
      |uR r_y - uR.rightLim y| + |uR l_y - uR.leftLim y| := by
    rw [abs_mul, hjump_eq y (hF_ioo y hy),
      show (uR r_y - uR l_y) - (uR.rightLim y - uR.leftLim y) =
        (uR r_y - uR.rightLim y) - (uR l_y - uR.leftLim y) by ring]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hφ_le1 y)).trans (abs_sub _ _)
  have hb3 : |∫ x in outerWin ε y, φ x * g x| ≤ ∫ t in outerWin ε y, |g t| := by
    have hfg_int : IntegrableOn (fun x ↦ φ x * g x) (outerWin ε y) volume :=
      (hg.mono_set hout_sub).norm.mono'
        (hφ_cont.aestronglyMeasurable.restrict.mul (hg.mono_set hout_sub).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hφ_le1 x))
    calc |∫ x in outerWin ε y, φ x * g x|
        ≤ ∫ x in outerWin ε y, ‖φ x * g x‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ t in outerWin ε y, |g t| :=
          setIntegral_mono_on hfg_int.norm (IntegrableOn.mono_set hg.abs hout_sub)
            measurableSet_Ioo fun x _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hφ_le1 x)
  have htri1 := abs_sub
    ((∫ x in innerWin ε y, (φ x - φ y) * rampSlope uR ε y) +
      ((uR r_y - uR l_y) - approxJump u y) * φ y)
    (∫ x in outerWin ε y, φ x * g x)
  have htri2 := abs_add_le
    (∫ x in innerWin ε y, (φ x - φ y) * rampSlope uR ε y)
    (((uR r_y - uR l_y) - approxJump u y) * φ y)
  linarith [htri1, htri2, hb1, hb2, hb3]

private lemma nonlocal_cohesive_sbvRecovery_le {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {g uR : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) (F : Finset ℝ) {ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) :
    let g_ε := sbvEigDensity F a b g uR ε
    ε⁻¹ * (∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g_ε x)) ≤
      c₀ * (∫ x in Ioo a b, nonlocalAvg a b ε g x) +
        ∑ y ∈ F, 2 * (ε + 1) *
          cohesiveF c₀ (|uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| / 2) := by
  classical
  dsimp only
  let g_ε := sbvEigDensity F a b g uR ε
  have hε : 0 < ε := hsep.1
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hg_ε_int : IntegrableOn g_ε (Ioo a b) volume := integrableOn_sbvEigDensity F hg uR ε
  let M := ⋃ y ∈ F, midWin ε y
  have hM_meas : MeasurableSet M := Finset.measurableSet_biUnion F fun _ _ ↦ measurableSet_Ioo
  have hM_sub : M ⊆ Ioo a b := by
    intro x hx; rw [mem_iUnion₂] at hx; obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨(hsep.2.1 y hy).1.trans (by linarith [hxy.1]),
      (by linarith [hxy.2] : x < _).trans (hsep.2.1 y hy).2⟩
  let hfun : ℝ → ℝ := fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g_ε x)
  have hh_int : IntegrableOn hfun (Ioo a b) volume := by
    have hfin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    refine Integrable.mono' (integrableOn_const (C := c₀) hfin)
      ((continuous_cohesiveF c₀).measurable.comp
        (measurable_const.mul (measurable_nonlocalAvg hg_ε_int))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (cohesiveF_nonneg hc₀ (mul_nonneg hε.le (nonlocalAvg_nonneg a b ε g_ε x)))]
    exact cohesiveF_le_const hc₀ _
  have hsplit : ∫ x in Ioo a b, hfun x = (∫ x in Ioo a b \ M, hfun x) + ∫ x in M, hfun x := by
    rw [← setIntegral_union disjoint_sdiff_self_left hM_meas
      (hh_int.mono_set sdiff_subset) (hh_int.mono_set hM_sub), sdiff_union_of_subset hM_sub]
  have hnavg_int : IntegrableOn (nonlocalAvg a b ε g) (Ioo a b) volume :=
    ((continuousOn_nonlocalAvg hab hε hg).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hout_bound : ∫ x in Ioo a b \ M, hfun x ≤
      ε * (c₀ * ∫ x in Ioo a b, nonlocalAvg a b ε g x) := by
    have hpt_out : ∀ x ∈ Ioo a b \ M, hfun x ≤ c₀ * (ε * nonlocalAvg a b ε g x) :=
        fun x ⟨_, hxM⟩ ↦ by
      have hw_sub : nonlocalWindow a b ε x ⊆ Ioo a b :=
        nonlocalWindow_def a b ε x ▸ inter_subset_right
      have hw_meas : MeasurableSet (nonlocalWindow a b ε x) :=
        nonlocalWindow_eq_Ioo a b ε x ▸ measurableSet_Ioo
      have havg_le : nonlocalAvg a b ε g_ε x ≤ nonlocalAvg a b ε g x := by
        rw [nonlocalAvg_def, nonlocalAvg_def]
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_on (IntegrableOn.mono_set hg_ε_int.abs hw_sub)
            (IntegrableOn.mono_set hg.abs hw_sub) hw_meas
            fun t ht ↦ ?_) (inv_nonneg.mpr measureReal_nonneg)
        have htx : t ∈ Ioo (x - ε) (x + ε) := (nonlocalWindow_def a b ε x ▸ ht).1
        have hsum0 : ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uR ε y) t = 0 :=
          Finset.sum_eq_zero fun y hy ↦ indicator_of_notMem (fun hm ↦ hxM (mem_biUnion hy
            ⟨by linarith [hm.1, htx.2], by linarith [hm.2, htx.1]⟩)) _
        dsimp [g_ε, sbvEigDensity]; rw [hsum0, add_zero]
        by_cases ht_ind : t ∈ Ioo a b \ sbvJumpUnion F ε
        · rw [indicator_of_mem ht_ind]
        · rw [indicator_of_notMem ht_ind, abs_zero]; exact abs_nonneg _
      exact (monotone_cohesiveF hc₀ (mul_le_mul_of_nonneg_left havg_le hε.le)).trans
        (cohesiveF_le_mul hc₀ _)
    have h1 := setIntegral_mono_on (hh_int.mono_set sdiff_subset)
      (IntegrableOn.mono_set ((hnavg_int.const_mul ε).const_mul c₀) sdiff_subset)
      (measurableSet_Ioo.diff hM_meas) hpt_out
    have h2 := setIntegral_mono_set ((hnavg_int.const_mul ε).const_mul c₀)
      (ae_of_all _ fun x ↦ mul_nonneg hc₀ (mul_nonneg hε.le (nonlocalAvg_nonneg a b ε g x)))
      (Eventually.of_forall (sdiff_subset (s := Ioo a b) (t := M)))
    exact (h1.trans h2).trans_eq (by rw [integral_const_mul, integral_const_mul]; ring)
  have hmid_bound : ∫ x in M, hfun x ≤
      ε * ∑ y ∈ F, 2 * (ε + 1) *
        cohesiveF c₀ (|uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| / 2) := by
    rw [integral_biUnion_finset F (fun _ _ ↦ measurableSet_Ioo) hsep.pairwiseDisjoint_midWin
      (fun y hy ↦ hh_int.mono_set (fun z hz ↦ hM_sub (mem_biUnion hy hz))), Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    let C_y := cohesiveF c₀ (|uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| / 2)
    have hpt_mid : ∀ x ∈ midWin ε y, hfun x ≤ C_y := fun x hx ↦ by
      have hx_in : x ∈ Ioo (a + ε) (b - ε) :=
        ⟨by linarith [(hsep.2.1 y hy).1, hx.1], by linarith [(hsep.2.1 y hy).2, hx.2]⟩
      have hwin_sub : Ioo (x - ε) (x + ε) ⊆ outerWin ε y := fun t ht ↦
        ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
      have hout_ioo : outerWin ε y ⊆ Ioo a b := fun t ht ↦
        ⟨(hsep.2.1 y hy).1.trans ht.1, ht.2.trans (hsep.2.1 y hy).2⟩
      have hg_on_out : ∀ t ∈ outerWin ε y,
          |g_ε t| = (innerWin ε y).indicator (fun _ ↦ |rampSlope uR ε y|) t := fun t ht ↦ by
        have htU : t ∈ sbvJumpUnion F ε := mem_biUnion hy ht
        change |(Ioo a b \ sbvJumpUnion F ε).indicator g t +
          ∑ z ∈ F, (innerWin ε z).indicator (fun _ ↦ rampSlope uR ε z) t| = _
        rw [indicator_of_notMem (fun h : t ∈ Ioo a b \ sbvJumpUnion F ε ↦ h.2 htU), zero_add,
          Finset.sum_eq_single y (fun z hz hne ↦ indicator_of_notMem (fun hm ↦
            Set.disjoint_left.mp (hsep.pairwiseDisjoint_outerWin hy hz (Ne.symm hne)) ht
              ⟨by linarith [hm.1], by linarith [hm.2]⟩) _) (fun h ↦ (h hy).elim)]
        by_cases hti : t ∈ innerWin ε y <;> simp [hti]
      have hint_out : ∫ t in outerWin ε y, |g_ε t| =
          |uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| := by
        have hin_sub : innerWin ε y ⊆ outerWin ε y := fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [setIntegral_congr_fun measurableSet_Ioo hg_on_out,
          setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hin_sub,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
          show y + ε ^ 2 - (y - ε ^ 2) = 2 * ε ^ 2 by ring, rampSlope, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * ε ^ 2), mul_div_cancel₀ _ (by positivity)]
      have hwin_le : ∫ t in Ioo (x - ε) (x + ε), |g_ε t| ≤ ∫ t in outerWin ε y, |g_ε t| :=
        setIntegral_mono_set (IntegrableOn.mono_set hg_ε_int.abs hout_ioo)
          (ae_of_all _ fun t ↦ abs_nonneg _) (Eventually.of_forall hwin_sub)
      dsimp [hfun, C_y]; rw [nonlocalAvg_of_mem_Ioo_inner hε hx_in g_ε]
      exact monotone_cohesiveF hc₀ (by linarith [hwin_le, hint_out])
    calc ∫ x in midWin ε y, hfun x
        ≤ ∫ _ in midWin ε y, C_y :=
          setIntegral_mono_on (hh_int.mono_set (fun z hz ↦ hM_sub (mem_biUnion hy hz)))
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo hpt_mid
      _ = ε * (2 * (ε + 1) * C_y) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
  calc ε⁻¹ * ∫ x in Ioo a b, hfun x
      = ε⁻¹ * ((∫ x in Ioo a b \ M, hfun x) + ∫ x in M, hfun x) := by rw [hsplit]
    _ ≤ ε⁻¹ * (ε * (c₀ * ∫ x in Ioo a b, nonlocalAvg a b ε g x) +
          ε * ∑ y ∈ F, 2 * (ε + 1) *
            cohesiveF c₀ (|uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hout_bound hmid_bound) (inv_nonneg.mpr hε.le)
    _ = c₀ * (∫ x in Ioo a b, nonlocalAvg a b ε g x) +
          ∑ y ∈ F, 2 * (ε + 1) *
            cohesiveF c₀ (|uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| / 2) := by
        rw [← mul_add, inv_mul_cancel_left₀ hε.ne']

private lemma approxEnergy_sbvRecoveryLp_le {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u uR g : ℝ → ℝ} (hJ_fin : (approxJumpSet a b u).Finite)
    (huR_bound : ∀ x ∈ Ioo a b, |uR x| ≤ K)
    (huR_rep : ∀ x ∈ Ioo a b, uR x = uR a + (∫ t in a..x, bvACDeriv a b u t) +
      ∑ y ∈ hJ_fin.toFinset, if y ≤ x then approxJump u y else 0)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {ε : ℝ} (hsep : IsJumpSeparated hJ_fin.toFinset a b ε) :
    let F := hJ_fin.toFinset
    approxEnergy a b c₀ K ε (sbvRecoveryLp hab F u uR ε)
        (lebesgueDensityMeasure a b (sbvEigDensity F a b g uR ε)) ≤
      (((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
          c₀ * (∫ x in Ioo a b, nonlocalAvg a b ε g x) +
          ∑ y ∈ F, 2 * (ε + 1) *
            cohesiveF c₀ (|uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| / 2) : ℝ) :
        EReal) := by
  dsimp only
  let F := hJ_fin.toFinset
  have hε : 0 < ε := hsep.1
  obtain ⟨hu_w11_raw, hbv_deriv_raw, -, hbound_raw⟩ :=
    sbvRecoveryFun_w11_and_piecewise hab hJ_fin huR_bound huR_rep hsep
  have huFam_ae : (sbvRecoveryLp hab F u uR ε : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      sbvRecoveryFun F a b u uR ε :=
    (memLp_one_iff_integrable.mpr (ac_and_integrableOn_sbvRecoveryFun hab F u uR ε).2).coeFn_toLp
  have hu_w11 : MemW11Ioo a b (sbvRecoveryLp hab F u uR ε) := hu_w11_raw.congr_ae huFam_ae.symm
  have hK_fam : MemLinftyLe a b K (sbvRecoveryLp hab F u uR ε) :=
    (MemLinftyLe.congr_ae huFam_ae.symm)
      ((memLinftyLe_iff _).mpr (ae_restrict_of_forall_mem measurableSet_Ioo hbound_raw))
  have hg_ε_int : IntegrableOn (sbvEigDensity F a b g uR ε) (Ioo a b) volume :=
    integrableOn_sbvEigDensity F hg uR ε
  have hderiv_ae : bvACDeriv a b (sbvRecoveryLp hab F u uR ε) =ᵐ[volume.restrict (Ioo a b)]
      sbvDerivDensity F a b u uR ε := by
    rw [bvACDeriv_congr_ae huFam_ae]; exact hbv_deriv_raw
  let S := Ioo a b \ sbvJumpUnion F ε
  have hS_meas : MeasurableSet S := measurableSet_Ioo.diff (measurableSet_sbvJumpUnion F ε)
  have hdiff_ae : (fun x ↦ bvACDeriv a b (sbvRecoveryLp hab F u uR ε) x -
      sbvEigDensity F a b g uR ε x) =ᵐ[volume.restrict (Ioo a b)]
      S.indicator (fun x ↦ bvACDeriv a b u x - g x) := by
    filter_upwards [hderiv_ae] with x hx
    rw [hx]; dsimp [sbvDerivDensity, sbvEigDensity]
    rw [add_sub_add_right_eq_sub]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, sub_zero]
  have hl2_ind : MemLp (S.indicator (fun x ↦ bvACDeriv a b u x - g x)) 2
      (volume.restrict (Ioo a b)) :=
    hl2.norm.mono' (hl2.aestronglyMeasurable.indicator hS_meas) (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
  have hl2_fam : MemLp (fun x ↦ bvACDeriv a b (sbvRecoveryLp hab F u uR ε) x -
      sbvEigDensity F a b g uR ε x) 2 (volume.restrict (Ioo a b)) :=
    hl2_ind.ae_eq hdiff_ae.symm
  rw [approxEnergy_eq_of_admissible hc₀ hε hu_w11 hK_fam hg_ε_int hl2_fam, EReal.coe_le_coe_iff]
  have hsq_le : ∫ x in Ioo a b, (bvACDeriv a b (sbvRecoveryLp hab F u uR ε) x -
      sbvEigDensity F a b g uR ε x) ^ 2 ≤ ∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2 := by
    rw [integral_congr_ae (hdiff_ae.mono fun x hx ↦ congrArg (· ^ 2) hx)]
    refine setIntegral_mono_on hl2_ind.integrable_sq hl2.integrable_sq measurableSet_Ioo
      fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, sq, zero_mul]; exact sq_nonneg _
  have hnonloc := nonlocal_cohesive_sbvRecovery_le (uR := uR) hab hc₀ hg F hsep
  dsimp only at hnonloc
  linarith [hsq_le, hnonloc]

/-! ### 4. Continuous-parameter and sequential `SBV²` recovery theorems -/

/-- Existence of a continuous-parameter recovery family `(uFam ε, γFam ε)` as `ε → 0⁺` for
every admissible pair `(u, γ)` with `u ∈ SBV²(a, b)`, converging to `(u, γ)` in `L¹(a, b)` and
the flat norm on `(a, b)` and satisfying the `Γ`-limsup energy bound. -/
theorem exists_nhdsGT_recovery_of_memSBV2 {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemSBV2 a b u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    ∃ (uFam : ℝ → L1Ioo a b) (γFam : ℝ → SignedMeasure (Ioo a b)),
      Tendsto uFam (𝓝[>] 0) (𝓝 u) ∧
      Tendsto (fun ε ↦ FlatMeasureIoo.ofSignedMeasure (γFam ε)) (𝓝[>] 0)
        (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) ∧
      limsup (fun ε ↦ approxEnergy a b c₀ K ε (uFam ε) (γFam ε)) (𝓝[>] 0) ≤
        limitEnergy a b c₀ K u γ := by
  classical
  obtain ⟨hu_sbv, _, hJ_fin⟩ := (memSBV2_iff u).mp hu
  obtain ⟨hu_bv, hu_cantor⟩ := (memSBV_iff u).mp hu_sbv
  obtain ⟨uR, huR_bv, -, -, huR_rlim, huR_rc, huR_ae, -, -⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab hu_bv
  obtain ⟨hK_pos, huR_bound⟩ :=
    nonneg_and_abs_le_of_memLinftyLe_rightContinuous hab hK huR_rc huR_ae
  obtain ⟨huR_rep, hsing⟩ :=
    sbv2_rep_and_singularPart hab hu_bv hu_cantor hJ_fin huR_bv huR_rlim huR_ae
  let F := hJ_fin.toFinset
  have hF_ioo : ∀ y ∈ F, y ∈ Ioo a b := fun y hy ↦ (hJ_fin.mem_toFinset.mp hy).1
  have hev_sep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsJumpSeparated F a b ε :=
    eventually_isJumpSeparated F hF_ioo
  let uFam : ℝ → L1Ioo a b := sbvRecoveryLp hab F u uR
  let γFam : ℝ → SignedMeasure (Ioo a b) :=
    fun ε ↦ lebesgueDensityMeasure a b (sbvEigDensity F a b g uR ε)
  have huFam_ae (ε : ℝ) : (uFam ε : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      sbvRecoveryFun F a b u uR ε :=
    (memLp_one_iff_integrable.mpr (ac_and_integrableOn_sbvRecoveryFun hab F u uR ε).2).coeFn_toLp
  have hu_tend : Tendsto uFam (𝓝[>] 0) (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖uFam ε - u‖ ≤ 2 * K * (F.card : ℝ) * (2 * ε ^ 2 + 4 * ε) := by
      filter_upwards [hev_sep] with ε hsep
      have hε : 0 < ε := hsep.1
      obtain ⟨-, -, heq_out, hbound_u⟩ :=
        sbvRecoveryFun_w11_and_piecewise hab hJ_fin huR_bound huR_rep hsep
      have hu_ε_int := (ac_and_integrableOn_sbvRecoveryFun hab F u uR ε).2
      have hsub_ae : ((uFam ε - u : L1Ioo a b) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          fun x ↦ sbvRecoveryFun F a b u uR ε x - uR x := by
        filter_upwards [Lp.coeFn_sub (uFam ε) u, huFam_ae ε, huR_ae] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [L1.norm_eq_integral_norm,
        integral_congr_ae (hsub_ae.mono fun x hx ↦ congrArg norm hx)]
      have hpt_le : ∀ x ∈ Ioo a b,
          ‖sbvRecoveryFun F a b u uR ε x - uR x‖ ≤
            (sbvJumpUnion F ε).indicator (fun _ ↦ 2 * K) x := fun x hx ↦ by
        rw [Real.norm_eq_abs]
        by_cases hxU : x ∈ sbvJumpUnion F ε
        · rw [indicator_of_mem hxU]
          exact (abs_sub _ _).trans
            ((add_le_add (hbound_u x hx) (huR_bound x hx)).trans_eq (by ring))
        · rw [heq_out x ⟨hx, hxU⟩, sub_self, abs_zero, indicator_of_notMem hxU]
      have hU_sub : sbvJumpUnion F ε ⊆ Ioo a b := by
        intro z hz; rw [sbvJumpUnion, mem_iUnion₂] at hz; obtain ⟨y, hy, hzy⟩ := hz
        exact ⟨(hsep.2.1 y hy).1.trans hzy.1, hzy.2.trans (hsep.2.1 y hy).2⟩
      have hind_int : IntegrableOn ((sbvJumpUnion F ε).indicator (fun _ ↦ 2 * K))
          (Ioo a b) volume :=
        ((integrable_indicator_iff (measurableSet_sbvJumpUnion F ε)).mpr
          (integrableOn_const (measure_ne_top_of_subset hU_sub
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)))).integrableOn
      have hint_le := setIntegral_mono_on (hu_ε_int.sub (hu_bv.integrableOn.congr_fun_ae
        huR_ae.symm)).norm hind_int measurableSet_Ioo hpt_le
      rw [setIntegral_indicator (measurableSet_sbvJumpUnion F ε), inter_eq_right.mpr hU_sub,
        setIntegral_const, smul_eq_mul] at hint_le
      have hvol_le : volume.real (sbvJumpUnion F ε) ≤ (F.card : ℝ) * (2 * ε ^ 2 + 4 * ε) := by
        rw [sbvJumpUnion,
          measureReal_biUnion_finset hsep.pairwiseDisjoint_outerWin (fun _ _ ↦ measurableSet_Ioo)
            (fun _ _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
        have hstep : ∀ y ∈ F, volume.real (outerWin ε y) = 2 * ε ^ 2 + 4 * ε := fun y _ ↦ by
          rw [Real.volume_real_Ioo_of_le (by nlinarith)]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul]
      calc ∫ x in Ioo a b, ‖sbvRecoveryFun F a b u uR ε x - uR x‖
          ≤ volume.real (sbvJumpUnion F ε) * (2 * K) := hint_le
        _ ≤ ((F.card : ℝ) * (2 * ε ^ 2 + 4 * ε)) * (2 * K) :=
            mul_le_mul_of_nonneg_right hvol_le (by positivity)
        _ = 2 * K * (F.card : ℝ) * (2 * ε ^ 2 + 4 * ε) := by ring
    have hlim0 : Tendsto (fun ε : ℝ ↦ 2 * K * (F.card : ℝ) * (2 * ε ^ 2 + 4 * ε))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ 2 * K * (F.card : ℝ) * (2 * ε ^ 2 + 4 * ε)) :=
        continuous_const.mul
          ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd_ev hlim0
  have hshift_r : ∀ y : ℝ, Tendsto (fun ε : ℝ ↦ y + ε ^ 2 + 2 * ε) (𝓝[>] 0) (𝓝[>] y) := fun y ↦ by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ y + ε ^ 2 + 2 * ε) :=
        (continuous_const.add (continuous_pow 2)).add (continuous_const.mul continuous_id)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      change y < y + ε ^ 2 + 2 * ε; nlinarith
  have hshift_l : ∀ y : ℝ, Tendsto (fun ε : ℝ ↦ y - ε ^ 2 - 2 * ε) (𝓝[>] 0) (𝓝[<] y) := fun y ↦ by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ y - ε ^ 2 - 2 * ε) :=
        (continuous_const.sub (continuous_pow 2)).sub (continuous_const.mul continuous_id)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      change y - ε ^ 2 - 2 * ε < y; nlinarith
  have hγ_tend : Tendsto (fun ε ↦ FlatMeasureIoo.ofSignedMeasure (γFam ε)) (𝓝[>] 0)
      (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := by
    rw [tendsto_flatMeasureIoo_iff]
    let B_flat : ℝ → ℝ := fun ε ↦ ∑ y ∈ F, (2 * K * ε ^ 2 +
      (|uR (y + ε ^ 2 + 2 * ε) - uR.rightLim y| +
        |uR (y - ε ^ 2 - 2 * ε) - uR.leftLim y|) +
      ∫ t in outerWin ε y, |g t|)
    have hbd_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), flatNormIoo a b (γFam ε - γ) ≤ B_flat ε := by
      filter_upwards [hev_sep] with ε hsep
      exact flatNormIoo_sbvRecovery_le hu_bv hJ_fin huR_bv huR_ae huR_bound hg hγ hsing hsep
    have hB_lim : Tendsto B_flat (𝓝[>] 0) (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ F, (0 : ℝ) by simp]
      refine tendsto_sum_finset F fun y hy ↦ ?_
      have ht_k : Tendsto (fun ε : ℝ ↦ 2 * K * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ 2 * K * ε ^ 2) :=
          continuous_const.mul (continuous_pow 2)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have ht_r : Tendsto (fun ε : ℝ ↦ |uR (y + ε ^ 2 + 2 * ε) - uR.rightLim y|)
          (𝓝[>] 0) (𝓝 0) := by
        have h0 := ((huR_bv.tendsto_rightLim y).comp (hshift_r y)).sub_const (uR.rightLim y)
        rw [sub_self] at h0
        have h1 : Tendsto (fun ε : ℝ ↦ |uR (y + ε ^ 2 + 2 * ε) - uR.rightLim y|)
            (𝓝[>] 0) (𝓝 |(0 : ℝ)|) := (continuous_abs.tendsto (0 : ℝ)).comp h0
        rwa [abs_zero] at h1
      have ht_l : Tendsto (fun ε : ℝ ↦ |uR (y - ε ^ 2 - 2 * ε) - uR.leftLim y|)
          (𝓝[>] 0) (𝓝 0) := by
        have h0 := ((huR_bv.tendsto_leftLim y).comp (hshift_l y)).sub_const (uR.leftLim y)
        rw [sub_self] at h0
        have h1 : Tendsto (fun ε : ℝ ↦ |uR (y - ε ^ 2 - 2 * ε) - uR.leftLim y|)
            (𝓝[>] 0) (𝓝 |(0 : ℝ)|) := (continuous_abs.tendsto (0 : ℝ)).comp h0
        rwa [abs_zero] at h1
      have ht_g : Tendsto (fun ε : ℝ ↦ ∫ t in outerWin ε y, |g t|) (𝓝[>] 0) (𝓝 0) := by
        have hdom : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo a b, (outerWin ε y).indicator (|g ·|) t)
            (𝓝[>] 0) (𝓝 (∫ _ in Ioo a b, (0 : ℝ))) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ |g z|) ?_ ?_ hg.abs ?_
          · exact Eventually.of_forall fun ε ↦ hg.abs.1.indicator measurableSet_Ioo
          · exact Eventually.of_forall fun ε ↦ ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)]
              by_cases hz : z ∈ outerWin ε y
              · rw [indicator_of_mem hz]
              · rw [indicator_of_notMem hz]; exact abs_nonneg _
          · have hne_ae : ∀ᵐ z ∂volume.restrict (Ioo a b), z ≠ y := by
              rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
              have hsub : {z : ℝ | ¬z ≠ y} ∩ Ioo a b ⊆ {y} :=
                fun z hz ↦ mem_singleton_iff.mpr (Classical.not_not.mp hz.1)
              exact measure_mono_null hsub (measure_singleton y)
            filter_upwards [hne_ae] with z hzy
            refine tendsto_const_nhds.congr' ?_
            have ht_rad : Tendsto (fun ε : ℝ ↦ ε ^ 2 + 2 * ε) (𝓝[>] 0) (𝓝 0) := by
              have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 + 2 * ε) :=
                (continuous_pow 2).add (continuous_const.mul continuous_id)
              simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
            filter_upwards [(tendsto_order.mp ht_rad).2 |z - y|
              (abs_pos.mpr (sub_ne_zero.mpr hzy))] with ε hε_lt
            have hnot : z ∉ outerWin ε y := fun hm ↦
              (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩).not_gt hε_lt
            exact (indicator_of_notMem hnot _).symm
        rw [setIntegral_const, smul_zero] at hdom
        refine hdom.congr' ?_
        filter_upwards [hev_sep] with ε hsep
        have hout_sub : outerWin ε y ⊆ Ioo a b := fun z hz ↦
          ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans (hsep.2.1 y hy).2⟩
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hout_sub]
      simpa using (ht_k.add (ht_r.add ht_l)).add ht_g
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ flatNormIoo_nonneg _) hbd_ev hB_lim
  have henergy_le : limsup (fun ε ↦ approxEnergy a b c₀ K ε (uFam ε) (γFam ε)) (𝓝[>] 0) ≤
      limitEnergy a b c₀ K u γ := by
    let B_en : ℝ → ℝ := fun ε ↦
      (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
        c₀ * (∫ x in Ioo a b, nonlocalAvg a b ε g x) +
        ∑ y ∈ F, 2 * (ε + 1) *
          cohesiveF c₀ (|uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| / 2)
    have hE_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        approxEnergy a b c₀ K ε (uFam ε) (γFam ε) ≤ (B_en ε : EReal) := by
      filter_upwards [hev_sep] with ε hsep
      exact approxEnergy_sbvRecoveryLp_le hab hc₀ hJ_fin huR_bound huR_rep hg hl2 hsep
    let E_val : ℝ :=
      (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in Ioo a b, |g x|) +
        2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
        c₀ * (bvCantorPart a b u).radonNorm
    have hE_eq : limitEnergy a b c₀ K u γ = (E_val : EReal) := by
      rw [hγ]; exact limitEnergy_eq_of_admissible hc₀ hu_bv hK hg hl2
    have hjump_eq := (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hu_bv huR_bv huR_ae).2.2
    have htsum_eq : (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) =
        ∑ y ∈ F, cohesiveF c₀ (|approxJump u y| / 2) := by
      let e : {y : ℝ // y ∈ F} ≃ approxJumpSet a b u :=
        { toFun := fun y ↦ ⟨y.1, hJ_fin.mem_toFinset.mp y.2⟩
          invFun := fun x ↦ ⟨x.1, hJ_fin.mem_toFinset.mpr x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← e.tsum_eq (fun x : approxJumpSet a b u ↦ cohesiveF c₀ (|approxJump u x.1| / 2))]
      dsimp only [e]
      exact Finset.tsum_subtype' F fun y ↦ cohesiveF c₀ (|approxJump u y| / 2)
    have hB_tend : Tendsto B_en (𝓝[>] 0) (𝓝 E_val) := by
      have hE_simp : E_val = (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
          c₀ * (∫ x in Ioo a b, |g x|) +
          ∑ y ∈ F, 2 * (0 + 1) * cohesiveF c₀ (|approxJump u y| / 2) := by
        dsimp [E_val]; rw [hu_cantor, SignedMeasure.radonNorm_zero, mul_zero, add_zero, htsum_eq,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hE_simp]
      refine (tendsto_const_nhds.add ((tendsto_integral_nonlocalAvg hab hg).const_mul c₀)).add ?_
      refine tendsto_sum_finset F fun y hy ↦ ?_
      have ht_fac : Tendsto (fun ε : ℝ ↦ 2 * (ε + 1)) (𝓝[>] 0) (𝓝 (2 * (0 + 1))) := by
        have hc : Continuous (fun ε : ℝ ↦ 2 * (ε + 1)) :=
          continuous_const.mul (continuous_id.add continuous_const)
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have ht_diff : Tendsto
          (fun ε : ℝ ↦ |uR (y + ε ^ 2 + 2 * ε) - uR (y - ε ^ 2 - 2 * ε)| / 2)
          (𝓝[>] 0) (𝓝 (|approxJump u y| / 2)) := by
        rw [hjump_eq y (hF_ioo y hy)]
        exact ((continuous_abs.tendsto _).comp
          (((huR_bv.tendsto_rightLim y).comp (hshift_r y)).sub
            ((huR_bv.tendsto_leftLim y).comp (hshift_l y)))).div_const 2
      exact ht_fac.mul (((continuous_cohesiveF c₀).tendsto _).comp ht_diff)
    have hB_ereal : Tendsto (fun ε ↦ (B_en ε : EReal)) (𝓝[>] 0) (𝓝 (E_val : EReal)) :=
      (continuous_coe_real_ereal.tendsto E_val).comp hB_tend
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    rw [hE_eq, ← hB_ereal.limsup_eq]
    exact limsup_le_limsup hE_ev
  exact ⟨uFam, γFam, hu_tend, hγ_tend, henergy_le⟩

/-- Sequential `Γ`-limsup upper bound for every admissible pair `(u, γ)` with `u ∈ SBV²(a, b)`
and every positive sequence `ε_n → 0`. -/
theorem seqGammaLimsup_le_limitEnergy_of_memSBV2 {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemSBV2 a b u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    seqGammaLimsup a b c₀ K ε u γ ≤ limitEnergy a b c₀ K u γ := by
  obtain ⟨uFam, γFam, hu_tend, hγ_tend, hsup_le⟩ :=
    exists_nhdsGT_recovery_of_memSBV2 hab hc₀ hu hK hg hγ hl2
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Filter.Eventually.of_forall hε_pos⟩
  have hcomp_sup :
      limsup (fun n ↦ approxEnergyProd a b c₀ K (ε n)
        (uFam (ε n), FlatMeasureIoo.ofSignedMeasure (γFam (ε n)))) atTop ≤
        limsup (fun δ ↦ approxEnergy a b c₀ K δ (uFam δ) (γFam δ)) (𝓝[>] 0) :=
    hε_gt.limsup_comp_le_limsup (u := fun δ ↦ approxEnergy a b c₀ K δ (uFam δ) (γFam δ))
  rw [seqGammaLimsup_eq_gammaLimsup]
  exact (TauCeti.gammaLimsup_le_limsup ((hu_tend.comp hε_gt).prodMk_nhds
    (hγ_tend.comp hε_gt))).trans (hcomp_sup.trans hsup_le)

end Papers.arxiv_2106_06470
