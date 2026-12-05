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

public import Papers.arxiv_2106_06470.CompactnessKInfty
public import Papers.arxiv_2106_06470.GammaLimsup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump-Window Smeared Recovery Primitives for `K = ∞` (`arXiv:2106.06470v2`)

Jump-separation windows `outerWin`, `midWin`, `innerWin`, flat-norm error bounds for linear ramp
smearing of finite jump sets (`flatNormIoo_ac_step_recovery_le`, `smear_w11_and_outside_eq`), and
subinterval `SBV²` recovery inputs (`exists_subinterval_recovery`) for `Corollary 6.5`, verified
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».outerWin`, `midWin`, `innerWin`, `sbvJumpUnion`, `rampSlope`,
  `IsJumpSeparated`.
- `Papers.«arxiv-2106.06470».eventually_isJumpSeparated`,
  `Papers.«arxiv-2106.06470».IsJumpSeparated.pairwiseDisjoint_outerWin`,
  `Papers.«arxiv-2106.06470».IsJumpSeparated.pairwiseDisjoint_midWin`,
  `Papers.«arxiv-2106.06470».stepSum_window_diff`.
- `Papers.«arxiv-2106.06470».flatNormIoo_ac_step_recovery_le`,
  `Papers.«arxiv-2106.06470».smear_w11_and_outside_eq`,
  `Papers.«arxiv-2106.06470».exists_subinterval_recovery`,
  `Papers.«arxiv-2106.06470».tendsto_setIntegral_outerWin_zero`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, Corollary 6.5 (`main.tex:1515–1549`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Jump-smearing windows and separation predicates -/

/-- Outer jump-smearing window `(y - ε² - 2ε, y + ε² + 2ε)`. -/
abbrev outerWin (ε y : ℝ) : Set ℝ := Ioo (y - ε ^ 2 - 2 * ε) (y + ε ^ 2 + 2 * ε)
/-- Middle jump-smearing window `(y - ε² - ε, y + ε² + ε)`. -/
abbrev midWin (ε y : ℝ) : Set ℝ := Ioo (y - ε ^ 2 - ε) (y + ε ^ 2 + ε)
/-- Inner linear-ramp window `(y - ε², y + ε²)`. -/
abbrev innerWin (ε y : ℝ) : Set ℝ := Ioo (y - ε ^ 2) (y + ε ^ 2)

/-- Union of outer jump-smearing windows over a finite jump set `F`. -/
@[expose] def sbvJumpUnion (F : Finset ℝ) (ε : ℝ) : Set ℝ := ⋃ y ∈ F, outerWin ε y

/-- Constant derivative slope `(u(y + ε² + 2ε) - u(y - ε² - 2ε)) / (2ε²)` on `innerWin ε y`. -/
@[expose] noncomputable def rampSlope (uTil : ℝ → ℝ) (ε y : ℝ) : ℝ :=
  (uTil (y + ε ^ 2 + 2 * ε) - uTil (y - ε ^ 2 - 2 * ε)) / (2 * ε ^ 2)

/-- Definitional expansion of `rampSlope`. -/
theorem rampSlope_def (uTil : ℝ → ℝ) (ε y : ℝ) :
    rampSlope uTil ε y =
      (uTil (y + ε ^ 2 + 2 * ε) - uTil (y - ε ^ 2 - 2 * ε)) / (2 * ε ^ 2) := by
  rw [rampSlope]

/-- Positivity and pairwise separation of `outerWin ε y` windows inside `(a, b)` for `y ∈ F`. -/
@[expose] def IsJumpSeparated (F : Finset ℝ) (a b ε : ℝ) : Prop :=
  0 < ε ∧ (∀ y ∈ F, a < y - ε ^ 2 - 2 * ε ∧ y + ε ^ 2 + 2 * ε < b) ∧
    ∀ y₁ ∈ F, ∀ y₂ ∈ F, y₁ ≠ y₂ → 2 * ε ^ 2 + 4 * ε < |y₁ - y₂|

/-- Integrability of a finite sum of integrable functions on `ℝ`. -/
theorem integrable_sum_finset {α : Type*} (s : Finset α) {μ : Measure ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ y ∈ s, Integrable (f y) μ) : Integrable (fun x ↦ ∑ y ∈ s, f y x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y₀ s hy₀ ih =>
    simp only [Finset.sum_insert hy₀]
    exact (hf y₀ (Finset.mem_insert_self y₀ s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- For any finite subset `F ⊆ (a, b)`, the jump windows become separated for sufficiently small
`ε > 0`. -/
theorem eventually_isJumpSeparated (F : Finset ℝ) {a b : ℝ}
    (hF : ∀ y ∈ F, y ∈ Ioo a b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsJumpSeparated F a b ε := by
  classical
  have ht1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 + 2 * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 + 2 * ε) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2 + 4 * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ 2 * ε ^ 2 + 4 * ε) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ F, a < y - ε ^ 2 - 2 * ε ∧ y + ε ^ 2 + 2 * ε < b := by
    rw [Filter.eventually_all_finset]; intro y hy
    filter_upwards [(tendsto_order.mp ht1).2 _
      (lt_min (sub_pos.mpr (hF y hy).1) (sub_pos.mpr (hF y hy).2))] with ε hε
    exact ⟨by linarith [lt_min_iff.mp hε], by linarith [lt_min_iff.mp hε]⟩
  have hev_sep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ F.offDiag, 2 * ε ^ 2 + 4 * ε < |p.1 - p.2| := by
    rw [Filter.eventually_all_finset]; intro p hp
    exact (tendsto_order.mp ht2).2 _ (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2))
  filter_upwards [self_mem_nhdsWithin, hev_bd, hev_sep] with ε hε hbd hsep
  exact ⟨hε, hbd, fun y₁ hy₁ y₂ hy₂ hne ↦ hsep (y₁, y₂) (Finset.mem_offDiag.mpr ⟨hy₁, hy₂, hne⟩)⟩

/-- Pairwise disjointness of closed outer jump windows under `IsJumpSeparated`. -/
theorem IsJumpSeparated.pairwiseDisjoint_Icc {F : Finset ℝ} {a b ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) :
    (F : Set ℝ).PairwiseDisjoint (fun y ↦ Icc (y - ε ^ 2 - 2 * ε) (y + ε ^ 2 + 2 * ε)) := by
  intro y₁ hy₁ y₂ hy₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
  have hd := hsep.2.2 y₁ hy₁ y₂ hy₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hd; linarith [hz₁.2, hz₂.1]
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hd; linarith [hz₁.1, hz₂.2]

/-- Pairwise disjointness of `outerWin ε y` under `IsJumpSeparated`. -/
theorem IsJumpSeparated.pairwiseDisjoint_outerWin {F : Finset ℝ} {a b ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) : (F : Set ℝ).PairwiseDisjoint (outerWin ε) :=
  hsep.pairwiseDisjoint_Icc.mono fun _ ↦ Ioo_subset_Icc_self

/-- Pairwise disjointness of `midWin ε y` under `IsJumpSeparated`. -/
theorem IsJumpSeparated.pairwiseDisjoint_midWin {F : Finset ℝ} {a b ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) : (F : Set ℝ).PairwiseDisjoint (midWin ε) :=
  hsep.pairwiseDisjoint_outerWin.mono fun _ _ hz ↦
    ⟨by linarith [hz.1, hsep.1], by linarith [hz.2, hsep.1]⟩

/-- Increment of `stepSum F c` across a separated outer window equals `c y`. -/
theorem stepSum_window_diff {F : Finset ℝ} {a b ε : ℝ} (hsep : IsJumpSeparated F a b ε)
    (c : ℝ → ℝ) {y : ℝ} (hy : y ∈ F) :
    stepSum F c (y + ε ^ 2 + 2 * ε) - stepSum F c (y - ε ^ 2 - 2 * ε) = c y := by
  have hε := hsep.1; have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [stepSum_apply, stepSum_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single y]
  · split_ifs <;> linarith
  · intro z hz hne; have hd := hsep.2.2 z hz y hy hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hd; split_ifs <;> linarith
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hd; split_ifs <;> linarith
  · exact fun h ↦ (h hy).elim

private lemma sbvDensity_sub_eq_sum {F : Finset ℝ} {a b ε : ℝ}
    (hsep : IsJumpSeparated F a b ε) (h uTil : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    ((Ioo a b \ sbvJumpUnion F ε).indicator h t +
        ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t) - h t =
      ∑ y ∈ F, ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t -
        (outerWin ε y).indicator h t) := by
  have hε := hsep.1
  by_cases htU : t ∈ sbvJumpUnion F ε
  · rw [indicator_of_notMem (show t ∉ Ioo a b \ sbvJumpUnion F ε from fun hm ↦ hm.2 htU),
      zero_add]
    obtain ⟨y₀, hy₀, hty₀⟩ := mem_iUnion₂.mp htU
    have hsum_h : ∑ y ∈ F, (outerWin ε y).indicator h t = h t := by
      rw [Finset.sum_eq_single y₀ (fun y hy hne ↦ indicator_of_notMem
          (Set.disjoint_left.mp (hsep.pairwiseDisjoint_outerWin hy₀ hy (Ne.symm hne)) hty₀) _)
        (fun hm ↦ (hm hy₀).elim), indicator_of_mem hty₀]
    rw [Finset.sum_sub_distrib, hsum_h]
  · rw [indicator_of_mem (show t ∈ Ioo a b \ sbvJumpUnion F ε from ⟨ht, htU⟩)]
    have h0a : ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t = 0 :=
      Finset.sum_eq_zero fun y hy ↦ indicator_of_notMem
        (fun hm ↦ htU (mem_biUnion hy ⟨by linarith [hm.1], by linarith [hm.2]⟩)) _
    have h0b : ∑ y ∈ F, (outerWin ε y).indicator h t = 0 :=
      Finset.sum_eq_zero fun y hy ↦ indicator_of_notMem (fun hm ↦ htU (mem_biUnion hy hm)) _
    rw [h0a, Finset.sum_sub_distrib, h0a, h0b]; ring

private lemma signedIntegralIoo_attach_dirac {a b : ℝ} (F : Finset ℝ)
    (hF : ∀ y ∈ F, y ∈ Ioo a b) (c : ℝ → ℝ) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Ioo a b))
    {M : ℝ} (hM : ∀ x ∈ Ioo a b, |φ x| ≤ M) :
    signedIntegralIoo
      (∑ y ∈ F.attach, c y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) φ =
      ∑ y ∈ F, c y * φ y := by
  classical
  have hsub : ∀ S : Finset (Ioo a b),
      signedIntegralIoo (∑ y ∈ S, c y.1 • (Measure.dirac y).toSignedMeasure) φ =
        ∑ y ∈ S, c y.1 * φ y.1 :=
    Finset.induction (by simp [signedIntegralIoo_zero_measure]) fun y₀ s hy₀ ih ↦ by
      rw [Finset.sum_insert hy₀, Finset.sum_insert hy₀,
        signedIntegralIoo_measure_add (integrable_of_continuousOn_bounded hφc hM)
          (integrable_of_continuousOn_bounded hφc hM),
        signedIntegralIoo_measure_smul (c y₀.1) (integrable_of_continuousOn_bounded hφc hM),
        signedIntegralIoo_dirac, ih]
  let emb : {y : ℝ // y ∈ F} ↪ Ioo a b :=
    ⟨fun y ↦ ⟨y.1, hF y.1 y.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : Ioo a b ↦ z.1) h)⟩
  rw [show (∑ y ∈ F.attach, c y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) =
      ∑ z ∈ F.attach.map emb, c z.1 • (Measure.dirac z).toSignedMeasure by
    rw [Finset.sum_map]; rfl, hsub, Finset.sum_map]
  exact Finset.sum_attach F (fun y ↦ c y * φ y)

/-! ### 2. Restriction flat-norm monotonicity, ramp smearing, and subinterval recovery -/

/-- Transitivity of `restrictSignedMeasureIoo` across nested subintervals. -/
theorem restrictSignedMeasureIoo_trans {a₀ b₀ a₁ b₁ c d : ℝ}
    (hsub : Ioo c d ⊆ Ioo a₁ b₁) (μ : SignedMeasure (Ioo a₀ b₀)) :
    restrictSignedMeasureIoo a₁ b₁ c d (restrictSignedMeasureIoo a₀ b₀ a₁ b₁ μ) =
      restrictSignedMeasureIoo a₀ b₀ c d μ := by
  ext s hs
  rw [restrictSignedMeasureIoo_apply a₁ b₁ c d _ hs, restrictSignedMeasureIoo_apply a₀ b₀ c d _ hs,
    restrictSignedMeasureIoo_apply a₀ b₀ a₁ b₁ _
      (((measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr hs).preimage
        measurable_subtype_coe)]
  congr 1; ext x
  exact ⟨fun ⟨_, ⟨z, hzs, hyz⟩, hyx⟩ ↦ ⟨z, hzs, hyz.trans hyx⟩,
    fun ⟨z, hzs, hzx⟩ ↦ ⟨⟨z.1, hsub z.2⟩, ⟨z, hzs, rfl⟩, hzx⟩⟩

/-- Flat-norm contraction under `restrictSignedMeasureIoo`. -/
theorem flatNormIoo_restrict_le {a' b' c d : ℝ} (hsub : Ioo c d ⊆ Ioo a' b')
    (μ : SignedMeasure (Ioo a' b')) :
    flatNormIoo c d (restrictSignedMeasureIoo a' b' c d μ) ≤ flatNormIoo a' b' μ := by
  rw [← flatNormOnOpen_Ioo_sub_eq hsub μ, ← flatNormOnOpen_Ioo_eq μ]
  exact flatNormOnOpen_mono hsub μ

/-- Flat-norm error bound when replacing a finite jump measure `σ + g ℒ¹` on `(a', b')` by the
ramp-smeared density `g_ε`. -/
theorem flatNormIoo_ac_step_recovery_le {a' b' K M : ℝ}
    {φ g : ℝ → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) (hM : ∀ x ∈ Icc a' b', |deriv φ x| ≤ M)
    (F : Finset ℝ) (hF : ∀ y ∈ F, y ∈ Ioo a' b') (c : ℝ → ℝ)
    (hu_bd : ∀ x ∈ Ioo a' b', |φ x + stepSum F c x| ≤ K)
    (hg : IntegrableOn g (Ioo a' b') volume) {ε : ℝ} (hsep : IsJumpSeparated F a' b' ε) :
    let uTil := fun x ↦ φ x + stepSum F c x
    let g_ε := fun x ↦ (Ioo a' b' \ sbvJumpUnion F ε).indicator g x +
      ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x
    let σ := ∑ y ∈ F.attach,
      c y.1 • (Measure.dirac (⟨y.1, hF y.1 y.2⟩ : Ioo a' b')).toSignedMeasure
    flatNormIoo a' b' (lebesgueDensityMeasure a' b' g_ε - (σ + lebesgueDensityMeasure a' b' g)) ≤
      ∑ y ∈ F, (2 * K * ε ^ 2 + M * (2 * ε ^ 2 + 4 * ε) + ∫ t in outerWin ε y, |g t|) := by
  classical
  dsimp only
  let uTil := fun x ↦ φ x + stepSum F c x
  let g_ε := fun x ↦ (Ioo a' b' \ sbvJumpUnion F ε).indicator g x +
    ∑ y ∈ F, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x
  let σ : SignedMeasure (Ioo a' b') :=
    ∑ y ∈ F.attach, c y.1 • (Measure.dirac (⟨y.1, hF y.1 y.2⟩ : Ioo a' b')).toSignedMeasure
  have hε : 0 < ε := hsep.1; have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hg_ε_int : IntegrableOn g_ε (Ioo a' b') volume :=
    (((integrable_indicator_iff (measurableSet_Ioo.diff
      (Finset.measurableSet_biUnion F fun _ _ ↦ measurableSet_Ioo))).mpr
        (hg.mono_set sdiff_subset)).add
      (integrable_sum_finset F fun y _ ↦ (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)))).integrableOn
  refine flatNormIoo_le_iff.mpr fun ψ hψ ↦ ?_
  obtain ⟨hψ_lip, hψ_le1, _⟩ := (isFlatTestFunIoo_iff a' b' ψ).mp hψ
  have hψ_cont : Continuous ψ := hψ.continuous
  have hψ_int (μ : SignedMeasure (Ioo a' b')) :
      Integrable (fun x : Ioo a' b' ↦ ψ x.1) μ.totalVariation :=
    integrable_of_continuousOn_bounded hψ_cont.continuousOn fun x _ ↦ hψ_le1 x
  have hsub_meas : lebesgueDensityMeasure a' b' g_ε - (σ + lebesgueDensityMeasure a' b' g) =
      lebesgueDensityMeasure a' b' (fun x ↦ g_ε x - g x) - σ := by
    rw [lebesgueDensityMeasure_sub hg_ε_int hg]; abel
  have hdens : signedIntegralIoo (lebesgueDensityMeasure a' b' (fun x ↦ g_ε x - g x)) ψ =
      ∫ x in Ioo a' b', ψ x * (g_ε x - g x) := by
    rw [lebesgueDensityMeasure_def]
    exact signedIntegralIoo_withDensityᵥ_volume (hg_ε_int.sub hg)
      (hψ_cont.comp continuous_subtype_val).aestronglyMeasurable fun x _ ↦ hψ_le1 x
  rw [hsub_meas, signedIntegralIoo_measure_sub (hψ_int _) (hψ_int _), hdens,
    signedIntegralIoo_attach_dirac F hF c hψ_cont.continuousOn fun x _ ↦ hψ_le1 x]
  have hterm_int (y : ℝ) (hy : y ∈ F) :
      IntegrableOn (fun x ↦ ψ x * ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x -
        (outerWin ε y).indicator g x)) (Ioo a' b') volume := by
    have hc : IntegrableOn (fun _ : ℝ ↦ rampSlope uTil ε y) (innerWin ε y) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hdiff := ((integrable_indicator_iff measurableSet_Ioo).mpr hc).sub
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hg.mono_set fun z hz ↦ ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans (hsep.2.1 y hy).2⟩))
    exact (hdiff.norm.mono' (hψ_cont.aestronglyMeasurable.mul hdiff.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψ_le1 x))).integrableOn
  have hdens_sum : ∫ x in Ioo a' b', ψ x * (g_ε x - g x) =
      ∑ y ∈ F, ∫ x in Ioo a' b', ψ x * ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x -
        (outerWin ε y).indicator g x) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [sbvDensity_sub_eq_sum hsep g uTil hx, Finset.mul_sum], integral_finsetSum F hterm_int]
  rw [hdens_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
  have hin_sub : innerWin ε y ⊆ Ioo a' b' := fun z hz ↦
    ⟨(hsep.2.1 y hy).1.trans (by linarith [hz.1]),
      (by linarith [hz.2] : z < _).trans (hsep.2.1 y hy).2⟩
  have hout_sub : outerWin ε y ⊆ Ioo a' b' := fun z hz ↦
    ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans (hsep.2.1 y hy).2⟩
  have hsplit_int : ∫ x in Ioo a' b', ψ x *
      ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x - (outerWin ε y).indicator g x) =
      (∫ x in innerWin ε y, ψ x * rampSlope uTil ε y) - ∫ x in outerWin ε y, ψ x * g x := by
    have hpt : ∀ x, ψ x * ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x -
        (outerWin ε y).indicator g x) =
        (innerWin ε y).indicator (fun z ↦ ψ z * rampSlope uTil ε y) x -
          (outerWin ε y).indicator (fun z ↦ ψ z * g z) x := fun x ↦ by
      rw [mul_sub]; congr 1
      · by_cases h : x ∈ innerWin ε y <;> simp [h]
      · by_cases h : x ∈ outerWin ε y <;> simp [h]
    have hi1 : IntegrableOn (fun x ↦ (innerWin ε y).indicator (fun z ↦ ψ z * rampSlope uTil ε y) x)
        (Ioo a' b') volume := ((integrable_indicator_iff measurableSet_Ioo).mpr
      (((hψ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self).mul_const _)).integrableOn
    have hi2 : IntegrableOn (fun x ↦ (outerWin ε y).indicator (fun z ↦ ψ z * g z) x)
        (Ioo a' b') volume := ((integrable_indicator_iff measurableSet_Ioo).mpr
      ((hg.mono_set hout_sub).norm.mono'
        (hψ_cont.aestronglyMeasurable.restrict.mul (hg.mono_set hout_sub).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ_le1 x)))).integrableOn
    simp_rw [hpt]
    rw [integral_sub hi1 hi2, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hin_sub,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hout_sub]
  let l_y := y - ε ^ 2 - 2 * ε; let r_y := y + ε ^ 2 + 2 * ε
  have hly_ioo : l_y ∈ Ioo a' b' :=
    ⟨(hsep.2.1 y hy).1, by dsimp [l_y]; linarith [(hsep.2.1 y hy).2]⟩
  have hry_ioo : r_y ∈ Ioo a' b' :=
    ⟨by dsimp [r_y]; linarith [(hsep.2.1 y hy).1], (hsep.2.1 y hy).2⟩
  have hramp_const :
      ∫ x in innerWin ε y, ψ y * rampSlope uTil ε y = (uTil r_y - uTil l_y) * ψ y := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
      show y + ε ^ 2 - (y - ε ^ 2) = 2 * ε ^ 2 by ring, rampSlope]
    have hne2 : (2 * ε ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hne2]; ring
  have hdecomp : (∫ x in Ioo a' b', ψ x * ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x -
        (outerWin ε y).indicator g x)) - c y * ψ y =
      (∫ x in innerWin ε y, (ψ x - ψ y) * rampSlope uTil ε y) +
        ((uTil r_y - uTil l_y) - c y) * ψ y - ∫ x in outerWin ε y, ψ x * g x := by
    have hsub_in : ∫ x in innerWin ε y, (ψ x - ψ y) * rampSlope uTil ε y =
        (∫ x in innerWin ε y, ψ x * rampSlope uTil ε y) -
          ∫ x in innerWin ε y, ψ y * rampSlope uTil ε y := by
      simp_rw [sub_mul]
      exact integral_sub ((((hψ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self)).mul_const _)
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    rw [hsplit_int, hsub_in, hramp_const]; ring
  have hb1 : |∫ x in innerWin ε y, (ψ x - ψ y) * rampSlope uTil ε y| ≤ 2 * K * ε ^ 2 := by
    have hK_nn : 0 ≤ K := (abs_nonneg _).trans (hu_bd y (hF y hy))
    have hramp_le : |rampSlope uTil ε y| ≤ K / ε ^ 2 := by
      rw [rampSlope, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ε ^ 2)]
      have hdu : |uTil r_y - uTil l_y| ≤ 2 * K :=
        (abs_sub _ _).trans
          ((add_le_add (hu_bd r_y hry_ioo) (hu_bd l_y hly_ioo)).trans_eq (by ring))
      calc |uTil r_y - uTil l_y| / (2 * ε ^ 2) ≤ (2 * K) / (2 * ε ^ 2) :=
            div_le_div_of_nonneg_right hdu (by positivity)
        _ = K / ε ^ 2 := by field_simp
    have hlip_in : ∀ x ∈ innerWin ε y, |ψ x - ψ y| ≤ ε ^ 2 := fun x hx ↦ by
      have hd := hψ_lip.dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hd
      exact hd.trans (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    calc |∫ x in innerWin ε y, (ψ x - ψ y) * rampSlope uTil ε y|
        ≤ ∫ x in innerWin ε y, ‖(ψ x - ψ y) * rampSlope uTil ε y‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ _ in innerWin ε y, (K : ℝ) := by
          refine setIntegral_mono_on
            ((((hψ_cont.sub continuous_const).continuousOn.integrableOn_compact
              isCompact_Icc).mono_set Ioo_subset_Icc_self).mul_const _).norm
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo fun x hx ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          calc |ψ x - ψ y| * |rampSlope uTil ε y|
              ≤ ε ^ 2 * (K / ε ^ 2) :=
                mul_le_mul (hlip_in x hx) hramp_le (abs_nonneg _) (by positivity)
            _ = K := mul_div_cancel₀ K hε2.ne'
      _ = 2 * K * ε ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
  have hb2 : |((uTil r_y - uTil l_y) - c y) * ψ y| ≤ M * (2 * ε ^ 2 + 4 * ε) := by
    have hdiff : (uTil r_y - uTil l_y) - c y = φ r_y - φ l_y := by
      dsimp only [uTil]; linarith [stepSum_window_diff hsep c hy]
    have hmvt := (convex_Icc a' b').norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hφ_c1.differentiable one_ne_zero x)) (fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hM x hx)
      (Ioo_subset_Icc_self hly_ioo) (Ioo_subset_Icc_self hry_ioo)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show 0 < r_y - l_y by dsimp [r_y, l_y]; linarith)] at hmvt
    rw [hdiff, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hψ_le1 y)).trans
      (hmvt.trans_eq (by dsimp [r_y, l_y]; ring))
  have hb3 : |∫ x in outerWin ε y, ψ x * g x| ≤ ∫ t in outerWin ε y, |g t| := by
    have hfg : IntegrableOn (fun x ↦ ψ x * g x) (outerWin ε y) volume :=
      (hg.mono_set hout_sub).norm.mono'
        (hψ_cont.aestronglyMeasurable.restrict.mul (hg.mono_set hout_sub).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ_le1 x))
    calc |∫ x in outerWin ε y, ψ x * g x|
        ≤ ∫ x in outerWin ε y, ‖ψ x * g x‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ t in outerWin ε y, |g t| :=
          setIntegral_mono_on hfg.norm (IntegrableOn.mono_set hg.abs hout_sub)
            measurableSet_Ioo fun x _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hψ_le1 x)
  rw [hdecomp]
  linarith [abs_sub ((∫ x in innerWin ε y, (ψ x - ψ y) * rampSlope uTil ε y) +
      ((uTil r_y - uTil l_y) - c y) * ψ y) (∫ x in outerWin ε y, ψ x * g x),
    abs_add_le (∫ x in innerWin ε y, (ψ x - ψ y) * rampSlope uTil ε y)
      (((uTil r_y - uTil l_y) - c y) * ψ y)]

/-- Integrating the ramp-smeared derivative `w_ε` produces a `W^{1,1}(a, b)` function agreeing with
`uTil` outside `sbvJumpUnion J ε`. -/
theorem smear_w11_and_outside_eq {a b C₀ ε : ℝ} (hab : a < b)
    {G' : ℝ → ℝ} (hG'_int : IntegrableOn G' (Ioo a b) volume)
    (J : Finset ℝ) (jump : ℝ → ℝ) (hsep : IsJumpSeparated J a b ε) :
    let uTil := fun x ↦ C₀ + (∫ t in a..x, (Ioo a b).indicator G' t) + stepSum J jump x
    let w_ε := fun x ↦ (Ioo a b \ sbvJumpUnion J ε).indicator G' x +
      ∑ y ∈ J, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x
    let u_ε := fun x ↦ C₀ + ∫ t in a..x, w_ε t
    Integrable w_ε volume ∧ IntegrableOn u_ε (Ioo a b) volume ∧
      MemW11Ioo a b u_ε ∧ bvACDeriv a b u_ε =ᵐ[volume.restrict (Ioo a b)] w_ε ∧
      (∀ x ∈ Ioo a b \ sbvJumpUnion J ε, u_ε x = uTil x) := by
  classical
  dsimp only
  let uTil := fun x ↦ C₀ + (∫ t in a..x, (Ioo a b).indicator G' t) + stepSum J jump x
  let w_ε := fun x ↦ (Ioo a b \ sbvJumpUnion J ε).indicator G' x +
    ∑ y ∈ J, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x
  let u_ε := fun x ↦ C₀ + ∫ t in a..x, w_ε t
  have hε : 0 < ε := hsep.1; have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hG'_glob : Integrable ((Ioo a b).indicator G') volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hG'_int
  have hw_int : Integrable w_ε volume :=
    ((integrable_indicator_iff (measurableSet_Ioo.diff
      (Finset.measurableSet_biUnion J fun _ _ ↦ measurableSet_Ioo))).mpr
        (hG'_int.mono_set sdiff_subset)).add
      (integrable_sum_finset J fun y _ ↦ (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)))
  have hu_ac : AbsolutelyContinuousOnInterval u_ε a b :=
    ((LipschitzWith.const C₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hw_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hu_int : IntegrableOn u_ε (Ioo a b) volume := by
    have hcont : ContinuousOn u_ε (Icc a b) := by simpa [uIcc_of_le hab.le] using hu_ac.continuousOn
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hderiv_ae : deriv u_ε =ᵐ[volume.restrict (Ioo a b)] w_ε := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hw_int.locallyIntegrable]
      with x hx _
    have hd : HasDerivAt u_ε (0 + w_ε x) x := (hasDerivAt_const x C₀).add (hx a)
    rw [zero_add] at hd; exact hd.deriv
  have hu_w11 : MemW11Ioo a b u_ε :=
    (memW11Ioo_iff_exists_absolutelyContinuous hab).mpr
      ⟨u_ε, hu_ac, hw_int.integrableOn.congr_fun_ae hderiv_ae.symm, Filter.EventuallyEq.rfl⟩
  have hbv_deriv_ae : bvACDeriv a b u_ε =ᵐ[volume.restrict (Ioo a b)] w_ε :=
    (MemW11Ioo.deriv_ae_eq_bvACDeriv hab hu_ac Filter.EventuallyEq.rfl).symm.trans hderiv_ae
  have hjump_int : ∀ y ∈ J,
      ∫ t in outerWin ε y, ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t -
        (outerWin ε y).indicator G' t) = jump y := fun y hy ↦ by
    let l_y := y - ε ^ 2 - 2 * ε; let r_y := y + ε ^ 2 + 2 * ε
    have hly_ioo : l_y ∈ Ioo a b :=
      ⟨(hsep.2.1 y hy).1, by dsimp [l_y]; linarith [(hsep.2.1 y hy).2]⟩
    have hry_ioo : r_y ∈ Ioo a b :=
      ⟨by dsimp [r_y]; linarith [(hsep.2.1 y hy).1], (hsep.2.1 y hy).2⟩
    have hlry : l_y ≤ r_y := by dsimp [l_y, r_y]; linarith
    have hin_sub : innerWin ε y ⊆ outerWin ε y :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hout_sub : outerWin ε y ⊆ Ioo a b :=
      fun z hz ↦ ⟨hly_ioo.1.trans hz.1, hz.2.trans hry_ioo.2⟩
    have hint2 : IntegrableOn ((outerWin ε y).indicator G') (outerWin ε y) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr (hG'_int.mono_set hout_sub)).integrableOn
    rw [integral_sub ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).integrableOn
        hint2,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hin_sub, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
      show y + ε ^ 2 - (y - ε ^ 2) = 2 * ε ^ 2 by ring, rampSlope,
      mul_div_cancel₀ _ (by positivity), setIntegral_indicator measurableSet_Ioo, inter_self]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := l_y) (c := r_y) hG'_glob.intervalIntegrable hG'_glob.intervalIntegrable
    have hG_int : ∫ t in outerWin ε y, G' t =
        (∫ t in a..r_y, (Ioo a b).indicator G' t) - ∫ t in a..l_y, (Ioo a b).indicator G' t := by
      have hlr_eq : ∫ t in outerWin ε y, G' t = ∫ t in l_y..r_y, (Ioo a b).indicator G' t := by
        rw [intervalIntegral.integral_of_le hlry, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
          (indicator_of_mem (s := Ioo a b) (hout_sub ht) G').symm
      linarith
    have hdu : uTil r_y - uTil l_y = ((∫ t in a..r_y, (Ioo a b).indicator G' t) -
        ∫ t in a..l_y, (Ioo a b).indicator G' t) + jump y := by
      dsimp only [uTil]; linarith [stepSum_window_diff hsep jump hy]
    linarith
  have heq_outside : ∀ x ∈ Ioo a b \ sbvJumpUnion J ε, u_ε x = uTil x := fun x ⟨hx, hxU⟩ ↦ by
    have hG_ind_ax : ∫ t in a..x, (Ioo a b).indicator G' t = ∫ t in Ioo a x, G' t := by
      rw [intervalIntegral.integral_of_le hx.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        indicator_of_mem (s := Ioo a b) ⟨ht.1, ht.2.trans hx.2⟩ G'
    have hsub_int : ∫ t in a..x, w_ε t =
        (∫ t in a..x, (Ioo a b).indicator G' t) + ∫ t in Ioo a x, (w_ε t - G' t) := by
      rw [hG_ind_ax, intervalIntegral.integral_of_le hx.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        integral_sub hw_int.integrableOn (hG'_int.mono_set (Ioo_subset_Ioo_right hx.2.le))]; ring
    have hpiece_int (y : ℝ) (hy : y ∈ J) :
        IntegrableOn (fun t ↦ (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t -
          (outerWin ε y).indicator G' t) (Ioo a x) volume :=
      (((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).sub
        ((integrable_indicator_iff measurableSet_Ioo).mpr (hG'_int.mono_set fun z hz ↦
          ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans (hsep.2.1 y hy).2⟩))).integrableOn
    have hcongr_ax : ∫ t in Ioo a x, (w_ε t - G' t) = ∑ y ∈ J, ∫ t in Ioo a x,
        ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t -
          (outerWin ε y).indicator G' t) := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
          sbvDensity_sub_eq_sum hsep G' uTil ⟨ht.1, ht.2.trans_le hx.2.le⟩,
        integral_finsetSum J hpiece_int]
    have hterm_ax : ∀ y ∈ J,
        ∫ t in Ioo a x, ((innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t -
          (outerWin ε y).indicator G' t) = if y ≤ x then jump y else 0 := fun y hy ↦ by
      have hx_not_y : x ∉ outerWin ε y := fun hm ↦ hxU (mem_biUnion hy hm)
      split_ifs with hyx
      · have hry_le : y + ε ^ 2 + 2 * ε ≤ x :=
          by_contra fun hlt ↦ hx_not_y ⟨by linarith, not_le.mp hlt⟩
        have hout_sub : outerWin ε y ⊆ Ioo a x := fun z hz ↦
          ⟨(hsep.2.1 y hy).1.trans hz.1, hz.2.trans_le hry_le⟩
        let f : ℝ → ℝ := fun t ↦ (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t -
          (outerWin ε y).indicator G' t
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
      · have hx_le : x ≤ y - ε ^ 2 - 2 * ε :=
          by_contra fun hgt ↦ hx_not_y ⟨not_le.mp hgt, by linarith⟩
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have ht_out : t ∉ outerWin ε y := fun hm ↦ (ht.2.trans_le hx_le).not_gt hm.1
        have ht_in : t ∉ innerWin ε y := fun hm ↦ ht_out ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [indicator_of_notMem ht_in, indicator_of_notMem ht_out, sub_self]
    rw [show u_ε x = C₀ + ∫ t in a..x, w_ε t from rfl, hsub_int, hcongr_ax,
      Finset.sum_congr rfl hterm_ax]
    dsimp only [uTil]; rw [stepSum_apply]; ring
  exact ⟨hw_int, hu_int, hu_w11, hbv_deriv_ae, heq_outside⟩

/-- Subinterval `SBV²` recovery approximation extracting `C¹` AC part, uniform derivative bounds,
finite jump sets, and flat-norm/energy convergence from `exists_sbv2_recovery_approx_uniform`. -/
theorem exists_subinterval_recovery {a' b' c₀ K' : ℝ} (hab' : a' < b') (hc₀ : 0 ≤ c₀)
    {w' : L1Ioo a' b'} {γ' : SignedMeasure (Ioo a' b')} {g : ℝ → ℝ}
    (hw' : MemBV volume (iooOpens a' b') w') (hK_bd : MemLinftyLe a' b' K' w')
    (hg : IntegrableOn g (Ioo a' b') volume)
    (hγ' : γ' = bvSingularPart a' b' w' + lebesgueDensityMeasure a' b' g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a' b' w' x - g x) 2 (volume.restrict (Ioo a' b')))
    {wR : ℝ → ℝ} (hwR_bv : BoundedVariationOn wR univ) (hwR_rlim : ∀ x, wR.rightLim x = wR x)
    (hwR_rc : ∀ x, ContinuousWithinAt wR (Ici x) x)
    (hwR_ae : wR =ᵐ[volume.restrict (Ioo a' b')] w') :
    let E_lim : ℝ :=
      (∫ x in Ioo a' b', (bvACDeriv a' b' w' x - g x) ^ 2) + c₀ * (∫ x in Ioo a' b', |g x|) +
        2 * (∑' x : approxJumpSet a' b' w', cohesiveF c₀ (|approxJump w' x.1| / 2)) +
        c₀ * (bvCantorPart a' b' w').radonNorm
    ∃ (φ : ℕ → ℝ → ℝ) (F : ℕ → Finset ℝ) (c gHat : ℕ → ℝ → ℝ) (err M B_en : ℕ → ℝ)
      (γHat : ℕ → SignedMeasure (Ioo a' b')),
      (∀ k, ContDiff ℝ 1 (φ k)) ∧
      (∀ k, ∀ x ∈ Icc a' b', |deriv (φ k) x| ≤ M k) ∧
      (∀ k, 0 ≤ M k) ∧
      (∀ k, ∀ y ∈ F k, y ∈ Ioo a' b') ∧
      (∀ k, ∀ x ∈ Ioo a' b', |φ k x + stepSum (F k) (c k) x| ≤ K') ∧
      (∀ k, ∀ x ∈ Ioo a' b', |φ k x + stepSum (F k) (c k) x - wR x| ≤ err k) ∧
      Tendsto err atTop (𝓝 0) ∧
      (∀ k, IntegrableOn (gHat k) (Ioo a' b') volume) ∧
      (∀ k, MemLp (fun x ↦ deriv (φ k) x - gHat k x) 2 (volume.restrict (Ioo a' b'))) ∧
      Tendsto B_en atTop (𝓝 E_lim) ∧
      (∀ k, (∫ x in Ioo a' b', (deriv (φ k) x - gHat k x) ^ 2) +
          c₀ * (∫ x in Ioo a' b', |gHat k x|) +
          2 * (∑ y ∈ F k, cohesiveF c₀ (|c k y| / 2)) ≤ B_en k) ∧
      (∀ k (hF : ∀ y ∈ F k, y ∈ Ioo a' b'),
        γHat k = (∑ y ∈ (F k).attach,
          c k y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) +
          lebesgueDensityMeasure a' b' (gHat k)) ∧
      Tendsto (fun k ↦ flatNormIoo a' b' (γHat k - γ')) atTop (𝓝 0) := by
  classical
  obtain ⟨φ, F, c, gHat, err, B_en, hφ_c1, hφ_l2, hF, hv_bd, hv_err, herr, hgHat, hdiff_l2, _,
    hBen_lim, hBen_bd, uHat, γHat, huHat_ae, huHat_props, hconv, -⟩ :=
    exists_sbv2_recovery_approx_uniform hab' hc₀ hw' hK_bd hg hγ' hl2
      hwR_bv hwR_rlim hwR_rc hwR_ae
  have hex_M (k : ℕ) : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ x ∈ Icc a' b', |deriv (φ k) x| ≤ M0 := by
    obtain ⟨m0, hm0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hφ_c1 k).continuous_deriv le_rfl).continuousOn
    exact ⟨max m0 0, le_max_right _ _, fun x hx ↦ (hm0 x hx).trans (le_max_left _ _)⟩
  choose M hM_nn hM_bd using hex_M
  have hγ_form (k : ℕ) (hFk : ∀ y ∈ F k, y ∈ Ioo a' b') :
      γHat k = (∑ y ∈ (F k).attach,
        c k y.1 • (Measure.dirac ⟨y.1, hFk y.1 y.2⟩).toSignedMeasure) +
        lebesgueDensityMeasure a' b' (gHat k) := by
    let Mnn : ℝ≥0 := ⟨M k, hM_nn k⟩
    have hlip : LipschitzOnWith Mnn (φ k) (Icc a' b') :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ (hφ_c1 k).differentiable one_ne_zero x)
        (fun x hx ↦ show ‖deriv (φ k) x‖ ≤ (Mnn : ℝ) from hM_bd k x hx) (convex_Icc a' b')
    have hφ_ac : AbsolutelyContinuousOnInterval (φ k) a' b' :=
      (by simpa [uIcc_of_le hab'.le] using hlip :
        LipschitzOnWith Mnn (φ k) (uIcc a' b')).absolutelyContinuousOnInterval
    have hsing := (ac_add_stepSum_sbv2_props (c₀ := c₀) hab' hφ_ac (hφ_l2 k) (F k) hFk
      (c k)).2.2.2.2.1
    rw [(huHat_props k).2.2.1, bvSingularPart_congr_ae (huHat_ae k), hsing]
  exact ⟨φ, F, c, gHat, err, M, B_en, γHat, hφ_c1, hM_bd, hM_nn, hF, hv_bd, hv_err, herr,
    hgHat, hdiff_l2, hBen_lim, hBen_bd, hγ_form, tendsto_flatMeasureIoo_iff.mp hconv.2⟩

/-- Shrinking window integral `∫_{outerWin (ε n) y} |g|` tends to `0` as `ε n → 0`. -/
theorem tendsto_setIntegral_outerWin_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {y : ℝ} (hy : y ∈ Ioo a b) :
    Tendsto (fun n ↦ ∫ t in outerWin (ε n) y, |g t|) atTop (𝓝 0) := by
  have ht_rad : Tendsto (fun n ↦ |ε n ^ 2 + 2 * ε n|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ε n ^ 2 + 2 * ε n) atTop (𝓝 (0 : ℝ)) := by
      simpa using (hε.pow 2).add (tendsto_const_nhds.mul hε)
    simpa [abs_zero] using h0.abs
  have hev_sub : ∀ᶠ n in atTop, outerWin (ε n) y ⊆ Ioo a b := by
    filter_upwards [(tendsto_order.mp ht_rad).2 (min (y - a) (b - y))
      (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))] with n hn t ht
    have hlt := lt_min_iff.mp hn
    have h1 := (abs_lt.mp hlt.1).2; have h2 := (abs_lt.mp hlt.2).2
    have h3 := (abs_lt.mp hlt.1).1; have h4 := (abs_lt.mp hlt.2).1
    exact ⟨by linarith [ht.1, le_abs_self (ε n ^ 2 + 2 * ε n)],
      by linarith [ht.2, le_abs_self (ε n ^ 2 + 2 * ε n)]⟩
  have hdom : Tendsto (fun n ↦ ∫ t in Ioo a b, (outerWin (ε n) y).indicator (|g ·|) t)
      atTop (𝓝 (∫ _ in Ioo a b, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ |g z|)
      (Eventually.of_forall fun n ↦ hg.abs.1.indicator measurableSet_Ioo)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun z ↦ ?_) hg.abs ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)]
      by_cases hz : z ∈ outerWin (ε n) y
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]; exact abs_nonneg _
    · have hne : ∀ᵐ z ∂volume.restrict (Ioo a b), z ≠ y := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
        exact measure_mono_null (fun z hz ↦ mem_singleton_iff.mpr (by_contra fun hne ↦ hz.1 hne))
          (measure_singleton y)
      filter_upwards [hne] with z hzy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp ht_rad).2 |z - y|
        (abs_pos.mpr (sub_ne_zero.mpr hzy))] with n hn
      have hnot : z ∉ outerWin (ε n) y := fun hm ↦ by
        have h1 : |z - y| ≤ |ε n ^ 2 + 2 * ε n| := abs_le.mpr
          ⟨by linarith [hm.1, le_abs_self (ε n ^ 2 + 2 * ε n)],
           by linarith [hm.2, le_abs_self (ε n ^ 2 + 2 * ε n)]⟩
        exact h1.not_gt hn
      exact (indicator_of_notMem hnot _).symm
  rw [setIntegral_const, smul_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [hev_sub] with n hn
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hn]

end Papers.arxiv_2106_06470
