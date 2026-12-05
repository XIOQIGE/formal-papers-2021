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

public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Papers.arxiv_2106_06470.Defs

import PaperLib.Analysis.BoundedVariation.OneDimDecomposition
import PaperLib.Analysis.Sobolev.IntervalFlatNorm
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Papers.arxiv_2106_06470.Compactness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Subinterval Cutoff Localization on the `Γ`-Lower Limit (`arXiv:2106.06470v2`)

Subinterval cutoff extension `(u^I, γ^I)` of a `BV(a, b)` displacement `u` and Radon measure
`γ ∈ 𝓜(a, b)` over an open subinterval `I = (α, β) ⊆ (a, b)` (`a ≤ α < β ≤ b`), compatibility
with `BV` decomposition and admissibility, and Lemma `cutoff` (`main.tex:954–992`):
`seqGammaLiminf ... u^I γ^I ≤ seqGammaLiminfOn ... u γ (Ioo α β)`, verified under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».cutoffFun`: pointwise subinterval cutoff extension extending
  `u|_[α,β]` by `approxRightLim u α` on `(a, α)` and `approxLeftLim u β` on `(β, b)`.
- `Papers.«arxiv-2106.06470».cutoffLp`: `L¹(a, b)` element representing `cutoffFun a b u α β`.
- `Papers.«arxiv-2106.06470».cutoffMeasure`: signed Radon measure `γ ⌞ (α, β)` on `(a, b)`.
- `Papers.«arxiv-2106.06470».cutoff_memBV_and_admissible`: `BV`, `L^∞`, approximate derivative,
  singular part, and `L²` admissibility preservation for `(cutoffLp, cutoffMeasure)`.
- `Papers.«arxiv-2106.06470».cutoff_bvCantorPart_and_approxJump`: exact Cantor-part restriction
  and approximate-jump preservation for `cutoffLp`.
- `Papers.«arxiv-2106.06470».seqGammaLiminf_cutoff_le`: Lemma `cutoff` (`main.tex:954–969`).

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: estimate from below 1d`, Subsection
  `subsec: estimate from below volume part 1d`, Lemma `cutoff` (`main.tex:954–992`); used in
  Proposition `VPEP` Step 2 (`main.tex:1110–1140`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Cutoff displacement `cutoffFun`, `cutoffLp`, and measure restriction `cutoffMeasure` -/

/-- Pointwise subinterval cutoff extension `u^I` on `(a, b)`: equal to `approxRightLim u α` on
`(a, α)`, `u(x)` on `[α, β] ∩ (a, b)`, `approxLeftLim u β` on `(β, b)`, and `0` off `(a, b)`. -/
@[expose] noncomputable def cutoffFun (a b : ℝ) (u : ℝ → ℝ) (α β : ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioo a b then
    if x < α then approxRightLim u α else if x ≤ β then u x else approxLeftLim u β
  else 0

/-- Unfolding identity for `cutoffFun`. -/
theorem cutoffFun_def (a b : ℝ) (u : ℝ → ℝ) (α β : ℝ) :
    cutoffFun a b u α β = fun x ↦ if x ∈ Ioo a b then
      if x < α then approxRightLim u α else if x ≤ β then u x else approxLeftLim u β
    else 0 := rfl

/-- Evaluation identity for `cutoffFun`. -/
@[simp] theorem cutoffFun_apply (a b : ℝ) (u : ℝ → ℝ) (α β x : ℝ) :
    cutoffFun a b u α β x = if x ∈ Ioo a b then
      if x < α then approxRightLim u α else if x ≤ β then u x else approxLeftLim u β
    else 0 := rfl

/-- Evaluation of `cutoffFun` inside `(a, b)`. -/
theorem cutoffFun_of_mem_Ioo {a b α β x : ℝ} (u : ℝ → ℝ) (hx : x ∈ Ioo a b) :
    cutoffFun a b u α β x =
      if x < α then approxRightLim u α else if x ≤ β then u x else approxLeftLim u β :=
  ite_eq_left hx

/-- Integrability of `cutoffFun a b u α β` on `(a, b)` whenever `u` is integrable on `(a, b)`. -/
theorem integrableOn_cutoffFun {a b : ℝ} (α β : ℝ) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo a b) volume) :
    IntegrableOn (cutoffFun a b u α β) (Ioo a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  let C : ℝ := max |approxRightLim u α| |approxLeftLim u β|
  have hC_nn : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
  let g : ℝ → ℝ := (Iio α).indicator (fun _ ↦ approxRightLim u α) +
    ((Icc α β).indicator u + (Ici α ∩ Ioi β).indicator (fun _ ↦ approxLeftLim u β))
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
    ((aestronglyMeasurable_const (μ := volume.restrict (Ioo a b))).indicator
      measurableSet_Iio).add ((hu.aestronglyMeasurable.indicator measurableSet_Icc).add
        (aestronglyMeasurable_const.indicator (measurableSet_Ici.inter measurableSet_Ioi)))
  have hcut_ae : cutoffFun a b u α β =ᵐ[volume.restrict (Ioo a b)] g := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    rw [cutoffFun_of_mem_Ioo u hx]; dsimp only [g, Pi.add_apply]
    by_cases h1 : x < α
    · simp [h1, h1.not_ge]
    · by_cases h2 : x ≤ β <;> simp [h1, not_lt.mp h1, h2, not_le.mp]
  refine Integrable.mono' (hu.norm.add (integrable_const C)) (hg_meas.congr hcut_ae.symm)
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, cutoffFun_apply]
  split_ifs
  · exact (le_max_left _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · exact le_add_of_nonneg_right hC_nn
  · exact (le_max_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [abs_zero]; exact add_nonneg (abs_nonneg _) hC_nn

/-- `L¹(a, b)` representative `u^I` of the subinterval cutoff extension `cutoffFun a b u α β`. -/
@[expose] noncomputable def cutoffLp (a b : ℝ) (u : L1Ioo a b) (α β : ℝ) : L1Ioo a b :=
  (memLp_one_iff_integrable.mpr (integrableOn_cutoffFun α β (L1.integrable_coeFn u))).toLp
    (cutoffFun a b u α β)

/-- Unfolding identity for `cutoffLp`. -/
theorem cutoffLp_def (a b : ℝ) (u : L1Ioo a b) (α β : ℝ) :
    cutoffLp a b u α β =
      (memLp_one_iff_integrable.mpr (integrableOn_cutoffFun α β (L1.integrable_coeFn u))).toLp
        (cutoffFun a b u α β) := rfl

/-- Almost-everywhere equality `(cutoffLp a b u α β : ℝ → ℝ) =ᵐ cutoffFun a b u α β` on
`(a, b)`. -/
theorem cutoffLp_ae_eq (a b : ℝ) (u : L1Ioo a b) (α β : ℝ) :
    (cutoffLp a b u α β : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] cutoffFun a b u α β :=
  (memLp_one_iff_integrable.mpr (integrableOn_cutoffFun α β (L1.integrable_coeFn u))).coeFn_toLp

/-- Signed Radon measure restriction `γ^I := γ ⌞ (α, β)` on `(a, b)`. -/
@[expose] noncomputable def cutoffMeasure (a b : ℝ) (γ : SignedMeasure (Ioo a b)) (α β : ℝ) :
    SignedMeasure (Ioo a b) :=
  γ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β)

/-- Unfolding identity for `cutoffMeasure`. -/
theorem cutoffMeasure_def (a b : ℝ) (γ : SignedMeasure (Ioo a b)) (α β : ℝ) :
    cutoffMeasure a b γ α β = γ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) := rfl

/-- Evaluation of `cutoffMeasure` on measurable subsets of `(a, b)`. -/
@[simp] theorem cutoffMeasure_apply (a b : ℝ) (γ : SignedMeasure (Ioo a b)) (α β : ℝ)
    {s : Set (Ioo a b)} (hs : MeasurableSet s) :
    cutoffMeasure a b γ α β s = γ (s ∩ (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β)) :=
  VectorMeasure.restrict_apply γ (measurableSet_Ioo.preimage measurable_subtype_coe) hs

/-- Restriction of a Lebesgue density measure `g ℒ¹` to `(α, β)` equals `1_{(α,β)} g ℒ¹`. -/
theorem cutoffMeasure_lebesgueDensityMeasure {a b α β : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    cutoffMeasure a b (lebesgueDensityMeasure a b g) α β =
      lebesgueDensityMeasure a b ((Ioo α β).indicator g) := by
  let S : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β
  have hS : MeasurableSet S := measurableSet_Ioo.preimage measurable_subtype_coe
  have hg_int : Integrable (fun x : Ioo a b ↦ g x.1) (lebesgueIoo a b) :=
    (integrable_lebesgueIoo_iff_integrableOn a b g).mpr hg
  have hind_int : Integrable (fun x : Ioo a b ↦ (Ioo α β).indicator g x.1) (lebesgueIoo a b) :=
    (integrable_lebesgueIoo_iff_integrableOn a b _).mpr (hg.indicator measurableSet_Ioo)
  ext s hs
  rw [cutoffMeasure_apply a b _ α β hs, lebesgueDensityMeasure_def, lebesgueDensityMeasure_def,
    withDensityᵥ_apply hg_int (hs.inter hS), withDensityᵥ_apply hind_int hs,
    ← setIntegral_indicator hS]
  refine setIntegral_congr_fun hs fun x _ ↦ ?_
  by_cases hx : x.1 ∈ Ioo α β <;> simp [S, hx]

/-! ### 2. Preservation of `BV`, `L^∞`, Radon decomposition, and admissibility under cutoff -/

private lemma bv_rep_abs_le_of_memLinftyLe {a b K : ℝ} {u uR : ℝ → ℝ}
    (hK : MemLinftyLe a b K u) (huR_bv : BoundedVariationOn uR univ)
    (huR_rc : ∀ x, ContinuousWithinAt uR (Ici x) x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) :
    (∀ x ∈ Ico a b, |uR x| ≤ K) ∧ ∀ x ∈ Ioc a b, |uR.leftLim x| ≤ K := by
  have hae : ∀ᵐ y ∂volume.restrict (Ioo a b), |uR y| ≤ K := by
    filter_upwards [huR_ae, (memLinftyLe_iff u).mp hK] with y hy hyK; rwa [hy]
  have hnull : volume (Ioo a b ∩ {y | K < |uR y|}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae))
    exact fun _ ⟨hy1, hy2⟩ h ↦ not_le.mpr hy2 (h hy1)
  refine ⟨fun x hx ↦ by_contra fun hgt ↦ ?_, fun x hx ↦ by_contra fun hgt ↦ ?_⟩
  · push Not at hgt
    obtain ⟨V, hV_open, hxV, hV_sub⟩ := mem_nhdsWithin.mp ((huR_rc x).abs (Ioi_mem_nhds hgt))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x hxV
    have hpos : 0 < volume (Ioo x (min (x + r) b)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min (by linarith) hx.2))
    refine hpos.ne' (measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ ?_) hnull)
    have hyd : y < x + r := hy2.trans_le (min_le_left _ _)
    exact ⟨⟨hx.1.trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩,
      hV_sub ⟨hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
        hy1.le⟩⟩
  · push Not at hgt
    obtain ⟨V, hV_open, hxV, hV_sub⟩ :=
      mem_nhdsWithin.mp ((huR_bv.tendsto_leftLim x).abs (Ioi_mem_nhds hgt))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x hxV
    have hpos : 0 < volume (Ioo (max (x - r) a) x) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (by linarith) hx.1))
    refine hpos.ne' (measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ ?_) hnull)
    have hcy : x - r < y := (le_max_left _ _).trans_lt hy1
    exact ⟨⟨(le_max_right _ _).trans_lt hy1, hy2.trans_le hx.2⟩,
      hV_sub ⟨hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
        hy2⟩⟩

private lemma clamped_bv_props {α β : ℝ} (hαβ : α < β) {uR : ℝ → ℝ}
    (huR_bv : BoundedVariationOn uR univ) (huR_rc : ∀ x, ContinuousWithinAt uR (Ici x) x) :
    let uR_I : ℝ → ℝ := fun x ↦ if x < α then uR α else if x ≤ β then uR x else uR.leftLim β
    ∃ huR_I_bv : BoundedVariationOn uR_I univ,
      huR_I_bv.vectorMeasure = huR_bv.vectorMeasure.restrict (Ioo α β) := by
  intro uR_I
  have huR_rlim_α : uR.rightLim α = uR α := (huR_rc α).rightLim_eq
  have hvar_Iic : eVariationOn uR_I (Iic β) ≤ eVariationOn uR univ := by
    let φ : ℝ → ℝ := fun x ↦ max x α
    have heq : EqOn uR_I (uR ∘ φ) (Iic β) := fun x hx ↦ by
      dsimp only [uR_I, Function.comp_apply, φ]
      by_cases hxα : x < α
      · rw [ite_eq_left hxα, max_eq_right hxα.le]
      · rw [ite_eq_right hxα, ite_eq_left (mem_Iic.mp hx), max_eq_left (not_lt.mp hxα)]
    exact (eVariationOn.congr heq).le.trans (eVariationOn.comp_le_of_monotoneOn uR φ
      (fun _ _ _ _ h ↦ max_le_max_right α h) (fun _ _ ↦ mem_univ _))
  have hvar_Ici : eVariationOn uR_I (Ici β) ≤ edist (uR.leftLim β) (uR β) := by
    rw [eVariationOn]; refine iSup_le fun ⟨n, p, hp_mono, hp_mem⟩ ↦ ?_
    let S : Finset ℕ := (Finset.range n).filter fun i ↦ p i = β ∧ β < p (i + 1)
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
      by_contra hne
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hp_mono (Nat.succ_le_of_lt hlt), h1.2, h2.1]
      · linarith [hp_mono (Nat.succ_le_of_lt hgt), h2.2, h1.1]
    have hterm : ∀ i ∈ Finset.range n, edist (uR_I (p (i + 1))) (uR_I (p i)) ≤
        if i ∈ S then edist (uR.leftLim β) (uR β) else 0 := fun i hi ↦ by
      have hlt_or_eq (y : ℝ) (hy : β ≤ y) :
          (y = β ∧ uR_I y = uR β) ∨ (β < y ∧ uR_I y = uR.leftLim β) := by
        rcases eq_or_lt_of_le hy with rfl | hgt
        · exact Or.inl ⟨rfl, by
            dsimp [uR_I]; rw [ite_eq_right (not_lt.mpr hαβ.le), ite_eq_left le_rfl]⟩
        · exact Or.inr ⟨hgt, by
            dsimp [uR_I]
            rw [ite_eq_right (not_lt.mpr (hαβ.le.trans hy)), ite_eq_right (not_le.mpr hgt)]⟩
      rcases hlt_or_eq (p i) (hp_mem i) with ⟨hpi, hvi⟩ | ⟨hpi, hvi⟩ <;>
        rcases hlt_or_eq (p (i + 1)) (hp_mem (i + 1)) with ⟨hpi1, hvi1⟩ | ⟨hpi1, hvi1⟩
      · rw [hvi1, hvi, edist_self, ite_eq_right
          (fun h ↦ by linarith [(Finset.mem_filter.mp h).2.2])]
      · rw [hvi1, hvi, ite_eq_left (Finset.mem_filter.mpr ⟨hi, hpi, hpi1⟩)]
      · linarith [hp_mono (Nat.le_succ i)]
      · rw [hvi1, hvi, edist_self, ite_eq_right
          (fun h ↦ by linarith [(Finset.mem_filter.mp h).2.1])]
    calc ∑ i ∈ Finset.range n, edist (uR_I (p (i + 1))) (uR_I (p i))
        ≤ ∑ i ∈ Finset.range n, if i ∈ S then edist (uR.leftLim β) (uR β) else 0 :=
          Finset.sum_le_sum hterm
      _ = S.card • edist (uR.leftLim β) (uR β) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
            Finset.sum_const]
      _ ≤ 1 • edist (uR.leftLim β) (uR β) := by gcongr
      _ = edist (uR.leftLim β) (uR β) := one_nsmul _
  have huR_I_bv : BoundedVariationOn uR_I univ := by
    have hunion : eVariationOn uR_I univ =
        eVariationOn uR_I (Iic β) + eVariationOn uR_I (Ici β) := by
      rw [← Iic_union_Ici (a := β)]; exact eVariationOn.union uR_I isGreatest_Iic isLeast_Ici
    exact (hunion ▸ ENNReal.add_lt_top.mpr ⟨hvar_Iic.trans_lt (lt_top_iff_ne_top.mpr huR_bv),
      hvar_Ici.trans_lt (edist_lt_top _ _)⟩).ne
  refine ⟨huR_I_bv, ?_⟩
  have hleft_le {x : ℝ} (hx : x ≤ α) : uR_I.leftLim x = uR α :=
    leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      dsimp only [uR_I]; rw [ite_eq_left (hy.trans_le hx)])
  have hleft_mid {x : ℝ} (hx1 : α < x) (hx2 : x ≤ β) : uR_I.leftLim x = uR.leftLim x :=
    leftLim_eq_of_tendsto ((huR_bv.tendsto_leftLim x).congr' <| by
      filter_upwards [Ioo_mem_nhdsLT hx1] with y ⟨hy1, hy2⟩
      dsimp only [uR_I]; rw [ite_eq_right (not_lt.mpr hy1.le), ite_eq_left (hy2.le.trans hx2)])
  have hleft_ge {x : ℝ} (hx : β < x) : uR_I.leftLim x = uR.leftLim β :=
    leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsLT hx] with y ⟨hy1, _⟩; dsimp only [uR_I]
      rw [ite_eq_right (not_lt.mpr (hαβ.le.trans hy1.le)), ite_eq_right (not_le.mpr hy1)])
  have hright_lt {x : ℝ} (hx : x < α) : uR_I.rightLim x = uR α :=
    rightLim_eq_of_tendsto (tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT hx] with y ⟨_, hy2⟩; dsimp only [uR_I]; rw [ite_eq_left hy2])
  have hright_mid {x : ℝ} (hx1 : α ≤ x) (hx2 : x < β) : uR_I.rightLim x = uR.rightLim x :=
    rightLim_eq_of_tendsto ((huR_bv.tendsto_rightLim x).congr' <| by
      filter_upwards [Ioo_mem_nhdsGT hx2] with y ⟨hy1, hy2⟩
      dsimp only [uR_I]; rw [ite_eq_right (not_lt.mpr (hx1.trans hy1.le)), ite_eq_left hy2.le])
  have hright_ge {x : ℝ} (hx : β ≤ x) : uR_I.rightLim x = uR.leftLim β :=
    rightLim_eq_of_tendsto (tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y); dsimp only [uR_I]
      rw [ite_eq_right (not_lt.mpr (hαβ.le.trans (hx.trans hy.le))),
        ite_eq_right (not_le.mpr (hx.trans_lt hy))])
  refine VectorMeasure.ext_of_Icc _ _ fun s t hst ↦ ?_
  rw [huR_I_bv.vectorMeasure_Icc hst,
    VectorMeasure.restrict_apply _ measurableSet_Ioo measurableSet_Icc]
  rcases le_or_gt t α with htα | hαt
  · rw [eq_empty_iff_forall_notMem.mpr
        (fun _ (h : _ ∈ Icc s t ∩ Ioo α β) ↦ by linarith [h.1.2, h.2.1]),
      VectorMeasure.empty, hleft_le (hst.trans htα)]
    rcases lt_or_eq_of_le htα with hlt | rfl
    · rw [hright_lt hlt, sub_self]
    · rw [hright_mid le_rfl hαβ, huR_rlim_α, sub_self]
  · rcases le_or_gt β s with hβs | hsβ
    · rw [eq_empty_iff_forall_notMem.mpr
          (fun _ (h : _ ∈ Icc s t ∩ Ioo α β) ↦ by linarith [h.1.1, h.2.2]),
        VectorMeasure.empty, hright_ge (hβs.trans hst)]
      rcases eq_or_lt_of_le hβs with rfl | hgt
      · rw [hleft_mid hαβ le_rfl, sub_self]
      · rw [hleft_ge hgt, sub_self]
    · rcases le_or_gt s α with hsα | hαs
      · rcases lt_or_ge t β with htβ | hβt
        · have heq : Icc s t ∩ Ioo α β = Ioc α t := by
            ext x; exact ⟨fun ⟨⟨_, hxt⟩, hxa, _⟩ ↦ ⟨hxa, hxt⟩,
              fun ⟨hxa, hxt⟩ ↦ ⟨⟨hsα.trans hxa.le, hxt⟩, hxa, hxt.trans_lt htβ⟩⟩
          rw [heq, huR_bv.vectorMeasure_Ioc hαt.le, hright_mid hαt.le htβ, hleft_le hsα,
            huR_rlim_α]
        · have heq : Icc s t ∩ Ioo α β = Ioo α β :=
            inter_eq_right.mpr fun _ h ↦ ⟨hsα.trans h.1.le, h.2.le.trans hβt⟩
          rw [heq, huR_bv.vectorMeasure_Ioo hαβ, hright_ge hβt, hleft_le hsα, huR_rlim_α]
      · rcases lt_or_ge t β with htβ | hβt
        · have heq : Icc s t ∩ Ioo α β = Icc s t :=
            inter_eq_left.mpr fun _ h ↦ ⟨hαs.trans_le h.1, h.2.trans_lt htβ⟩
          rw [heq, huR_bv.vectorMeasure_Icc hst, hright_mid (hαs.le.trans hst) htβ,
            hleft_mid hαs hsβ.le]
        · have heq : Icc s t ∩ Ioo α β = Ico s β := by
            ext x; exact ⟨fun ⟨⟨hxs, _⟩, _, hxb⟩ ↦ ⟨hxs, hxb⟩,
              fun ⟨hxs, hxb⟩ ↦ ⟨⟨hxs, hxb.le.trans hβt⟩, hαs.trans_le hxs, hxb⟩⟩
          rw [heq, huR_bv.vectorMeasure_Ico hsβ.le, hright_ge hβt, hleft_mid hαs hsβ.le]

private lemma comapSignedMeasureIoo_restrict {a b : ℝ} (μ : SignedMeasure ℝ) {T : Set ℝ}
    (hT : MeasurableSet T) :
    comapSignedMeasureIoo a b (μ.restrict T) =
      (comapSignedMeasureIoo a b μ).restrict (((↑) : Ioo a b → ℝ) ⁻¹' T) := by
  have hemb := measurableEmbedding_coe_Ioo a b
  have hTp : MeasurableSet (((↑) : Ioo a b → ℝ) ⁻¹' T) := hT.preimage measurable_subtype_coe
  ext s hs
  rw [comapSignedMeasureIoo_apply a b _ hs, VectorMeasure.restrict_apply _ hTp hs,
    comapSignedMeasureIoo_apply a b _ (hs.inter hTp),
    VectorMeasure.restrict_apply _ hT (hemb.measurableSet_image.mpr hs), image_inter_preimage]

/-- Distributional derivative identity `bvDeriv a b u^I = (bvDeriv a b u) ⌞ (α, β)` together
with `BV` and `L^∞` preservation under subinterval cutoff. -/
theorem cutoff_bvDeriv_eq {a b K α β : ℝ} (hab : a < b)
    (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) {u : L1Ioo a b}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u) :
    MemBV volume (iooOpens a b) (cutoffLp a b u α β) ∧
      MemLinftyLe a b K (cutoffLp a b u α β) ∧
      bvDeriv a b (cutoffLp a b u α β) =
        (bvDeriv a b u).restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) := by
  obtain ⟨uR, huR_bv, _, _, huR_rlim, huR_rc, huR_ae, _, _⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab hu
  have hlim := hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hu huR_bv huR_ae
  have hα_lim : approxRightLim u α = uR α := by
    rw [(hlim.1 α ⟨haα, hαβ.trans_le hβb⟩).2, huR_rlim α]
  have hβ_lim : approxLeftLim u β = uR.leftLim β :=
    (hlim.2.1 β ⟨haα.trans_lt hαβ, hβb⟩).2
  let uR_I : ℝ → ℝ := fun x ↦ if x < α then uR α else if x ≤ β then uR x else uR.leftLim β
  obtain ⟨huR_I_bv, hvec⟩ := clamped_bv_props hαβ huR_bv huR_rc
  have huR_I_ae : uR_I =ᵐ[volume.restrict (Ioo a b)] (cutoffLp a b u α β : ℝ → ℝ) := by
    have hae1 : uR_I =ᵐ[volume.restrict (Ioo a b)] cutoffFun a b u α β := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, huR_ae] with x hx_ioo hux
      rw [cutoffFun_of_mem_Ioo u hx_ioo, hα_lim, hβ_lim]
      dsimp only [uR_I]
      split_ifs <;> simp_all
    exact hae1.trans (cutoffLp_ae_eq a b u α β).symm
  have huR_I_memBV : MemBV volume (iooOpens a b) uR_I :=
    memBV_iff.mpr ⟨(huR_I_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self, huR_I_bv.totalVariationOn_lt_top _⟩
  have hbd := bv_rep_abs_le_of_memLinftyLe hK huR_bv huR_rc huR_ae
  have huR_I_K : ∀ x ∈ Ioo a b, |uR_I x| ≤ K := fun x hx_ioo ↦ by
    dsimp only [uR_I]
    by_cases hx1 : x < α
    · rw [ite_eq_left hx1]; exact hbd.1 α ⟨haα, hαβ.trans_le hβb⟩
    · rw [ite_eq_right hx1]
      by_cases hx2 : x ≤ β
      · rw [ite_eq_left hx2]; exact hbd.1 x ⟨hx_ioo.1.le, hx_ioo.2⟩
      · rw [ite_eq_right hx2]; exact hbd.2 β ⟨haα.trans_lt hαβ, hβb⟩
  have hu_cutoff_bv : MemBV volume (iooOpens a b) (cutoffLp a b u α β) :=
    (memBV_congr_ae huR_I_ae).mp huR_I_memBV
  have hu_cutoff_K : MemLinftyLe a b K (cutoffLp a b u α β) := by
    rw [memLinftyLe_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, huR_I_ae] with x hx_ioo hux
    rw [← hux]; exact huR_I_K x hx_ioo
  have hderiv : bvDeriv a b (cutoffLp a b u α β) =
      (bvDeriv a b u).restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) := by
    rw [bvDeriv_congr_ae huR_I_ae.symm, bvDeriv_def,
      derivSignedMeasure_eq_comap_vectorMeasure huR_I_bv, hvec,
      comapSignedMeasureIoo_restrict _ measurableSet_Ioo,
      ← derivSignedMeasure_eq_comap_vectorMeasure huR_bv,
      derivSignedMeasure_congr_ae huR_ae, ← bvDeriv_def]
  exact ⟨hu_cutoff_bv, hu_cutoff_K, hderiv⟩

private lemma restrict_mutuallySingular_lebesgueIoo {a b : ℝ} {σ : SignedMeasure (Ioo a b)}
    (hσ : σ ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure) {S : Set (Ioo a b)}
    (hS : MeasurableSet S) :
    σ.restrict S ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure := by
  rw [SignedMeasure.mutuallySingular_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hσ ⊢
  rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hS,
    ← SignedMeasure.totalVariation_eq_variation]
  exact hσ.mono_ac Measure.restrict_le_self.absolutelyContinuous Measure.AbsolutelyContinuous.rfl

private lemma restrict_lebesgueDensityMeasure {a b α β : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    (lebesgueDensityMeasure a b g).restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) =
      lebesgueDensityMeasure a b ((Ioo α β).indicator g) := by
  rw [← cutoffMeasure_def, cutoffMeasure_lebesgueDensityMeasure hg]

private lemma cutoff_bvDeriv_and_singularPart {a b K α β : ℝ} (hab : a < b)
    (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) {u : L1Ioo a b}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u) :
    MemBV volume (iooOpens a b) (cutoffLp a b u α β) ∧
      MemLinftyLe a b K (cutoffLp a b u α β) ∧
      bvDeriv a b (cutoffLp a b u α β) =
        (bvDeriv a b u).restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) ∧
      bvACDeriv a b (cutoffLp a b u α β) =ᵐ[volume.restrict (Ioo a b)]
        (Ioo α β).indicator (bvACDeriv a b u) ∧
      bvSingularPart a b (cutoffLp a b u α β) =
        (bvSingularPart a b u).restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) := by
  let S : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β
  have hS : MeasurableSet S := measurableSet_Ioo.preimage measurable_subtype_coe
  obtain ⟨hu_bv, hu_K, hderiv⟩ := cutoff_bvDeriv_eq hab haα hαβ hβb hu hK
  have hderiv_decomp : bvDeriv a b (cutoffLp a b u α β) =
      (bvSingularPart a b u).restrict S +
        lebesgueDensityMeasure a b ((Ioo α β).indicator (bvACDeriv a b u)) := by
    rw [hderiv, bvDeriv_eq_add_singularPart u, VectorMeasure.restrict_add, add_comm,
      restrict_lebesgueDensityMeasure (integrableOn_bvACDeriv a b u)]
  have hσ_ms := restrict_mutuallySingular_lebesgueIoo
    (SignedMeasure.mutuallySingular_singularPart (derivSignedMeasure a b u) (lebesgueIoo a b)) hS
  have hprops := singular_add_lebesgueDensityMeasure_props hσ_ms
    ((integrableOn_bvACDeriv a b u).indicator (measurableSet_Ioo (a := α) (b := β)))
  have hsing : bvSingularPart a b (cutoffLp a b u α β) = (bvSingularPart a b u).restrict S := by
    rw [bvSingularPart_def, ← bvDeriv_def, hderiv_decomp]; exact hprops.1
  have hac : bvACDeriv a b (cutoffLp a b u α β) =ᵐ[volume.restrict (Ioo a b)]
      (Ioo α β).indicator (bvACDeriv a b u) := by
    filter_upwards [hprops.2.1] with x hx; rwa [bvACDeriv_apply, hderiv_decomp]
  exact ⟨hu_bv, hu_K, hderiv, hac, hsing⟩

/-- Subinterval cutoff localization preserves `BV(a, b)`, `‖·‖_{L^∞} ≤ K`, and
`IsLimitAdmissible`, with `bvACDeriv` and `bvSingularPart` restricted to `I = (α, β)`. -/
theorem cutoff_memBV_and_admissible {a b K α β : ℝ} (hab : a < b)
    (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) {u : L1Ioo a b}
    {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    MemBV volume (iooOpens a b) (cutoffLp a b u α β) ∧
      MemLinftyLe a b K (cutoffLp a b u α β) ∧
      bvACDeriv a b (cutoffLp a b u α β) =ᵐ[volume.restrict (Ioo a b)]
        (Ioo α β).indicator (bvACDeriv a b u) ∧
      bvSingularPart a b (cutoffLp a b u α β) =
        (bvSingularPart a b u).restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) ∧
      cutoffMeasure a b γ α β =
        bvSingularPart a b (cutoffLp a b u α β) +
          lebesgueDensityMeasure a b ((Ioo α β).indicator g) ∧
      MemLp (fun x ↦ bvACDeriv a b (cutoffLp a b u α β) x - (Ioo α β).indicator g x) 2
        (volume.restrict (Ioo a b)) := by
  obtain ⟨hu_bv, hu_K, -, hac, hsing⟩ := cutoff_bvDeriv_and_singularPart hab haα hαβ hβb hu hK
  have hγ_eq : cutoffMeasure a b γ α β = bvSingularPart a b (cutoffLp a b u α β) +
      lebesgueDensityMeasure a b ((Ioo α β).indicator g) := by
    rw [cutoffMeasure_def, hγ, VectorMeasure.restrict_add, restrict_lebesgueDensityMeasure hg,
      hsing]
  have hl2_I : MemLp (fun x ↦ bvACDeriv a b (cutoffLp a b u α β) x - (Ioo α β).indicator g x) 2
      (volume.restrict (Ioo a b)) := by
    refine (hl2.indicator (measurableSet_Ioo (a := α) (b := β)).nullMeasurableSet).ae_eq
      (hac.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; by_cases hxI : x ∈ Ioo α β <;> simp [hxI]
  exact ⟨hu_bv, hu_K, hac, hsing, hγ_eq, hl2_I⟩

/-- Exact Cantor-part restriction and approximate-jump preservation under subinterval cutoff. -/
theorem cutoff_bvCantorPart_and_approxJump {a b K α β : ℝ} (hab : a < b)
    (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) {u : L1Ioo a b}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u) :
    bvCantorPart a b (cutoffLp a b u α β) =
        (bvCantorPart a b u).restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) ∧
      (bvCantorPart a b (cutoffLp a b u α β)).totalVariation =
        (bvCantorPart a b u).totalVariation.restrict (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) ∧
      approxJumpSet a b (cutoffLp a b u α β) = approxJumpSet a b u ∩ Ioo α β ∧
      (∀ x ∈ Ioo α β, approxJump (cutoffLp a b u α β) x = approxJump u x) ∧
      (∀ x ∈ Ioo a b \ Ioo α β, approxJump (cutoffLp a b u α β) x = 0) := by
  let S : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β
  have hS : MeasurableSet S := measurableSet_Ioo.preimage measurable_subtype_coe
  obtain ⟨hu_bv, -, hderiv, -, hsing⟩ := cutoff_bvDeriv_and_singularPart hab haα hαβ hβb hu hK
  have hsum : (bvJumpPart a b u).restrict S + (bvCantorPart a b u).restrict S =
      bvSingularPart a b (cutoffLp a b u α β) := by
    rw [← VectorMeasure.restrict_add, ← bvSingularPart_eq_jump_add_cantor u, hsing]
  have hj_at : IsPurelyAtomicSignedMeasure ((bvJumpPart a b u).restrict S) := by
    have hj_orig : IsPurelyAtomicSignedMeasure (bvJumpPart a b u) := by
      rw [bvJumpPart_def]
      exact SignedMeasure.isPurelyAtomicSignedMeasure_atomicPart (derivSignedMeasure a b u)
    obtain ⟨T, hT_cnt, hT_zero⟩ := (isPurelyAtomicSignedMeasure_iff _).mp hj_orig
    refine (isPurelyAtomicSignedMeasure_iff _).mpr ⟨T, hT_cnt, le_antisymm ?_ bot_le⟩
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hS,
      ← SignedMeasure.totalVariation_eq_variation,
      Measure.restrict_apply hT_cnt.measurableSet.compl]
    exact (measure_mono inter_subset_left).trans_eq hT_zero
  have hc_dif : IsDiffuseSignedMeasure ((bvCantorPart a b u).restrict S) := by
    refine (isDiffuseSignedMeasure_iff _).mpr fun x ↦ ?_
    rw [VectorMeasure.restrict_apply _ hS (measurableSet_singleton x)]
    by_cases hx : x ∈ S
    · rw [singleton_inter_of_mem hx, bvCantorPart_def, SignedMeasure.singularContinuousPart_def]
      exact (isDiffuseSignedMeasure_iff _).mp
        (SignedMeasure.isDiffuseSignedMeasure_diffusePart _) x
    · rw [singleton_inter_of_notMem hx, VectorMeasure.empty]
  have hcantor : bvCantorPart a b (cutoffLp a b u α β) = (bvCantorPart a b u).restrict S := by
    have hsplit := SignedMeasure.eq_atomicPart_and_diffusePart hsum hj_at hc_dif
    rw [bvCantorPart_def, SignedMeasure.singularContinuousPart_def, ← bvSingularPart_def]
    exact hsplit.2.symm
  have htv : (bvCantorPart a b (cutoffLp a b u α β)).totalVariation =
      (bvCantorPart a b u).totalVariation.restrict S := by
    rw [hcantor, SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hS,
      ← SignedMeasure.totalVariation_eq_variation]
  have hjump_in : ∀ x ∈ Ioo α β, approxJump (cutoffLp a b u α β) x = approxJump u x := by
    intro x hx; have hx_ioo : x ∈ Ioo a b := ⟨haα.trans_lt hx.1, hx.2.trans_le hβb⟩
    rw [← derivSignedMeasure_singleton_eq_approxJump_of_memBV hab hu_bv ⟨x, hx_ioo⟩,
      ← bvDeriv_def, hderiv, VectorMeasure.restrict_apply _ hS (measurableSet_singleton _),
      singleton_inter_of_mem (show (⟨x, hx_ioo⟩ : Ioo a b) ∈ S from hx), bvDeriv_def,
      derivSignedMeasure_singleton_eq_approxJump_of_memBV hab hu ⟨x, hx_ioo⟩]
  have hjump_out : ∀ x ∈ Ioo a b \ Ioo α β, approxJump (cutoffLp a b u α β) x = 0 := by
    intro x ⟨hx_ioo, hx_not⟩
    rw [← derivSignedMeasure_singleton_eq_approxJump_of_memBV hab hu_bv ⟨x, hx_ioo⟩,
      ← bvDeriv_def, hderiv, VectorMeasure.restrict_apply _ hS (measurableSet_singleton _),
      singleton_inter_of_notMem (show (⟨x, hx_ioo⟩ : Ioo a b) ∉ S from hx_not),
      VectorMeasure.empty]
  have hjset : approxJumpSet a b (cutoffLp a b u α β) = approxJumpSet a b u ∩ Ioo α β := by
    ext x; simp only [mem_approxJumpSet_iff, mem_inter_iff]
    refine ⟨fun ⟨hx_ioo, hne⟩ ↦ ?_, fun ⟨⟨hx_ioo, hne⟩, hxI⟩ ↦ ⟨hx_ioo, by rwa [hjump_in x hxI]⟩⟩
    by_cases hxI : x ∈ Ioo α β
    · exact ⟨⟨hx_ioo, by rwa [← hjump_in x hxI]⟩, hxI⟩
    · exact False.elim (hne (hjump_out x ⟨hx_ioo, hxI⟩))
  exact ⟨hcantor, htv, hjset, hjump_in, hjump_out⟩

/-! ### 3. Localization inequality on `seqGammaLiminf` (`Lemma cutoff`) -/

private lemma exists_pt_Ioo_le_avg_error {p q : ℝ} (hpq : p < q) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo p q) volume) :
    ∃ y ∈ Ioo p q, h y ≤ (q - p)⁻¹ * ∫ x in Ioo p q, h x := by
  let m : ℝ := (q - p)⁻¹ * ∫ x in Ioo p q, h x
  by_contra hnone; push Not at hnone
  have : IsFiniteMeasure (volume.restrict (Ioo p q)) := Real.isFiniteMeasure_restrict_Ioo p q
  have hf_int : IntegrableOn (fun x ↦ h x - m) (Ioo p q) volume := hh.sub (integrable_const m)
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioo p q)] fun x ↦ h x - m :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ sub_nonneg.mpr (hnone x hx).le
  have hpos_vol : 0 < volume (Function.support (fun x ↦ h x - m) ∩ Ioo p q) := by
    refine lt_of_lt_of_le ?_ (measure_mono fun x hx ↦ ⟨sub_ne_zero.mpr (hnone x hx).ne', hx⟩)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hpq)
  have hpos_int : 0 < ∫ x in Ioo p q, (h x - m) :=
    (setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int).mpr hpos_vol
  have hzero_int : ∫ x in Ioo p q, (h x - m) = 0 := by
    rw [integral_sub hh (integrable_const m), setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le hpq.le]
    have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
    dsimp only [m]; field_simp; ring
  linarith

private lemma setIntegral_abs_le_sqrt_mul_subset {A S : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA_fin : volume A < ⊤) {ξ : ℝ → ℝ} (hξ : MemLp ξ 2 (volume.restrict A))
    (hL2 : ∫ z in A, ξ z ^ 2 ≤ C) (hS_sub : S ⊆ A) :
    ∫ z in S, |ξ z| ≤ Real.sqrt C * Real.sqrt (volume.real S) := by
  have hA_inst : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  have hS_inst : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hS_sub le_rfl)
  have hξS : MemLp ξ 2 (volume.restrict S) :=
    hξ.mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have hξS1 : Integrable ξ (volume.restrict S) := hξS.integrable (by norm_num)
  have h_eLp : eLpNorm ξ 1 (volume.restrict S) ≤
      eLpNorm ξ 2 (volume.restrict S) * (volume.restrict S univ) ^ (1 / 1 - 1 / (2 : ℝ)) := by
    simpa [one_div] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hξS.aestronglyMeasurable
  have h1_eq : (∫ z in S, |ξ z|) = (eLpNorm ξ 1 (volume.restrict S)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hξS1.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hξS1.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have h2_le : (eLpNorm ξ 2 (volume.restrict S)).toReal ≤ Real.sqrt C := by
    refine (Real.le_sqrt ENNReal.toReal_nonneg hC).mpr ?_
    rw [hξS.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, inv_eq_one_div,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact (setIntegral_mono_set hξ.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hS_sub)).trans (by simpa only [Real.norm_eq_abs, sq_abs] using hL2)
  have hvol_eq : ((volume.restrict S univ) ^ (1 / 1 - 1 / (2 : ℝ))).toReal =
      Real.sqrt (volume.real S) := by
    rw [show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num, Measure.restrict_apply_univ,
      ← ENNReal.toReal_rpow, Measure.real, Real.sqrt_eq_rpow]
  rw [h1_eq, ← hvol_eq]
  have hmul := ENNReal.toReal_mono (ENNReal.mul_ne_top hξS.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top (volume.restrict S) univ))) h_eLp
  rw [ENNReal.toReal_mul] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right h2_le ENNReal.toReal_nonneg)

private lemma flatNormIoo_trapezoid_indicator_le {a b c₁ d₁ h : ℝ} (hh : 0 < h)
    (hac : a ≤ c₁) (hdb : d₁ ≤ b) {w : ℝ → ℝ} (hw : IntegrableOn w (Ioo a b) volume) :
    let J := Ioo (c₁ + h) (d₁ - h)
    let W := Ioo c₁ d₁ \ J
    flatNormIoo a b (lebesgueDensityMeasure a b (J.indicator w)) ≤
      (1 + h⁻¹) * flatNormIoo a b (lebesgueDensityMeasure a b w) + ∫ x in W, |w x| := by
  intro J W
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (min ((x - c₁) / h) ((d₁ - x) / h)))
  have hχ_bd (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_zero {x : ℝ} (hx : x ∉ Ioo c₁ d₁) : χ x = 0 := by
    refine max_eq_left (min_le_of_right_le ?_)
    rcases not_and_or.mp hx with hle | hge
    · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
    · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
  have hχ_one {x : ℝ} (hx : x ∈ J) : χ x = 1 := by
    dsimp only [χ, J] at hx ⊢
    rw [min_eq_left (le_min ((one_le_div hh).mpr (by linarith [hx.1]))
      ((one_le_div hh).mpr (by linarith [hx.2]))), max_eq_right zero_le_one]
  have hχ_lip (x y : ℝ) : |χ x - χ y| ≤ h⁻¹ * |x - y| := by
    have hL1 : |(x - c₁) / h - (y - c₁) / h| ≤ h⁻¹ * |x - y| := by
      rw [show (x - c₁) / h - (y - c₁) / h = h⁻¹ * (x - y) by field_simp; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hL2 : |(d₁ - x) / h - (d₁ - y) / h| ≤ h⁻¹ * |x - y| := by
      rw [show (d₁ - x) / h - (d₁ - y) / h = h⁻¹ * (y - x) by field_simp; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hh), abs_sub_comm]
    dsimp only [χ]
    exact ((abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp)
      ((abs_min_sub_min_le_max 1 _ 1 _).trans (max_le (by simp)
        (abs_min_sub_min_le_max _ _ _ _))))).trans (max_le hL1 hL2)
  have hχ_cont : Continuous χ := by dsimp only [χ]; fun_prop
  have hJ_sub_cd : J ⊆ Ioo c₁ d₁ := Ioo_subset_Ioo (by linarith) (by linarith)
  have hcd_sub_ab : Ioo c₁ d₁ ⊆ Ioo a b := Ioo_subset_Ioo hac hdb
  refine flatNormIoo_le_iff.mpr fun φ hφ ↦ ?_
  have hφ_lip (x y : ℝ) : |φ x - φ y| ≤ |x - y| := by
    simpa [NNReal.coe_one, one_mul, Real.dist_eq] using hφ.1.dist_le_mul x y
  obtain ⟨_, hφ_bd, hφ_zero⟩ := (isFlatTestFunIoo_iff a b φ).mp hφ
  let L : ℝ := 1 + h⁻¹
  have hL_ge : 1 ≤ L := le_add_of_nonneg_right (inv_nonneg.mpr hh.le)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
  let ψ : ℝ → ℝ := fun x ↦ L⁻¹ * (χ x * φ x)
  have hψ_flat : IsFlatTestFunIoo a b ψ := by
    rw [isFlatTestFunIoo_iff]
    refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [NNReal.coe_one, one_mul, Real.dist_eq, ψ, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hL_pos)]
      have h1 : |χ x * (φ x - φ y)| ≤ 1 * |x - y| := by
        rw [abs_mul, abs_of_nonneg (hχ_bd x).1]
        exact mul_le_mul (hχ_bd x).2 (hφ_lip x y) (abs_nonneg _) zero_le_one
      have h2 : |(χ x - χ y) * φ y| ≤ h⁻¹ * |x - y| := by
        rw [abs_mul]; exact (mul_le_mul (hχ_lip x y) (hφ_bd y) (abs_nonneg _)
          (by positivity)).trans_eq (mul_one _)
      have hsum : |χ x * φ x - χ y * φ y| ≤ L * |x - y| := by
        rw [show χ x * φ x - χ y * φ y = χ x * (φ x - φ y) + (χ x - χ y) * φ y by ring]
        exact (abs_add_le _ _).trans (by linarith [h1, h2])
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hL_pos.le)).trans_eq (by field_simp)
    · dsimp only [ψ]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hL_pos), abs_mul, abs_of_nonneg (hχ_bd x).1]
      exact (mul_le_mul (inv_le_one_of_one_le₀ hL_ge) (mul_le_mul (hχ_bd x).2 (hφ_bd x)
        (abs_nonneg _) zero_le_one) (by positivity) zero_le_one).trans_eq (by ring)
    · dsimp only [ψ]; rw [hφ_zero x hx, mul_zero, mul_zero]
  have h_si_J : signedIntegralIoo (lebesgueDensityMeasure a b (J.indicator w)) φ =
      ∫ x in J, φ x * w x := by
    rw [lebesgueDensityMeasure_def, lebesgueIoo_def,
      signedIntegralIoo_withDensityᵥ_volume (hw.indicator measurableSet_Ioo)
        (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable (M := 1)
        fun x _ ↦ hφ_bd x,
      show (fun x ↦ φ x * J.indicator w x) = J.indicator (fun x ↦ φ x * w x) from
        by ext x; by_cases hx : x ∈ J <;> simp [hx],
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (hJ_sub_cd.trans hcd_sub_ab)]
  have h_si_w : signedIntegralIoo (lebesgueDensityMeasure a b w) ψ =
      L⁻¹ * ∫ x in Ioo a b, (χ x * φ x) * w x := by
    have hψ_bd (x : ℝ) : |ψ x| ≤ 1 := (isFlatTestFunIoo_iff a b ψ).mp hψ_flat |>.2.1 x
    rw [lebesgueDensityMeasure_def, lebesgueIoo_def,
      signedIntegralIoo_withDensityᵥ_volume hw
        (hψ_flat.continuous.comp continuous_subtype_val).aestronglyMeasurable (M := 1)
        fun x _ ↦ hψ_bd x,
      setIntegral_congr_fun measurableSet_Ioo
        fun x _ ↦ show ψ x * w x = L⁻¹ * ((χ x * φ x) * w x) from by dsimp only [ψ]; ring,
      integral_const_mul]
  have h_flat_w := abs_signedIntegralIoo_le_flatNormIoo (lebesgueDensityMeasure a b w) hψ_flat
  rw [h_si_w, abs_mul, abs_of_pos (inv_pos.mpr hL_pos), inv_mul_le_iff₀ hL_pos] at h_flat_w
  dsimp only [L] at h_flat_w
  have hprod_int : IntegrableOn (fun x ↦ (χ x * φ x) * w x) (Ioo a b) volume := by
    refine hw.bdd_mul (c := 1) (hχ_cont.mul hφ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd x).1]
    exact (mul_le_mul (hχ_bd x).2 (hφ_bd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h_eq_J : ∫ x in J, φ x * w x =
      (∫ x in Ioo a b, (χ x * φ x) * w x) - ∫ x in W, (χ x * φ x) * w x := by
    have hs1 := setIntegral_sdiff measurableSet_Ioo hprod_int hcd_sub_ab
    have hs2 := setIntegral_sdiff measurableSet_Ioo (hprod_int.mono_set hcd_sub_ab) hJ_sub_cd
    have h0 : ∫ x in Ioo a b \ Ioo c₁ d₁, (χ x * φ x) * w x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hχ_zero hx.2, zero_mul, zero_mul]
    have hJ_congr : ∫ x in J, (χ x * φ x) * w x = ∫ x in J, φ x * w x :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hχ_one hx, one_mul]
    dsimp only [W, J] at hs2 hJ_congr ⊢; linarith
  have hW_bd : |∫ x in W, (χ x * φ x) * w x| ≤ ∫ x in W, |w x| := by
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (hprod_int.mono_set (sdiff_subset.trans hcd_sub_ab)).abs
      (hw.mono_set (sdiff_subset.trans hcd_sub_ab)).abs
      (measurableSet_Ioo.diff measurableSet_Ioo) fun x _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hχ_bd x).1]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hχ_bd x).2 (hφ_bd x) (abs_nonneg _)
      zero_le_one) (abs_nonneg _)).trans_eq (by rw [one_mul, one_mul])
  rw [h_si_J, h_eq_J]
  exact (abs_sub (∫ x in Ioo a b, (χ x * φ x) * w x)
    (∫ x in W, (χ x * φ x) * w x)).trans (add_le_add h_flat_w hW_bd)

private lemma exists_ac_rep_of_memW11Ioo_memLinftyLe {a b K : ℝ} (hab : a < b)
    {u : L1Ioo a b} (hw : MemW11Ioo a b u) (hK : MemLinftyLe a b K u) :
    ∃ v : ℝ → ℝ, Continuous v ∧ AbsolutelyContinuousOnInterval v a b ∧
      v =ᵐ[volume.restrict (Ioo a b)] (u : ℝ → ℝ) ∧ 0 ≤ K ∧ ∀ x : ℝ, |v x| ≤ K := by
  obtain ⟨v, hv_cont, hv_ae, _, _, _, hv_K⟩ := exists_continuous_rep_of_memW11Ioo hab hw
  obtain ⟨hK_nn, hv_allK⟩ := hv_K K hK
  obtain ⟨v₀, hv₀_ac, -, hv₀_ae⟩ := (memW11Ioo_iff_exists_absolutelyContinuous hab).mp hw
  have hv₀_cont : ContinuousOn v₀ (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hv₀_ac.continuousOn
  let v_ext : ℝ → ℝ := fun x ↦ v₀ (projIcc a b hab.le x)
  have hv_ext_cont : Continuous v_ext :=
    (continuousOn_iff_continuous_domRestrict.mp hv₀_cont).comp continuous_projIcc
  have heq_ioo : ∀ z ∈ Ioo a b, v z = v_ext z := fun z hz ↦ by
    by_contra hne
    have hopen : IsOpen (Ioo a b ∩ {y | v y ≠ v_ext y}) :=
      isOpen_Ioo.inter (isOpen_ne_fun hv_cont hv_ext_cont)
    have hae_v : v =ᵐ[volume.restrict (Ioo a b)] v_ext :=
      hv_ae.trans (hv₀_ae.symm.trans (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
        dsimp only [v_ext]; rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hy)]))
    have hnull : volume (Ioo a b ∩ {y | v y ≠ v_ext y}) = 0 :=
      measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ not_imp.mpr ⟨hy1, hy2⟩)
        (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae_v))
    exact (hopen.measure_pos volume ⟨z, hz, hne⟩).ne' hnull
  have heq_icc : EqOn v₀ v (uIcc a b) := fun z hz ↦ by
    rw [uIcc_of_le hab.le] at hz
    have hve := closure_minimal (fun y hy ↦ (heq_ioo y hy).symm)
      (isClosed_eq hv_ext_cont hv_cont) ((closure_Ioo hab.ne).symm ▸ hz)
    simpa [v_ext, projIcc_of_mem hab.le hz] using hve
  exact ⟨v, hv_cont, hv₀_ac.congr heq_icc, hv_ae, hK_nn, hv_allK⟩

private lemma clamped_ac_memW11_and_deriv {a b K α β : ℝ} (hab : a < b)
    (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) {u_n : L1Ioo a b} {uRep : ℝ → ℝ}
    (hu_ac : AbsolutelyContinuousOnInterval uRep a b)
    (hu_ae : uRep =ᵐ[volume.restrict (Ioo a b)] (u_n : ℝ → ℝ))
    (hu_K : ∀ x : ℝ, |uRep x| ≤ K) :
    let v_fun : ℝ → ℝ := fun x ↦ uRep (min (max x α) β)
    ∃ v : L1Ioo a b,
      MemW11Ioo a b v ∧ MemLinftyLe a b K v ∧
      (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v_fun ∧
      bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)]
        (Ioo α β).indicator (bvACDeriv a b u_n) := by
  intro v_fun
  have h1 : AbsolutelyContinuousOnInterval v_fun a α :=
    (TauCeti.absolutelyContinuousOnInterval_add_smul (uRep α) (0 : ℝ) a α).congr fun x hx ↦ by
      rw [uIcc_of_le haα] at hx; dsimp only [v_fun]
      rw [smul_zero, add_zero, max_eq_right hx.2, min_eq_left hαβ.le]
  have h2 : AbsolutelyContinuousOnInterval v_fun α β := by
    have h_ab := ((absolutelyContinuousOnInterval_iff_and (c := α)
      (by rw [uIcc_of_le hab.le]; exact ⟨haα, hαβ.le.trans hβb⟩)).mp hu_ac).2
    have hac_mid := ((absolutelyContinuousOnInterval_iff_and (c := β)
      (by rw [uIcc_of_le (hαβ.le.trans hβb)]; exact ⟨hαβ.le, hβb⟩)).mp h_ab).1
    exact hac_mid.congr fun x hx ↦ by
      rw [uIcc_of_le hαβ.le] at hx; dsimp only [v_fun]; rw [max_eq_left hx.1, min_eq_left hx.2]
  have h3 : AbsolutelyContinuousOnInterval v_fun β b :=
    (TauCeti.absolutelyContinuousOnInterval_add_smul (uRep β) (0 : ℝ) β b).congr fun x hx ↦ by
      rw [uIcc_of_le hβb] at hx; dsimp only [v_fun]
      rw [smul_zero, add_zero, max_eq_left (hαβ.le.trans hx.1), min_eq_right hx.1]
  have hv_ac : AbsolutelyContinuousOnInterval v_fun a b := (h1.trans h2).trans h3
  have hv_int : IntegrableOn v_fun (Ioo a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      hv_ac.continuousOn.intervalIntegrable).mono_set Ioo_subset_Ioc_self
  let v : L1Ioo a b := (memLp_one_iff_integrable.mpr hv_int).toLp v_fun
  have hv_ae : (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v_fun :=
    (memLp_one_iff_integrable.mpr hv_int).coeFn_toLp
  have hv_deriv_int : IntegrableOn (deriv v_fun) (Ioo a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      hv_ac.intervalIntegrable_deriv).mono_set Ioo_subset_Ioc_self
  have hv_w11 : MemW11Ioo a b v :=
    (memW11Ioo_iff_exists_absolutelyContinuous hab).mpr ⟨v_fun, hv_ac, hv_deriv_int, hv_ae.symm⟩
  have hv_K : MemLinftyLe a b K v := by
    rw [memLinftyLe_iff]; filter_upwards [hv_ae] with x hx; rw [hx]; exact hu_K _
  have hderiv_v : deriv v_fun =ᵐ[volume.restrict (Ioo a b)]
      (Ioo α β).indicator (deriv uRep) := by
    have hnull : ({α, β} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioo a b)) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.toFinite _).countable.measure_zero volume))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnull] with x _ hne
    rcases lt_trichotomy x α with hlt | rfl | hgt
    · have hev : v_fun =ᶠ[𝓝 x] fun _ ↦ uRep α := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        dsimp only [v_fun]; rw [max_eq_right hy.le, min_eq_left hαβ.le]
      rw [hev.deriv_eq, deriv_const]
      exact (indicator_of_notMem (by rintro ⟨h1, _⟩; exact hlt.not_ge h1.le) _).symm
    · exact False.elim (hne (Or.inl rfl))
    · rcases lt_trichotomy x β with hlt2 | rfl | hgt2
      · have hev : v_fun =ᶠ[𝓝 x] uRep := by
          filter_upwards [Ioo_mem_nhds hgt hlt2] with y hy
          dsimp only [v_fun]; rw [max_eq_left hy.1.le, min_eq_left hy.2.le]
        rw [hev.deriv_eq, indicator_of_mem (⟨hgt, hlt2⟩ : x ∈ Ioo α β)]
      · exact False.elim (hne (Or.inr rfl))
      · have hev : v_fun =ᶠ[𝓝 x] fun _ ↦ uRep β := by
          filter_upwards [Ioi_mem_nhds hgt2] with y hy
          dsimp only [v_fun]; rw [max_eq_left (hαβ.le.trans hy.le), min_eq_right hy.le]
        rw [hev.deriv_eq, deriv_const]
        exact (indicator_of_notMem (by rintro ⟨_, h2⟩; exact hgt2.not_ge h2.le) _).symm
  have hderiv_u : deriv uRep =ᵐ[volume.restrict (Ioo a b)] bvACDeriv a b u_n :=
    MemW11Ioo.deriv_ae_eq_bvACDeriv hab hu_ac hu_ae
  have hbv_ac : bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)]
      (Ioo α β).indicator (bvACDeriv a b u_n) := by
    refine (MemW11Ioo.deriv_ae_eq_bvACDeriv hab hv_ac hv_ae.symm).symm.trans
      (hderiv_v.trans (hderiv_u.mono fun x hx ↦ ?_))
    by_cases hxI : x ∈ Ioo α β <;> simp [hxI, hx]
  exact ⟨v, hv_w11, hv_K, hv_ae, hbv_ac⟩

private lemma volume_real_Ioc_union_Ico_le {α β δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (Ioc α (α + δ) ∪ Ico (β - δ) β) ≤ 2 * δ := by
  have hm : volume (Ioc α (α + δ) ∪ Ico (β - δ) β) ≤ ENNReal.ofReal (2 * δ) := by
    refine (measure_union_le _ _).trans_eq ?_
    rw [Real.volume_Ioc, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hm

private lemma cutoff_l1_step_bound {a b K α β δ α_n β_n errR errL : ℝ}
    (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) (hδ_pos : 0 < δ)
    (hδ_small : 4 * δ < β - α) (hK_nn : 0 ≤ K)
    {u : L1Ioo a b} {uR : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (huR_bv : BoundedVariationOn uR univ) (huR_rlim : ∀ x, uR.rightLim x = uR x)
    (huR_rc : ∀ x, ContinuousWithinAt uR (Ici x) x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] (u : ℝ → ℝ))
    (hR_close : ∀ x ∈ Ioo α (α + δ), |uR x - uR α| ≤ errR)
    (hL_close : ∀ x ∈ Ioo (β - δ) β, |uR x - uR.leftLim β| ≤ errL)
    {uRep : ℝ → ℝ} (huRep_K : ∀ x, |uRep x| ≤ K)
    (hα_n_mem : α_n ∈ Ioo (α + δ / 2) (α + δ)) (hβ_n_mem : β_n ∈ Ioo (β - δ) (β - δ / 2))
    {d₁ : ℝ} (h_d1_int : ∫ x in Ioo a b, |uRep x - uR x| = d₁)
    (hdiff_int : IntegrableOn (fun x ↦ |uRep x - uR x|) (Ioo a b) volume)
    (hα_n_le : |uRep α_n - uR α_n| ≤ (2 / δ) * d₁)
    (hβ_n_le : |uRep β_n - uR β_n| ≤ (2 / δ) * d₁)
    {v : L1Ioo a b} (hv_ae : (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ uRep (min (max x α_n) β_n)) :
    ‖v - cutoffLp a b u α β‖ ≤
      ((b - a) * (2 / δ) + 1) * d₁ + (b - a) * (errR + errL) + 4 * K * δ := by
  have hbd := bv_rep_abs_le_of_memLinftyLe hK huR_bv huR_rc huR_ae
  have hlim := hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hu huR_bv huR_ae
  have hα_lim : approxRightLim u α = uR α := by
    rw [(hlim.1 α ⟨haα, hαβ.trans_le hβb⟩).2, huR_rlim α]
  have hβ_lim : approxLeftLim u β = uR.leftLim β := (hlim.2.1 β ⟨haα.trans_lt hαβ, hβb⟩).2
  let uR_I : ℝ → ℝ := fun x ↦ if x < α then uR α else if x ≤ β then uR x else uR.leftLim β
  have huR_I_ae : (cutoffLp a b u α β : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] uR_I := by
    refine (cutoffLp_ae_eq a b u α β).trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, huR_ae] with x hx_ioo hux
    rw [cutoffFun_of_mem_Ioo u hx_ioo, hα_lim, hβ_lim]; dsimp only [uR_I]; split_ifs <;> simp_all
  let v_fun : ℝ → ℝ := fun x ↦ uRep (min (max x α_n) β_n)
  have hαβ_n : α_n < β_n := by linarith [hα_n_mem.2, hβ_n_mem.1]
  have hα_n_in : α_n ∈ Ioo α (α + δ) := ⟨by linarith [hα_n_mem.1], hα_n_mem.2⟩
  have hβ_n_in : β_n ∈ Ioo (β - δ) β := ⟨hβ_n_mem.1, by linarith [hβ_n_mem.2]⟩
  have herrR_nn : 0 ≤ errR := (abs_nonneg _).trans (hR_close α_n hα_n_in)
  have herrL_nn : 0 ≤ errL := (abs_nonneg _).trans (hL_close β_n hβ_n_in)
  have hd1_nn : 0 ≤ d₁ := h_d1_int ▸ integral_nonneg fun _ ↦ abs_nonneg _
  rw [L1.norm_eq_integral_norm]
  have hcon : (fun x ↦ ‖(v - cutoffLp a b u α β : L1Ioo a b) x‖) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ |v_fun x - uR_I x| := by
    filter_upwards [Lp.coeFn_sub v (cutoffLp a b u α β), hv_ae, huR_I_ae] with x h1 h2 h3
    rw [Real.norm_eq_abs, h1, Pi.sub_apply, h2, h3]
  rw [integral_congr_ae hcon]
  let B1 : Set ℝ := Ioo a α
  let B2 : Set ℝ := Ioo β b
  let B3 : Set ℝ := Ioo α (α + δ) ∪ Ioo (β - δ) β
  let bound : ℝ → ℝ := B1.indicator (fun _ ↦ (2 / δ) * d₁ + errR) +
    B2.indicator (fun _ ↦ (2 / δ) * d₁ + errL) + B3.indicator (fun _ ↦ 2 * K) +
    fun x ↦ |uRep x - uR x|
  have hpt : (fun x ↦ |v_fun x - uR_I x|) ≤ᵐ[volume.restrict (Ioo a b)] bound := by
    have hnull : ({α, α + δ, β - δ, β} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioo a b)) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.toFinite _).countable.measure_zero volume))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnull] with x hx_ioo hne
    have hB1_nn : 0 ≤ B1.indicator (fun _ ↦ (2 / δ) * d₁ + errR) x :=
      indicator_nonneg (fun _ _ ↦ by positivity) x
    have hB2_nn : 0 ≤ B2.indicator (fun _ ↦ (2 / δ) * d₁ + errL) x :=
      indicator_nonneg (fun _ _ ↦ by positivity) x
    have hB3_nn : 0 ≤ B3.indicator (fun _ ↦ 2 * K) x :=
      indicator_nonneg (fun _ _ ↦ by positivity) x
    have hB3_case (hxB : x ∈ B3) (hxa : α ≤ x) (hxb : x ≤ β) :
        |v_fun x - uR_I x| ≤ bound x := by
      dsimp only [bound, Pi.add_apply]; rw [indicator_of_mem hxB]
      have huR_bd : |uR_I x| ≤ K := by
        dsimp only [uR_I]; rw [ite_eq_right (not_lt.mpr hxa), ite_eq_left hxb]
        exact hbd.1 x ⟨hx_ioo.1.le, hx_ioo.2⟩
      have hle : |v_fun x - uR_I x| ≤ 2 * K :=
        (abs_sub _ _).trans (by linarith [huRep_K (min (max x α_n) β_n)])
      linarith [abs_nonneg (uRep x - uR x)]
    dsimp only [bound, Pi.add_apply]
    rcases lt_trichotomy x α with h1 | rfl | h1
    · have hle1 : |v_fun x - uR_I x| ≤ B1.indicator (fun _ ↦ (2 / δ) * d₁ + errR) x := by
        dsimp only [v_fun, uR_I]
        rw [max_eq_right (by linarith [hα_n_mem.1]), min_eq_left hαβ_n.le, ite_eq_left h1,
          indicator_of_mem (⟨hx_ioo.1, h1⟩ : x ∈ B1)]
        exact (abs_sub_le _ (uR α_n) _).trans (add_le_add hα_n_le (hR_close α_n hα_n_in))
      linarith [abs_nonneg (uRep x - uR x)]
    · exact False.elim (hne (Or.inl rfl))
    · rcases lt_trichotomy x (α + δ) with h2 | rfl | h2
      · exact hB3_case (Or.inl ⟨h1, h2⟩) h1.le (by linarith)
      · exact False.elim (hne (Or.inr (Or.inl rfl)))
      · rcases lt_trichotomy x (β - δ) with h3 | rfl | h3
        · have hle : |v_fun x - uR_I x| ≤ |uRep x - uR x| := by
            dsimp only [v_fun, uR_I]
            rw [max_eq_left (by linarith [hα_n_mem.2]), min_eq_left (by linarith [hβ_n_mem.1]),
              ite_eq_right (not_lt.mpr h1.le), ite_eq_left (by linarith)]
          linarith
        · exact False.elim (hne (Or.inr (Or.inr (Or.inl rfl))))
        · rcases lt_trichotomy x β with h4 | rfl | h4
          · exact hB3_case (Or.inr ⟨h3, h4⟩) h1.le h4.le
          · exact False.elim (hne (Or.inr (Or.inr (Or.inr rfl))))
          · have hle2 : |v_fun x - uR_I x| ≤ B2.indicator (fun _ ↦ (2 / δ) * d₁ + errL) x := by
              dsimp only [v_fun, uR_I]
              rw [max_eq_left (hαβ_n.le.trans (by linarith [hβ_n_mem.2])),
                min_eq_right (by linarith [hβ_n_mem.2]),
                ite_eq_right (not_lt.mpr (hαβ.le.trans h4.le)), ite_eq_right (not_le.mpr h4),
                indicator_of_mem (⟨h4, hx_ioo.2⟩ : x ∈ B2)]
              exact (abs_sub_le _ (uR β_n) _).trans (add_le_add hβ_n_le (hL_close β_n hβ_n_in))
            linarith [abs_nonneg (uRep x - uR x)]
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hB1_int : IntegrableOn (B1.indicator fun _ ↦ (2 / δ) * d₁ + errR) (Ioo a b) volume :=
    (integrable_const _).indicator measurableSet_Ioo
  have hB2_int : IntegrableOn (B2.indicator fun _ ↦ (2 / δ) * d₁ + errL) (Ioo a b) volume :=
    (integrable_const _).indicator measurableSet_Ioo
  have hB3_int : IntegrableOn (B3.indicator fun _ ↦ 2 * K) (Ioo a b) volume :=
    (integrable_const _).indicator (measurableSet_Ioo.union measurableSet_Ioo)
  have h_lhs_int : IntegrableOn (fun x ↦ |v_fun x - uR_I x|) (Ioo a b) volume := by
    refine (L1.integrable_coeFn (v - cutoffLp a b u α β)).norm.congr ?_
    filter_upwards [Lp.coeFn_sub v (cutoffLp a b u α β), hv_ae, huR_I_ae] with x h1 h2 h3
    rw [Real.norm_eq_abs, h1, Pi.sub_apply, h2, h3]
  have hB12_int : IntegrableOn (fun x ↦ B1.indicator (fun _ ↦ (2 / δ) * d₁ + errR) x +
      B2.indicator (fun _ ↦ (2 / δ) * d₁ + errL) x) (Ioo a b) volume := hB1_int.add hB2_int
  have hB123_int : IntegrableOn (fun x ↦
      (B1.indicator (fun _ ↦ (2 / δ) * d₁ + errR) x +
        B2.indicator (fun _ ↦ (2 / δ) * d₁ + errL) x) +
      B3.indicator (fun _ ↦ 2 * K) x) (Ioo a b) volume := hB12_int.add hB3_int
  have hint_mono := setIntegral_mono_ae_restrict h_lhs_int (hB123_int.add hdiff_int) hpt
  dsimp only [bound, Pi.add_apply] at hint_mono
  rw [integral_add hB123_int hdiff_int, integral_add hB12_int hB3_int,
    integral_add hB1_int hB2_int, h_d1_int] at hint_mono
  have hi_exact (S : Set ℝ) (hS : MeasurableSet S) (hsub : S ⊆ Ioo a b) (c : ℝ) :
      ∫ x in Ioo a b, S.indicator (fun _ ↦ c) x = volume.real S * c := by
    rw [setIntegral_indicator hS, inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul]
  have hi1 : ∫ x in Ioo a b, B1.indicator (fun _ ↦ (2 / δ) * d₁ + errR) x =
      (α - a) * ((2 / δ) * d₁ + errR) := by
    rw [hi_exact B1 measurableSet_Ioo (Ioo_subset_Ioo le_rfl (hαβ.le.trans hβb)),
      Real.volume_real_Ioo_of_le haα]
  have hi2 : ∫ x in Ioo a b, B2.indicator (fun _ ↦ (2 / δ) * d₁ + errL) x =
      (b - β) * ((2 / δ) * d₁ + errL) := by
    rw [hi_exact B2 measurableSet_Ioo (Ioo_subset_Ioo (haα.trans hαβ.le) le_rfl),
      Real.volume_real_Ioo_of_le hβb]
  have hi3 : ∫ x in Ioo a b, B3.indicator (fun _ ↦ 2 * K) x ≤ 4 * K * δ := by
    rw [setIntegral_indicator (measurableSet_Ioo.union measurableSet_Ioo), setIntegral_const,
      smul_eq_mul]
    have hvol_B3 : volume.real (Ioo a b ∩ B3) ≤ 2 * δ := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono inter_subset_right).trans
        ((measure_union_le _ _).trans_eq (by
          rw [Real.volume_Ioo, Real.volume_Ioo,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring)))
    exact (mul_le_mul_of_nonneg_right hvol_B3 (by positivity)).trans_eq (by ring)
  have h1 : ((α - a) + (b - β)) * ((2 / δ) * d₁) ≤ (b - a) * ((2 / δ) * d₁) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (α - a) * errR ≤ (b - a) * errR := mul_le_mul_of_nonneg_right (by linarith) herrR_nn
  have h3 : (b - β) * errL ≤ (b - a) * errL := mul_le_mul_of_nonneg_right (by linarith) herrL_nn
  linarith [show (α - a) * ((2 / δ) * d₁ + errR) + (b - β) * ((2 / δ) * d₁ + errL) =
      ((α - a) + (b - β)) * ((2 / δ) * d₁) + (α - a) * errR + (b - β) * errL by ring,
    show ((b - a) * (2 / δ) + 1) * d₁ + (b - a) * (errR + errL) =
      (b - a) * ((2 / δ) * d₁) + d₁ + (b - a) * errR + (b - a) * errL by ring]

private lemma cutoff_flat_step_bound {a b K α β δ α_n β_n C : ℝ}
    (hab : a < b) (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b)
    (hδ_pos : 0 < δ) (hC : 0 ≤ C)
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {u_n : L1Ioo a b} {γ_n : SignedMeasure (Ioo a b)} {g_n : ℝ → ℝ}
    (hw_n : MemW11Ioo a b u_n) (hg_n : IntegrableOn g_n (Ioo a b) volume)
    (hγ_n : γ_n = lebesgueDensityMeasure a b g_n)
    (hl2_n : MemLp (fun x ↦ bvACDeriv a b u_n x - g_n x) 2 (volume.restrict (Ioo a b)))
    (hL2_n : ∫ x in Ioo α β, (bvACDeriv a b u_n x - g_n x) ^ 2 ≤ C)
    (hα_n_mem : α_n ∈ Ioo (α + δ / 2) (α + δ)) (hβ_n_mem : β_n ∈ Ioo (β - δ) (β - δ / 2))
    {v : L1Ioo a b} (hv_w11 : MemW11Ioo a b v)
    (hv_ac_deriv : bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)]
      (Ioo α_n β_n).indicator (bvACDeriv a b u_n))
    {uRep uR : ℝ → ℝ} (huRep_ae : uRep =ᵐ[volume.restrict (Ioo a b)] (u_n : ℝ → ℝ))
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] (u : ℝ → ℝ))
    {d₁ d₂ : ℝ} (h_d1_int : ∫ x in Ioo a b, |uRep x - uR x| = d₁)
    (hd₂_eq : flatNormIoo a b (γ_n - γ) = d₂) :
    let η := lebesgueDensityMeasure a b ((Ioo α_n β_n).indicator g_n)
    let C_ξ := ∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2
    flatNormIoo a b (η - cutoffMeasure a b γ α β) ≤
      ‖v - cutoffLp a b u α β‖ + (1 + 2 / δ) * (d₁ + d₂) +
        (Real.sqrt C + Real.sqrt C_ξ) * (2 * Real.sqrt (2 * δ)) := by
  intro η C_ξ
  let ξ : ℝ → ℝ := fun x ↦ bvACDeriv a b u x - g x
  let ξ_n : ℝ → ℝ := fun x ↦ bvACDeriv a b u_n x - g_n x
  have hξ_int : IntegrableOn ξ (Ioo a b) volume := hl2.integrable one_le_two
  have hξn_int : IntegrableOn ξ_n (Ioo a b) volume := hl2_n.integrable one_le_two
  have hcut_adm := cutoff_memBV_and_admissible hab haα hαβ hβb hu hK hg hγ hl2
  have h_v_eq : bvDeriv a b v =
      lebesgueDensityMeasure a b ((Ioo α_n β_n).indicator (bvACDeriv a b u_n)) := by
    rw [bvDeriv_eq_add_singularPart v, hv_w11.bvSingularPart_eq_zero, add_zero]
    exact lebesgueDensityMeasure_congr_ae hv_ac_deriv
  have h_η_eq : η = bvDeriv a b v - lebesgueDensityMeasure a b ((Ioo α_n β_n).indicator ξ_n) := by
    rw [h_v_eq, ← lebesgueDensityMeasure_sub ((integrableOn_bvACDeriv a b u_n).indicator
      measurableSet_Ioo) (hξn_int.indicator measurableSet_Ioo)]
    exact congrArg (lebesgueDensityMeasure a b)
      (by ext x; dsimp only [ξ_n]; by_cases hx : x ∈ Ioo α_n β_n <;> simp [hx])
  have h_γI_eq : cutoffMeasure a b γ α β =
      bvDeriv a b (cutoffLp a b u α β) - lebesgueDensityMeasure a b ((Ioo α β).indicator ξ) := by
    rw [hcut_adm.2.2.2.2.1, bvDeriv_eq_add_singularPart (cutoffLp a b u α β),
      lebesgueDensityMeasure_congr_ae hcut_adm.2.2.1]
    have hsub_m : lebesgueDensityMeasure a b ((Ioo α β).indicator g) =
        lebesgueDensityMeasure a b ((Ioo α β).indicator (bvACDeriv a b u)) -
          lebesgueDensityMeasure a b ((Ioo α β).indicator ξ) := by
      rw [← lebesgueDensityMeasure_sub ((integrableOn_bvACDeriv a b u).indicator
        measurableSet_Ioo) (hξ_int.indicator measurableSet_Ioo)]
      exact congrArg (lebesgueDensityMeasure a b)
        (by ext x; dsimp only [ξ]; by_cases hx : x ∈ Ioo α β <;> simp [hx])
    rw [hsub_m]; abel
  have h_sub_eq : η - cutoffMeasure a b γ α β =
      bvDeriv a b (v - cutoffLp a b u α β) -
        (lebesgueDensityMeasure a b ((Ioo α_n β_n).indicator ξ_n) -
          lebesgueDensityMeasure a b ((Ioo α β).indicator ξ)) := by
    rw [h_η_eq, h_γI_eq, bvDeriv_sub hv_w11.memBV hcut_adm.1]; abel
  have h_bv_flat : flatNormIoo a b (bvDeriv a b (v - cutoffLp a b u α β)) ≤
      ‖v - cutoffLp a b u α β‖ := by
    rw [bvDeriv_def, derivSignedMeasure_def, L1.norm_eq_integral_norm]
    refine (flatNormIoo_bvDeriv_le_integral_abs (hv_w11.memBV.sub hcut_adm.1)).trans_eq
      (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub v (cutoffLp a b u α β)] with x hx
    rw [Real.norm_eq_abs, hx, Pi.sub_apply]
  let J := Ioo (α + δ) (β - δ)
  have hαβ_n_sub : Ioo α_n β_n ⊆ Ioo α β :=
    Ioo_subset_Ioo (by linarith [hα_n_mem.1]) (by linarith [hβ_n_mem.2])
  have hJ_sub_n : J ⊆ Ioo α_n β_n :=
    Ioo_subset_Ioo (by linarith [hα_n_mem.2]) (by linarith [hβ_n_mem.1])
  have hJ_sub_I : J ⊆ Ioo α β := Ioo_subset_Ioo (by linarith) (by linarith)
  have h_dens_split :
      lebesgueDensityMeasure a b ((Ioo α_n β_n).indicator ξ_n) -
        lebesgueDensityMeasure a b ((Ioo α β).indicator ξ) =
      lebesgueDensityMeasure a b ((Ioo α_n β_n \ J).indicator ξ_n) -
        lebesgueDensityMeasure a b ((Ioo α β \ J).indicator ξ) +
        lebesgueDensityMeasure a b (J.indicator (fun x ↦ ξ_n x - ξ x)) := by
    have hpt : (fun x ↦ (Ioo α_n β_n).indicator ξ_n x - (Ioo α β).indicator ξ x) =
        fun x ↦ ((Ioo α_n β_n \ J).indicator ξ_n x - (Ioo α β \ J).indicator ξ x) +
          J.indicator (fun x ↦ ξ_n x - ξ x) x := by
      ext x; by_cases hxJ : x ∈ J
      · simp [hJ_sub_n hxJ, hJ_sub_I hxJ, hxJ]
      · by_cases hxn : x ∈ Ioo α_n β_n <;> by_cases hxI : x ∈ Ioo α β <;> simp [hxn, hxI, hxJ]
    have hIn : MeasurableSet (Ioo α_n β_n) := measurableSet_Ioo
    have hI : MeasurableSet (Ioo α β) := measurableSet_Ioo
    have hJ : MeasurableSet J := measurableSet_Ioo
    exact (lebesgueDensityMeasure_sub (hξn_int.indicator hIn) (hξ_int.indicator hI)).symm.trans
      ((congrArg (lebesgueDensityMeasure a b) hpt).trans
        ((lebesgueDensityMeasure_add ((hξn_int.indicator (hIn.diff hJ)).sub
          (hξ_int.indicator (hI.diff hJ))) ((hξn_int.sub hξ_int).indicator hJ)).trans
          (congrArg (· + lebesgueDensityMeasure a b (J.indicator fun x ↦ ξ_n x - ξ x))
            (lebesgueDensityMeasure_sub (hξn_int.indicator (hIn.diff hJ))
              (hξ_int.indicator (hI.diff hJ))))))
  have hIJ_sub : Ioo α β \ J ⊆ Ioc α (α + δ) ∪ Ico (β - δ) β := fun x ⟨⟨hx1, hx2⟩, hxJ⟩ ↦ by
    by_cases h1 : x ≤ α + δ
    · exact Or.inl ⟨hx1, h1⟩
    · exact Or.inr ⟨le_of_not_gt fun h2 ↦ hxJ ⟨not_le.mp h1, h2⟩, hx2⟩
  have hvol_union := volume_real_Ioc_union_Ico_le (α := α) (β := β) hδ_pos.le
  have h_fin_union : volume (Ioc α (α + δ) ∪ Ico (β - δ) β) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (by
      rw [Real.volume_Ioc, Real.volume_Ico]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hfin_I : volume (Ioo α β) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hfin_ab : volume (Ioo a b) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hC_ξ_nn : 0 ≤ C_ξ := integral_nonneg fun _ ↦ sq_nonneg _
  have hl2_I : MemLp ξ_n 2 (volume.restrict (Ioo α β)) :=
    hl2_n.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo haα hβb) le_rfl)
  have h_wing_bound (T : Set ℝ) (f : ℝ → ℝ) (hf_int : IntegrableOn f (Ioo a b) volume)
      (hT : MeasurableSet T) (A : Set ℝ) (hA_fin : volume A < ⊤)
      (hf_lp : MemLp f 2 (volume.restrict A)) (M : ℝ) (hM : 0 ≤ M)
      (hL2 : ∫ z in A, f z ^ 2 ≤ M) (hT_sub : Ioo a b ∩ T ⊆ A)
      (hT_vol : Ioo a b ∩ T ⊆ Ioc α (α + δ) ∪ Ico (β - δ) β) :
      flatNormIoo a b (lebesgueDensityMeasure a b (T.indicator f)) ≤
        Real.sqrt M * Real.sqrt (2 * δ) := by
    rw [lebesgueDensityMeasure_def, lebesgueIoo_def]
    refine (flatNormIoo_withDensityᵥ_le_integral_abs (hf_int.indicator hT)).trans ?_
    rw [show (fun x ↦ |T.indicator f x|) = T.indicator (fun x ↦ |f x|) from
        by ext x; by_cases hx : x ∈ T <;> simp [hx], setIntegral_indicator hT]
    exact (setIntegral_abs_le_sqrt_mul_subset hM hA_fin hf_lp hL2 hT_sub).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        ((measureReal_mono hT_vol h_fin_union).trans hvol_union)) (Real.sqrt_nonneg _))
  have h_wing_n := h_wing_bound (Ioo α_n β_n \ J) ξ_n hξn_int
    (measurableSet_Ioo.diff measurableSet_Ioo) (Ioo α β) hfin_I hl2_I C hC hL2_n
    (fun _ ⟨_, hx⟩ ↦ hαβ_n_sub hx.1)
    ((inter_subset_right.trans (sdiff_subset_sdiff_left hαβ_n_sub)).trans hIJ_sub)
  have h_wing_u := h_wing_bound (Ioo α β \ J) ξ hξ_int
    (measurableSet_Ioo.diff measurableSet_Ioo) (Ioo a b) hfin_ab hl2 C_ξ hC_ξ_nn le_rfl
    inter_subset_left (inter_subset_right.trans hIJ_sub)
  have h_mid : flatNormIoo a b (lebesgueDensityMeasure a b (J.indicator (fun x ↦ ξ_n x - ξ x))) ≤
      (1 + 2 / δ) * (d₁ + d₂) + (Real.sqrt C + Real.sqrt C_ξ) * Real.sqrt (2 * δ) := by
    have htrap := flatNormIoo_trapezoid_indicator_le (by positivity : 0 < δ / 2)
      (by linarith : a ≤ α + δ / 2) (by linarith : β - δ / 2 ≤ b) (hξn_int.sub hξ_int)
    rw [show Ioo ((α + δ / 2) + δ / 2) ((β - δ / 2) - δ / 2) = J from by congr 1 <;> ring,
      show 1 + (δ / 2)⁻¹ = 1 + 2 / δ from by field_simp] at htrap
    let W := Ioo (α + δ / 2) (β - δ / 2) \ J
    have hW_sub_I : W ⊆ Ioo α β := fun x ⟨⟨hx1, hx2⟩, _⟩ ↦ ⟨by linarith, by linarith⟩
    have h_w_flat : flatNormIoo a b (lebesgueDensityMeasure a b (fun x ↦ ξ_n x - ξ x)) ≤
        d₁ + d₂ := by
      have h1 : bvDeriv a b u_n - γ_n = lebesgueDensityMeasure a b ξ_n := by
        rw [bvDeriv_eq_add_singularPart u_n, hw_n.bvSingularPart_eq_zero, add_zero, hγ_n,
          ← lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u_n) hg_n]
      have h2 : bvDeriv a b u - γ = lebesgueDensityMeasure a b ξ := by
        rw [bvDeriv_eq_add_singularPart u, hγ, add_comm (bvSingularPart a b u),
          add_sub_add_right_eq_sub,
          ← lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u) hg]
      rw [lebesgueDensityMeasure_sub hξn_int hξ_int, ← h1, ← h2,
        show bvDeriv a b u_n - γ_n - (bvDeriv a b u - γ) =
          (bvDeriv a b u_n - bvDeriv a b u) - (γ_n - γ) by abel,
        ← bvDeriv_sub hw_n.memBV hu, ← hd₂_eq]
      refine (flatNormIoo_sub_le _ _).trans (add_le_add ?_ le_rfl)
      have hae_sub : ((u_n : ℝ → ℝ) - (u : ℝ → ℝ)) =ᵐ[volume.restrict (Ioo a b)]
          fun x ↦ uRep x - uR x := by
        filter_upwards [huRep_ae, huR_ae] with x hx1 hx2; rw [Pi.sub_apply, hx1, hx2]
      rw [bvDeriv_congr_ae hae_sub, bvDeriv_def, derivSignedMeasure_def, ← h_d1_int]
      exact flatNormIoo_bvDeriv_le_integral_abs ((memBV_congr_ae hae_sub).mp (hw_n.memBV.sub hu))
    have h_W_int : ∫ x in W, |ξ_n x - ξ x| ≤
        (Real.sqrt C + Real.sqrt C_ξ) * Real.sqrt (2 * δ) := by
      have hW_vol : volume.real W ≤ 2 * δ :=
        (measureReal_mono (fun _ hx ↦ hIJ_sub ⟨hW_sub_I hx, hx.2⟩) h_fin_union).trans hvol_union
      have hW_sub_ab : W ⊆ Ioo a b := hW_sub_I.trans (Ioo_subset_Ioo haα hβb)
      have h_abs_tri : ∫ x in W, |ξ_n x - ξ x| ≤ (∫ x in W, |ξ_n x|) + ∫ x in W, |ξ x| := by
        rw [← integral_add (hξn_int.mono_set hW_sub_ab).abs (hξ_int.mono_set hW_sub_ab).abs]
        exact setIntegral_mono_on ((hξn_int.sub hξ_int).mono_set hW_sub_ab).abs
          ((hξn_int.mono_set hW_sub_ab).abs.add (hξ_int.mono_set hW_sub_ab).abs)
          (measurableSet_Ioo.diff measurableSet_Ioo) fun _ _ ↦ abs_sub _ _
      have h_n_bd := (setIntegral_abs_le_sqrt_mul_subset hC hfin_I hl2_I hL2_n hW_sub_I).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW_vol) (Real.sqrt_nonneg _))
      have h_u_bd := (setIntegral_abs_le_sqrt_mul_subset hC_ξ_nn hfin_ab hl2 le_rfl
        hW_sub_ab).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW_vol) (Real.sqrt_nonneg _))
      linarith
    exact htrap.trans (add_le_add (mul_le_mul_of_nonneg_left h_w_flat (by positivity)) h_W_int)
  rw [h_sub_eq, h_dens_split]
  exact ((flatNormIoo_sub_le _ _).trans (add_le_add h_bv_flat
    ((flatNormIoo_add_le _ _).trans (add_le_add
      ((flatNormIoo_sub_le _ _).trans (add_le_add h_wing_n h_wing_u)) h_mid)))).trans_eq (by ring)

private lemma cutoff_good_step_bounds {a b c₀ K α β δ C errR errL : ℝ}
    (hab : a < b) (hc₀ : 0 ≤ c₀) (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b)
    (hδ_pos : 0 < δ) (hδ_small : 4 * δ < β - α) (hC : 0 ≤ C) (hK_nn : 0 ≤ K)
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ} {uR : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    (huR_bv : BoundedVariationOn uR univ) (huR_rlim : ∀ x, uR.rightLim x = uR x)
    (huR_rc : ∀ x, ContinuousWithinAt uR (Ici x) x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] (u : ℝ → ℝ))
    (hR_close : ∀ x ∈ Ioo α (α + δ), |uR x - uR α| ≤ errR)
    (hL_close : ∀ x ∈ Ioo (β - δ) β, |uR x - uR.leftLim β| ≤ errL)
    {u_n : L1Ioo a b} {γ_n : SignedMeasure (Ioo a b)} {g_n : ℝ → ℝ} {ε_n : ℝ}
    (hw_n : MemW11Ioo a b u_n) (hK_n : MemLinftyLe a b K u_n)
    (hg_n : IntegrableOn g_n (Ioo a b) volume)
    (hγ_n : γ_n = lebesgueDensityMeasure a b g_n)
    (hl2_n : MemLp (fun x ↦ bvACDeriv a b u_n x - g_n x) 2 (volume.restrict (Ioo a b)))
    (hL2_n : ∫ x in Ioo α β, (bvACDeriv a b u_n x - g_n x) ^ 2 ≤ C)
    (hε_pos : 0 < ε_n) (hε_lt : ε_n < δ / 2) :
    let d₁ := ‖u_n - u‖
    let d₂ := flatNormIoo a b (γ_n - γ)
    let C_ξ := ∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2
    ∃ (v : L1Ioo a b) (η : SignedMeasure (Ioo a b)),
      approxEnergy a b c₀ K ε_n v η ≤ approxEnergyOn a b c₀ K ε_n u_n γ_n (Ioo α β) ∧
      ‖v - cutoffLp a b u α β‖ ≤
        ((b - a) * (2 / δ) + 1) * d₁ + (b - a) * (errR + errL) + 4 * K * δ ∧
      flatNormIoo a b (η - cutoffMeasure a b γ α β) ≤
        ((b - a) * (2 / δ) + 1) * d₁ + (b - a) * (errR + errL) + 4 * K * δ +
          (1 + 2 / δ) * (d₁ + d₂) +
          (Real.sqrt C + Real.sqrt C_ξ) * (2 * Real.sqrt (2 * δ)) := by
  intro d₁ d₂ C_ξ
  obtain ⟨uRep, -, huRep_ac, huRep_ae, -, huRep_K⟩ :=
    exists_ac_rep_of_memW11Ioo_memLinftyLe hab hw_n hK_n
  have h_d1_int : ∫ x in Ioo a b, |uRep x - uR x| = d₁ := by
    dsimp only [d₁]; rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
    filter_upwards [huRep_ae, huR_ae, Lp.coeFn_sub u_n u] with x hx1 hx2 hsub
    rw [Real.norm_eq_abs, hsub, Pi.sub_apply, hx1, hx2]
  have hdiff_int : IntegrableOn (fun x ↦ |uRep x - uR x|) (Ioo a b) volume :=
    ((L1.integrable_coeFn (u_n - u)).norm.congr (by
      filter_upwards [Lp.coeFn_sub u_n u] with x hx
      rw [hx, Pi.sub_apply, Real.norm_eq_abs])).congr
      (by filter_upwards [huRep_ae, huR_ae] with x hx1 hx2; rw [hx1, hx2])
  have hsub_R : Ioo (α + δ / 2) (α + δ) ⊆ Ioo a b := Ioo_subset_Ioo (by linarith) (by linarith)
  have hsub_L : Ioo (β - δ) (β - δ / 2) ⊆ Ioo a b := Ioo_subset_Ioo (by linarith) (by linarith)
  obtain ⟨α_n, hα_n_mem, hα_n_err⟩ :=
    exists_pt_Ioo_le_avg_error (by linarith : α + δ / 2 < α + δ) (hdiff_int.mono_set hsub_R)
  obtain ⟨β_n, hβ_n_mem, hβ_n_err⟩ :=
    exists_pt_Ioo_le_avg_error (by linarith : β - δ < β - δ / 2) (hdiff_int.mono_set hsub_L)
  have h_pt_le (p q y : ℝ) (hsub : Ioo p q ⊆ Ioo a b) (heq : q - p = δ / 2)
      (herr : |uRep y - uR y| ≤ (q - p)⁻¹ * ∫ x in Ioo p q, |uRep x - uR x|) :
      |uRep y - uR y| ≤ (2 / δ) * d₁ := by
    refine herr.trans (by
      rw [show (q - p)⁻¹ = 2 / δ from by rw [heq]; field_simp, ← h_d1_int]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hdiff_int
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub)) (by positivity))
  obtain ⟨v, hv_w11, hv_K, hv_ae, hv_ac_deriv⟩ := clamped_ac_memW11_and_deriv hab (α := α_n)
    (β := β_n) (by linarith [hα_n_mem.1]) (by linarith [hα_n_mem.2, hβ_n_mem.1])
    (by linarith [hβ_n_mem.2]) huRep_ac huRep_ae huRep_K
  let h_fun : ℝ → ℝ := (Ioo α_n β_n).indicator g_n
  let η : SignedMeasure (Ioo a b) := lebesgueDensityMeasure a b h_fun
  have hh_int : IntegrableOn h_fun (Ioo a b) volume := hg_n.indicator measurableSet_Ioo
  have hv_l2 : MemLp (fun x ↦ bvACDeriv a b v x - h_fun x) 2 (volume.restrict (Ioo a b)) :=
    (hl2_n.indicator (measurableSet_Ioo (a := α_n) (b := β_n)).nullMeasurableSet).ae_eq
      (hv_ac_deriv.mono fun x hx ↦ by
        dsimp only [h_fun]; rw [hx]; by_cases hxI : x ∈ Ioo α_n β_n <;> simp [hxI])
  have hE_le : approxEnergy a b c₀ K ε_n v η ≤ approxEnergyOn a b c₀ K ε_n u_n γ_n (Ioo α β) := by
    have hαβ_sub_ab : Ioo α β ⊆ Ioo a b := Ioo_subset_Ioo haα hβb
    have hαβ_n_sub : Ioo α_n β_n ⊆ Ioo α β :=
      Ioo_subset_Ioo (by linarith [hα_n_mem.1]) (by linarith [hβ_n_mem.2])
    rw [approxEnergy_eq_of_admissible hc₀ hε_pos hv_w11 hv_K hh_int hv_l2, hγ_n,
      approxEnergyOn_eq_of_admissible hc₀ hε_pos hw_n hK_n hg_n hl2_n hαβ_sub_ab,
      EReal.coe_le_coe_iff]
    have h_l2_le : (∫ x in Ioo a b, (bvACDeriv a b v x - h_fun x) ^ 2) ≤
        ∫ x in Ioo α β, (bvACDeriv a b u_n x - g_n x) ^ 2 := by
      have hcon : (fun x ↦ (bvACDeriv a b v x - h_fun x) ^ 2) =ᵐ[volume.restrict (Ioo a b)]
          (Ioo α_n β_n).indicator (fun x ↦ (bvACDeriv a b u_n x - g_n x) ^ 2) :=
        hv_ac_deriv.mono fun x hx ↦ by
          dsimp only [h_fun]; rw [hx]; by_cases hxI : x ∈ Ioo α_n β_n <;> simp [hxI]
      rw [integral_congr_ae hcon, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (hαβ_n_sub.trans hαβ_sub_ab)]
      exact setIntegral_mono_set (IntegrableOn.mono_set hl2_n.integrable_sq hαβ_sub_ab)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hαβ_n_sub)
    have h_nl_le : ε_n⁻¹ * (∫ x in Ioo a b, cohesiveF c₀ (ε_n * nonlocalAvg a b ε_n h_fun x)) ≤
        ε_n⁻¹ * ∫ x in Ioo α β, cohesiveF c₀ (ε_n * nonlocalAvg a b ε_n g_n x) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε_pos.le)
      have hs := setIntegral_sdiff measurableSet_Ioo
        (integrableOn_cohesiveF_nonlocalAvg (c₀ := c₀) hab hε_pos hh_int Ioo_subset_Icc_self)
        hαβ_sub_ab
      have hzero_diff : ∫ x in Ioo a b \ Ioo α β,
          cohesiveF c₀ (ε_n * nonlocalAvg a b ε_n h_fun x) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hwin : ∫ t in nonlocalWindow a b ε_n x, |h_fun t| = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
            rw [nonlocalWindow_def] at ht
            have htnot : t ∉ Ioo α_n β_n := fun ht_mem ↦ by
              rcases not_and_or.mp hx.2 with hle | hge
              · linarith [not_lt.mp hle, ht.1.2, hα_n_mem.1, ht_mem.1]
              · linarith [not_lt.mp hge, ht.1.1, hβ_n_mem.2, ht_mem.2]
            dsimp only [h_fun]; rw [indicator_of_notMem htnot, abs_zero]
        rw [nonlocalAvg_def, hwin, mul_zero, mul_zero, cohesiveF_zero]
      have hIcc : Ioo α β ⊆ Icc a b := hαβ_sub_ab.trans Ioo_subset_Icc_self
      have hmono_in : ∫ x in Ioo α β, cohesiveF c₀ (ε_n * nonlocalAvg a b ε_n h_fun x) ≤
          ∫ x in Ioo α β, cohesiveF c₀ (ε_n * nonlocalAvg a b ε_n g_n x) := by
        refine setIntegral_mono_on (integrableOn_cohesiveF_nonlocalAvg hab hε_pos hh_int hIcc)
          (integrableOn_cohesiveF_nonlocalAvg hab hε_pos hg_n hIcc) measurableSet_Ioo fun x _ ↦
            monotone_cohesiveF hc₀ (mul_le_mul_of_nonneg_left ?_ hε_pos.le)
        rw [nonlocalAvg_def, nonlocalAvg_def]
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
          (hh_int.mono_set (nonlocalWindow_def a b ε_n _ ▸ inter_subset_right)).norm
          (hg_n.mono_set (nonlocalWindow_def a b ε_n _ ▸ inter_subset_right)).norm
          (measurableSet_Ioo.inter measurableSet_Ioo) fun t _ ↦ ?_)
          (inv_nonneg.mpr ENNReal.toReal_nonneg)
        dsimp only [h_fun]; by_cases ht : t ∈ Ioo α_n β_n <;> simp [ht]
      linarith
    exact add_le_add h_l2_le h_nl_le
  have hl1_bd := cutoff_l1_step_bound haα hαβ hβb hδ_pos hδ_small hK_nn hu hK huR_bv
    huR_rlim huR_rc huR_ae hR_close hL_close huRep_K hα_n_mem hβ_n_mem h_d1_int hdiff_int
    (h_pt_le _ _ α_n hsub_R (by ring) hα_n_err) (h_pt_le _ _ β_n hsub_L (by ring) hβ_n_err) hv_ae
  have hflat_bd := cutoff_flat_step_bound hab haα hαβ hβb hδ_pos hC hu hK hg hγ hl2
    hw_n hg_n hγ_n hl2_n hL2_n hα_n_mem hβ_n_mem hv_w11 hv_ac_deriv huRep_ae huR_ae h_d1_int rfl
  exact ⟨v, η, hE_le, hl1_bd, hflat_bd.trans (by linarith [hl1_bd])⟩

/-- Subinterval cutoff inequality on the sequential `Γ`-lower limit (`Lemma cutoff`,
`main.tex:954–969`): `E'(u^I, γ^I) ≤ E'(u, γ, I)` for any open subinterval `I = (α, β) ⊆ (a, b)`
(`a ≤ α < β ≤ b`) and any admissible pair `(u, γ)`. -/
theorem seqGammaLiminf_cutoff_le {a b c₀ K α β : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    seqGammaLiminf a b c₀ K ε (cutoffLp a b u α β) (cutoffMeasure a b γ α β) ≤
      seqGammaLiminfOn a b c₀ K ε u γ (Ioo α β) := by
  rw [seqGammaLiminfOn_def]
  refine le_iInf fun uSeq ↦ le_iInf fun γSeq ↦ le_iInf fun hconv ↦ ?_
  let f : ℕ → EReal := fun n ↦ approxEnergyOn a b c₀ K (ε n) (uSeq n) (γSeq n) (Ioo α β)
  let L : EReal := liminf f atTop
  rcases eq_or_lt_of_le (le_top : L ≤ ⊤) with htop | hL_lt
  · change seqGammaLiminf a b c₀ K ε (cutoffLp a b u α β) (cutoffMeasure a b γ α β) ≤ L
    rw [htop]; exact le_top
  have hL_nn : 0 ≤ L := by
    dsimp only [L]; rw [liminf_eq_iSup_iInf_of_nat]
    exact le_iSup_of_le 0 (le_iInf fun _ ↦ le_iInf fun _ ↦ EReal.coe_ennreal_nonneg _)
  let C : ℝ := L.toReal + 1
  have hL_eq : L = (L.toReal : EReal) :=
    (EReal.coe_toReal hL_lt.ne (lt_of_lt_of_le EReal.bot_lt_zero hL_nn).ne').symm
  have hC_nn : 0 ≤ C := add_nonneg (EReal.toReal_nonneg hL_nn) zero_le_one
  have hL_lt_C : L < (C : EReal) := by rw [hL_eq, EReal.coe_lt_coe_iff]; dsimp only [C]; linarith
  obtain ⟨uR, huR_bv, _, _, huR_rlim, huR_rc, huR_ae, _, _⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab hu
  have hK_nn : 0 ≤ K := (abs_nonneg (uR a)).trans
    ((bv_rep_abs_le_of_memLinftyLe hK huR_bv huR_rc huR_ae).1 a ⟨le_rfl, hab⟩)
  let C_ξ : ℝ := ∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2
  have hC_ξ_nn : 0 ≤ C_ξ := integral_nonneg fun _ ↦ sq_nonneg _
  let d₁ : ℕ → ℝ := fun n ↦ ‖uSeq n - u‖
  let d₂ : ℕ → ℝ := fun n ↦ flatNormIoo a b (γSeq n - γ)
  have hd₁_lim : Tendsto d₁ atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((tendstoL1Flat_iff _ _ _ _ _ _).mp hconv).1
  have hd₂_lim : Tendsto d₂ atTop (𝓝 0) :=
    tendsto_flatMeasureIoo_iff.mp ((tendstoL1Flat_iff _ _ _ _ _ _).mp hconv).2
  have h_delta_exists (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ 4 * δ < β - α ∧
      (∀ x ∈ Ioo α (α + δ), |uR x - uR α| ≤ 1 / (8 * ((k : ℝ) + 1) * (b - a + 1))) ∧
      (∀ x ∈ Ioo (β - δ) β, |uR x - uR.leftLim β| ≤ 1 / (8 * ((k : ℝ) + 1) * (b - a + 1))) ∧
      4 * K * δ + (Real.sqrt C + Real.sqrt C_ξ) * (2 * Real.sqrt (2 * δ)) <
        1 / (4 * ((k : ℝ) + 1)) := by
    let r_err : ℝ := 1 / (8 * ((k : ℝ) + 1) * (b - a + 1))
    have hr_pos : 0 < r_err := by have : 0 < b - a := sub_pos.mpr hab; positivity
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((huR_rc α).mono_left (nhdsWithin_mono α Ioi_subset_Ici_self)) r_err hr_pos
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (huR_bv.tendsto_leftLim β) r_err hr_pos
    have h_lim0 : Tendsto (fun δ : ℝ ↦
        4 * K * δ + (Real.sqrt C + Real.sqrt C_ξ) * (2 * Real.sqrt (2 * δ))) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun δ : ℝ ↦
        4 * K * δ + (Real.sqrt C + Real.sqrt C_ξ) * (2 * Real.sqrt (2 * δ))).tendsto 0
    obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.tendsto_nhds_nhds.mp h_lim0
      (1 / (4 * ((k : ℝ) + 1))) (by positivity)
    let δ : ℝ := min ((β - α) / 8) (min r₁ (min r₂ (r₃ / 2)))
    have hδ_pos : 0 < δ :=
      lt_min (by linarith) (lt_min hr₁_pos (lt_min hr₂_pos (half_pos hr₃_pos)))
    have hδ1 : δ ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : dist δ 0 < r₃ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hr₃_pos)
    refine ⟨δ, hδ_pos, by linarith [min_le_left ((β - α) / 8) (min r₁ (min r₂ (r₃ / 2)))],
      fun x hx ↦ (hr₁ hx.1 (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2])).le,
      fun x hx ↦ (hr₂ hx.2 (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1])).le, ?_⟩
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity :
      0 ≤ 4 * K * δ + (Real.sqrt C + Real.sqrt C_ξ) * (2 * Real.sqrt (2 * δ)))] using hr₃ hd3
  choose δ_seq hδ_pos hδ_small hR_close hL_close hδ_err using h_delta_exists
  have hN₀_exists (k : ℕ) : ∃ N₀ : ℕ, ∀ n ≥ N₀, ε n < δ_seq k / 2 ∧
      ((b - a) * (2 / δ_seq k) + 1) * d₁ n +
        (1 + 2 / δ_seq k) * (d₁ n + d₂ n) < 1 / (2 * ((k : ℝ) + 1)) := by
    have h_sum_lim : Tendsto (fun n ↦
        ((b - a) * (2 / δ_seq k) + 1) * d₁ n +
          (1 + 2 / δ_seq k) * (d₁ n + d₂ n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hd₁_lim).add
        (tendsto_const_nhds.mul (hd₁_lim.add hd₂_lim))
    exact eventually_atTop.mp ((hε_lim.eventually (gt_mem_nhds (half_pos (hδ_pos k)))).and
      (h_sum_lim.eventually (gt_mem_nhds (by positivity))))
  choose N₀ hN₀ using hN₀_exists
  let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun k acc ↦ max (acc + 1) (N₀ (k + 1)))
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [N]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge (k : ℕ) : N₀ k ≤ N k := by
    induction k with | zero => exact le_rfl | succ _ _ => exact le_max_right _ _
  let kOf (n : ℕ) : ℕ := @Nat.findGreatest (fun k ↦ N k ≤ n) (fun k ↦ Nat.decLe (N k) n) n
  have hkOf_N {n : ℕ} (hn : N 0 ≤ n) : N (kOf n) ≤ n :=
    @Nat.findGreatest_spec 0 (fun k ↦ N k ≤ n) (fun k ↦ Nat.decLe (N k) n) n (Nat.zero_le n) hn
  have hkOf_le {k n : ℕ} (hn : N k ≤ n) : k ≤ kOf n :=
    @Nat.le_findGreatest k (fun k ↦ N k ≤ n) (fun k ↦ Nat.decLe (N k) n) n
      ((hN_mono.id_le k).trans hn) hn
  let Good (n : ℕ) : Prop := f n ≤ (C : EReal)
  have hstep' (n : ℕ) : ∃ p : L1Ioo a b × SignedMeasure (Ioo a b),
      (N 0 ≤ n ∧ Good n →
        approxEnergy a b c₀ K (ε n) p.1 p.2 ≤ f n ∧
        ‖p.1 - cutoffLp a b u α β‖ < 1 / ((kOf n : ℝ) + 1) ∧
        flatNormIoo a b (p.2 - cutoffMeasure a b γ α β) < 1 / ((kOf n : ℝ) + 1)) ∧
      (¬(N 0 ≤ n ∧ Good n) → p = (cutoffLp a b u α β, cutoffMeasure a b γ α β)) := by
    rcases Classical.em (N 0 ≤ n ∧ Good n) with ⟨hn, hgood⟩ | h
    · have hadm : IsApproxAdmissible a b K (uSeq n) (γSeq n) := by_contra fun hnot ↦
        not_le_of_gt (EReal.coe_lt_top C)
          ((approxEnergyOn_of_not_admissible hnot (Ioo α β)) ▸ hgood)
      obtain ⟨hw_n, hK_n, g_n, hg_n, hγ_n, hl2_n⟩ := (isApproxAdmissible_iff _ _ _ _ _).mp hadm
      have hL2_n : ∫ x in Ioo α β, (bvACDeriv a b (uSeq n) x - g_n x) ^ 2 ≤ C := by
        have hfg : f n ≤ (C : EReal) := hgood
        dsimp only [f] at hfg
        rw [hγ_n, approxEnergyOn_eq_of_admissible hc₀ (hε_pos n) hw_n hK_n hg_n hl2_n
          (Ioo_subset_Ioo haα hβb), EReal.coe_le_coe_iff] at hfg
        have hnl_nn : 0 ≤ (ε n)⁻¹ *
            ∫ x in Ioo α β, cohesiveF c₀ (ε n * nonlocalAvg a b (ε n) g_n x) :=
          mul_nonneg (inv_nonneg.mpr (hε_pos n).le) (integral_nonneg fun x ↦
            cohesiveF_nonneg hc₀ (mul_nonneg (hε_pos n).le (nonlocalAvg_nonneg _ _ _ _ _)))
        linarith
      let k := kOf n
      obtain ⟨hε_lt, hd_lt⟩ := hN₀ k n ((hN_ge k).trans (hkOf_N hn))
      obtain ⟨v, η, hE, hl1, hflat⟩ := cutoff_good_step_bounds hab hc₀ haα hαβ hβb
        (hδ_pos k) (hδ_small k) hC_nn hK_nn hu hK hg hγ hl2 huR_bv huR_rlim huR_rc huR_ae
        (hR_close k) (hL_close k) hw_n hK_n hg_n hγ_n hl2_n hL2_n (hε_pos n) hε_lt
      have h1 : (b - a) * (1 / (8 * ((k : ℝ) + 1) * (b - a + 1)) +
          1 / (8 * ((k : ℝ) + 1) * (b - a + 1))) ≤ 1 / (4 * ((k : ℝ) + 1)) := by
        rw [show (b - a) * (1 / (8 * ((k : ℝ) + 1) * (b - a + 1)) +
            1 / (8 * ((k : ℝ) + 1) * (b - a + 1))) =
            ((b - a) / (b - a + 1)) * (1 / (4 * ((k : ℝ) + 1))) by field_simp; ring]
        exact mul_le_of_le_one_left (by positivity)
          ((div_le_one (by linarith [sub_pos.mpr hab])).mpr (by linarith))
      have hδk : 0 < δ_seq k := hδ_pos k
      have h_part2_nn : 0 ≤ (1 + 2 / δ_seq k) * (d₁ n + d₂ n) :=
        mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (flatNormIoo_nonneg _))
      have h_sqrt_nn : 0 ≤ (Real.sqrt C + Real.sqrt C_ξ) * (2 * Real.sqrt (2 * δ_seq k)) := by
        positivity
      have hhalf : 1 / (4 * ((k : ℝ) + 1)) + 1 / (4 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) =
          1 / ((k : ℝ) + 1) := by field_simp; ring
      have hδk_err := hδ_err k
      dsimp only [C_ξ] at hδk_err h_sqrt_nn; dsimp only [d₁, d₂] at hd_lt h_part2_nn
      exact ⟨(v, η), fun _ ↦ ⟨hE, by
          change ‖v - cutoffLp a b u α β‖ < 1 / ((k : ℝ) + 1); linarith [hl1, hδk_err],
        by change flatNormIoo a b (η - cutoffMeasure a b γ α β) < 1 / ((k : ℝ) + 1)
           linarith [hflat, hδk_err]⟩, fun hno ↦ absurd ⟨hn, hgood⟩ hno⟩
    · exact ⟨(cutoffLp a b u α β, cutoffMeasure a b γ α β), fun hp ↦ absurd hp h, fun _ ↦ rfl⟩
  let vSeq : ℕ → L1Ioo a b := fun n ↦ (hstep' n).choose.1
  let ηSeq : ℕ → SignedMeasure (Ioo a b) := fun n ↦ (hstep' n).choose.2
  have h_inv_tend (φ : ℕ → ℝ) (hφ_nn : ∀ n, 0 ≤ φ n)
      (hφ_bd : ∀ n, N 0 ≤ n ∧ Good n → φ n < 1 / ((kOf n : ℝ) + 1))
      (hφ_else : ∀ n, ¬(N 0 ≤ n ∧ Good n) → φ n = 0) : Tendsto φ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro r hr; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    refine ⟨N k, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nn n)]
    rcases Classical.em (N 0 ≤ n ∧ Good n) with h | h
    · exact (hφ_bd n h).trans_le (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (hkOf_le hn))) |>.trans hk
    · rw [hφ_else n h]; exact hr
  have hv_tend : Tendsto vSeq atTop (𝓝 (cutoffLp a b u α β)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (h_inv_tend _ (fun _ ↦ norm_nonneg _)
      (fun n h ↦ ((hstep' n).choose_spec.1 h).2.1) fun n h ↦ by
        dsimp only [vSeq]
        rw [congrArg Prod.fst ((hstep' n).choose_spec.2 h), sub_self, norm_zero])
  have hη_tend : Tendsto (fun n ↦ FlatMeasureIoo.ofSignedMeasure (ηSeq n)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure (cutoffMeasure a b γ α β))) :=
    tendsto_flatMeasureIoo_iff.mpr (h_inv_tend _ (fun _ ↦ flatNormIoo_nonneg _)
      (fun n h ↦ ((hstep' n).choose_spec.1 h).2.2) fun n h ↦ by
        dsimp only [ηSeq]
        rw [congrArg Prod.snd ((hstep' n).choose_spec.2 h), sub_self, flatNormIoo_zero])
  have h_seq_le : seqGammaLiminf a b c₀ K ε (cutoffLp a b u α β) (cutoffMeasure a b γ α β) ≤
      liminf (fun n ↦ approxEnergy a b c₀ K (ε n) (vSeq n) (ηSeq n)) atTop := by
    rw [seqGammaLiminf_def, seqGammaLiminfOn_def]
    exact iInf_le_of_le vSeq (iInf_le_of_le ηSeq (iInf_le _ ⟨hv_tend, hη_tend⟩))
  refine h_seq_le.trans ?_
  rw [liminf_eq_iSup_iInf_of_nat]
  refine iSup_le fun M ↦ ?_
  by_contra hgt; push Not at hgt
  let t := ⨅ n, ⨅ (_ : n ≥ M), approxEnergy a b c₀ K (ε n) (vSeq n) (ηSeq n)
  let m := min t (C : EReal)
  have hinf_le_L : (⨅ n, ⨅ (_ : n ≥ max M (N 0)), f n) ≤ L := by
    dsimp only [L]; rw [liminf_eq_iSup_iInf_of_nat]
    exact le_iSup (fun j ↦ ⨅ n, ⨅ (_ : n ≥ j), f n) (max M (N 0))
  have hex : ∃ n, max M (N 0) ≤ n ∧ f n < m := by
    by_contra hno; push Not at hno
    exact (hinf_le_L.trans_lt (lt_min hgt hL_lt_C)).not_ge
      (le_iInf fun n ↦ le_iInf fun hn ↦ hno n hn)
  obtain ⟨n, hn_ge', hfn_lt'⟩ := hex
  have hE_le : approxEnergy a b c₀ K (ε n) (vSeq n) (ηSeq n) ≤ f n :=
    ((hstep' n).choose_spec.1
      ⟨(le_max_right M (N 0)).trans hn_ge', hfn_lt'.le.trans (min_le_right t _)⟩).1
  exact not_le_of_gt
    ((iInf₂_le n ((le_max_left M (N 0)).trans hn_ge')).trans_lt (hE_le.trans_lt hfn_lt'))
    (min_le_left t _)

end Papers.arxiv_2106_06470
