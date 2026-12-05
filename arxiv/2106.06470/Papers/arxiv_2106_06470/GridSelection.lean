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

public import Papers.arxiv_2106_06470.ScalarEnergy

import PaperLib.Analysis.BoundedVariation.BraidesLemmas
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlocal Window Averages, Grid Selection, and Fubini Limits (`arXiv:2106.06470v2`)

Analytic properties of `nonlocalWindow` and `nonlocalAvg`, the `2ε`-spaced interior grid `gridPts`
($\mathscr{G}_\varepsilon$) and subgrid `smallGridPts` ($\mathscr{G}_\varepsilon'$), periodic
mean-value grid selection and localized subinterval forms, the localized large-average spike lower
bound, and the Fubini dominated-convergence limit of `∫ x in Ioo a b, nonlocalAvg a b ε g x`.

## Main declarations

- `Papers.«arxiv-2106.06470».nonlocalWindow_eq_Ioo`, `volume_real_nonlocalWindow_pos`,
  `nonlocalAvg_of_mem_Ioo_inner`, `nonlocalAvg_congr_ae`, `continuousOn_nonlocalAvg`.
- `Papers.«arxiv-2106.06470».gridPts`, `smallGridPts`, `volume_real_sdiff_biUnion_Ioo_le`,
  `volume_real_sdiff_biUnion_Icc_le`.
- `Papers.«arxiv-2106.06470».exists_grid_phase_cohesiveF`, `exists_grid_selection_le_nonlocal`,
  `two_mul_le_nonlocal_on_Ioo_of_large_avg`, `tendsto_integral_nonlocalAvg`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: compactness1d`, Lemma `app` & eq. `eq_f_integral_mv` (lines
  623–660), complement bounds (lines 700, 723, 1038), Remark `rmk:en-lb` (lines 736–745); Section
  `sec: estimate from below 1d`, Proposition `JPEP`, eq. `inseration1` (lines 825–830); Section
  `sec:upper-limit`, Proposition `SBVupperbpundestimate` (lines 1372–1377).

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_06470

/-! ### 1. Properties of `nonlocalWindow` and `nonlocalAvg` -/

/-- Representation of `nonlocalWindow a b ε x` as a single open interval. -/
theorem nonlocalWindow_eq_Ioo (a b ε x : ℝ) :
    nonlocalWindow a b ε x = Ioo (max (x - ε) a) (min (x + ε) b) := by
  rw [nonlocalWindow_def, Ioo_inter_Ioo]

private lemma measurableSet_nonlocalWindow (a b ε x : ℝ) :
    MeasurableSet (nonlocalWindow a b ε x) := nonlocalWindow_eq_Ioo a b ε x ▸ measurableSet_Ioo

private lemma nonlocalWindow_subset_Ioo (a b ε x : ℝ) : nonlocalWindow a b ε x ⊆ Ioo a b :=
  nonlocalWindow_def a b ε x ▸ inter_subset_right

/-- Explicit Lebesgue measure of `nonlocalWindow a b ε x`. -/
theorem volume_real_nonlocalWindow (a b ε x : ℝ) :
    volume.real (nonlocalWindow a b ε x) = max (min (x + ε) b - max (x - ε) a) 0 := by
  rw [nonlocalWindow_eq_Ioo, Real.volume_real_Ioo]

/-- Strict positivity of the window measure for every `x ∈ [a, b]` when `a < b` and `0 < ε`. -/
theorem volume_real_nonlocalWindow_pos_of_mem_Icc {a b ε x : ℝ} (hab : a < b) (hε : 0 < ε)
    (hx : x ∈ Icc a b) : 0 < volume.real (nonlocalWindow a b ε x) := by
  rw [volume_real_nonlocalWindow]
  have hlt : max (x - ε) a < min (x + ε) b := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith [hx.1], hab⟩⟩
  exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ 0)

/-- Strict positivity of `volume.real (nonlocalWindow a b ε x)` when `x ∈ (a, b)` and `0 < ε`. -/
theorem volume_real_nonlocalWindow_pos {a b ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo a b) :
    0 < volume.real (nonlocalWindow a b ε x) :=
  volume_real_nonlocalWindow_pos_of_mem_Icc (hx.1.trans hx.2) hε (Ioo_subset_Icc_self hx)

private lemma eps_le_volume_real_nonlocalWindow {a b ε x : ℝ} (hε : 0 < ε)
    (h2ε : 2 * ε ≤ b - a) (hx : x ∈ Ioo a b) : ε ≤ volume.real (nonlocalWindow a b ε x) := by
  rw [volume_real_nonlocalWindow]; refine le_trans ?_ (le_max_left _ 0)
  rw [le_sub_iff_add_le, le_min_iff]
  constructor <;> cases le_total (x - ε) a with
  | inl h => rw [max_eq_right h]; linarith [hx.1, hx.2]
  | inr h => rw [max_eq_left h]; linarith [hx.1, hx.2]

/-- When `(x - ε, x + ε) ⊆ (a, b)`, the intersected window equals `(x - ε, x + ε)`. -/
theorem nonlocalWindow_of_sub_Ioo {a b ε x : ℝ} (hsub : Ioo (x - ε) (x + ε) ⊆ Ioo a b) :
    nonlocalWindow a b ε x = Ioo (x - ε) (x + ε) := by
  rw [nonlocalWindow_def, inter_eq_self_of_subset_left hsub]

/-- Evaluation of `nonlocalAvg` when `(x - ε, x + ε) ⊆ (a, b)` and `0 < ε`. -/
theorem nonlocalAvg_of_sub_Ioo {a b ε x : ℝ} (hε : 0 < ε)
    (hsub : Ioo (x - ε) (x + ε) ⊆ Ioo a b) (g : ℝ → ℝ) :
    nonlocalAvg a b ε g x = (2 * ε)⁻¹ * ∫ t in Ioo (x - ε) (x + ε), |g t| := by
  rw [nonlocalAvg_def, nonlocalWindow_of_sub_Ioo hsub, Real.volume_real_Ioo_of_le (by linarith)]
  ring_nf

/-- Evaluation of `ε * nonlocalAvg a b ε g x` at interior points `x ∈ (a + ε, b - ε)` (`0 < ε`). -/
theorem nonlocalAvg_of_mem_Ioo_inner {a b ε x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Ioo (a + ε) (b - ε)) (g : ℝ → ℝ) :
    ε * nonlocalAvg a b ε g x = (1 / 2) * ∫ t in Ioo (x - ε) (x + ε), |g t| := by
  rw [nonlocalAvg_of_sub_Ioo hε (Ioo_subset_Ioo (by linarith [hx.1]) (by linarith [hx.2])),
    ← mul_assoc]
  have hε0 : ε ≠ 0 := hε.ne'; congr 1; field_simp

/-- Agreement of `nonlocalAvg a b ε g` and `nonlocalAvg α β ε g` on `(α + ε, β - ε)` for
`(α, β) ⊆ (a, b)`. -/
theorem nonlocalAvg_eq_of_sub_Ioo {a b α β ε x : ℝ} (hα : a ≤ α) (hβ : β ≤ b)
    (hx : x ∈ Ioo (α + ε) (β - ε)) (g : ℝ → ℝ) :
    nonlocalAvg a b ε g x = nonlocalAvg α β ε g x := by
  rw [nonlocalAvg_def, nonlocalAvg_def,
    nonlocalWindow_of_sub_Ioo (Ioo_subset_Ioo (by linarith [hx.1]) (by linarith [hx.2])),
    nonlocalWindow_of_sub_Ioo (Ioo_subset_Ioo (by linarith [hx.1]) (by linarith [hx.2]))]

/-- Pointwise congruence of `nonlocalAvg a b ε` under a.e. equality on `(a, b)`. -/
theorem nonlocalAvg_congr_ae {a b ε : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : g₁ =ᵐ[volume.restrict (Ioo a b)] g₂) (x : ℝ) :
    nonlocalAvg a b ε g₁ x = nonlocalAvg a b ε g₂ x := by
  have hw : g₁ =ᵐ[volume.restrict (nonlocalWindow a b ε x)] g₂ :=
    ae_restrict_of_ae_restrict_of_subset (nonlocalWindow_subset_Ioo a b ε x) h
  exact congrArg _ (integral_congr_ae (hw.fun_comp abs))

private lemma continuous_setIntegral_nonlocalWindow {a b ε : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    Continuous (fun x ↦ ∫ t in nonlocalWindow a b ε x, |g t|) := by
  let G : ℝ → ℝ := (Ioo a b).indicator (fun t ↦ |g t|)
  have hG : Integrable G volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg.norm
  let P : ℝ → ℝ := fun u ↦ ∫ t in a..u, G t
  have hP : Continuous P := hG.continuous_primitive a
  let l : ℝ → ℝ := fun x ↦ max (x - ε) a
  let r : ℝ → ℝ := fun x ↦ max (l x) (min (x + ε) b)
  have hl : Continuous l := (continuous_id.sub continuous_const).max continuous_const
  have hr : Continuous r := hl.max ((continuous_id.add continuous_const).min continuous_const)
  refine ((hP.comp hr).sub (hP.comp hl)).congr fun x ↦ ?_
  dsimp [P, r, l]
  rcases le_or_gt (max (x - ε) a) (min (x + ε) b) with hle | hgt
  · rw [max_eq_right hle]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := max (x - ε) a) (c := min (x + ε) b)
      hG.intervalIntegrable hG.intervalIntegrable
    rw [show (∫ t in a..min (x + ε) b, G t) - ∫ t in a..max (x - ε) a, G t =
        ∫ t in max (x - ε) a..min (x + ε) b, G t by linarith,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, nonlocalWindow_eq_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ indicator_of_mem
      (nonlocalWindow_subset_Ioo a b ε x ((nonlocalWindow_eq_Ioo a b ε x).symm ▸ ht)) _
  · rw [max_eq_left hgt.le, sub_self, nonlocalWindow_eq_Ioo, Ioo_eq_empty (not_lt.mpr hgt.le),
      setIntegral_empty]

/-- Continuity of `nonlocalAvg a b ε g` on `[a, b]` when `a < b`, `0 < ε`, and `g` is integrable
on `(a, b)`. -/
theorem continuousOn_nonlocalAvg {a b ε : ℝ} {g : ℝ → ℝ} (hab : a < b) (hε : 0 < ε)
    (hg : IntegrableOn g (Ioo a b) volume) : ContinuousOn (nonlocalAvg a b ε g) (Icc a b) := by
  have hvol : Continuous (fun x ↦ volume.real (nonlocalWindow a b ε x)) := by
    rw [funext (volume_real_nonlocalWindow a b ε)]; fun_prop
  exact (hvol.continuousOn.inv₀ fun _ hx ↦
    (volume_real_nonlocalWindow_pos_of_mem_Icc hab hε hx).ne').mul
      (continuous_setIntegral_nonlocalWindow hg).continuousOn

/-- Multiplying `cohesiveF c₀ (ε * nonlocalAvg a b ε g x)` by a continuous cutoff vanishing
outside `(a, b)` yields a globally continuous function on `ℝ`. -/
theorem continuous_cutoff_mul_cohesiveF_nonlocalAvg {a b c₀ ε : ℝ} {φ g : ℝ → ℝ}
    (hab : a < b) (hε : 0 < ε) (hg : IntegrableOn g (Ioo a b) volume) (hφ : Continuous φ)
    (hφ_zero : ∀ x ∉ Ioo a b, φ x = 0) :
    Continuous (fun x ↦ φ x * cohesiveF c₀ (ε * nonlocalAvg a b ε g x)) := by
  let ψ : ℝ → ℝ := fun x ↦ φ x * cohesiveF c₀ (ε * nonlocalAvg a b ε g x)
  have hψ_Icc : ContinuousOn ψ (Icc a b) :=
    hφ.continuousOn.mul ((continuous_cohesiveF c₀).comp_continuousOn
      (continuousOn_const.mul (continuousOn_nonlocalAvg hab hε hg)))
  have hψ_compl : ContinuousOn ψ (Ioo a b)ᶜ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by dsimp [ψ]; rw [hφ_zero x hx, zero_mul]
  rw [continuous_iff_isClosed]; intro U hU
  have hunion : ψ ⁻¹' U = (Icc a b ∩ ψ ⁻¹' U) ∪ ((Ioo a b)ᶜ ∩ ψ ⁻¹' U) := by
    ext x; simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
    exact ⟨fun hx ↦ if h : x ∈ Ioo a b then Or.inl ⟨Ioo_subset_Icc_self h, hx⟩ else Or.inr ⟨h, hx⟩,
      by rintro (⟨-, hx⟩ | ⟨-, hx⟩) <;> exact hx⟩
  rw [hunion]
  exact (hψ_Icc.preimage_isClosed_of_isClosed isClosed_Icc hU).union
    (hψ_compl.preimage_isClosed_of_isClosed isOpen_Ioo.isClosed_compl hU)

/-- Integrability of `x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g x)` on any subset `s ⊆ [a, b]`
when `a < b`, `0 < ε`, and `g` is integrable on `(a, b)`. -/
theorem integrableOn_cohesiveF_nonlocalAvg {a b c₀ ε : ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hab : a < b) (hε : 0 < ε) (hg : IntegrableOn g (Ioo a b) volume) (hs : s ⊆ Icc a b) :
    IntegrableOn (fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g x)) s volume :=
  (((continuous_cohesiveF c₀).comp_continuousOn
    (continuousOn_const.mul (continuousOn_nonlocalAvg hab hε hg))).integrableOn_compact
      isCompact_Icc).mono_set hs

/-! ### 2. Grid sets `gridPts` and `smallGridPts` -/

/-- The `2ε`-spaced interior grid `{x₀ + 2εα : α ∈ ℤ, x₀ + 2εα ∈ (a + ε, b - ε)}` for `0 < ε`
(and `∅` when `ε ≤ 0`). -/
noncomputable def gridPts (a b ε x₀ : ℝ) : Finset ℝ :=
  if 0 < ε then
    (Finset.Icc (⌊(a + ε - x₀) / (2 * ε)⌋ + 1) (⌈(b - ε - x₀) / (2 * ε)⌉ - 1)).image
      (fun α : ℤ ↦ x₀ + 2 * ε * (α : ℝ))
  else ∅

private lemma gridShift_injective {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) :
    Function.Injective (fun α : ℤ ↦ x₀ + 2 * ε * (α : ℝ)) := fun α₁ α₂ h ↦
  Int.cast_injective (mul_left_cancel₀ (by linarith : 2 * ε ≠ 0)
    (by dsimp at h; linarith : 2 * ε * (α₁ : ℝ) = 2 * ε * (α₂ : ℝ)))

private lemma mem_gridIndex_Icc_iff {a b ε x₀ : ℝ} (hε : 0 < ε) {α : ℤ} :
    α ∈ Finset.Icc (⌊(a + ε - x₀) / (2 * ε)⌋ + 1) (⌈(b - ε - x₀) / (2 * ε)⌉ - 1) ↔
      x₀ + 2 * ε * (α : ℝ) ∈ Ioo (a + ε) (b - ε) := by
  have h2ε : 0 < 2 * ε := by linarith
  rw [Finset.mem_Icc, Int.add_one_le_iff, Int.floor_lt, Int.le_sub_one_iff, Int.lt_ceil,
    div_lt_iff₀ h2ε, lt_div_iff₀ h2ε, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[simp]
theorem mem_gridPts_iff {a b ε x₀ y : ℝ} :
    y ∈ gridPts a b ε x₀ ↔
      0 < ε ∧ y ∈ Ioo (a + ε) (b - ε) ∧ ∃ α : ℤ, y = x₀ + 2 * ε * (α : ℝ) := by
  dsimp [gridPts]; split_ifs with hε
  · rw [Finset.mem_image]; simp_rw [mem_gridIndex_Icc_iff hε]
    exact ⟨fun ⟨α, hy, h⟩ ↦ ⟨hε, h ▸ hy, α, h.symm⟩, fun ⟨_, hy, α, h⟩ ↦ ⟨α, h ▸ hy, h.symm⟩⟩
  · simp [hε]

theorem gridPts_of_nonpos {a b ε x₀ : ℝ} (hε : ε ≤ 0) : gridPts a b ε x₀ = ∅ := by
  ext y; simp [not_lt.mpr hε]

theorem gridPts_eq_empty_of_le {a b ε x₀ : ℝ} (h : b - ε ≤ a + ε) : gridPts a b ε x₀ = ∅ := by
  ext y; rw [mem_gridPts_iff, Ioo_eq_empty (not_lt.mpr h)]; simp

/-- Every closed `ε`-neighborhood `[y - ε, y + ε]` of `y ∈ gridPts a b ε x₀` lies in `(a, b)`. -/
theorem Icc_subset_Ioo_of_mem_gridPts {a b ε x₀ y : ℝ} (hy : y ∈ gridPts a b ε x₀) :
    Icc (y - ε) (y + ε) ⊆ Ioo a b := by
  rw [mem_gridPts_iff] at hy
  exact fun _ ht ↦ ⟨by linarith [hy.2.1.1, ht.1], by linarith [hy.2.1.2, ht.2]⟩

/-- The union of closed intervals `[y - ε, y + ε]` over `gridPts a b ε x₀` lies in `(a, b)`. -/
theorem biUnion_Icc_gridPts_subset_Ioo (a b ε x₀ : ℝ) :
    (⋃ y ∈ gridPts a b ε x₀, Icc (y - ε) (y + ε)) ⊆ Ioo a b :=
  iUnion₂_subset fun _ ↦ Icc_subset_Ioo_of_mem_gridPts

/-- The union of open intervals `(y - ε, y + ε)` over `gridPts a b ε x₀` lies in `(a, b)`. -/
theorem biUnion_Ioo_gridPts_subset_Ioo (a b ε x₀ : ℝ) :
    (⋃ y ∈ gridPts a b ε x₀, Ioo (y - ε) (y + ε)) ⊆ Ioo a b :=
  iUnion₂_subset fun _ hy ↦ Ioo_subset_Icc_self.trans (Icc_subset_Ioo_of_mem_gridPts hy)

/-- Pairwise disjointness of the half-open cells `[y - ε, y + ε)` across `y ∈ gridPts a b ε x₀`. -/
theorem pairwiseDisjoint_Ico_gridPts (a b ε x₀ : ℝ) :
    (gridPts a b ε x₀ : Set ℝ).PairwiseDisjoint (fun y ↦ Ico (y - ε) (y + ε)) := by
  intro y₁ hy₁ y₂ hy₂ hne
  rw [Finset.mem_coe, mem_gridPts_iff] at hy₁ hy₂
  obtain ⟨hε, -, α₁, rfl⟩ := hy₁; obtain ⟨-, -, α₂, rfl⟩ := hy₂
  rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
  rcases lt_or_gt_of_ne (fun h : α₁ = α₂ ↦ hne (by rw [h])) with hlt | hgt
  · have hle : (α₁ : ℝ) + 1 ≤ (α₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [ht₁.2, ht₂.1, mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 2 * ε)]
  · have hle : (α₂ : ℝ) + 1 ≤ (α₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith [ht₂.2, ht₁.1, mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 2 * ε)]

/-- Pairwise disjointness of the open windows `(y - ε, y + ε)` across `y ∈ gridPts a b ε x₀`. -/
theorem pairwiseDisjoint_Ioo_gridPts (a b ε x₀ : ℝ) :
    (gridPts a b ε x₀ : Set ℝ).PairwiseDisjoint (fun y ↦ Ioo (y - ε) (y + ε)) :=
  fun _ hy₁ _ hy₂ hne ↦ (pairwiseDisjoint_Ico_gridPts a b ε x₀ hy₁ hy₂ hne).mono
    Ioo_subset_Ico_self Ioo_subset_Ico_self

/-- The `2ε`-shrunk interior `(a + 2ε, b - 2ε)` is covered by `[y - ε, y + ε)` over `gridPts`. -/
theorem Ioo_inner_subset_biUnion_Ico_gridPts {a b ε x₀ : ℝ} (hε : 0 < ε) :
    Ioo (a + 2 * ε) (b - 2 * ε) ⊆ ⋃ y ∈ gridPts a b ε x₀, Ico (y - ε) (y + ε) := by
  intro t ht; have h2ε : 0 < 2 * ε := by linarith
  let α : ℤ := ⌊(t + ε - x₀) / (2 * ε)⌋; let y : ℝ := x₀ + 2 * ε * (α : ℝ)
  have hle : y - ε ≤ t := by
    have hfl := (le_div_iff₀ h2ε).mp (Int.floor_le ((t + ε - x₀) / (2 * ε))); dsimp [y, α]; linarith
  have hlt : t < y + ε := by
    have hfl := Int.lt_floor_add_one ((t + ε - x₀) / (2 * ε))
    have heq : (t - ε - x₀) / (2 * ε) + 1 = (t + ε - x₀) / (2 * ε) := by field_simp; ring
    have hmul := (div_lt_iff₀ h2ε).mp (by dsimp [α]; linarith : (t - ε - x₀) / (2 * ε) < (α : ℝ))
    dsimp [y]; linarith
  exact mem_biUnion (mem_gridPts_iff.mpr ⟨hε, ⟨by linarith [ht.1], by linarith [ht.2]⟩, α, rfl⟩)
    ⟨hle, hlt⟩

theorem Ioo_inner_subset_biUnion_Icc_gridPts {a b ε x₀ : ℝ} (hε : 0 < ε) :
    Ioo (a + 2 * ε) (b - 2 * ε) ⊆ ⋃ y ∈ gridPts a b ε x₀, Icc (y - ε) (y + ε) :=
  (Ioo_inner_subset_biUnion_Ico_gridPts hε).trans (iUnion₂_mono fun _ _ ↦ Ico_subset_Icc_self)

private lemma width_le_two_mul_eps_card_gridPts_add_two {a b ε x₀ : ℝ} (hε : 0 < ε) :
    b - a ≤ 2 * ε * (((gridPts a b ε x₀).card : ℝ) + 2) := by
  have h2ε : 0 < 2 * ε := by linarith
  let u : ℝ := (a + ε - x₀) / (2 * ε); let v : ℝ := (b - ε - x₀) / (2 * ε)
  rw [show (gridPts a b ε x₀).card = (⌈v⌉ - 1 + 1 - (⌊u⌋ + 1)).toNat by
    rw [gridPts, ite_eq_left hε, Finset.card_image_of_injective _ (gridShift_injective hε x₀),
      Int.card_Icc], show b - a = 2 * ε * (v - u + 1) by dsimp [u, v]; field_simp; ring]
  have h1 : ((⌈v⌉ - 1 + 1 - (⌊u⌋ + 1) : ℤ) : ℝ) ≤
      ((((⌈v⌉ - 1 + 1 - (⌊u⌋ + 1)).toNat : ℕ) : ℤ) : ℝ) := by exact_mod_cast Int.self_le_toNat _
  push_cast at h1
  exact mul_le_mul_of_nonneg_left (by linarith [Int.le_ceil v, Int.floor_le u]) h2ε.le

/-- Measure bound on the complement in `(a, b)` of any union of open grid windows `(y - ε, y + ε)`
for `S ⊆ gridPts a b ε x₀`. -/
theorem volume_real_sdiff_biUnion_Ioo_le {a b ε x₀ : ℝ} {S : Finset ℝ}
    (hab : a < b) (hε : 0 < ε) (hS : S ⊆ gridPts a b ε x₀) :
    volume.real (Ioo a b \ ⋃ y ∈ S, Ioo (y - ε) (y + ε)) ≤
      2 * ε * (((gridPts a b ε x₀ \ S).card : ℝ) + 2) := by
  let U : Set ℝ := ⋃ y ∈ S, Ioo (y - ε) (y + ε)
  have hU_meas : MeasurableSet U := S.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo
  have hU_sub : U ⊆ Ioo a b :=
    iUnion₂_subset fun _ hy ↦ Ioo_subset_Icc_self.trans (Icc_subset_Ioo_of_mem_gridPts (hS hy))
  have hab_fin : volume (Ioo a b) ≠ ⊤ := (by simp [Real.volume_Ioo] : volume (Ioo a b) < ⊤).ne
  have hsdiff : volume.real (Ioo a b \ U) = volume.real (Ioo a b) - volume.real U := by
    have hadd := measureReal_sdiff_add_inter (μ := volume) (s := Ioo a b) hU_meas hab_fin
    rw [inter_eq_self_of_subset_right hU_sub] at hadd; linarith
  have hdisj := (pairwiseDisjoint_Ioo_gridPts a b ε x₀).subset (Finset.coe_subset.mpr hS)
  have hU_vol : volume.real U = 2 * ε * (S.card : ℝ) := by
    rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)
      (fun y _ ↦ (by simp [Real.volume_Ioo] : volume (Ioo (y - ε) (y + ε)) < ⊤).ne),
      Finset.sum_congr rfl (g := fun _ ↦ 2 * ε) fun y _ ↦ by
        rw [Real.volume_real_Ioo_of_le (by linarith)]; ring,
      Finset.sum_const, nsmul_eq_mul]; ring
  have hcards : ((gridPts a b ε x₀ \ S).card : ℝ) + (S.card : ℝ) =
      ((gridPts a b ε x₀).card : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hS
  have hwidth := width_le_two_mul_eps_card_gridPts_add_two (a := a) (b := b) (x₀ := x₀) hε
  rw [hsdiff, Real.volume_real_Ioo_of_le hab.le, hU_vol]; nlinarith

/-- Measure bound on the complement in `(a, b)` of any union of closed grid intervals
`[y - ε, y + ε]` for `S ⊆ gridPts a b ε x₀`. -/
theorem volume_real_sdiff_biUnion_Icc_le {a b ε x₀ : ℝ} {S : Finset ℝ}
    (hab : a < b) (hε : 0 < ε) (hS : S ⊆ gridPts a b ε x₀) :
    volume.real (Ioo a b \ ⋃ y ∈ S, Icc (y - ε) (y + ε)) ≤
      2 * ε * (((gridPts a b ε x₀ \ S).card : ℝ) + 2) :=
  (measureReal_mono (sdiff_subset_sdiff_right (iUnion₂_mono fun _ _ ↦ Ioo_subset_Icc_self))
    (measure_ne_top_of_subset sdiff_subset
      (by simp [Real.volume_Ioo] : volume (Ioo a b) < ⊤).ne)).trans
    (volume_real_sdiff_biUnion_Ioo_le hab hε hS)

/-- The subgrid `{y ∈ gridPts a b ε x₀ : ε * nonlocalAvg a b ε g y < 1}`. -/
noncomputable def smallGridPts (a b ε x₀ : ℝ) (g : ℝ → ℝ) : Finset ℝ :=
  (gridPts a b ε x₀).filter (fun y ↦ ε * nonlocalAvg a b ε g y < 1)

theorem smallGridPts_subset_gridPts (a b ε x₀ : ℝ) (g : ℝ → ℝ) :
    smallGridPts a b ε x₀ g ⊆ gridPts a b ε x₀ := Finset.filter_subset _ _

@[simp]
theorem mem_smallGridPts_iff {a b ε x₀ y : ℝ} {g : ℝ → ℝ} :
    y ∈ smallGridPts a b ε x₀ g ↔ y ∈ gridPts a b ε x₀ ∧ ε * nonlocalAvg a b ε g y < 1 :=
  Finset.mem_filter

/-! ### 3. Periodic grid phase and subgrid selection -/

/-- Localized periodic mean-value grid selection on any open subinterval `(α, β) ⊆ (a, b)`. -/
theorem exists_grid_phase_cohesiveF_subinterval {a b α β c₀ ε : ℝ} {g : ℝ → ℝ}
    (hα : a ≤ α) (hαβ : α < β) (hβ : β ≤ b) (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (hg : IntegrableOn g (Ioo a b) volume) :
    ∃ x₀ ∈ Icc (0 : ℝ) (2 * ε),
      2 * ∑ y ∈ gridPts α β ε x₀, cohesiveF c₀ (ε * nonlocalAvg a b ε g y) ≤
        ε⁻¹ * ∫ x in Ioo α β, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) := by
  have hab : a < b := lt_of_le_of_lt hα (lt_of_lt_of_le hαβ hβ)
  have h2ε : 0 < 2 * ε := by linarith
  let φ : ℝ → ℝ := fun x ↦ max 0 (min 1 (min ((x - α) / ε) ((β - x) / ε)))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_zero : ∀ x ∉ Ioo α β, φ x = 0 := by
    intro x hx; dsimp [φ]; rw [max_eq_left_iff, mem_Ioo, not_and_or, not_lt, not_lt] at *
    rcases hx with hxα | hxβ
    · exact (min_le_right 1 _).trans
        ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
    · exact (min_le_right 1 _).trans
        ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
  have hφ_one : ∀ x ∈ Ioo (α + ε) (β - ε), φ x = 1 := fun x hx ↦ by
    dsimp [φ]; rw [min_eq_left (le_min ((le_div_iff₀ hε).mpr (by linarith [hx.1]))
      ((le_div_iff₀ hε).mpr (by linarith [hx.2]))), max_eq_right zero_le_one]
  let F : ℝ → ℝ := fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g x)
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦
    cohesiveF_nonneg hc₀ (mul_nonneg hε.le (nonlocalAvg_nonneg a b ε g x))
  let ψ : ℝ → ℝ := fun x ↦ φ x * F x
  have hψ_cont : Continuous ψ :=
    continuous_cutoff_mul_cohesiveF_nonlocalAvg hab hε hg hφ_cont fun x hx ↦
      hφ_zero x fun hmem ↦ hx (Ioo_subset_Ioo hα hβ hmem)
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_Icc (a := α) (b := β)) fun x hx ↦ by
      dsimp [ψ]; rw [hφ_zero x (fun hm ↦ hx (Ioo_subset_Icc_self hm)), zero_mul]
  obtain ⟨x₀, hx₀, -, hsum, heq⟩ :=
    MeasureTheory.exists_integral_eq_mul_tsum_shift hψ_cont hψ_supp h2ε
  refine ⟨x₀, hx₀, ?_⟩
  let idx := Finset.Icc (⌊(α + ε - x₀) / (2 * ε)⌋ + 1) (⌈(β - ε - x₀) / (2 * ε)⌉ - 1)
  have hgrid : ∑ y ∈ gridPts α β ε x₀, F y ≤ ∑' k : ℤ, ψ (x₀ + (k : ℝ) * (2 * ε)) := by
    rw [gridPts, ite_eq_left hε,
      Finset.sum_image (f := F) (fun _ _ _ _ h ↦ gridShift_injective hε x₀ h)]
    have hcongr : ∑ k ∈ idx, F (x₀ + 2 * ε * (k : ℝ)) =
        ∑ k ∈ idx, ψ (x₀ + (k : ℝ) * (2 * ε)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [show x₀ + (k : ℝ) * (2 * ε) = x₀ + 2 * ε * (k : ℝ) by ring]
        dsimp [ψ]; rw [hφ_one _ ((mem_gridIndex_Icc_iff hε).mp hk), one_mul]
    exact hcongr ▸ hsum.sum_le_tsum idx fun _ _ ↦ mul_nonneg (le_max_left 0 _) (hF_nn _)
  have hint : ∫ x, ψ x ≤ ∫ x in Ioo α β, F x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      dsimp [ψ]; rw [hφ_zero x hx, zero_mul]]
    exact setIntegral_mono_on (hψ_cont.integrable_of_hasCompactSupport hψ_supp).integrableOn
      (integrableOn_cohesiveF_nonlocalAvg hab hε hg
        ((Ioo_subset_Ioo hα hβ).trans Ioo_subset_Icc_self))
      measurableSet_Ioo fun x _ ↦
        mul_le_of_le_one_left (hF_nn x) (max_le zero_le_one (min_le_left 1 _))
  have hmul := (mul_le_mul_of_nonneg_left hgrid h2ε.le).trans (heq.symm.le.trans hint)
  exact (le_inv_mul_iff₀' hε).mpr (by linarith)

/-- Periodic mean-value grid selection on `(a, b)`. -/
theorem exists_grid_phase_cohesiveF {a b c₀ ε : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hc₀ : 0 ≤ c₀) (hε : 0 < ε) (hg : IntegrableOn g (Ioo a b) volume) :
    ∃ x₀ ∈ Icc (0 : ℝ) (2 * ε),
      2 * ∑ y ∈ gridPts a b ε x₀, cohesiveF c₀ (ε * nonlocalAvg a b ε g y) ≤
        ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) :=
  exists_grid_phase_cohesiveF_subinterval le_rfl hab le_rfl hc₀ hε hg

/-- Subadditivity bound on a subinterval `(α, β) ⊆ (a, b)` for any `s ⊆ (α + 2ε, β - 2ε)`. -/
theorem two_mul_cohesiveF_half_setIntegral_le_nonlocal_subinterval {a b α β c₀ ε : ℝ}
    {g : ℝ → ℝ} {s : Set ℝ} (hα : a ≤ α) (hαβ : α < β) (hβ : β ≤ b) (hc₀ : 0 ≤ c₀)
    (hε : 0 < ε) (hg : IntegrableOn g (Ioo a b) volume)
    (hs : s ⊆ Ioo (α + 2 * ε) (β - 2 * ε)) :
    2 * cohesiveF c₀ ((1 / 2) * ∫ t in s, |g t|) ≤
      ε⁻¹ * ∫ x in Ioo α β, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) := by
  obtain ⟨x₀, -, hx₀⟩ := exists_grid_phase_cohesiveF_subinterval hα hαβ hβ hc₀ hε hg
  let G := gridPts α β ε x₀
  have hg_abs : IntegrableOn (fun t ↦ |g t|) (Ioo a b) volume := hg.norm
  have hg_cov : IntegrableOn (fun t ↦ |g t|) (⋃ y ∈ G, Ico (y - ε) (y + ε)) volume :=
    hg_abs.mono_set ((iUnion₂_mono fun _ _ ↦ Ico_subset_Icc_self).trans
      ((biUnion_Icc_gridPts_subset_Ioo α β ε x₀).trans (Ioo_subset_Ioo hα hβ)))
  have hint_le : ∫ t in s, |g t| ≤ ∑ y ∈ G, ∫ t in Ioo (y - ε) (y + ε), |g t| :=
    (setIntegral_mono_set hg_cov (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (hs.trans (Ioo_inner_subset_biUnion_Ico_gridPts hε)))).trans_eq
      ((integral_biUnion_finset G (fun _ _ ↦ measurableSet_Ico)
        (pairwiseDisjoint_Ico_gridPts α β ε x₀)
        (fun y hy ↦ hg_cov.mono_set fun _ ht ↦ mem_biUnion hy ht)).trans
        (Finset.sum_congr rfl fun _ _ ↦ setIntegral_congr_set Ioo_ae_eq_Ico.symm))
  have h1 : cohesiveF c₀ ((1 / 2) * ∫ t in s, |g t|) ≤
      cohesiveF c₀ (∑ y ∈ G, (1 / 2) * ∫ t in Ioo (y - ε) (y + ε), |g t|) := by
    rw [← Finset.mul_sum]
    exact monotone_cohesiveF hc₀ (mul_le_mul_of_nonneg_left hint_le (by norm_num))
  have h2 : cohesiveF c₀ (∑ y ∈ G, (1 / 2) * ∫ t in Ioo (y - ε) (y + ε), |g t|) ≤
      ∑ y ∈ G, cohesiveF c₀ (ε * nonlocalAvg a b ε g y) := by
    refine (cohesiveF_sum_le G hc₀ fun _ _ ↦ mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := (mem_gridPts_iff.mp hy).2.1
    rw [nonlocalAvg_of_mem_Ioo_inner hε ⟨by linarith [hy'.1], by linarith [hy'.2]⟩ g]
  linarith

/-- Localized subgrid selection on any open subinterval `(α, β) ⊆ (a, b)`. -/
theorem exists_grid_selection_le_nonlocal_subinterval {a b α β c₀ ε : ℝ} {g : ℝ → ℝ}
    (hα : a ≤ α) (hαβ : α < β) (hβ : β ≤ b) (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hg : IntegrableOn g (Ioo a b) volume) :
    ∃ x₀ ∈ Icc (0 : ℝ) (2 * ε),
      smallGridPts α β ε x₀ g ⊆ gridPts α β ε x₀ ∧
        (∫ t in ⋃ y ∈ smallGridPts α β ε x₀ g, Ioo (y - ε) (y + ε), |g t|) +
            2 * (((gridPts α β ε x₀ \ smallGridPts α β ε x₀ g).card : ℝ)) ≤
          (c₀ * ε)⁻¹ * ∫ x in Ioo α β, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) := by
  obtain ⟨x₀, hx₀_mem, hx₀_le⟩ :=
    exists_grid_phase_cohesiveF_subinterval hα hαβ hβ hc₀.le hε hg
  let G := gridPts α β ε x₀; let G' := smallGridPts α β ε x₀ g
  have hg_abs : IntegrableOn (fun t ↦ |g t|) (Ioo a b) volume := hg.norm
  refine ⟨x₀, hx₀_mem, smallGridPts_subset_gridPts α β ε x₀ g, ?_⟩
  have hsplit : ∑ y ∈ G, cohesiveF c₀ (ε * nonlocalAvg a b ε g y) =
      (∑ y ∈ G', cohesiveF c₀ (ε * nonlocalAvg a b ε g y)) +
        ∑ y ∈ G \ G', cohesiveF c₀ (ε * nonlocalAvg a b ε g y) := by
    change _ = (∑ y ∈ G.filter _, _) + ∑ y ∈ G \ G.filter _, _
    rw [← Finset.filter_not]; exact (Finset.sum_filter_add_sum_filter_not G _ _).symm
  have hsmall : 2 * ∑ y ∈ G', cohesiveF c₀ (ε * nonlocalAvg a b ε g y) =
      c₀ * ∫ t in ⋃ y ∈ G', Ioo (y - ε) (y + ε), |g t| := by
    have hdisj := (pairwiseDisjoint_Ioo_gridPts α β ε x₀).subset
      (Finset.coe_subset.mpr (smallGridPts_subset_gridPts α β ε x₀ g))
    rw [integral_biUnion_finset G' (fun _ _ ↦ measurableSet_Ioo) hdisj fun y hy ↦
      hg_abs.mono_set ((Ioo_subset_Icc_self.trans (Icc_subset_Ioo_of_mem_gridPts
        (smallGridPts_subset_gridPts α β ε x₀ g hy))).trans (Ioo_subset_Ioo hα hβ)),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [mem_smallGridPts_iff] at hy; have hy_in := (mem_gridPts_iff.mp hy.1).2.1
    rw [nonlocalAvg_eq_of_sub_Ioo hα hβ hy_in g, cohesiveF_of_lt hy.2,
      nonlocalAvg_of_mem_Ioo_inner hε hy_in g]; ring
  have hlarge : 2 * ∑ y ∈ G \ G', cohesiveF c₀ (ε * nonlocalAvg a b ε g y) =
      c₀ * (2 * ((G \ G').card : ℝ)) := by
    have hconst : ∀ y ∈ G \ G', cohesiveF c₀ (ε * nonlocalAvg a b ε g y) = c₀ := fun y hy ↦ by
      rw [Finset.mem_sdiff, mem_smallGridPts_iff, not_and] at hy
      rw [nonlocalAvg_eq_of_sub_Ioo hα hβ (mem_gridPts_iff.mp hy.1).2.1 g]
      exact cohesiveF_of_ge (not_lt.mp (hy.2 hy.1))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
  have hmul : c₀ * ((∫ t in ⋃ y ∈ G', Ioo (y - ε) (y + ε), |g t|) + 2 * ((G \ G').card : ℝ)) ≤
      ε⁻¹ * ∫ x in Ioo α β, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) := by
    linarith [mul_add 2 (∑ y ∈ G', cohesiveF c₀ (ε * nonlocalAvg a b ε g y))
      (∑ y ∈ G \ G', cohesiveF c₀ (ε * nonlocalAvg a b ε g y))]
  rw [mul_inv, mul_assoc]; exact (le_inv_mul_iff₀ hc₀).mpr hmul

/-- Grid selection bound on `(a, b)` bounding `∫_{⋃_{G'} I_ε} |g| + 2 * #(G \ G')`. -/
theorem exists_grid_selection_le_nonlocal {a b c₀ ε : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hε : 0 < ε) (hg : IntegrableOn g (Ioo a b) volume) :
    ∃ x₀ : ℝ,
      smallGridPts a b ε x₀ g ⊆ gridPts a b ε x₀ ∧
        (∫ t in ⋃ y ∈ smallGridPts a b ε x₀ g, Ioo (y - ε) (y + ε), |g t|) +
            2 * (((gridPts a b ε x₀ \ smallGridPts a b ε x₀ g).card : ℝ)) ≤
          (c₀ * ε)⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) := by
  obtain ⟨x₀, -, hsub, hle⟩ :=
    exists_grid_selection_le_nonlocal_subinterval le_rfl hab le_rfl hc₀ hε hg
  exact ⟨x₀, hsub, hle⟩

/-! ### 4. Local spike lower bound and Fubini upper limit -/

private lemma integral_window_mul_swap {a b ε B : ℝ} {w q : ℝ → ℝ}
    (hB : 0 ≤ B) (hw_cont : ContinuousOn w (Icc a b))
    (hw_nn : ∀ x ∈ Ioo a b, 0 ≤ w x) (hw_le : ∀ x ∈ Ioo a b, w x ≤ B)
    (hq : IntegrableOn q (Ioo a b) volume) (hq_nn : ∀ t, 0 ≤ q t) :
    IntegrableOn (fun t ↦ (∫ x in nonlocalWindow a b ε t, w x) * q t) (Ioo a b) volume ∧
      IntegrableOn (fun x ↦ w x * ∫ t in nonlocalWindow a b ε x, q t) (Ioo a b) volume ∧
      (∫ x in Ioo a b, w x * ∫ t in nonlocalWindow a b ε x, q t) =
        ∫ t in Ioo a b, (∫ x in nonlocalWindow a b ε t, w x) * q t := by
  let μ := volume.restrict (Ioo a b)
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ |p.1 - p.2| < ε}
  have hD_meas : MeasurableSet D :=
    ((isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const)).measurableSet
  let K : ℝ × ℝ → ℝ := D.indicator (fun p ↦ w p.1 * q p.2)
  have hK_aesm : AEStronglyMeasurable K (μ.prod μ) :=
    ((((hw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).comp_fst).mul
      hq.aestronglyMeasurable.comp_snd).indicator hD_meas
  have hc_int : IntegrableOn (fun _ : ℝ ↦ B) (Ioo a b) volume :=
    integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo a b) < ⊤).ne
  have hK_int : Integrable K (μ.prod μ) := by
    refine (hc_int.mul_prod hq).mono' hK_aesm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [K]
    by_cases hp : p ∈ D
    · rw [indicator_of_mem hp, abs_of_nonneg (mul_nonneg (hw_nn p.1 hp.1) (hq_nn p.2))]
      exact mul_le_mul_of_nonneg_right (hw_le p.1 hp.1) (hq_nn p.2)
    · rw [indicator_of_notMem hp, abs_zero]; exact mul_nonneg hB (hq_nn p.2)
  have hslice_x : ∀ x ∈ Ioo a b, w x * (∫ t in nonlocalWindow a b ε x, q t) = ∫ t, K (x, t) ∂μ :=
    fun x hx ↦ by
      have hind : (fun t ↦ K (x, t)) = (Ioo (x - ε) (x + ε)).indicator (fun t ↦ w x * q t) := by
        ext t; simp only [K, D, indicator_apply, mem_ofPred_eq, abs_lt, mem_Ioo]
        exact if_congr ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩ rfl rfl
      change _ = ∫ t in Ioo a b, K (x, t)
      rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        ← nonlocalWindow_def, integral_const_mul]
  have hslice_t : ∀ t ∈ Ioo a b,
      ∫ x, K (x, t) ∂μ = (∫ x in nonlocalWindow a b ε t, w x) * q t := fun t _ ↦ by
    have hind : ∀ x ∈ Ioo a b,
        K (x, t) = (Ioo (t - ε) (t + ε)).indicator (fun y ↦ w y * q t) x := fun x hx ↦ by
      simp only [K, D, indicator_apply, mem_ofPred_eq, abs_lt, mem_Ioo]
      exact if_congr ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩ rfl rfl
    change ∫ x in Ioo a b, K (x, t) = _
    rw [setIntegral_congr_fun measurableSet_Ioo hind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, ← nonlocalWindow_def, integral_mul_const]
  have hR : IntegrableOn (fun t ↦ ∫ x, K (x, t) ∂μ) (Ioo a b) volume := hK_int.integral_prod_right
  have hL : IntegrableOn (fun x ↦ ∫ t, K (x, t) ∂μ) (Ioo a b) volume := hK_int.integral_prod_left
  exact ⟨hR.congr_fun hslice_t measurableSet_Ioo,
    hL.congr_fun (fun x hx ↦ (hslice_x x hx).symm) measurableSet_Ioo,
    (setIntegral_congr_fun measurableSet_Ioo hslice_x).trans
      ((integral_integral_swap (f := fun x t ↦ K (x, t)) hK_int).trans
        (setIntegral_congr_fun measurableSet_Ioo hslice_t))⟩

/-- Localized `2 * c₀` lower bound: if `a + 3ε ≤ x₀`, `x₀ + 3ε ≤ b`, and `∫_{I_ε(x₀)} |g| ≥ 2`,
then `ε⁻¹ * ∫_{I_{2ε}(x₀)} cohesiveF c₀ (ε * nonlocalAvg a b ε g x) ≥ 2 * c₀`. -/
theorem two_mul_le_nonlocal_on_Ioo_of_large_avg {a b c₀ ε x₀ : ℝ} {g : ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hε : 0 < ε) (hg : IntegrableOn g (Ioo a b) volume)
    (ha : a + 3 * ε ≤ x₀) (hb : x₀ + 3 * ε ≤ b)
    (hlarge : 2 ≤ ∫ t in Ioo (x₀ - ε) (x₀ + ε), |g t|) :
    2 * c₀ ≤
      ε⁻¹ * ∫ x in Ioo (x₀ - 2 * ε) (x₀ + 2 * ε),
        cohesiveF c₀ (ε * nonlocalAvg a b ε g x) := by
  let S₁ : Set ℝ := Ioo (x₀ - 2 * ε) (x₀ + 2 * ε); let S₂ : Set ℝ := Ioo (x₀ - ε) (x₀ + ε)
  have hS₂_S₁ : S₂ ⊆ S₁ := Ioo_subset_Ioo (by linarith) (by linarith)
  have hg_abs : IntegrableOn (fun t ↦ |g t|) (Ioo a b) volume := hg.norm
  let M : ℝ := ∫ t in S₂, |g t|; have hM_pos : 0 < M := by linarith
  let h : ℝ → ℝ := S₂.indicator (fun s ↦ (2 / M) * |g s|)
  have hh_nn : ∀ t, 0 ≤ h t := fun t ↦
    indicator_nonneg (fun _ _ ↦ mul_nonneg (div_nonneg zero_le_two hM_pos.le) (abs_nonneg _)) t
  have hh_le_abs : ∀ t, h t ≤ |g t| := fun t ↦ by
    dsimp [h]; by_cases ht : t ∈ S₂
    · rw [indicator_of_mem ht]
      exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hM_pos).mpr hlarge)
    · rw [indicator_of_notMem ht]; exact abs_nonneg _
  have hh_int : Integrable h volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    ((hg_abs.mono_set (Ioo_subset_Ioo (by linarith) (by linarith))).const_mul (2 / M))
  have hh_tot : ∫ t, h t = 2 := by
    rw [integral_indicator measurableSet_Ioo, integral_const_mul]
    exact div_mul_cancel₀ 2 hM_pos.ne'
  have hwin_eq : ∀ x, ∫ t in nonlocalWindow (x₀ - 2 * ε) (x₀ + 2 * ε) ε x, h t =
      ∫ t in Ioo (x - ε) (x + ε), h t := fun x ↦ by
    dsimp [h]
    rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hset : S₂ ∩ nonlocalWindow (x₀ - 2 * ε) (x₀ + 2 * ε) ε x = S₂ ∩ Ioo (x - ε) (x + ε) := by
      ext t; simp only [nonlocalWindow_def, mem_inter_iff]
      exact ⟨fun ⟨h2, hx, _⟩ ↦ ⟨h2, hx⟩, fun ⟨h2, hx⟩ ↦ ⟨h2, hx, hS₂_S₁ h2⟩⟩
    rw [hset]
  obtain ⟨-, hLHS_int0, hfub0⟩ := integral_window_mul_swap (a := x₀ - 2 * ε) (b := x₀ + 2 * ε)
    (ε := ε) (B := 1) (w := fun _ ↦ 1) (q := h) zero_le_one continuousOn_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) hh_int.integrableOn hh_nn
  have hfub : ∫ x in S₁, ∫ t in Ioo (x - ε) (x + ε), h t = 4 * ε := by
    have hL : (∫ x in S₁, ∫ t in Ioo (x - ε) (x + ε), h t) =
        ∫ x in S₁, (1 : ℝ) * ∫ t in nonlocalWindow (x₀ - 2 * ε) (x₀ + 2 * ε) ε x, h t :=
      setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [one_mul, hwin_eq]
    have hR : (∫ t in S₁, (∫ x in nonlocalWindow (x₀ - 2 * ε) (x₀ + 2 * ε) ε t, (1 : ℝ)) * h t) =
        ∫ t in S₁, 2 * ε * h t := setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      by_cases ht2 : t ∈ S₂
      · rw [nonlocalWindow_of_sub_Ioo (Ioo_subset_Ioo (by linarith [ht2.1]) (by linarith [ht2.2])),
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
      · dsimp [h]; rw [indicator_of_notMem ht2, mul_zero, mul_zero]
    rw [hL, hfub0, hR, integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
      fun t ht ↦ indicator_of_notMem (fun hm ↦ ht (hS₂_S₁ hm)) _, hh_tot]; ring
  have hpw : ∀ x ∈ S₁, (c₀ / 2) * (∫ t in Ioo (x - ε) (x + ε), h t) ≤
      cohesiveF c₀ (ε * nonlocalAvg a b ε g x) := fun x hx ↦ by
    have hwin_le : ∫ t in Ioo (x - ε) (x + ε), h t ≤ 2 :=
      hh_tot ▸ setIntegral_le_integral hh_int (Eventually.of_forall hh_nn)
    have hh_le_g : ∫ t in Ioo (x - ε) (x + ε), h t ≤ ∫ t in Ioo (x - ε) (x + ε), |g t| :=
      setIntegral_mono_on hh_int.integrableOn
        (hg_abs.mono_set (Ioo_subset_Ioo (by linarith [hx.1]) (by linarith [hx.2])))
        measurableSet_Ioo fun t _ ↦ hh_le_abs t
    rw [show (c₀ / 2) * (∫ t in Ioo (x - ε) (x + ε), h t) =
        cohesiveF c₀ ((1 / 2) * ∫ t in Ioo (x - ε) (x + ε), h t) by
      rw [cohesiveF_eq_min, min_eq_left (by linarith)]; ring,
      nonlocalAvg_of_mem_Ioo_inner hε ⟨by linarith [hx.1], by linarith [hx.2]⟩ g]
    exact monotone_cohesiveF hc₀ (mul_le_mul_of_nonneg_left hh_le_g (by norm_num))
  have hLHS_int : IntegrableOn (fun x ↦ (c₀ / 2) * ∫ t in Ioo (x - ε) (x + ε), h t) S₁ volume :=
    (hLHS_int0.congr_fun (fun x _ ↦ by rw [one_mul, hwin_eq]) measurableSet_Ioo).const_mul _
  have hF_int : IntegrableOn (fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g x)) S₁ volume :=
    integrableOn_cohesiveF_nonlocalAvg (by linarith) hε hg
      ((Ioo_subset_Ioo (by linarith) (by linarith)).trans Ioo_subset_Icc_self)
  have hint_mono : (c₀ / 2) * (4 * ε) ≤
      ∫ x in S₁, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) := by
    rw [← hfub, ← integral_const_mul]
    exact setIntegral_mono_on hLHS_int hF_int measurableSet_Ioo hpw
  exact (le_inv_mul_iff₀' hε).mpr (by linarith)

/-- Fubini dominated-convergence limit: for `a < b` and `IntegrableOn g (Ioo a b) volume`,
`∫ x in Ioo a b, nonlocalAvg a b ε g x` converges to `∫ t in Ioo a b, |g t|` as `ε → 0⁺`. -/
theorem tendsto_integral_nonlocalAvg {a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : IntegrableOn g (Ioo a b) volume) :
    Tendsto (fun ε ↦ ∫ x in Ioo a b, nonlocalAvg a b ε g x) (𝓝[>] 0)
      (𝓝 (∫ t in Ioo a b, |g t|)) := by
  let μ := volume.restrict (Ioo a b)
  let F : ℝ → ℝ → ℝ := fun ε t ↦
    (∫ x in nonlocalWindow a b ε t, (volume.real (nonlocalWindow a b ε x))⁻¹) * |g t|
  have hhalf : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hprops : ∀ ε ∈ Ioo 0 ((b - a) / 2),
      IntegrableOn (F ε) (Ioo a b) volume ∧
        (∫ x in Ioo a b, nonlocalAvg a b ε g x = ∫ t, F ε t ∂μ) ∧
        (∀ t ∈ Ioo a b, ‖F ε t‖ ≤ 2 * |g t|) ∧
        (∀ t ∈ Ioo (a + 2 * ε) (b - 2 * ε), F ε t = |g t|) := by
    intro ε ⟨hε, hε_lt⟩; have h2ε : 2 * ε ≤ b - a := by linarith
    have hvol_cont : ContinuousOn (fun x ↦ (volume.real (nonlocalWindow a b ε x))⁻¹) (Icc a b) := by
      have hc : Continuous (fun x ↦ volume.real (nonlocalWindow a b ε x)) := by
        rw [funext (volume_real_nonlocalWindow a b ε)]; fun_prop
      exact hc.continuousOn.inv₀ fun _ hx ↦
        (volume_real_nonlocalWindow_pos_of_mem_Icc hab hε hx).ne'
    obtain ⟨hF_int, -, hfub⟩ := integral_window_mul_swap (a := a) (b := b) (ε := ε) (B := ε⁻¹)
      (w := fun x ↦ (volume.real (nonlocalWindow a b ε x))⁻¹) (q := fun t ↦ |g t|)
      (inv_nonneg.mpr hε.le) hvol_cont (fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg)
      (fun x hx ↦ inv_anti₀ hε (eps_le_volume_real_nonlocalWindow hε h2ε hx)) hg.norm
      (fun _ ↦ abs_nonneg _)
    have hF_bound : ∀ t ∈ Ioo a b, ‖F ε t‖ ≤ 2 * |g t| := fun t _ ↦ by
      dsimp [F]
      have hnn : 0 ≤ ∫ x in nonlocalWindow a b ε t, (volume.real (nonlocalWindow a b ε x))⁻¹ :=
        setIntegral_nonneg (measurableSet_nonlocalWindow a b ε t)
          fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg
      rw [abs_of_nonneg (mul_nonneg hnn (abs_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hw_fin : volume (nonlocalWindow a b ε t) ≠ ⊤ :=
        measure_ne_top_of_subset (nonlocalWindow_subset_Ioo a b ε t)
          (by simp [Real.volume_Ioo] : volume (Ioo a b) < ⊤).ne
      have hmono := setIntegral_mono_on
        ((hvol_cont.integrableOn_compact isCompact_Icc).mono_set
          ((nonlocalWindow_subset_Ioo a b ε t).trans Ioo_subset_Icc_self))
        (integrableOn_const hw_fin) (measurableSet_nonlocalWindow a b ε t) fun x hx ↦
          inv_anti₀ hε (eps_le_volume_real_nonlocalWindow hε h2ε
            (nonlocalWindow_subset_Ioo a b ε t hx))
      rw [setIntegral_const, smul_eq_mul] at hmono
      have hw_vol : volume.real (nonlocalWindow a b ε t) ≤ 2 * ε := by
        have h1 := measureReal_mono (nonlocalWindow_def a b ε t ▸ inter_subset_left)
          (by simp [Real.volume_Ioo] : volume (Ioo (t - ε) (t + ε)) < ⊤).ne
        rwa [Real.volume_real_Ioo_of_le (by linarith), show t + ε - (t - ε) = 2 * ε by ring] at h1
      exact hmono.trans ((mul_le_mul_of_nonneg_right hw_vol (inv_nonneg.mpr hε.le)).trans_eq
        (mul_inv_cancel_right₀ hε.ne' 2))
    have hF_inner : ∀ t ∈ Ioo (a + 2 * ε) (b - 2 * ε), F ε t = |g t| := fun t ht ↦ by
      dsimp [F]
      rw [nonlocalWindow_of_sub_Ioo (Ioo_subset_Ioo (by linarith [ht.1]) (by linarith [ht.2]))]
      have hconst : ∀ x ∈ Ioo (t - ε) (t + ε),
          (volume.real (nonlocalWindow a b ε x))⁻¹ = (2 * ε)⁻¹ := fun x hx ↦ by
        rw [nonlocalWindow_of_sub_Ioo
          (Ioo_subset_Ioo (by linarith [ht.1, hx.1]) (by linarith [ht.2, hx.2])),
          Real.volume_real_Ioo_of_le (by linarith)]; ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith), show t + ε - (t - ε) = 2 * ε by ring,
        mul_inv_cancel₀ (by linarith), one_mul]
    exact ⟨hF_int, hfub, hF_bound, hF_inner⟩
  have hlim_F : Tendsto (fun ε ↦ ∫ t, F ε t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, |g t| ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ 2 * |g t|) ?_ ?_
      (hg.norm.const_mul 2) ?_
    · filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε; exact (hprops ε hε).1.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
      exact (ae_restrict_mem measurableSet_Ioo).mono (hprops ε hε).2.2.1
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
      let δ : ℝ := min ((b - a) / 2) (min ((t - a) / 2) ((b - t) / 2))
      have hδ : 0 < δ :=
        lt_min hhalf (lt_min (half_pos (sub_pos.mpr ht.1)) (half_pos (sub_pos.mpr ht.2)))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε0, hε_lt⟩
      exact ((hprops ε ⟨hε0, lt_of_lt_of_le hε_lt (min_le_left _ _)⟩).2.2.2 t
        ⟨by linarith [lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))],
          by linarith [lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))]⟩).symm
  refine hlim_F.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε; exact ((hprops ε hε).2.1).symm

/-! ### 5. Concrete evaluation and non-vacuity checks -/

example : (1 / 2 : ℝ) * nonlocalAvg 0 4 (1 / 2) (fun _ ↦ 3) 2 = 3 / 2 := by
  rw [nonlocalAvg_of_mem_Ioo_inner (by norm_num) ⟨by norm_num, by norm_num⟩]
  norm_num [setIntegral_const, Real.volume_real_Ioo_of_le]

example : (1 : ℝ) ∈ gridPts 0 4 (1 / 2) 0 ∧ (2 : ℝ) ∈ gridPts 0 4 (1 / 2) 0 := by
  refine ⟨?_, ?_⟩ <;> rw [mem_gridPts_iff]
  · exact ⟨by norm_num, ⟨by norm_num, by norm_num⟩, 1, by norm_num⟩
  · exact ⟨by norm_num, ⟨by norm_num, by norm_num⟩, 2, by norm_num⟩

end Papers.arxiv_2106_06470
