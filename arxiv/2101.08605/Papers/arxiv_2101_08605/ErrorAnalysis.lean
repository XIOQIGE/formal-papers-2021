module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Trillet, Pierre Duysinx, Eduardo
   Fernández, "Analytical relationships for imposing minimum length scale in the robust Topology
   Optimization formulation", arXiv:2101.08605, https://arxiv.org/abs/2101.08605. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2101_08605.ThreeFieldScheme

/-!
# Sources of Error in the Analytical Minimum Length Scale Method

Formalizes Section 5 (`sec:5`) of Denis Trillet, Pierre Duysinx, and Eduardo Fernández,
*Note on the minimum length scale and its defining parameters* (`arXiv:2101.08605`), analyzing
the three discrepancies between the continuous sharp-Heaviside analytical model and discrete
numerical topology optimization:

1. **Discretization rounding error** (`Sec:rounding_error`): a finite-element radius rounding
   error `|r_meas - r_anal| ≤ δr` induces a normalized diameter offset bounded by
   `2 * δr / r_fil`, which decreases monotonically under mesh refinement (`r₁ ≤ r₂`).
2. **Smoothed Heaviside cut-off threshold shift** (Eqs. 17–20, `Eq:Heaviside_varepsilon`–
   `Eq:Heaviside_varepsilon_3`): post-processing a projected density `smoothedHeaviside β η t`
   at cut-off `ε ∈ (0, 1)` is equivalent to thresholding the filtered field at the shifted
   threshold `exactCutoffThreshold β η ε`, which converges to `η` as `β → +∞` and matches the
   large-`β` approximation `approxCutoffThreshold β η ε = η + (1 / β) * Real.artanh (2 * ε - 1)`.
3. **Non-infinitesimal eroded feature size** (`Sec:Infinitesimal_Size`): requiring a finite
   eroded solid radius `r_min.Solid^ero = α * r_fil` (`0 ≤ α < 1`) increases the normalized
   initial solid strip half-width `nonInfinitesimalPulseRatio η_ero α = h_α / (2 * r_fil)`
   above its infinitesimal (`α = 0`) value `1 - √(1 - η_ero)`.

## Main declarations

- `normalizedDiameterError_le`, `normalizedDiameterError_anti_rfil`: discretization rounding
  error bound and mesh-refinement monotonicity (`Sec:rounding_error`).
- `cutoffPostProcess`: binary post-processing map at cut-off `ε` (Eq. 17).
- `exactCutoffThreshold`, `smoothedHeaviside_exactCutoffThreshold`,
  `cutoffPostProcess_smoothedHeaviside_iff`: exact shifted threshold inverting
  `smoothedHeaviside β η` at `ε` (corrected Eq. 18).
- `approxCutoffThreshold`, `approxCutoffThreshold_half`, `exactCutoffThreshold_half_half`:
  large-`β` shifted threshold `η + (1 / β) * Real.artanh (2 * ε - 1)` (Eq. 20) and zero-shift
  identities at `ε = 1 / 2`.
- `tendsto_approxCutoffThreshold`, `tendsto_exactCutoffThreshold`,
  `tendsto_beta_mul_sub_exactCutoffThreshold`: asymptotic behavior as `β → +∞`.
- `erodedFilteredDensity`, `nonInfinitesimalPulseRatio`,
  `erodedFilteredDensity_nonInfinitesimalPulseRatio`, `nonInfinitesimalPulseRatio_zero`,
  `nonInfinitesimalPulseRatio_ge_zero`, `nonInfinitesimalPulseRatio_gt_zero`: non-infinitesimal
  eroded pulse width ratio and comparison against the infinitesimal-erosion baseline.

## Source correspondence

- `Sec:rounding_error` (`Article.tex:603–630`): `normalizedDiameterError_le`,
  `normalizedDiameterError_anti_rfil`.
- Eq. (17) (`Article.tex:636–644`): `cutoffPostProcess`.
- `Eq:Heaviside_varepsilon` (`Article.tex:660`): `exactCutoffThreshold`,
  `smoothedHeaviside_exactCutoffThreshold`, `cutoffPostProcess_smoothedHeaviside_iff`.
- `Eq:Heaviside_varepsilon_2`–`Eq:Heaviside_varepsilon_3` (`Article.tex:668–683`):
  `approxCutoffThreshold`, `approxCutoffThreshold_half`, `tendsto_approxCutoffThreshold`,
  `tendsto_exactCutoffThreshold`, `tendsto_beta_mul_sub_exactCutoffThreshold`.
- `Sec:Infinitesimal_Size` (`Article.tex:715–738`): `erodedFilteredDensity`,
  `nonInfinitesimalPulseRatio`, `erodedFilteredDensity_nonInfinitesimalPulseRatio`,
  `nonInfinitesimalPulseRatio_zero`, `nonInfinitesimalPulseRatio_ge_zero`,
  `nonInfinitesimalPulseRatio_gt_zero`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2101_08605

noncomputable section

/-! ### Section 5.1: Discretization rounding error -/

/-- When a measured discrete radius `r_meas` deviates from the analytical radius `r_anal` by
at most `δr` on a mesh with filter radius `r_fil > 0`, the normalized diameter `2 * r / r_fil`
differs from its analytical value by at most `2 * δr / r_fil`. -/
theorem normalizedDiameterError_le {r_meas r_anal r_fil δr : ℝ}
    (hr_fil : 0 < r_fil) (hδ : |r_meas - r_anal| ≤ δr) :
    |2 * r_meas / r_fil - 2 * r_anal / r_fil| ≤ 2 * δr / r_fil := by
  have hdiff : 2 * r_meas / r_fil - 2 * r_anal / r_fil =
      (2 / r_fil) * (r_meas - r_anal) := by
    ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos zero_lt_two hr_fil)]
  calc
    (2 / r_fil) * |r_meas - r_anal| ≤ (2 / r_fil) * δr :=
      mul_le_mul_of_nonneg_left hδ (div_nonneg zero_le_two hr_fil.le)
    _ = 2 * δr / r_fil := by ring

/-- Mesh refinement (`0 < r₁ ≤ r₂`, increasing the number of elements per filter radius)
reduces the normalized diameter rounding error `2 * δr / r_fil` for any `δr ≥ 0`. -/
theorem normalizedDiameterError_anti_rfil {δr r₁ r₂ : ℝ}
    (hδ : 0 ≤ δr) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    2 * δr / r₂ ≤ 2 * δr / r₁ :=
  div_le_div_of_nonneg_left (mul_nonneg zero_le_two hδ) hr₁ hr

/-! ### Section 5.2: Smoothed Heaviside cut-off threshold shift -/

/-- Binary post-processing projection with cut-off threshold `ε`, returning `1` when the
projected density satisfies `ε ≤ t` and `0` otherwise. -/
@[expose]
def cutoffPostProcess (ε t : ℝ) : ℝ :=
  if ε ≤ t then 1 else 0

lemma cutoffPostProcess_def (ε t : ℝ) :
    cutoffPostProcess ε t = if ε ≤ t then 1 else 0 :=
  rfl

@[simp]
lemma cutoffPostProcess_of_le {ε t : ℝ} (h : ε ≤ t) :
    cutoffPostProcess ε t = 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

@[simp]
lemma cutoffPostProcess_of_lt {ε t : ℝ} (h : t < ε) :
    cutoffPostProcess ε t = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr h hle).elim

@[simp]
lemma cutoffPostProcess_eq_one_iff {ε t : ℝ} :
    cutoffPostProcess ε t = 1 ↔ ε ≤ t := by
  rw [cutoffPostProcess_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

private lemma tanh_mem_Ioo (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Set.mem_Ioo, Real.tanh_eq]
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hn : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 0 < Real.exp x + Real.exp (-x) := add_pos hp hn
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    linarith
  · rw [div_lt_one hden]
    linarith

private lemma tanh_pos_of_pos' {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  exact div_pos (sub_pos.mpr hlt) (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))

/-- Exact shifted projection threshold `η_ε` for which a sharp Heaviside projection at `η_ε`
yields the same solid/void transition level as `smoothedHeaviside β η` post-processed at
cut-off `ε`. -/
@[expose]
def exactCutoffThreshold (β η ε : ℝ) : ℝ :=
  η + (1 / β) *
    Real.artanh (ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η))

lemma exactCutoffThreshold_def (β η ε : ℝ) :
    exactCutoffThreshold β η ε =
      η + (1 / β) *
        Real.artanh (ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η)) :=
  rfl

/-- For `β > 0`, `η ∈ (0, 1)`, and `ε ∈ (0, 1)`, the argument of `Real.artanh` in
`exactCutoffThreshold β η ε` lies strictly in `(-1, 1)`. -/
theorem exactCutoffThreshold_arg_mem_Ioo {β η ε : ℝ}
    (hβ : 0 < β) (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η) ∈
      Set.Ioo (-1 : ℝ) 1 := by
  have ha0 : 0 < Real.tanh (β * η) := tanh_pos_of_pos' (mul_pos hβ hη0)
  have ha1 : Real.tanh (β * η) < 1 := (tanh_mem_Ioo (β * η)).2
  have hb0 : 0 < Real.tanh (β * (1 - η)) := tanh_pos_of_pos' (mul_pos hβ (sub_pos.mpr hη1))
  have hb1 : Real.tanh (β * (1 - η)) < 1 := (tanh_mem_Ioo (β * (1 - η))).2
  rw [Set.mem_Ioo]
  constructor
  · have h1 : 0 < ε * Real.tanh (β * (1 - η)) := mul_pos hε0 hb0
    have h2 : (1 - ε) * Real.tanh (β * η) < 1 * 1 :=
      mul_lt_mul'' (by linarith) ha1 (by linarith) ha0.le
    linarith
  · have h1 : ε * Real.tanh (β * (1 - η)) < 1 * 1 :=
      mul_lt_mul'' hε1 hb1 hε0.le hb0.le
    have h2 : 0 < (1 - ε) * Real.tanh (β * η) := mul_pos (by linarith) ha0
    linarith

/-- Evaluating `smoothedHeaviside β η` at `exactCutoffThreshold β η ε` recovers the cut-off
value `ε`. -/
theorem smoothedHeaviside_exactCutoffThreshold {β η ε : ℝ}
    (hβ : 0 < β) (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    smoothedHeaviside β η (exactCutoffThreshold β η ε) = ε := by
  have hmem := exactCutoffThreshold_arg_mem_Ioo hβ hη0 hη1 hε0 hε1
  have hden : Real.tanh (β * η) + Real.tanh (β * (1 - η)) ≠ 0 :=
    (smoothedHeaviside_denom_pos hβ hη0 hη1).ne'
  rw [smoothedHeaviside_def, exactCutoffThreshold_def]
  have harg : β * (η + (1 / β) *
      Real.artanh (ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η)) - η) =
      Real.artanh (ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η)) := by
    field_simp [hβ.ne']
    ring
  rw [harg, Real.tanh_artanh hmem]
  have hnum : Real.tanh (β * η) +
      (ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η)) =
      ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) := by
    ring
  rw [hnum, mul_div_cancel_right₀ ε hden]

/-- Post-processing `smoothedHeaviside β η t` at cut-off `ε` yields `1` if and only if the
filtered density `t` meets or exceeds `exactCutoffThreshold β η ε`. -/
theorem cutoffPostProcess_smoothedHeaviside_iff {β η ε t : ℝ}
    (hβ : 0 < β) (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    cutoffPostProcess ε (smoothedHeaviside β η t) = 1 ↔ exactCutoffThreshold β η ε ≤ t := by
  rw [cutoffPostProcess_eq_one_iff]
  conv_lhs => rw [← smoothedHeaviside_exactCutoffThreshold hβ hη0 hη1 hε0 hε1]
  exact (smoothedHeaviside_strictMono hβ hη0 hη1).le_iff_le

/-- Large-`β` analytical approximation `η + (1 / β) * Real.artanh (2 * ε - 1)` to the shifted
cut-off threshold. -/
@[expose]
def approxCutoffThreshold (β η ε : ℝ) : ℝ :=
  η + (1 / β) * Real.artanh (2 * ε - 1)

lemma approxCutoffThreshold_def (β η ε : ℝ) :
    approxCutoffThreshold β η ε = η + (1 / β) * Real.artanh (2 * ε - 1) :=
  rfl

/-- At the midpoint cut-off `ε = 1 / 2`, the large-`β` threshold shift vanishes identically
for all `β` and `η`. -/
theorem approxCutoffThreshold_half (β η : ℝ) :
    approxCutoffThreshold β η (1 / 2) = η := by
  rw [approxCutoffThreshold_def]
  have h : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  rw [h, Real.artanh_zero, mul_zero, add_zero]

/-- At `η = 1 / 2` and `ε = 1 / 2`, the exact cut-off threshold shift also vanishes
identically for all `β`. -/
theorem exactCutoffThreshold_half_half (β : ℝ) :
    exactCutoffThreshold β (1 / 2) (1 / 2) = 1 / 2 := by
  rw [exactCutoffThreshold_def]
  have h : (1 / 2 : ℝ) * (Real.tanh (β * (1 / 2)) + Real.tanh (β * (1 - 1 / 2))) -
      Real.tanh (β * (1 / 2)) = 0 := by
    ring_nf
  rw [h, Real.artanh_zero, mul_zero, add_zero]

private lemma tendsto_tanh_atTop' : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun x ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    ext x
    rw [Real.tanh_eq]
    have h1 : Real.exp x - Real.exp (-x) = Real.exp x * (1 - Real.exp (-2 * x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    have h2 : Real.exp x + Real.exp (-x) = Real.exp x * (1 + Real.exp (-2 * x)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      ring_nf
    rw [h1, h2, mul_div_mul_left _ _ (Real.exp_ne_zero x)]
  rw [heq]
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hdiv : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hlim).div (tendsto_const_nhds.add hlim) (by norm_num)
  simpa using hdiv

private lemma continuousAt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ContinuousAt Real.artanh x := by
  have hcont : ContinuousOn Real.artanh (Set.Ioo (-1 : ℝ) 1) := by
    have hcongr : Set.EqOn Real.artanh
        (fun y ↦ 1 / 2 * Real.log ((1 + y) / (1 - y))) (Set.Ioo (-1 : ℝ) 1) :=
      fun y hy ↦ Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hy)
    refine ContinuousOn.congr ?_ hcongr
    refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
    · refine (continuousOn_const.add continuousOn_id).div
        (continuousOn_const.sub continuousOn_id) ?_
      intro y hy
      linarith [hy.2]
    · intro y hy
      have hy1 : 0 < 1 + y := by linarith [hy.1]
      have hy2 : 0 < 1 - y := by linarith [hy.2]
      exact (div_pos hy1 hy2).ne'
  exact hcont.continuousAt (Ioo_mem_nhds hx.1 hx.2)

/-- As `β → +∞`, `approxCutoffThreshold β η ε` converges to the unshifted threshold `η`. -/
theorem tendsto_approxCutoffThreshold (η ε : ℝ) :
    Tendsto (fun β ↦ approxCutoffThreshold β η ε) atTop (𝓝 η) := by
  have hlim : Tendsto (fun β : ℝ ↦ η + (1 / β) * Real.artanh (2 * ε - 1))
      atTop (𝓝 (η + 0 * Real.artanh (2 * ε - 1))) :=
    tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.congr fun β ↦ (one_div β).symm).mul_const _)
  simpa [approxCutoffThreshold_def] using hlim

/-- As `β → +∞`, the rescaled threshold shift `β * (exactCutoffThreshold β η ε - η)`
converges to `Real.artanh (2 * ε - 1)`. -/
theorem tendsto_beta_mul_sub_exactCutoffThreshold {η ε : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun β ↦ β * (exactCutoffThreshold β η ε - η))
      atTop (𝓝 (Real.artanh (2 * ε - 1))) := by
  have h1 : Tendsto (fun β ↦ Real.tanh (β * η)) atTop (𝓝 1) :=
    tendsto_tanh_atTop'.comp (tendsto_id.atTop_mul_const hη0)
  have h2 : Tendsto (fun β ↦ Real.tanh (β * (1 - η))) atTop (𝓝 1) :=
    tendsto_tanh_atTop'.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hη1))
  have harg : Tendsto
      (fun β ↦ ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η))
      atTop (𝓝 (2 * ε - 1)) := by
    have hlim := ((tendsto_const_nhds (x := ε)).mul (h1.add h2)).sub h1
    have hval : ε * (1 + 1) - 1 = 2 * ε - 1 := by ring
    rwa [hval] at hlim
  have hmem : (2 * ε - 1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo]
    constructor <;> linarith
  have hart : Tendsto
      (fun β ↦ Real.artanh
        (ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η)))
      atTop (𝓝 (Real.artanh (2 * ε - 1))) :=
    (continuousAt_artanh_of_mem_Ioo hmem).tendsto.comp harg
  refine hart.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [exactCutoffThreshold_def]
  field_simp [hβ.ne']
  ring

/-- As `β → +∞`, `exactCutoffThreshold β η ε` converges to the unshifted threshold `η`. -/
theorem tendsto_exactCutoffThreshold {η ε : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun β ↦ exactCutoffThreshold β η ε) atTop (𝓝 η) := by
  have h1 : Tendsto (fun β ↦ Real.tanh (β * η)) atTop (𝓝 1) :=
    tendsto_tanh_atTop'.comp (tendsto_id.atTop_mul_const hη0)
  have h2 : Tendsto (fun β ↦ Real.tanh (β * (1 - η))) atTop (𝓝 1) :=
    tendsto_tanh_atTop'.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hη1))
  have harg : Tendsto
      (fun β ↦ ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η))
      atTop (𝓝 (2 * ε - 1)) := by
    have hlim := ((tendsto_const_nhds (x := ε)).mul (h1.add h2)).sub h1
    have hval : ε * (1 + 1) - 1 = 2 * ε - 1 := by ring
    rwa [hval] at hlim
  have hmem : (2 * ε - 1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo]
    constructor <;> linarith
  have hart : Tendsto
      (fun β ↦ Real.artanh
        (ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η)))
      atTop (𝓝 (Real.artanh (2 * ε - 1))) :=
    (continuousAt_artanh_of_mem_Ioo hmem).tendsto.comp harg
  have hinv : Tendsto (fun β : ℝ ↦ 1 / β) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.congr fun β ↦ (one_div β).symm
  have hprod : Tendsto
      (fun β ↦ η + (1 / β) * Real.artanh
        (ε * (Real.tanh (β * η) + Real.tanh (β * (1 - η))) - Real.tanh (β * η)))
      atTop (𝓝 (η + 0 * Real.artanh (2 * ε - 1))) :=
    tendsto_const_nhds.add (hinv.mul hart)
  simpa [exactCutoffThreshold_def] using hprod

/-! ### Section 5.3: Non-infinitesimal eroded feature size -/

/-- One-dimensional cone-filtered density at the eroded boundary `x_ero = α * r_fil` for a
solid strip of normalized half-width `s = h / (2 * r_fil)` with `0 ≤ α ≤ s ≤ 1`. -/
@[expose]
def erodedFilteredDensity (s α : ℝ) : ℝ :=
  if s + α ≤ 1 then 2 * s - s ^ 2 - α ^ 2 else 1 - (1 - (s - α)) ^ 2 / 2

lemma erodedFilteredDensity_def (s α : ℝ) :
    erodedFilteredDensity s α =
      if s + α ≤ 1 then 2 * s - s ^ 2 - α ^ 2 else 1 - (1 - (s - α)) ^ 2 / 2 :=
  rfl

/-- Normalized initial solid pulse half-width `s = h_α / (2 * r_fil)` required to achieve an
eroded solid member radius `r_min.Solid^ero = α * r_fil` at erosion threshold `η_ero`. -/
@[expose]
def nonInfinitesimalPulseRatio (η_ero α : ℝ) : ℝ :=
  if η_ero ≤ 1 - 2 * α ^ 2 then
    1 - Real.sqrt (1 - η_ero - α ^ 2)
  else
    1 + α - Real.sqrt (2 * (1 - η_ero))

lemma nonInfinitesimalPulseRatio_def (η_ero α : ℝ) :
    nonInfinitesimalPulseRatio η_ero α =
      if η_ero ≤ 1 - 2 * α ^ 2 then
        1 - Real.sqrt (1 - η_ero - α ^ 2)
      else
        1 + α - Real.sqrt (2 * (1 - η_ero)) :=
  rfl

/-- At `α = 0` (the infinitesimal eroded-size limit), `nonInfinitesimalPulseRatio η_ero 0`
recovers `1 - √(1 - η_ero)` whenever `η_ero ≤ 1`. -/
@[simp]
theorem nonInfinitesimalPulseRatio_zero {η_ero : ℝ} (hη : η_ero ≤ 1) :
    nonInfinitesimalPulseRatio η_ero 0 = 1 - Real.sqrt (1 - η_ero) := by
  rw [nonInfinitesimalPulseRatio_def]
  have hcond : η_ero ≤ 1 - 2 * (0 : ℝ) ^ 2 := by linarith
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim]
  ring_nf

/-- For `0 ≤ α < 1` and `2 * α - α ^ 2 ≤ η_ero ≤ 1 - α ^ 2 / 2`,
`nonInfinitesimalPulseRatio η_ero α` satisfies `α ≤ s ≤ 1` (with `α < s` whenever
`2 * α * (1 - α) < η_ero`) and solves `erodedFilteredDensity s α = η_ero`. -/
theorem erodedFilteredDensity_nonInfinitesimalPulseRatio {η_ero α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hlow : 2 * α - α ^ 2 ≤ η_ero) (hhigh : η_ero ≤ 1 - α ^ 2 / 2) :
    let s := nonInfinitesimalPulseRatio η_ero α
    α ≤ s ∧ s ≤ 1 ∧ erodedFilteredDensity s α = η_ero := by
  intro s
  dsimp only [s]
  rw [nonInfinitesimalPulseRatio_def]
  split_ifs with hcase
  · have hnonneg : 0 ≤ 1 - η_ero - α ^ 2 := by linarith [sq_nonneg α]
    have hα_le : α ≤ Real.sqrt (1 - η_ero - α ^ 2) := by
      calc
        α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα0).symm
        _ ≤ Real.sqrt (1 - η_ero - α ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hle_one_sub : Real.sqrt (1 - η_ero - α ^ 2) ≤ 1 - α := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      calc
        Real.sqrt (1 - η_ero - α ^ 2) ≤ Real.sqrt ((1 - α) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 - α := Real.sqrt_sq h1α.le
    have hs_sum : 1 - Real.sqrt (1 - η_ero - α ^ 2) + α ≤ 1 := by linarith
    refine ⟨by linarith, by linarith [Real.sqrt_nonneg (1 - η_ero - α ^ 2)], ?_⟩
    rw [erodedFilteredDensity_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hs_sum).elim]
    have hsq : Real.sqrt (1 - η_ero - α ^ 2) ^ 2 = 1 - η_ero - α ^ 2 := Real.sq_sqrt hnonneg
    calc
      2 * (1 - Real.sqrt (1 - η_ero - α ^ 2)) - (1 - Real.sqrt (1 - η_ero - α ^ 2)) ^ 2 - α ^ 2
          = 1 - Real.sqrt (1 - η_ero - α ^ 2) ^ 2 - α ^ 2 := by ring
      _ = 1 - (1 - η_ero - α ^ 2) - α ^ 2 := by rw [hsq]
      _ = η_ero := by ring
  · push Not at hcase
    have hnonneg : 0 ≤ 2 * (1 - η_ero) := by linarith [sq_nonneg α]
    have hα_le : α ≤ Real.sqrt (2 * (1 - η_ero)) := by
      calc
        α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα0).symm
        _ ≤ Real.sqrt (2 * (1 - η_ero)) := Real.sqrt_le_sqrt (by linarith)
    have hlt_twoα : Real.sqrt (2 * (1 - η_ero)) < 2 * α := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * α by linarith)]
      refine Real.sqrt_lt_sqrt hnonneg ?_
      linarith
    have hhalf : 1 / 2 < η_ero := by
      rcases lt_or_ge α (1 / 2) with hα_half | hα_half
      · nlinarith
      · nlinarith
    have hlt_one : Real.sqrt (2 * (1 - η_ero)) < 1 := by
      calc
        Real.sqrt (2 * (1 - η_ero)) < Real.sqrt 1 := Real.sqrt_lt_sqrt hnonneg (by linarith)
        _ = 1 := Real.sqrt_one
    have hs_sum : ¬ (1 + α - Real.sqrt (2 * (1 - η_ero)) + α ≤ 1) := by linarith
    refine ⟨by linarith, by linarith, ?_⟩
    rw [erodedFilteredDensity_def, ite_eq_right_iff.mpr fun hle ↦ (hs_sum hle).elim]
    have hsq : Real.sqrt (2 * (1 - η_ero)) ^ 2 = 2 * (1 - η_ero) := Real.sq_sqrt hnonneg
    calc
      1 - (1 - (1 + α - Real.sqrt (2 * (1 - η_ero)) - α)) ^ 2 / 2
          = 1 - Real.sqrt (2 * (1 - η_ero)) ^ 2 / 2 := by ring
      _ = 1 - (2 * (1 - η_ero)) / 2 := by rw [hsq]
      _ = η_ero := by ring

/-- A non-infinitesimal eroded solid member (`0 < α`) strictly increases the normalized initial
pulse width `nonInfinitesimalPulseRatio η_ero α` relative to the infinitesimal baseline
`α = 0` for any `η_ero < 1`. -/
theorem nonInfinitesimalPulseRatio_gt_zero {η_ero α : ℝ} (hη : η_ero < 1) (hα : 0 < α) :
    nonInfinitesimalPulseRatio η_ero 0 < nonInfinitesimalPulseRatio η_ero α := by
  rw [nonInfinitesimalPulseRatio_zero hη.le, nonInfinitesimalPulseRatio_def]
  split_ifs with hcase
  · have hnonneg : 0 ≤ 1 - η_ero - α ^ 2 := by linarith [sq_nonneg α]
    have hlt : Real.sqrt (1 - η_ero - α ^ 2) < Real.sqrt (1 - η_ero) :=
      Real.sqrt_lt_sqrt hnonneg (by nlinarith)
    linarith
  · push Not at hcase
    have hy : 0 < 1 - η_ero := sub_pos.mpr hη
    have h2y : Real.sqrt (2 * (1 - η_ero)) < 2 * α := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * α by linarith)]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hy_lt : Real.sqrt (2 * (1 - η_ero)) < 2 * Real.sqrt (1 - η_ero) := by
      have h2 : 2 * Real.sqrt (1 - η_ero) = Real.sqrt (4 * (1 - η_ero)) := by
        rw [show (4 : ℝ) * (1 - η_ero) = 2 ^ 2 * (1 - η_ero) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h2]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    linarith

/-- Non-strict comparison: for any `η_ero < 1` and `0 ≤ α`, the non-infinitesimal eroded
pulse width ratio is at least the infinitesimal baseline `nonInfinitesimalPulseRatio η_ero 0`. -/
theorem nonInfinitesimalPulseRatio_ge_zero {η_ero α : ℝ} (hη : η_ero < 1) (hα : 0 ≤ α) :
    nonInfinitesimalPulseRatio η_ero 0 ≤ nonInfinitesimalPulseRatio η_ero α := by
  rcases eq_or_lt_of_le hα with rfl | hαpos
  · exact le_rfl
  · exact (nonInfinitesimalPulseRatio_gt_zero hη hαpos).le

end

end Papers.arxiv_2101_08605
