module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Some
   geometric properties of nonparametric $\mu$-surfaces in $\mathbb{R}^3$", arXiv:2102.08714,
   https://arxiv.org/abs/2102.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_08714.EnergyDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model Energy Densities: Minimal Surfaces and `μ`-Elliptic Integrands

Formalizes the three model families of admissible energy densities from Bildhauer and Fuchs
(`arXiv:2102.08714`, Section 1, Examples `\ref{ex example 1}`, `\ref{ex example 2}`, and
`\ref{ex example 3}`), proving that each belongs to `MuEnergyDensity` for `μ > 2` and
establishing their explicit derivative, auxiliary, normalization, unit asymptotic slope, and
`μ`-decay formulas.

## Main declarations

- `gMinFun`, `gMin`: minimal surface energy density $g_{\min}(t) = \sqrt{1 + t^2}$
  (`\ref{ex example 1}`), together with `asympXi_gMin`, `sub_mul_firstDeriv_gMin`,
  `asympDefectH_gMin`, `isNormalized_gMin`, `isUnitAsympSlope_gMin`, and `hasMuDecay_gMin`.
- `gMuFun`, `gMu`: $\mu$-elliptic energy density
  $g_\mu(t) = t + \frac{1}{\mu - 2}(1 + t)^{2 - \mu}$ for $\mu > 1, \mu \neq 2$
  (`\ref{ex example 2}`), with derivative and auxiliary formulas (`deriv_gMuFun`,
  `deriv_deriv_gMuFun`, `asympXi_gMuFun`, `asympDefectH_gMuFun`, `sub_mul_firstDeriv_gMuFun`),
  the `MuEnergyDensity` instance `gMu` for $\mu > 2$, and `asympXi_gMu`, `asympDefectH_gMu`,
  `sub_mul_firstDeriv_gMu`, `isNormalized_gMu`, `isUnitAsympSlope_gMu`, `hasMuDecay_gMu`, and
  `not_integrable_mul_secondDeriv_gMu_two`.
- `gHatMuFun`, `gHatMu`: double-integral $\mu$-elliptic density
  $\hat{g}_\mu(t) = \int_0^t \int_0^s (1 + \tau^2)^{-\mu/2}\,d\tau\,ds$ (`\ref{ex example 3}`),
  explicit derivative formulas `firstDeriv_gHatMuFun` and `secondDeriv_gHatMuFun`, the
  `MuEnergyDensity` instance `gHatMu` for $\mu > 2$, and the $\mu = 3$ minimal-surface
  identifications (`gHatMu_three_eq`, `firstDeriv_gHatMu_three`, `asympXi_gHatMu_three`,
  `isUnitAsympSlope_gHatMu_three`, `not_isNormalized_gHatMu_three`, and
  `shiftNormalize_gHatMu_three_eq`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2102_08714

/-! ### Minimal surface energy density `g_{\min}(t) = √(1 + t²)` (Example `\ref{ex example 1}`) -/

/-- Minimal surface energy density `g_{\min}(t) = √(1 + t²)` (Example `\ref{ex example 1}`). -/
noncomputable def gMinFun (t : ℝ) : ℝ :=
  √(1 + t ^ 2)

/-- First derivative `g_{\min}'(t) = t / √(1 + t²)`. -/
theorem deriv_gMinFun (t : ℝ) : deriv gMinFun t = t / √(1 + t ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hd : HasDerivAt (fun s : ℝ ↦ √(1 + s ^ 2))
      ((↑(2 : ℕ) * t ^ (2 - 1)) / (2 * √(1 + t ^ 2))) t :=
    ((hasDerivAt_pow 2 t).const_add 1).sqrt hpos.ne'
  rw [show gMinFun = fun s : ℝ ↦ √(1 + s ^ 2) from rfl, hd.deriv]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hpos.ne']

/-- Second derivative `g_{\min}''(t) = 1 / (√(1 + t²)) ^ 3`. -/
theorem deriv_deriv_gMinFun (t : ℝ) : deriv (deriv gMinFun) t = 1 / √(1 + t ^ 2) ^ 3 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  have hd1 : HasDerivAt (fun s : ℝ ↦ √(1 + s ^ 2)) (t / √(1 + t ^ 2)) t := by
    have h := ((hasDerivAt_pow 2 t).const_add 1).sqrt hpos.ne'
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hpos.ne']
  have hd : HasDerivAt (fun s : ℝ ↦ s / √(1 + s ^ 2))
      ((1 * √(1 + t ^ 2) - t * (t / √(1 + t ^ 2))) / √(1 + t ^ 2) ^ 2) t :=
    (hasDerivAt_id' t).fun_div hd1 hsq
  have heq : deriv gMinFun = fun s : ℝ ↦ s / √(1 + s ^ 2) := funext deriv_gMinFun
  rw [heq, hd.deriv]
  field_simp [hsq]
  nlinarith [hsq2]

/-- Minimal surface energy density `g_{\min}` as a `MuEnergyDensity`
(Example `\ref{ex example 1}`). -/
noncomputable def gMin : MuEnergyDensity where
  toFun := gMinFun
  contDiffOn := by
    refine ContDiff.contDiffOn ?_
    exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity
  firstDeriv_zero := by
    have h : HasDerivWithinAt gMinFun
        ((↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1)) / (2 * √(1 + (0 : ℝ) ^ 2))) (Ici 0) 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)).hasDerivWithinAt
    rw [firstDeriv_def, h.derivWithin (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ≤ 0))]
    simp
  secondDeriv_pos {t} ht := by
    rw [secondDeriv_eq_deriv_deriv ht, deriv_deriv_gMinFun]
    positivity
  linearGrowth := by
    refine ⟨1, 1, 0, 1, zero_lt_one, zero_lt_one, le_rfl, zero_le_one, fun {t} ht ↦ ?_⟩
    have hpos : 0 < 1 + t ^ 2 := by positivity
    constructor
    · rw [sub_zero, one_mul, gMinFun, Real.le_sqrt ht hpos.le]
      linarith
    · rw [one_mul, gMinFun, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
  integrable_mul_secondDeriv := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (4 : ℝ) * (s + 1) ^ (-2 : ℝ)) (Ioi 0) :=
      (integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := 0) (m := 1) (by norm_num)
        (by norm_num)).const_mul 4
    have hcont : ContinuousOn (fun s : ℝ ↦ s * secondDeriv gMinFun s) (Ioi 0) :=
      continuousOn_id.mul ((continuousOn_secondDeriv
        ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity).contDiffOn).mono
        Ioi_subset_Ici_self)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [secondDeriv_eq_deriv_deriv hs, deriv_deriv_gMinFun, Real.norm_eq_abs]
    have hsqrt_pos : 0 < √(1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_of_pos (mul_pos hs (div_pos one_pos (pow_pos hsqrt_pos 3)))]
    have h1 : s + 1 ≤ 2 * √(1 + s ^ 2) := by
      have hpos4 : 0 < 4 * (1 + s ^ 2) := by positivity
      have : (s + 1) ^ 2 ≤ (2 * √(1 + s ^ 2)) ^ 2 := by
        calc (s + 1) ^ 2 ≤ 2 * (1 + s ^ 2) := by nlinarith [sq_nonneg (s - 1)]
          _ ≤ 4 * (1 + s ^ 2) := by linarith
          _ = (2 * √(1 + s ^ 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith [Real.sqrt_nonneg (1 + s ^ 2)]
    have hs1_pos : 0 < s + 1 := by linarith
    rw [Real.rpow_neg hs1_pos.le, Real.rpow_two, inv_eq_one_div, mul_one_div, mul_one_div,
      div_le_div_iff₀ (pow_pos hsqrt_pos 3) (sq_pos_of_pos hs1_pos)]
    have hle1 : s ≤ √(1 + s ^ 2) := (Real.le_sqrt hs.le (by positivity)).mpr (by nlinarith)
    calc s * (s + 1) ^ 2 ≤ √(1 + s ^ 2) * (s + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      _ ≤ √(1 + s ^ 2) * (2 * √(1 + s ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs1_pos.le h1 2) hsqrt_pos.le
      _ = 4 * √(1 + s ^ 2) ^ 3 := by ring

/-- Explicit formula `Ξ_{\min}(t) = 1 / √(1 + t²)` for `t ≥ 0` (Example `\ref{ex example 1}`). -/
theorem asympXi_gMin {t : ℝ} (ht : 0 ≤ t) :
    asympXi gMin t = 1 / √(1 + t ^ 2) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [asympXi_zero]
    have hcont : ContinuousWithinAt (secondDeriv gMin) (Ioi 0) 0 :=
      ((continuousOn_secondDeriv gMin.contDiffOn) 0 (le_rfl : (0 : ℝ) ≤ 0)).mono
        Ioi_subset_Ici_self
    have hlim : Tendsto (fun s : ℝ ↦ 1 / √(1 + s ^ 2) ^ 3) (𝓝[Ioi 0] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℝ ↦ 1 / √(1 + s ^ 2) ^ 3) 0 := by
        fun_prop (disch := norm_num)
      exact hc.continuousWithinAt.trans (by norm_num)
    have heq : secondDeriv gMin =ᶠ[𝓝[Ioi 0] 0] fun s : ℝ ↦ 1 / √(1 + s ^ 2) ^ 3 :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by
        rw [secondDeriv_eq_deriv_deriv hs]
        exact deriv_deriv_gMinFun s
    simpa using tendsto_nhds_unique (hcont.congr' heq) hlim
  · rw [asympXi_of_pos gMin hpos, show (gMin : ℝ → ℝ) = gMinFun from rfl, deriv_gMinFun]
    field_simp [hpos.ne']

/-- Explicit formula `g_{\min}(t) - t g_{\min}'(t) = 1 / √(1 + t²)` for `t ≥ 0`
(Example `\ref{ex example 1}`). -/
theorem sub_mul_firstDeriv_gMin {t : ℝ} (ht : 0 ≤ t) :
    gMin t - t * firstDeriv gMin t = 1 / √(1 + t ^ 2) := by
  rw [← asympXi_mul_self gMin.firstDeriv_zero ht, asympXi_gMin ht,
    show (gMin : ℝ → ℝ) = gMinFun from rfl, gMinFun]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsq]
  nlinarith [Real.sq_sqrt hpos.le]

/-- Explicit defect formula `h_{\min}(t) = 1 / (t √(1 + t²) + (1 + t²))` for `t ≥ 0`
(Example `\ref{ex example 1}`). -/
theorem asympDefectH_gMin {t : ℝ} (ht : 0 ≤ t) :
    gMin.asympDefectH t = 1 / (t * √(1 + t ^ 2) + (1 + t ^ 2)) := by
  rw [MuEnergyDensity.asympDefectH_def, ← asympXi_mul_self gMin.firstDeriv_zero ht, asympXi_gMin ht]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hden : t * √(1 + t ^ 2) + (1 + t ^ 2) ≠ 0 := by positivity
  field_simp [hsq, hden]
  have hsq2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  nlinarith [sq_nonneg t, sq_nonneg (√(1 + t ^ 2))]

/-- `gMin` satisfies `\eqref{main 5}` (`IsNormalized`). -/
theorem isNormalized_gMin : gMin.IsNormalized := by
  rw [MuEnergyDensity.isNormalized_def]
  have hlim : Tendsto (fun t : ℝ ↦ 1 / √(1 + t ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [one_div]
    exact inv_anti₀ ht ((Real.le_sqrt ht.le (by positivity)).mpr (by nlinarith))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (sub_mul_firstDeriv_gMin ht).symm

/-- `gMin` has unit asymptotic slope `lim_{t → ∞} g_{\min}'(t) = 1`. -/
theorem isUnitAsympSlope_gMin : gMin.IsUnitAsympSlope := by
  rw [MuEnergyDensity.isUnitAsympSlope_def]
  have hlim : Tendsto (fun t : ℝ ↦ t / √(1 + t ^ 2)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun t : ℝ ↦ 1 - (1 / √(1 + t ^ 2)) ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ 1 / √(1 + t ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ tendsto_inv_atTop_zero
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [one_div]
        exact inv_anti₀ ht ((Real.le_sqrt ht.le (by positivity)).mpr (by nlinarith))
      simpa using tendsto_const_nhds.sub (h0.pow 2)
    have hsqrt := hsq.sqrt
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hnn : 0 ≤ 1 - (1 / √(1 + t ^ 2)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le, one_sub_div hpos.ne']
      ring_nf
      positivity
    refine (Real.sqrt_eq_iff_mul_self_eq hnn
      (div_nonneg ht.le (Real.sqrt_nonneg _))).mpr ?_
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le, one_sub_div hpos.ne']
    field_simp [hpos.ne']
    rw [Real.sq_sqrt hpos.le]
    ring
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [firstDeriv_eq_deriv ht]
  exact (deriv_gMinFun t).symm

/-- `gMin` satisfies the `μ`-decay hypothesis `\eqref{cor 9}` with `μ = 3`. -/
theorem hasMuDecay_gMin : gMin.HasMuDecay 3 := by
  refine ⟨by norm_num, 1, 1, zero_lt_one, zero_lt_one, fun {t} ht ↦ ?_⟩
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : t ≤ √(1 + t ^ 2) := (Real.le_sqrt ht.le hpos.le).mpr (by nlinarith)
  have hexp1 : (2 : ℝ) - 3 = -1 := by norm_num
  have hexp2 : (1 : ℝ) - 3 = -2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_mul_firstDeriv_gMin ht.le,
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hpos)), hexp1, one_mul,
      Real.rpow_neg_one, one_div]
    exact inv_anti₀ ht hsqrt
  · exact (gMin.asympDefectH_bounds isUnitAsympSlope_gMin ht.le).1.le
  · rw [show 1 - firstDeriv gMin t = gMin.asympDefectH t from rfl, asympDefectH_gMin ht.le,
      hexp2, one_mul, Real.rpow_neg ht.le, Real.rpow_two, one_div]
    refine inv_anti₀ (sq_pos_of_pos ht) ?_
    nlinarith [sq_nonneg t]

/-! ### `μ`-elliptic energy density `g_μ(t) = t + (1 / (μ - 2))(1 + t)^(2 - μ)`
(`\ref{ex example 2}`) -/

/-- `μ`-elliptic energy density `g_μ(t) = t + (1 / (μ - 2)) (1 + t)^(2 - μ)` for `μ > 1`, `μ ≠ 2`
(Example `\ref{ex example 2}`). -/
noncomputable def gMuFun (μ t : ℝ) : ℝ :=
  t + (1 / (μ - 2)) * (1 + t) ^ (2 - μ)

/-- First derivative `g_μ'(t) = 1 - (1 + t)^(1 - μ)` for `t > 0` and `μ ≠ 2`
(Example `\ref{ex example 2}` takes `μ > 1, μ ≠ 2`). -/
theorem deriv_gMuFun {μ : ℝ} (hμ2 : μ ≠ 2) {t : ℝ} (ht : 0 < t) :
    deriv (gMuFun μ) t = 1 - (1 + t) ^ (1 - μ) := by
  have h1t : 0 < 1 + t := by linarith
  have hne : μ - 2 ≠ 0 := sub_ne_zero.mpr hμ2
  have hd := (hasDerivAt_id' t).add
    ((((hasDerivAt_id' t).const_add 1).rpow_const (p := 2 - μ) (Or.inl h1t.ne')).const_mul
      (1 / (μ - 2)))
  rw [show gMuFun μ = (fun x : ℝ ↦ x) + fun y : ℝ ↦ (1 / (μ - 2)) * (1 + y) ^ (2 - μ) from rfl,
    hd.deriv]
  have hexp : 2 - μ - 1 = 1 - μ := by ring
  rw [hexp]
  field_simp [hne]
  ring

/-- Second derivative `g_μ''(t) = (μ - 1) (1 + t)^(-μ)` for `t > 0` and `μ ≠ 2`
(Example `\ref{ex example 2}` takes `μ > 1, μ ≠ 2`). -/
theorem deriv_deriv_gMuFun {μ : ℝ} (hμ2 : μ ≠ 2) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (gMuFun μ)) t = (μ - 1) * (1 + t) ^ (-μ) := by
  have h1t : 0 < 1 + t := by linarith
  have heq : deriv (gMuFun μ) =ᶠ[𝓝 t] (fun _ : ℝ ↦ (1 : ℝ)) - fun y : ℝ ↦ (1 + y) ^ (1 - μ) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ deriv_gMuFun hμ2 hs
  have hd := (hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id' t).const_add 1).rpow_const (p := 1 - μ) (Or.inl h1t.ne'))
  rw [heq.deriv_eq, hd.deriv]
  have hexp : 1 - μ - 1 = -μ := by ring
  rw [hexp]
  ring

/-- `gMuFun μ` is `C²` on `[0, ∞)`. -/
theorem contDiffOn_gMuFun (μ : ℝ) : ContDiffOn ℝ 2 (gMuFun μ) (Ici 0) :=
  contDiffOn_id.add (contDiffOn_const.mul
    ((contDiffOn_const.add contDiffOn_id).rpow_const_of_ne fun t ht ↦ by
      simp only [id_eq]; linarith [mem_Ici.mp ht]))

/-- First derivative `firstDeriv (gMuFun μ) t = 1 - (1 + t)^(1 - μ)` for `t ≥ 0` and `μ ≠ 2`
(Example `\ref{ex example 2}` takes `μ > 1, μ ≠ 2`). -/
theorem firstDeriv_gMuFun {μ : ℝ} (hμ2 : μ ≠ 2) {t : ℝ} (ht : 0 ≤ t) :
    firstDeriv (gMuFun μ) t = 1 - (1 + t) ^ (1 - μ) := by
  have h1t : 0 < 1 + t := by linarith
  have hne : μ - 2 ≠ 0 := sub_ne_zero.mpr hμ2
  have hd := (hasDerivWithinAt_id t (Ici 0)).add
    (((((hasDerivWithinAt_id t (Ici 0)).const_add 1).rpow_const (p := 2 - μ)
      (Or.inl (by simp only [id_eq]; exact h1t.ne')))).const_mul (1 / (μ - 2)))
  rw [firstDeriv_def,
    show gMuFun μ = id + fun y : ℝ ↦ (1 / (μ - 2)) * (1 + id y) ^ (2 - μ) from rfl,
    hd.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hexp : 2 - μ - 1 = 1 - μ := by ring
  simp only [id_eq]
  rw [hexp]
  field_simp [hne]
  ring

/-- Explicit formula `Ξ_μ(t) = (1 - (1 + t)^(1 - μ)) / t` for `t > 0` and `μ ≠ 2`
(Example `\ref{ex example 2}` takes `μ > 1, μ ≠ 2`). -/
theorem asympXi_gMuFun {μ : ℝ} (hμ2 : μ ≠ 2) {t : ℝ} (ht : 0 < t) :
    asympXi (gMuFun μ) t = (1 - (1 + t) ^ (1 - μ)) / t := by
  rw [asympXi_of_pos (gMuFun μ) ht, deriv_gMuFun hμ2 ht]

/-- Explicit defect formula `1 - g_μ'(t) = (1 + t)^(1 - μ)` for `t ≥ 0` and `μ ≠ 2`
(Example `\ref{ex example 2}` takes `μ > 1, μ ≠ 2`). -/
theorem asympDefectH_gMuFun {μ : ℝ} (hμ2 : μ ≠ 2) {t : ℝ} (ht : 0 ≤ t) :
    1 - firstDeriv (gMuFun μ) t = (1 + t) ^ (1 - μ) := by
  rw [firstDeriv_gMuFun hμ2 ht]
  ring

/-- Explicit algebraic formula
`g_μ(t) - t g_μ'(t) = (1 + t)^(1 - μ) (((μ - 1) / (μ - 2)) t + 1 / (μ - 2))`
for all `t ≥ 0` and `μ ≠ 2` (Example `\ref{ex example 2}` takes `μ > 1, μ ≠ 2`). -/
theorem sub_mul_firstDeriv_gMuFun {μ : ℝ} (hμ2 : μ ≠ 2) {t : ℝ} (ht : 0 ≤ t) :
    gMuFun μ t - t * firstDeriv (gMuFun μ) t =
      (1 + t) ^ (1 - μ) * (((μ - 1) / (μ - 2)) * t + 1 / (μ - 2)) := by
  have hne : μ - 2 ≠ 0 := sub_ne_zero.mpr hμ2
  have h1t : 0 < 1 + t := by linarith
  have hpow2 : (1 + t) ^ (2 - μ) = (1 + t) ^ (1 - μ) * (1 + t) := by
    rw [show (2 : ℝ) - μ = (1 - μ) + 1 by ring, Real.rpow_add h1t, Real.rpow_one]
  rw [firstDeriv_gMuFun hμ2 ht, gMuFun, hpow2]
  field_simp [hne]
  ring

/-- `μ`-elliptic energy density `g_μ` as a `MuEnergyDensity` for `μ > 2`
(Example `\ref{ex example 2}`). -/
noncomputable def gMu (μ : ℝ) (hμ : 2 < μ) : MuEnergyDensity where
  toFun := gMuFun μ
  contDiffOn := contDiffOn_gMuFun μ
  firstDeriv_zero := by
    rw [firstDeriv_gMuFun hμ.ne' le_rfl]
    simp
  secondDeriv_pos {t} ht := by
    rw [secondDeriv_eq_deriv_deriv ht, deriv_deriv_gMuFun hμ.ne' ht]
    have h1t : 0 < 1 + t := by linarith
    have hμ1 : 0 < μ - 1 := by linarith
    exact mul_pos hμ1 (Real.rpow_pos_of_pos h1t _)
  linearGrowth := by
    have hμ2 : 0 < μ - 2 := by linarith
    refine ⟨1, 1, 0, 1 / (μ - 2), zero_lt_one, zero_lt_one, le_rfl, by positivity, fun {t} ht ↦ ?_⟩
    have h1t : 1 ≤ 1 + t := by linarith
    have hrpow_pos : 0 < (1 + t) ^ (2 - μ) := Real.rpow_pos_of_pos (by linarith) _
    have hrpow_le : (1 + t) ^ (2 - μ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1t (by linarith)
    simp only [sub_zero, one_mul, gMuFun]
    exact ⟨by nlinarith [div_pos one_pos hμ2], by nlinarith [div_pos one_pos hμ2]⟩
  integrable_mul_secondDeriv := by
    have hμ1 : 0 < μ - 1 := by linarith
    have hdom : IntegrableOn (fun s : ℝ ↦ (μ - 1) * (s + 1) ^ (1 - μ)) (Ioi 0) :=
      (integrableOn_add_rpow_Ioi_of_lt (a := 1 - μ) (c := 0) (m := 1) (by linarith)
        (by norm_num)).const_mul (μ - 1)
    have hcont : ContinuousOn (fun s : ℝ ↦ s * secondDeriv (gMuFun μ) s) (Ioi 0) :=
      continuousOn_id.mul
        ((continuousOn_secondDeriv (contDiffOn_gMuFun μ)).mono Ioi_subset_Ici_self)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [secondDeriv_eq_deriv_deriv hs, deriv_deriv_gMuFun hμ.ne' hs]
    have h1s : 0 < 1 + s := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hs (mul_pos hμ1 (Real.rpow_pos_of_pos h1s _)))]
    have h1s_eq : 1 + s = s + 1 := add_comm 1 s
    have hpow : (s + 1) ^ (1 - μ) = (s + 1) * (s + 1) ^ (-μ) := by
      rw [show (1 : ℝ) - μ = 1 + -μ by ring, Real.rpow_add (by linarith), Real.rpow_one]
    rw [h1s_eq, hpow]
    nlinarith [Real.rpow_pos_of_pos (show 0 < s + 1 by linarith) (-μ)]

/-- Explicit formula `Ξ_μ(t) = (1 - (1 + t)^(1 - μ)) / t` for `gMu μ hμ` at `t > 0`
(Example `\ref{ex example 2}`). -/
theorem asympXi_gMu {μ : ℝ} (hμ : 2 < μ) {t : ℝ} (ht : 0 < t) :
    asympXi (gMu μ hμ) t = (1 - (1 + t) ^ (1 - μ)) / t :=
  asympXi_gMuFun hμ.ne' ht

/-- Explicit defect formula `h_μ(t) = (1 + t)^(1 - μ)` for `gMu μ hμ` at `t ≥ 0`
(Example `\ref{ex example 2}`). -/
theorem asympDefectH_gMu {μ : ℝ} (hμ : 2 < μ) {t : ℝ} (ht : 0 ≤ t) :
    (gMu μ hμ).asympDefectH t = (1 + t) ^ (1 - μ) :=
  asympDefectH_gMuFun hμ.ne' ht

/-- Explicit formula `g_μ(t) - t g_μ'(t) = (1 + t)^(1 - μ) (((μ - 1) / (μ - 2)) t + 1 / (μ - 2))`
for `t ≥ 0` and `μ > 2` (Example `\ref{ex example 2}`). -/
theorem sub_mul_firstDeriv_gMu {μ : ℝ} (hμ : 2 < μ) {t : ℝ} (ht : 0 ≤ t) :
    gMu μ hμ t - t * firstDeriv (gMu μ hμ) t =
      (1 + t) ^ (1 - μ) * (((μ - 1) / (μ - 2)) * t + 1 / (μ - 2)) :=
  sub_mul_firstDeriv_gMuFun hμ.ne' ht

/-- `gMu μ hμ` satisfies `\eqref{main 5}` (`IsNormalized`) for `μ > 2`. -/
theorem isNormalized_gMu {μ : ℝ} (hμ : 2 < μ) : (gMu μ hμ).IsNormalized := by
  rw [MuEnergyDensity.isNormalized_def]
  have hne : μ - 2 ≠ 0 := by linarith
  have hlim1 : Tendsto (fun t : ℝ ↦ ((μ - 1) / (μ - 2)) * (t + 1) ^ (2 - μ)) atTop (𝓝 0) := by
    rw [← mul_zero ((μ - 1) / (μ - 2)), ← neg_neg (2 - μ)]
    exact tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
  have hlim2 : Tendsto (fun t : ℝ ↦ ((2 - μ) / (μ - 2)) * (t + 1) ^ (1 - μ)) atTop (𝓝 0) := by
    rw [← mul_zero ((2 - μ) / (μ - 2)), ← neg_neg (1 - μ)]
    exact tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
  have hsum := hlim1.add hlim2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [sub_mul_firstDeriv_gMu hμ ht.le]
  have h1t : 0 < t + 1 := by linarith
  have hpow2 : (t + 1) ^ (2 - μ) = (t + 1) ^ (1 - μ) * (t + 1) := by
    rw [show (2 : ℝ) - μ = (1 - μ) + 1 by ring, Real.rpow_add h1t, Real.rpow_one]
  rw [add_comm 1 t, hpow2]
  field_simp [hne]
  ring

/-- `gMu μ hμ` has unit asymptotic slope for `μ > 2`. -/
theorem isUnitAsympSlope_gMu {μ : ℝ} (hμ : 2 < μ) : (gMu μ hμ).IsUnitAsympSlope := by
  rw [MuEnergyDensity.isUnitAsympSlope_def]
  have hlim : Tendsto (fun t : ℝ ↦ 1 - (t + 1) ^ (1 - μ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ (t + 1) ^ (1 - μ)) atTop (𝓝 0) := by
      rw [← neg_neg (1 - μ)]
      exact (tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [firstDeriv_eq_deriv ht, show (gMu μ hμ : ℝ → ℝ) = gMuFun μ from rfl,
    deriv_gMuFun hμ.ne' ht, add_comm 1 t]

/-- `gMu μ hμ` satisfies the `μ`-decay hypothesis `\eqref{cor 9}` for any `μ > 2`. -/
theorem hasMuDecay_gMu {μ : ℝ} (hμ : 2 < μ) : (gMu μ hμ).HasMuDecay μ := by
  have hμ1 : 0 < μ - 1 := by linarith
  have hμ2 : 0 < μ - 2 := by linarith
  refine ⟨hμ, (μ - 1) / (μ - 2) + 1 / (μ - 2), 1, by positivity, zero_lt_one, fun {t} ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hle_t : t ≤ 1 + t := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_mul_firstDeriv_gMu hμ ht.le, abs_of_pos (by positivity)]
    have hp1 : (1 + t) ^ (1 - μ) ≤ t ^ (1 - μ) :=
      Real.rpow_le_rpow_of_nonpos ht hle_t (by linarith)
    have hpow2_1t : (1 + t) ^ (2 - μ) = (1 + t) ^ (1 - μ) * (1 + t) := by
      rw [show (2 : ℝ) - μ = (1 - μ) + 1 by ring, Real.rpow_add h1t, Real.rpow_one]
    have hp2 : (1 + t) ^ (2 - μ) ≤ t ^ (2 - μ) :=
      Real.rpow_le_rpow_of_nonpos ht hle_t (by linarith)
    calc (1 + t) ^ (1 - μ) * (((μ - 1) / (μ - 2)) * t + 1 / (μ - 2))
        ≤ ((μ - 1) / (μ - 2)) * ((1 + t) ^ (1 - μ) * (1 + t)) +
            (1 / (μ - 2)) * (1 + t) ^ (1 - μ) := by
          nlinarith [Real.rpow_pos_of_pos h1t (1 - μ), div_pos hμ1 hμ2, div_pos one_pos hμ2]
      _ = ((μ - 1) / (μ - 2)) * (1 + t) ^ (2 - μ) + (1 / (μ - 2)) * (1 + t) ^ (1 - μ) := by
          rw [hpow2_1t]
      _ ≤ ((μ - 1) / (μ - 2)) * t ^ (2 - μ) + (1 / (μ - 2)) * t ^ (2 - μ) := by
          have h1_le : (1 + t) ^ (1 - μ) ≤ t ^ (2 - μ) := by
            rcases le_or_gt 1 t with hge1 | hlt1
            · exact le_trans hp1 (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))
            · have h1 : (1 + t) ^ (1 - μ) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
              have h2 : (1 : ℝ) ≤ t ^ (2 - μ) :=
                Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht hlt1.le (by linarith)
              linarith
          exact add_le_add
            (mul_le_mul_of_nonneg_left hp2 (div_pos hμ1 hμ2).le)
            (mul_le_mul_of_nonneg_left h1_le (div_pos one_pos hμ2).le)
      _ = ((μ - 1) / (μ - 2) + 1 / (μ - 2)) * t ^ (2 - μ) := by ring
  · rw [firstDeriv_eq_deriv ht, show (gMu μ hμ : ℝ → ℝ) = gMuFun μ from rfl,
      deriv_gMuFun hμ.ne' ht, sub_sub_cancel]
    exact Real.rpow_nonneg h1t.le _
  · rw [firstDeriv_eq_deriv ht, show (gMu μ hμ : ℝ → ℝ) = gMuFun μ from rfl,
      deriv_gMuFun hμ.ne' ht, sub_sub_cancel, one_mul]
    exact Real.rpow_le_rpow_of_nonpos ht hle_t (by linarith)

/-- At the borderline exponent `μ = 2` (`g₂(t) = t - log(1 + t)`, `g₂''(s) = (1 + s)⁻²`),
the moment integral `∫₀^∞ s g₂''(s) ds` diverges (Remark `\ref{intro rem 1}`,
Example `\ref{ex example 2}`). -/
theorem not_integrable_mul_secondDeriv_gMu_two :
    ¬ IntegrableOn (fun s : ℝ ↦ s * secondDeriv (fun t : ℝ ↦ t - Real.log (1 + t)) s) (Ioi 0) := by
  intro hint
  have hderiv1 : ∀ r : ℝ, 0 < r →
      deriv (fun t : ℝ ↦ t - Real.log (1 + t)) r = 1 - (1 + r)⁻¹ := by
    intro r hr
    have h1r : (1 + r) ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (1 - 1 / (1 + r)) r :=
      (hasDerivAt_id' r).sub (((hasDerivAt_id' r).const_add 1).log h1r)
    rw [hd.deriv, one_div]
  have hderiv2 : ∀ s : ℝ, 0 < s →
      secondDeriv (fun t : ℝ ↦ t - Real.log (1 + t)) s = 1 / (1 + s) ^ 2 := by
    intro s hs
    have h1s : (1 + s) ≠ 0 := by linarith
    have heq : deriv (fun t : ℝ ↦ t - Real.log (1 + t)) =ᶠ[𝓝 s] fun r : ℝ ↦ 1 - (1 + r)⁻¹ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun r hr ↦ hderiv1 r hr
    have hd : HasDerivAt (fun r : ℝ ↦ 1 - (1 + r)⁻¹) (0 - -1 / (1 + s) ^ 2) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id' s).const_add 1).inv h1s)
    rw [secondDeriv_eq_deriv_deriv hs, heq.deriv_eq, hd.deriv]
    ring
  have hint1 : IntegrableOn
      (fun s : ℝ ↦ s * secondDeriv (fun t : ℝ ↦ t - Real.log (1 + t)) s) (Ioi 1) :=
    hint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ (-1 : ℝ)) (Ioi 1) :=
    continuousOn_const.mul
      (continuousOn_id.rpow_const fun s (hs : 1 < s) ↦ Or.inl (zero_lt_one.trans hs).ne')
  have hrpow : IntegrableOn (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ (-1 : ℝ)) (Ioi 1) := by
    refine hint1.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [hderiv2 s hs0, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg_one]
    rw [show (1 / 4 : ℝ) * s⁻¹ = 1 / (4 * s) by ring,
      show s * (1 / (1 + s) ^ 2) = s / (1 + s) ^ 2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hrpow1 : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ)) (Ioi 1) :=
    IntegrableOn.congr_fun (hrpow.const_mul 4) (fun s _ ↦ by ring) measurableSet_Ioi
  exact (lt_irrefl (-1 : ℝ)) ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hrpow1)

/-! ### Double-integral `μ`-elliptic density `ĝ_μ(t)` (Example `\ref{ex example 3}`) -/

/-- Inner integral `∫_0^s (1 + τ²)^(-μ / 2) dτ` for Example `\ref{ex example 3}`. -/
noncomputable def gHatMuInner (μ s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, (1 + τ ^ 2) ^ (-μ / 2)

/-- Double-integral energy density `ĝ_μ(t) = ∫_0^t ∫_0^s (1 + τ²)^(-μ / 2) dτ ds` for `μ > 2`
(Example `\ref{ex example 3}`). -/
noncomputable def gHatMuFun (μ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, gHatMuInner μ s

/-- Derivative of `gHatMuInner μ` on `ℝ`. -/
theorem hasDerivAt_gHatMuInner (μ s : ℝ) :
    HasDerivAt (gHatMuInner μ) ((1 + s ^ 2) ^ (-μ / 2)) s := by
  have hcont : Continuous (fun τ : ℝ ↦ (1 + τ ^ 2) ^ (-μ / 2)) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun τ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne'
  rw [show gHatMuInner μ = fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, (1 + τ ^ 2) ^ (-μ / 2) from rfl]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Derivative of `gHatMuFun μ` on `ℝ`. -/
theorem hasDerivAt_gHatMuFun (μ t : ℝ) :
    HasDerivAt (gHatMuFun μ) (gHatMuInner μ t) t := by
  have hcont : Continuous (gHatMuInner μ) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_gHatMuInner μ s).continuousAt
  rw [show gHatMuFun μ = fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, gHatMuInner μ s from rfl]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- First derivative `firstDeriv (gHatMuFun μ) t = gHatMuInner μ t` for `t ≥ 0`
(Example `\ref{ex example 3}`). -/
theorem firstDeriv_gHatMuFun (μ t : ℝ) (ht : 0 ≤ t) :
    firstDeriv (gHatMuFun μ) t = gHatMuInner μ t := by
  rw [firstDeriv_def, (hasDerivAt_gHatMuFun μ t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 t ht)]

/-- Second derivative `secondDeriv (gHatMuFun μ) t = (1 + t²)^(-μ / 2)` for `t ≥ 0`
(Example `\ref{ex example 3}`). -/
theorem secondDeriv_gHatMuFun (μ t : ℝ) (ht : 0 ≤ t) :
    secondDeriv (gHatMuFun μ) t = (1 + t ^ 2) ^ (-μ / 2) := by
  have heq : EqOn (firstDeriv (gHatMuFun μ)) (gHatMuInner μ) (Ici 0) :=
    fun s (hs : 0 ≤ s) ↦ firstDeriv_gHatMuFun μ s hs
  rw [secondDeriv_def, derivWithin_congr heq (firstDeriv_gHatMuFun μ t ht),
    (hasDerivAt_gHatMuInner μ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]

/-- `ĝ_μ` as a `MuEnergyDensity` for `μ > 2` (Example `\ref{ex example 3}`). -/
noncomputable def gHatMu (μ : ℝ) (hμ : 2 < μ) : MuEnergyDensity where
  toFun := gHatMuFun μ
  contDiffOn := by
    refine ContDiff.contDiffOn ?_
    have hcont2 : Continuous (fun s : ℝ ↦ (1 + s ^ 2) ^ (-μ / 2)) :=
      (continuous_const.add (continuous_id.pow 2)).rpow_const fun τ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne'
    have hcd1 : ContDiff ℝ 1 (gHatMuInner μ) :=
      contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_gHatMuInner μ s).differentiableAt,
        by simpa only [funext fun s ↦ (hasDerivAt_gHatMuInner μ s).deriv] using hcont2⟩
    exact (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun t ↦ (hasDerivAt_gHatMuFun μ t).differentiableAt, by simp,
        by simpa only [funext fun t ↦ (hasDerivAt_gHatMuFun μ t).deriv] using hcd1⟩
  firstDeriv_zero := by
    rw [firstDeriv_gHatMuFun μ 0 le_rfl]
    simp [gHatMuInner]
  secondDeriv_pos {t} ht := by
    rw [secondDeriv_gHatMuFun μ t ht.le]
    exact Real.rpow_pos_of_pos (by positivity) _
  linearGrowth := by
    have hcont : Continuous (fun τ : ℝ ↦ (1 + τ ^ 2) ^ (-μ / 2)) :=
      (continuous_const.add (continuous_id.pow 2)).rpow_const fun τ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne'
    have hint_ioi : IntegrableOn (fun τ : ℝ ↦ (1 + τ ^ 2) ^ (-μ / 2)) (Ioi 0) := by
      have h_split : IntegrableOn (fun τ : ℝ ↦ (1 + τ ^ 2) ^ (-μ / 2)) (Ioc 0 1 ∪ Ioi 1) := by
        refine IntegrableOn.union hcont.integrableOn_Ioc ?_
        refine (integrableOn_Ioi_rpow_of_lt (a := -μ) (c := 1) (by linarith) zero_lt_one).mono'
          hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
        have hsq : s ^ 2 ≤ 1 + s ^ 2 := by linarith
        calc (1 + s ^ 2) ^ (-μ / 2) ≤ (s ^ 2) ^ (-μ / 2) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (zero_lt_one.trans hs)) hsq (by linarith)
          _ = s ^ (-μ) := by
              rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (zero_lt_one.trans hs).le]
              ring_nf
      rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at h_split
    set a := gHatMuInner μ 1
    set A := max 1 (∫ τ in Ioi (0 : ℝ), (1 + τ ^ 2) ^ (-μ / 2))
    have ha : 0 < a := intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun τ _ ↦ Real.rpow_nonneg (by positivity) _)
      ⟨0, left_mem_Icc.mpr zero_le_one, Real.rpow_pos_of_pos (by positivity) _⟩
    have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨a, A, a, 0, ha, hA, ha.le, le_rfl, fun {t} ht ↦ ?_⟩
    have hinner_nn : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ gHatMuInner μ s := fun {s} hs ↦
      intervalIntegral.integral_nonneg hs fun τ _ ↦ Real.rpow_nonneg (by positivity) _
    have hinner_le : ∀ {s : ℝ}, 0 ≤ s → gHatMuInner μ s ≤ A := fun {s} hs ↦ by
      have h1 : gHatMuInner μ s ≤ ∫ τ in Ioi (0 : ℝ), (1 + τ ^ 2) ^ (-μ / 2) := by
        rw [gHatMuInner, intervalIntegral.integral_of_le hs]
        exact setIntegral_mono_set (μ := volume) hint_ioi
          (ae_of_all _ fun τ ↦ Real.rpow_nonneg (by positivity) _)
          Ioc_subset_Ioi_self.eventuallySubset
      exact le_trans h1 (le_max_right _ _)
    constructor
    · rcases le_or_gt t 1 with hle1 | hgt1
      · have hnn : 0 ≤ gHatMuFun μ t :=
          intervalIntegral.integral_nonneg ht fun s hs ↦ hinner_nn hs.1
        nlinarith
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((continuous_iff_continuousAt.mpr fun s ↦
            (hasDerivAt_gHatMuInner μ s).continuousAt).intervalIntegrable 0 1)
          ((continuous_iff_continuousAt.mpr fun s ↦
            (hasDerivAt_gHatMuInner μ s).continuousAt).intervalIntegrable 1 t)
        have h01 : 0 ≤ ∫ s in (0 : ℝ)..1, gHatMuInner μ s :=
          intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hinner_nn hs.1
        have h1t : a * (t - 1) ≤ ∫ s in (1 : ℝ)..t, gHatMuInner μ s := by
          have hc : ∫ _ in (1 : ℝ)..t, a = a * (t - 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          rw [← hc]
          refine intervalIntegral.integral_mono_on hgt1.le intervalIntegrable_const
            ((continuous_iff_continuousAt.mpr fun s ↦
              (hasDerivAt_gHatMuInner μ s).continuousAt).intervalIntegrable 1 t)
            fun s hs ↦ ?_
          have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 s)
          have hnn2 : 0 ≤ ∫ τ in (1 : ℝ)..s, (1 + τ ^ 2) ^ (-μ / 2) :=
            intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ Real.rpow_nonneg (by positivity) _
          change ∫ τ in (0 : ℝ)..1, (1 + τ ^ 2) ^ (-μ / 2) ≤
            ∫ τ in (0 : ℝ)..s, (1 + τ ^ 2) ^ (-μ / 2)
          linarith
        rw [gHatMuFun, ← hsplit]
        linarith
    · rw [add_zero]
      have hc : ∫ _ in (0 : ℝ)..t, A = A * t := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [gHatMuFun, ← hc]
      exact intervalIntegral.integral_mono_on ht
        ((continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_gHatMuInner μ s).continuousAt).intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs ↦ hinner_le hs.1
  integrable_mul_secondDeriv := by
    have hcont2 : Continuous (fun s : ℝ ↦ s * (1 + s ^ 2) ^ (-μ / 2)) :=
      continuous_id.mul ((continuous_const.add (continuous_id.pow 2)).rpow_const fun τ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne')
    have h_split : IntegrableOn (fun s : ℝ ↦ s * (1 + s ^ 2) ^ (-μ / 2)) (Ioc 0 1 ∪ Ioi 1) := by
      refine IntegrableOn.union hcont2.integrableOn_Ioc ?_
      refine (integrableOn_Ioi_rpow_of_lt (a := 1 - μ) (c := 1) (by linarith) zero_lt_one).mono'
        hcont2.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := zero_lt_one.trans hs
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hs0 (Real.rpow_pos_of_pos (by positivity) _))]
      have hsq : s ^ 2 ≤ 1 + s ^ 2 := by linarith
      calc s * (1 + s ^ 2) ^ (-μ / 2) ≤ s * (s ^ 2) ^ (-μ / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hs0) hsq (by linarith)) hs0.le
        _ = s ^ (1 - μ) := by
            rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le,
              show (1 : ℝ) - μ = 1 + 2 * (-μ / 2) by ring, Real.rpow_add hs0, Real.rpow_one]
            norm_num
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at h_split
    refine h_split.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    rw [secondDeriv_gHatMuFun μ s hs.le]

/-- Exact identification `ĝ_3(t) = g_{\min}(t) - 1` for `t ≥ 0` (Example `\ref{ex example 3}`). -/
theorem gHatMu_three_eq {t : ℝ} (ht : 0 ≤ t) :
    gHatMu 3 (by norm_num) t = gMin t - 1 := by
  have hinner : ∀ s : ℝ, gHatMuInner 3 s = deriv gMinFun s := by
    intro s
    have hcont : Continuous (fun τ : ℝ ↦ (1 + τ ^ 2) ^ (-(3 : ℝ) / 2)) :=
      (continuous_const.add (continuous_id.pow 2)).rpow_const fun τ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne'
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) s,
        HasDerivAt (deriv gMinFun) ((1 + τ ^ 2) ^ (-(3 : ℝ) / 2)) τ := by
      intro τ _
      have hpos : 0 < 1 + τ ^ 2 := by positivity
      have hd1 : DifferentiableAt ℝ (deriv gMinFun) τ := by
        rw [show deriv gMinFun = fun r : ℝ ↦ r / √(1 + r ^ 2) from funext deriv_gMinFun]
        exact (differentiableAt_id).fun_div
          (((differentiableAt_id.pow 2).const_add 1).sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne'
      refine hd1.hasDerivAt.congr_deriv ?_
      rw [deriv_deriv_gMinFun, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hpos.le, one_div, ← Real.rpow_neg hpos.le]
      norm_num
    rw [gHatMuInner,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 s),
      deriv_gMinFun]
    simp [deriv_gMinFun]
  have hderiv2 : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt gMinFun (gHatMuInner 3 s) s := by
    intro s _
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hd : DifferentiableAt ℝ gMinFun s :=
      ((differentiableAt_id.pow 2).const_add 1).sqrt hpos.ne'
    rw [hinner s]
    exact hd.hasDerivAt
  have hcont2 : Continuous (gHatMuInner 3) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_gHatMuInner 3 s).continuousAt
  have hcont_min : ContinuousOn gMinFun (Icc 0 t) :=
    ((continuous_const.add (continuous_id.pow 2)).sqrt).continuousOn
  rw [show (gHatMu 3 (by norm_num) : ℝ → ℝ) = gHatMuFun 3 from rfl,
    show (gMin : ℝ → ℝ) = gMinFun from rfl, gHatMuFun,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_min hderiv2
      (hcont2.intervalIntegrable 0 t)]
  simp [gMinFun]

/-- First derivative equality `(ĝ_3)'(t) = g_{\min}'(t)` for `t ≥ 0`
(Example `\ref{ex example 3}`). -/
theorem firstDeriv_gHatMu_three {t : ℝ} (ht : 0 ≤ t) :
    firstDeriv (gHatMu 3 (by norm_num)) t = firstDeriv gMin t := by
  have heq : EqOn (fun s : ℝ ↦ (gHatMu 3 (by norm_num)) s) (fun s : ℝ ↦ gMin s - 1) (Ici 0) :=
    fun s (hs : 0 ≤ s) ↦ gHatMu_three_eq hs
  rw [firstDeriv_def, derivWithin_congr heq (gHatMu_three_eq ht),
    derivWithin_sub_const, ← firstDeriv_def]

/-- `asympXi` equality `Ξ_{ĝ_3}(t) = Ξ_{\min}(t)` for `t ≥ 0` (Example `\ref{ex example 3}`). -/
theorem asympXi_gHatMu_three {t : ℝ} (ht : 0 ≤ t) :
    asympXi (gHatMu 3 (by norm_num)) t = asympXi gMin t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have heq : EqOn (firstDeriv (gHatMu 3 (by norm_num))) (firstDeriv gMin) (Ici 0) :=
      fun s (hs : 0 ≤ s) ↦ firstDeriv_gHatMu_three hs
    rw [asympXi_zero, asympXi_zero, secondDeriv_def, secondDeriv_def,
      derivWithin_congr heq (firstDeriv_gHatMu_three le_rfl)]
  · rw [asympXi_of_ne_zero _ hpos.ne', asympXi_of_ne_zero _ hpos.ne',
      firstDeriv_gHatMu_three ht]

/-- `ĝ_3` has unit asymptotic slope `lim_{t → ∞} (ĝ_3)'(t) = 1` (Example `\ref{ex example 3}`). -/
theorem isUnitAsympSlope_gHatMu_three : (gHatMu 3 (by norm_num)).IsUnitAsympSlope := by
  rw [MuEnergyDensity.isUnitAsympSlope_def]
  refine isUnitAsympSlope_gMin.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (firstDeriv_gHatMu_three ht).symm

/-- `ĝ_3` is not normalized (`lim_{t → ∞} (ĝ_3(t) - t (ĝ_3)'(t)) = -1 ≠ 0`), even though it
satisfies Assumption `\ref{main ass 1}` (`\eqref{main 5a}`, Example `\ref{ex example 3}`). -/
theorem not_isNormalized_gHatMu_three : ¬ (gHatMu 3 (by norm_num)).IsNormalized := by
  intro hnorm
  have hlim_neg1 : Tendsto
      (fun t : ℝ ↦ gHatMu 3 (by norm_num) t - t * firstDeriv (gHatMu 3 (by norm_num)) t)
      atTop (𝓝 (-1 : ℝ)) := by
    have h := isNormalized_gMin.sub_const (1 : ℝ)
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [gHatMu_three_eq ht, firstDeriv_gHatMu_three ht]
    ring
  have h01 : (0 : ℝ) = -1 := tendsto_nhds_unique hnorm hlim_neg1
  norm_num at h01

/-- Shifting `ĝ_3` by `shiftNormalize` recovers `gMin` on `[0, ∞)`:
`(ĝ_3).shiftNormalize t = g_{\min}(t)` for all `t ≥ 0` (Example `\ref{ex example 3}`). -/
theorem shiftNormalize_gHatMu_three_eq {t : ℝ} (ht : 0 ≤ t) :
    (gHatMu 3 (by norm_num)).shiftNormalize t = gMin t := by
  have hlim_neg1 : Tendsto
      (fun s : ℝ ↦ gHatMu 3 (by norm_num) s - s * firstDeriv (gHatMu 3 (by norm_num)) s)
      atTop (𝓝 (-1 : ℝ)) := by
    have h := isNormalized_gMin.sub_const (1 : ℝ)
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [gHatMu_three_eq hs, firstDeriv_gHatMu_three hs]
    ring
  have hK : (gHatMu 3 (by norm_num)) 0 -
      ∫ s in Ioi (0 : ℝ), s * secondDeriv (gHatMu 3 (by norm_num)) s = -1 :=
    tendsto_nhds_unique (gHatMu 3 (by norm_num)).tendsto_sub_mul_firstDeriv hlim_neg1
  change (gHatMu 3 (by norm_num)) t -
    ((gHatMu 3 (by norm_num)) 0 -
      ∫ s in Ioi (0 : ℝ), s * secondDeriv (gHatMu 3 (by norm_num)) s) = gMin t
  rw [hK, gHatMu_three_eq ht]
  ring

end Papers.arxiv_2102_08714
