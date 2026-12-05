module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12198.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sublevel-Set Diameters and Auxiliary Radial Weights

This module proves the Section 3.B–3.D properties of the sublevel pairwise diameters `R₁` and
`R₂` (`lyapunovPairDiam`, `ballPairDiam`) and the first stage of the auxiliary radial weight chain
(`auxH`, `auxVarphi`, `auxPhi`, `auxXi`, `auxBeta`, `auxGamma`, `contractionRate`, `auxG`) from
Lekang and Lamperski, *Wasserstein Contraction Bounds on Closed Convex Domains with Applications to
Stochastic Adaptive Control* (`arXiv:2109.12198v1`).

## Main declarations

* `Papers.arxiv_2109_12198.ballPairDiam_le_two_mul`,
  `Papers.arxiv_2109_12198.lyapunovPairDiam_le_ballPairDiam`,
  `Papers.arxiv_2109_12198.add_generator_le_of_lyapunovPairDiam_lt`:
  finiteness of `R₁` and `R₂`, `R₁ ≤ R₂ ≤ 2M`, positivity on non-singleton slices, and the
  outside-`R₁` Lyapunov sum decay inequality (`eq:linDecrease`).
* `Papers.arxiv_2109_12198.auxH_mono`, `Papers.arxiv_2109_12198.auxVarphi_antitone`,
  `Papers.arxiv_2109_12198.auxPhi_strictMono`, `Papers.arxiv_2109_12198.auxXi_pos`,
  `Papers.arxiv_2109_12198.auxBeta_pos`, `Papers.arxiv_2109_12198.auxGamma_pos`,
  `Papers.arxiv_2109_12198.contractionRate_pos`,
  `Papers.arxiv_2109_12198.two_mul_auxGamma_mul`,
  `Papers.arxiv_2109_12198.auxG_ge_half`, `Papers.arxiv_2109_12198.auxG_le_one`,
  `Papers.arxiv_2109_12198.auxG_antitone`, `Papers.arxiv_2109_12198.continuousOn_auxG`:
  positivity, monotonicity, continuity, and rate bounds for `h, φ, Φ, ξ, β, γ, a, g`.

## Source correspondence

* `general.tex`, Section 3.B–3.D, Eqs. `\label{eq:linDecrease}`, and rate `a`
  (`general.tex:58–70, 102–132`).
* `appendixGen.tex`, lines 20, 136–138, 209.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Sublevel-set pairwise diameters `R₁` and `R₂` -/

section SublevelDiameters

variable {E : Type*}

private lemma bddAbove_ballPairDiam_set [SeminormedAddCommGroup E] (𝒳 : Set E) (M : ℝ) :
    BddAbove ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
      {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M}) := by
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨p, ⟨-, -, hp1, hp2⟩, rfl⟩
  calc
    ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
    _ ≤ M + M := add_le_add hp1 hp2
    _ = 2 * M := (two_mul M).symm

/-- Nonnegativity of `ballPairDiam 𝒳 M` on any seminormed additive group. -/
theorem ballPairDiam_nonneg [SeminormedAddCommGroup E] (𝒳 : Set E) (M : ℝ) :
    0 ≤ ballPairDiam 𝒳 M := by
  rw [ballPairDiam_def]
  apply Real.sSup_nonneg
  rintro _ ⟨p, -, rfl⟩
  exact norm_nonneg _

/-- Upper bound `R₂ ≤ 2 * M` on `ballPairDiam 𝒳 M` for `0 ≤ M` (`general.tex:69`). -/
theorem ballPairDiam_le_two_mul [SeminormedAddCommGroup E] (𝒳 : Set E) {M : ℝ} (hM : 0 ≤ M) :
    ballPairDiam 𝒳 M ≤ 2 * M := by
  rw [ballPairDiam_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨p, ⟨-, -, hp1, hp2⟩, rfl⟩
  calc
    ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
    _ ≤ M + M := add_le_add hp1 hp2
    _ = 2 * M := (two_mul M).symm

/-- Contrapositive of the `ballPairDiam` supremum bound: if `x, y ∈ 𝒳` satisfy
`ballPairDiam 𝒳 M < ‖x - y‖`, then `M < ‖x‖ ∨ M < ‖y‖` (even if the ball slice is empty). -/
theorem lt_norm_or_lt_norm_of_ballPairDiam_lt [SeminormedAddCommGroup E] {𝒳 : Set E} {M : ℝ}
    {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hlt : ballPairDiam 𝒳 M < ‖x - y‖) :
    M < ‖x‖ ∨ M < ‖y‖ := by
  by_contra h
  push Not at h
  rcases h with ⟨hxM, hyM⟩
  have hle : ‖x - y‖ ≤ ballPairDiam 𝒳 M := by
    rw [ballPairDiam_def]
    exact le_csSup (bddAbove_ballPairDiam_set 𝒳 M) ⟨(x, y), ⟨hx, hy, hxM, hyM⟩, rfl⟩
  exact hlt.not_ge hle

/-- Finiteness (`BddAbove`) of the pairwise distances in the Lyapunov sublevel set
`{x, y ∈ 𝒳 | V x + V y ≤ 4 * C / lam}` from any linear lower bound `c₀ + c₁ * ‖x‖ ≤ V x`
(`c₁ > 0`). -/
theorem bddAbove_lyapunovPairDiam_of_linear_bound [SeminormedAddCommGroup E] {𝒳 : Set E}
    {V : E → ℝ} {lam C c₀ c₁ : ℝ} (hc₁ : 0 < c₁) (hlin : ∀ x ∈ 𝒳, c₀ + c₁ * ‖x‖ ≤ V x) :
    BddAbove ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
      {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ V p.1 + V p.2 ≤ 4 * C / lam}) := by
  refine ⟨(4 * C / lam - 2 * c₀) / c₁, ?_⟩
  rintro _ ⟨p, ⟨hp1, hp2, hpV⟩, rfl⟩
  have h1 := hlin p.1 hp1
  have h2 := hlin p.2 hp2
  have hsum : c₁ * (‖p.1‖ + ‖p.2‖) ≤ 4 * C / lam - 2 * c₀ := by linarith
  calc
    ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
    _ ≤ (4 * C / lam - 2 * c₀) / c₁ := (le_div_iff₀' hc₁).mpr hsum

private lemma norm_le_of_add_le_of_linGrowth [SeminormedAddCommGroup E] {𝒳 : Set E}
    {V : E → ℝ} {lam C M : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hV_nonneg : ∀ x ∈ 𝒳, 0 ≤ V x)
    (hgrowth : ∀ x ∈ 𝒳, M ≤ ‖x‖ → (4 * C / lam) * (2 * ‖x‖ + 1) ≤ V x)
    {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hxy : V x + V y ≤ 4 * C / lam) :
    ‖x‖ ≤ M ∧ ‖y‖ ≤ M := by
  have hpos : 0 < 4 * C / lam := div_pos (by positivity) hlam
  have h_one : ∀ z ∈ 𝒳, V z ≤ 4 * C / lam → ‖z‖ ≤ M := by
    intro z hz hzV
    by_contra hlt
    push Not at hlt
    have hgz := hgrowth z hz hlt.le
    have hz_pos : 0 < ‖z‖ := hM.trans_lt hlt
    have hmul : 4 * C / lam < (4 * C / lam) * (2 * ‖z‖ + 1) := by nlinarith
    linarith
  exact ⟨h_one x hx (by linarith [hV_nonneg y hy]), h_one y hy (by linarith [hV_nonneg x hx])⟩

/-- Finiteness (`BddAbove`) of the pairwise distances in the Lyapunov sublevel set under the
paper's linear-growth condition `eq:linGrowth` (`general.tex:58, 66-67`). -/
theorem bddAbove_lyapunovPairDiam_of_linGrowth [SeminormedAddCommGroup E] {𝒳 : Set E}
    {V : E → ℝ} {lam C M : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hV_nonneg : ∀ x ∈ 𝒳, 0 ≤ V x)
    (hgrowth : ∀ x ∈ 𝒳, M ≤ ‖x‖ → (4 * C / lam) * (2 * ‖x‖ + 1) ≤ V x) :
    BddAbove ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
      {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ V p.1 + V p.2 ≤ 4 * C / lam}) := by
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨p, ⟨hp1, hp2, hpV⟩, rfl⟩
  obtain ⟨hn1, hn2⟩ :=
    norm_le_of_add_le_of_linGrowth hC hlam hM hV_nonneg hgrowth hp1 hp2 hpV
  calc
    ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
    _ ≤ M + M := add_le_add hn1 hn2
    _ = 2 * M := (two_mul M).symm

/-- Comparison `R₁ ≤ R₂`: under `eq:linGrowth`, every pair `(x, y)` in the Lyapunov sublevel set
`V x + V y ≤ 4 * C / lam` satisfies `‖x‖ ≤ M ∧ ‖y‖ ≤ M`, so
`lyapunovPairDiam 𝒳 V lam C ≤ ballPairDiam 𝒳 M`. -/
theorem lyapunovPairDiam_le_ballPairDiam [SeminormedAddCommGroup E] {𝒳 : Set E}
    {V : E → ℝ} {lam C M : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hV_nonneg : ∀ x ∈ 𝒳, 0 ≤ V x)
    (hgrowth : ∀ x ∈ 𝒳, M ≤ ‖x‖ → (4 * C / lam) * (2 * ‖x‖ + 1) ≤ V x) :
    lyapunovPairDiam 𝒳 V lam C ≤ ballPairDiam 𝒳 M := by
  rw [lyapunovPairDiam_def, ballPairDiam_def]
  apply Real.sSup_le ?_ (by rw [← ballPairDiam_def]; exact ballPairDiam_nonneg 𝒳 M)
  rintro _ ⟨p, ⟨hp1, hp2, hpV⟩, rfl⟩
  obtain ⟨hn1, hn2⟩ :=
    norm_le_of_add_le_of_linGrowth hC hlam hM hV_nonneg hgrowth hp1 hp2 hpV
  exact le_csSup (bddAbove_ballPairDiam_set 𝒳 M) ⟨p, ⟨hp1, hp2, hn1, hn2⟩, rfl⟩

/-- Outside `R₁ = lyapunovPairDiam 𝒳 V lam C`, any pair `x, y ∈ 𝒳` with `R₁ < ‖x - y‖` satisfies
`4 * C / lam < V x + V y` (`general.tex:58`). -/
theorem four_mul_div_lt_add_of_lyapunovPairDiam_lt [SeminormedAddCommGroup E] {𝒳 : Set E}
    {V : E → ℝ} {lam C : ℝ}
    (hbdd : BddAbove ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
      {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ V p.1 + V p.2 ≤ 4 * C / lam}))
    {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hlt : lyapunovPairDiam 𝒳 V lam C < ‖x - y‖) :
    4 * C / lam < V x + V y := by
  by_contra hle
  push Not at hle
  have hsup : ‖x - y‖ ≤ lyapunovPairDiam 𝒳 V lam C := by
    rw [lyapunovPairDiam_def]
    exact le_csSup hbdd ⟨(x, y), ⟨hx, hy, hle⟩, rfl⟩
  exact hlt.not_ge hsup

/-- Lyapunov sum decay outside `R₁` (`eq:linDecrease`, `general.tex:60-62`): when `0 < lam`,
`lyapunovPairDiam 𝒳 V lam C < ‖x - y‖`, `AV x ≤ C - lam * V x`, and `AV y ≤ C - lam * V y`,
we have `AV x + AV y ≤ -(lam / 2) * (V x + V y)`. -/
theorem add_generator_le_of_lyapunovPairDiam_lt [SeminormedAddCommGroup E] {𝒳 : Set E}
    {V AV : E → ℝ} {lam C : ℝ}
    (hbdd : BddAbove ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
      {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ V p.1 + V p.2 ≤ 4 * C / lam}))
    (hlam : 0 < lam) {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳)
    (hlt : lyapunovPairDiam 𝒳 V lam C < ‖x - y‖)
    (hAVx : AV x ≤ C - lam * V x) (hAVy : AV y ≤ C - lam * V y) :
    AV x + AV y ≤ -(lam / 2) * (V x + V y) := by
  have hgt : 4 * C / lam < V x + V y :=
    four_mul_div_lt_add_of_lyapunovPairDiam_lt hbdd hx hy hlt
  have h4C : 4 * C < lam * (V x + V y) := (div_lt_iff₀' hlam).mp hgt
  linarith

/-- Strict positivity criterion for `lyapunovPairDiam` on a normed additive group. -/
theorem lyapunovPairDiam_pos [NormedAddCommGroup E] {𝒳 : Set E} {V : E → ℝ} {lam C : ℝ}
    (hbdd : BddAbove ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
      {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ V p.1 + V p.2 ≤ 4 * C / lam}))
    {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hxy : x ≠ y) (hV : V x + V y ≤ 4 * C / lam) :
    0 < lyapunovPairDiam 𝒳 V lam C := by
  rw [lyapunovPairDiam_def]
  exact (norm_sub_pos_iff.mpr hxy).trans_le (le_csSup hbdd ⟨(x, y), ⟨hx, hy, hV⟩, rfl⟩)

/-- Strict positivity criterion for `ballPairDiam` on a normed additive group. -/
theorem ballPairDiam_pos [NormedAddCommGroup E] {𝒳 : Set E} {M : ℝ}
    {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hxy : x ≠ y) (hxM : ‖x‖ ≤ M) (hyM : ‖y‖ ≤ M) :
    0 < ballPairDiam 𝒳 M := by
  rw [ballPairDiam_def]
  exact (norm_sub_pos_iff.mpr hxy).trans_le
    (le_csSup (bddAbove_ballPairDiam_set 𝒳 M) ⟨(x, y), ⟨hx, hy, hxM, hyM⟩, rfl⟩)

end SublevelDiameters

/-! ### 2. Auxiliary radial weights `h, φ, Φ, ξ, β, γ, a, g` -/

section AuxiliaryWeights

variable {σMin α M R₁ R₂ C : ℝ} {κ : ℝ → ℝ}

private lemma mul_kappa_nonneg_of_nonneg (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s * κ s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  · exact mul_nonneg hs (hκ_nonneg s hpos)

private lemma intervalIntegrable_mul_kappa
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ s * κ s) volume a b :=
  (hκ_int a ha).symm.trans (hκ_int b hb)

private lemma continuousOn_primitive_Ici {f : ℝ → ℝ}
    (hf : ∀ r ≥ 0, IntervalIntegrable f volume 0 r) :
    ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (Set.Ici 0) := by
  intro r hr
  have hr0 : 0 ≤ r := hr
  have hint : IntervalIntegrable f volume 0 (r + 1) := hf (r + 1) (by linarith)
  have h0 : (0 : ℝ) ∈ Set.uIcc 0 (r + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨le_rfl, by linarith⟩
  have hcont : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (Set.uIcc 0 (r + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' hint h0
  rw [Set.uIcc_of_le (by linarith)] at hcont
  have hnhds : Set.Icc 0 (r + 1) ∈ 𝓝[Set.Ici 0] r := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (r + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont r ⟨hr0, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Nonnegativity of `auxH σMin α M κ r` for `r ≥ 0`. -/
theorem auxH_nonneg (hα : 0 ≤ α) (hM : 0 ≤ M) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s) {r : ℝ}
    (hr : 0 ≤ r) :
    0 ≤ auxH σMin α M κ r := by
  rw [auxH_apply]
  refine mul_nonneg (by positivity) (add_nonneg ?_ (mul_nonneg (mul_nonneg hα hM) hr))
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr fun s hs ↦
    mul_kappa_nonneg_of_nonneg hκ_nonneg hs.1)

/-- Monotonicity of `auxH σMin α M κ` on `[0, ∞)`. -/
theorem auxH_mono (hα : 0 ≤ α) (hM : 0 ≤ M) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    MonotoneOn (auxH σMin α M κ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  simp only [auxH_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hκ_int r₁ hr₁) (intervalIntegrable_mul_kappa hκ_int hr₁ hr₂)
  have hint_nonneg : 0 ≤ ∫ s in r₁..r₂, s * κ s :=
    intervalIntegral.integral_nonneg hle fun s hs ↦
      mul_kappa_nonneg_of_nonneg hκ_nonneg (le_trans hr₁ hs.1)
  have hlin : α * M * r₁ ≤ α * M * r₂ :=
    mul_le_mul_of_nonneg_left hle (mul_nonneg hα hM)
  linarith

/-- Continuity of `auxH σMin α M κ` on `[0, ∞)`. -/
theorem continuousOn_auxH
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    ContinuousOn (auxH σMin α M κ) (Set.Ici 0) := by
  rw [auxH_def]
  exact continuousOn_const.mul
    ((continuousOn_const.mul (continuousOn_primitive_Ici hκ_int)).add
      (continuousOn_const.mul continuousOn_id))

/-- Strict positivity of `auxVarphi σMin α M κ r` for all `r : ℝ`. -/
theorem auxVarphi_pos (σMin α M : ℝ) (κ : ℝ → ℝ) (r : ℝ) :
    0 < auxVarphi σMin α M κ r := by
  rw [auxVarphi_apply]
  exact Real.exp_pos _

/-- Upper bound `auxVarphi σMin α M κ r ≤ 1` for `r ≥ 0`. -/
theorem auxVarphi_le_one (hα : 0 ≤ α) (hM : 0 ≤ M) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s) {r : ℝ}
    (hr : 0 ≤ r) :
    auxVarphi σMin α M κ r ≤ 1 := by
  rw [auxVarphi_apply, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (auxH_nonneg hα hM hκ_nonneg hr)

/-- Antitonicity of `auxVarphi σMin α M κ` on `[0, ∞)`. -/
theorem auxVarphi_antitone (hα : 0 ≤ α) (hM : 0 ≤ M) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    AntitoneOn (auxVarphi σMin α M κ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [auxVarphi_apply, auxVarphi_apply, Real.exp_le_exp]
  exact neg_le_neg (auxH_mono hα hM hκ_nonneg hκ_int hr₁ hr₂ hle)

/-- Continuity of `auxVarphi σMin α M κ` on `[0, ∞)`. -/
theorem continuousOn_auxVarphi
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    ContinuousOn (auxVarphi σMin α M κ) (Set.Ici 0) := by
  rw [auxVarphi_def]
  exact Real.continuous_exp.comp_continuousOn (continuousOn_auxH hκ_int).neg

private lemma intervalIntegrable_auxVarphi
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (auxVarphi σMin α M κ) volume a b :=
  ((continuousOn_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int).mono
    fun _ (hx : _ ∈ Set.uIcc a b) ↦ (le_min ha hb).trans hx.1).intervalIntegrable

private lemma intervalIntegrable_auxVarphi_inv
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ (auxVarphi σMin α M κ s)⁻¹) volume a b :=
  (((continuousOn_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int).inv₀ fun x _ ↦
    (auxVarphi_pos σMin α M κ x).ne').mono
    fun _ (hx : _ ∈ Set.uIcc a b) ↦ (le_min ha hb).trans hx.1).intervalIntegrable

/-- Nonnegativity of `auxPhi σMin α M κ r` for `r ≥ 0`. -/
theorem auxPhi_nonneg (σMin α M : ℝ) (κ : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ auxPhi σMin α M κ r := by
  rw [auxPhi_apply]
  exact intervalIntegral.integral_nonneg hr fun s _ ↦ (auxVarphi_pos σMin α M κ s).le

/-- Strict positivity of `auxPhi σMin α M κ r` for `r > 0`. -/
theorem auxPhi_pos (hα : 0 ≤ α) (hM : 0 ≤ M) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 < r) :
    0 < auxPhi σMin α M κ r := by
  rw [auxPhi_apply]
  have hanti : AntitoneOn (auxVarphi σMin α M κ) (Set.Ici 0) :=
    auxVarphi_antitone hα hM hκ_nonneg hκ_int
  have hle :
      ∫ _ in (0 : ℝ)..r, auxVarphi σMin α M κ r ≤ ∫ s in (0 : ℝ)..r, auxVarphi σMin α M κ s :=
    intervalIntegral.integral_mono_on hr.le intervalIntegrable_const
      (intervalIntegrable_auxVarphi hκ_int le_rfl hr.le) fun s hs ↦ hanti hs.1 hr.le hs.2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  exact (mul_pos hr (auxVarphi_pos σMin α M κ r)).trans_le hle

/-- Upper bound `auxPhi σMin α M κ r ≤ r` for `r ≥ 0`. -/
theorem auxPhi_le_self (hα : 0 ≤ α) (hM : 0 ≤ M) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 ≤ r) :
    auxPhi σMin α M κ r ≤ r := by
  rw [auxPhi_apply]
  have hle : ∫ s in (0 : ℝ)..r, auxVarphi σMin α M κ s ≤ ∫ _ in (0 : ℝ)..r, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hr (intervalIntegrable_auxVarphi hκ_int le_rfl hr)
      intervalIntegrable_const fun s hs ↦ auxVarphi_le_one hα hM hκ_nonneg hs.1
  simpa using hle

/-- Monotonicity of `auxPhi σMin α M κ` on `[0, ∞)`. -/
theorem auxPhi_mono
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    MonotoneOn (auxPhi σMin α M κ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [auxPhi_apply, auxPhi_apply]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hr₁)
    (intervalIntegrable_auxVarphi hκ_int hr₁ hr₂)
  have hnonneg : 0 ≤ ∫ s in r₁..r₂, auxVarphi σMin α M κ s :=
    intervalIntegral.integral_nonneg hle fun s _ ↦ (auxVarphi_pos σMin α M κ s).le
  linarith

/-- Strict monotonicity of `auxPhi σMin α M κ` on `[0, ∞)`. -/
theorem auxPhi_strictMono (hα : 0 ≤ α) (hM : 0 ≤ M) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    StrictMonoOn (auxPhi σMin α M κ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [auxPhi_apply, auxPhi_apply]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hr₁)
    (intervalIntegrable_auxVarphi hκ_int hr₁ hr₂)
  have hanti : AntitoneOn (auxVarphi σMin α M κ) (Set.Ici 0) :=
    auxVarphi_antitone hα hM hκ_nonneg hκ_int
  have hpos : 0 < ∫ s in r₁..r₂, auxVarphi σMin α M κ s := by
    have hle :
        ∫ _ in r₁..r₂, auxVarphi σMin α M κ r₂ ≤ ∫ s in r₁..r₂, auxVarphi σMin α M κ s :=
      intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
        (intervalIntegrable_auxVarphi hκ_int hr₁ hr₂) fun s hs ↦
          hanti (le_trans hr₁ hs.1) hr₂ hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (mul_pos (sub_pos.mpr hlt) (auxVarphi_pos σMin α M κ r₂)).trans_le hle
  linarith

/-- Continuity of `auxPhi σMin α M κ` on `[0, ∞)`. -/
theorem continuousOn_auxPhi
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    ContinuousOn (auxPhi σMin α M κ) (Set.Ici 0) := by
  rw [auxPhi_def]
  exact continuousOn_primitive_Ici fun _ hr ↦ intervalIntegrable_auxVarphi hκ_int le_rfl hr

private lemma intervalIntegrable_auxPhi
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (auxPhi σMin α M κ) volume a b :=
  ((continuousOn_auxPhi (σMin := σMin) (α := α) (M := M) hκ_int).mono
    fun _ (hx : _ ∈ Set.uIcc a b) ↦ (le_min ha hb).trans hx.1).intervalIntegrable

private lemma intervalIntegrable_auxPhi_div_auxVarphi
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ auxPhi σMin α M κ s / auxVarphi σMin α M κ s) volume a b :=
  (((continuousOn_auxPhi (σMin := σMin) (α := α) (M := M) hκ_int).div
    (continuousOn_auxVarphi hκ_int) fun x _ ↦
      (auxVarphi_pos σMin α M κ x).ne').mono fun _ (hx : _ ∈ Set.uIcc a b) ↦
        (le_min ha hb).trans hx.1).intervalIntegrable

private lemma integral_inv_auxVarphi_pos (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    0 < ∫ s in (0 : ℝ)..R₁, (auxVarphi σMin α M κ s)⁻¹ := by
  have hle : ∫ _ in (0 : ℝ)..R₁, (1 : ℝ) ≤ ∫ s in (0 : ℝ)..R₁, (auxVarphi σMin α M κ s)⁻¹ :=
    intervalIntegral.integral_mono_on hR₁.le intervalIntegrable_const
      (intervalIntegrable_auxVarphi_inv hκ_int le_rfl hR₁.le) fun s hs ↦
        (one_le_inv₀ (auxVarphi_pos σMin α M κ s)).mpr (auxVarphi_le_one hα hM hκ_nonneg hs.1)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  exact hR₁.trans_le hle

private lemma integral_auxPhi_div_auxVarphi_pos (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    0 < ∫ s in (0 : ℝ)..R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s := by
  have hhalf : 0 ≤ R₂ / 2 := by positivity
  have h1 :
      ∫ s in (0 : ℝ)..R₂, auxPhi σMin α M κ s ≤
        ∫ s in (0 : ℝ)..R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s := by
    refine intervalIntegral.integral_mono_on hR₂.le
      (intervalIntegrable_auxPhi hκ_int le_rfl hR₂.le)
      (intervalIntegrable_auxPhi_div_auxVarphi hκ_int le_rfl hR₂.le) fun s hs ↦ ?_
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_right (auxPhi_nonneg σMin α M κ hs.1)
      ((one_le_inv₀ (auxVarphi_pos σMin α M κ s)).mpr (auxVarphi_le_one hα hM hκ_nonneg hs.1))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxPhi (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hhalf)
    (intervalIntegrable_auxPhi hκ_int hhalf hR₂.le)
  have hfirst : 0 ≤ ∫ s in (0 : ℝ)..(R₂ / 2), auxPhi σMin α M κ s :=
    intervalIntegral.integral_nonneg hhalf fun s hs ↦ auxPhi_nonneg σMin α M κ hs.1
  have hsecond : 0 < ∫ s in (R₂ / 2)..R₂, auxPhi σMin α M κ s := by
    have hmono : MonotoneOn (auxPhi σMin α M κ) (Set.Ici 0) := auxPhi_mono hκ_int
    have hlow :
        ∫ _ in (R₂ / 2)..R₂, auxPhi σMin α M κ (R₂ / 2) ≤
          ∫ s in (R₂ / 2)..R₂, auxPhi σMin α M κ s :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (intervalIntegrable_auxPhi hκ_int hhalf hR₂.le) fun s hs ↦
          hmono hhalf (hhalf.trans hs.1) hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    have hphipos : 0 < auxPhi σMin α M κ (R₂ / 2) :=
      auxPhi_pos hα hM hκ_nonneg hκ_int (by positivity)
    exact (mul_pos (by linarith) hphipos).trans_le hlow
  linarith

/-- Strict positivity of `auxXi σMin α M R₁ κ` for `R₁ > 0`. -/
theorem auxXi_pos (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    0 < auxXi σMin α M R₁ κ := by
  rw [auxXi_def]
  exact inv_pos.mpr (integral_inv_auxVarphi_pos hα hM hR₁ hκ_nonneg hκ_int)

/-- Strict positivity of `auxBeta σMin α M R₂ κ` for `R₂ > 0`. -/
theorem auxBeta_pos (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₂ : 0 < R₂) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    0 < auxBeta σMin α M R₂ κ := by
  rw [auxBeta_def]
  exact inv_pos.mpr (integral_auxPhi_div_auxVarphi_pos hα hM hR₂ hκ_nonneg hκ_int)

/-- Strict positivity of `auxGamma σMin α M R₁ C κ`. -/
theorem auxGamma_pos (hσ : 0 < σMin) (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hC : 0 < C)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    0 < auxGamma σMin α M R₁ C κ := by
  rw [auxGamma_def]
  have hxi : 0 < auxXi σMin α M R₁ κ := auxXi_pos hα hM hR₁ hκ_nonneg hκ_int
  positivity

/-- Nonnegativity of `auxGamma σMin α M R₁ C κ`. -/
theorem auxGamma_nonneg (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hC : 0 < C)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    0 ≤ auxGamma σMin α M R₁ C κ := by
  have hxi : 0 ≤ auxXi σMin α M R₁ κ := (auxXi_pos hα hM hR₁ hκ_nonneg hκ_int).le
  rw [auxGamma_def]
  exact div_nonneg (mul_nonneg hxi (sq_nonneg σMin)) (by positivity)

/-- Strict positivity of `contractionRate σMin α M R₁ R₂ lam κ`. -/
theorem contractionRate_pos (hσ : 0 < σMin) (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {lam : ℝ} (hlam : 0 < lam) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    0 < contractionRate σMin α M R₁ R₂ lam κ := by
  rw [contractionRate_def]
  have hxi : 0 < auxXi σMin α M R₁ κ := auxXi_pos hα hM hR₁ hκ_nonneg hκ_int
  have hbeta : 0 < auxBeta σMin α M R₂ κ := auxBeta_pos hα hM hR₂ hκ_nonneg hκ_int
  have hmin : 0 < min (auxXi σMin α M R₁ κ * σMin ^ 2) (auxBeta σMin α M R₂ κ * σMin ^ 2) :=
    lt_min (mul_pos hxi (sq_pos_of_pos hσ)) (mul_pos hbeta (sq_pos_of_pos hσ))
  exact div_pos (lt_min hlam hmin) zero_lt_two

/-- Upper bound `contractionRate ... ≤ lam / 2`. -/
theorem contractionRate_le_half_lam (σMin α M R₁ R₂ lam : ℝ) (κ : ℝ → ℝ) :
    contractionRate σMin α M R₁ R₂ lam κ ≤ lam / 2 := by
  rw [contractionRate_def]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)

/-- Upper bound `contractionRate ... ≤ auxXi ... * σMin ^ 2 / 2`. -/
theorem contractionRate_le_half_xi_mul_sq (σMin α M R₁ R₂ lam : ℝ) (κ : ℝ → ℝ) :
    contractionRate σMin α M R₁ R₂ lam κ ≤ auxXi σMin α M R₁ κ * σMin ^ 2 / 2 := by
  rw [contractionRate_def]
  exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)

/-- Upper bound `contractionRate ... ≤ auxBeta ... * σMin ^ 2 / 2`. -/
theorem contractionRate_le_half_beta_mul_sq (σMin α M R₁ R₂ lam : ℝ) (κ : ℝ → ℝ) :
    contractionRate σMin α M R₁ R₂ lam κ ≤ auxBeta σMin α M R₂ κ * σMin ^ 2 / 2 := by
  rw [contractionRate_def]
  exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)

/-- Identity `2 * γ * C = ξ * σ_min² / 2` (`appendixGen.tex:209`). -/
theorem two_mul_auxGamma_mul (σMin α M R₁ : ℝ) {C : ℝ} (hC : 0 < C) (κ : ℝ → ℝ) :
    2 * auxGamma σMin α M R₁ C κ * C = auxXi σMin α M R₁ κ * σMin ^ 2 / 2 := by
  rw [auxGamma_def]
  have hC0 : C ≠ 0 := hC.ne'
  field_simp
  ring

/-- Lower bound `1 / 2 ≤ auxG σMin α M R₁ R₂ κ r` for `r ≥ 0` (`appendixGen.tex:20, 138`). -/
theorem auxG_ge_half (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 ≤ r) :
    1 / 2 ≤ auxG σMin α M R₁ R₂ κ r := by
  rw [auxG_apply]
  have hr1 : 0 ≤ min r R₁ := le_min hr hR₁.le
  have hr2 : 0 ≤ min r R₂ := le_min hr hR₂.le
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxVarphi_inv (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hr1)
    (intervalIntegrable_auxVarphi_inv hκ_int hr1 hR₁.le)
  have hrem1 : 0 ≤ ∫ s in min r R₁..R₁, (auxVarphi σMin α M κ s)⁻¹ :=
    intervalIntegral.integral_nonneg (min_le_right r R₁) fun s _ ↦
      inv_nonneg.mpr (auxVarphi_pos σMin α M κ s).le
  have hxi_pos : 0 < auxXi σMin α M R₁ κ := auxXi_pos hα hM hR₁ hκ_nonneg hκ_int
  have hprod1 :
      auxXi σMin α M R₁ κ * (∫ s in (0 : ℝ)..min r R₁, (auxVarphi σMin α M κ s)⁻¹) ≤ 1 := by
    calc
      auxXi σMin α M R₁ κ * (∫ s in (0 : ℝ)..min r R₁, (auxVarphi σMin α M κ s)⁻¹)
          ≤ auxXi σMin α M R₁ κ * (∫ s in (0 : ℝ)..R₁, (auxVarphi σMin α M κ s)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) hxi_pos.le
      _ = 1 := by
            rw [auxXi_def]
            exact inv_mul_cancel₀
              (integral_inv_auxVarphi_pos hα hM hR₁ hκ_nonneg hκ_int).ne'
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxPhi_div_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hr2)
    (intervalIntegrable_auxPhi_div_auxVarphi hκ_int hr2 hR₂.le)
  have hrem2 : 0 ≤ ∫ s in min r R₂..R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s :=
    intervalIntegral.integral_nonneg (min_le_right r R₂) fun s hs ↦
      div_nonneg (auxPhi_nonneg σMin α M κ (le_trans hr2 hs.1))
        (auxVarphi_pos σMin α M κ s).le
  have hbeta_pos : 0 < auxBeta σMin α M R₂ κ := auxBeta_pos hα hM hR₂ hκ_nonneg hκ_int
  have hprod2 :
      auxBeta σMin α M R₂ κ *
        (∫ s in (0 : ℝ)..min r R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s) ≤ 1 := by
    calc
      auxBeta σMin α M R₂ κ *
          (∫ s in (0 : ℝ)..min r R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s)
          ≤ auxBeta σMin α M R₂ κ *
            (∫ s in (0 : ℝ)..R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s) :=
            mul_le_mul_of_nonneg_left (by linarith) hbeta_pos.le
      _ = 1 := by
            rw [auxBeta_def]
            exact inv_mul_cancel₀
              (integral_auxPhi_div_auxVarphi_pos hα hM hR₂ hκ_nonneg hκ_int).ne'
  linarith

/-- Upper bound `auxG σMin α M R₁ R₂ κ r ≤ 1` for `r ≥ 0` (`appendixGen.tex:138`). -/
theorem auxG_le_one (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 ≤ r) :
    auxG σMin α M R₁ R₂ κ r ≤ 1 := by
  rw [auxG_apply]
  have hxi_pos : 0 < auxXi σMin α M R₁ κ := auxXi_pos hα hM hR₁ hκ_nonneg hκ_int
  have hbeta_pos : 0 < auxBeta σMin α M R₂ κ := auxBeta_pos hα hM hR₂ hκ_nonneg hκ_int
  have hi1 : 0 ≤ ∫ s in (0 : ℝ)..min r R₁, (auxVarphi σMin α M κ s)⁻¹ :=
    intervalIntegral.integral_nonneg (le_min hr hR₁.le) fun s _ ↦
      inv_nonneg.mpr (auxVarphi_pos σMin α M κ s).le
  have hi2 : 0 ≤ ∫ s in (0 : ℝ)..min r R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s :=
    intervalIntegral.integral_nonneg (le_min hr hR₂.le) fun s hs ↦
      div_nonneg (auxPhi_nonneg σMin α M κ hs.1) (auxVarphi_pos σMin α M κ s).le
  have ht1 : 0 ≤ (auxXi σMin α M R₁ κ / 4) *
      (∫ s in (0 : ℝ)..min r R₁, (auxVarphi σMin α M κ s)⁻¹) := by positivity
  have ht2 : 0 ≤ (auxBeta σMin α M R₂ κ / 4) *
      (∫ s in (0 : ℝ)..min r R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s) := by positivity
  linarith

/-- Antitonicity of `auxG σMin α M R₁ R₂ κ` on `[0, ∞)`. -/
theorem auxG_antitone (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    AntitoneOn (auxG σMin α M R₁ R₂ κ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  simp only [auxG_apply]
  have hr1 : 0 ≤ min r₁ R₁ := le_min hr₁ hR₁.le
  have hr2 : 0 ≤ min r₁ R₂ := le_min hr₁ hR₂.le
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxVarphi_inv (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hr1)
    (intervalIntegrable_auxVarphi_inv hκ_int hr1 (le_min hr₂ hR₁.le))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxPhi_div_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hr2)
    (intervalIntegrable_auxPhi_div_auxVarphi hκ_int hr2 (le_min hr₂ hR₂.le))
  have hrem1 : 0 ≤ ∫ s in min r₁ R₁..min r₂ R₁, (auxVarphi σMin α M κ s)⁻¹ :=
    intervalIntegral.integral_nonneg (min_le_min_right R₁ hle) fun s _ ↦
      inv_nonneg.mpr (auxVarphi_pos σMin α M κ s).le
  have hrem2 : 0 ≤ ∫ s in min r₁ R₂..min r₂ R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s :=
    intervalIntegral.integral_nonneg (min_le_min_right R₂ hle) fun s hs ↦
      div_nonneg (auxPhi_nonneg σMin α M κ (le_trans hr2 hs.1))
        (auxVarphi_pos σMin α M κ s).le
  have hxi_pos : 0 < auxXi σMin α M R₁ κ := auxXi_pos hα hM hR₁ hκ_nonneg hκ_int
  have hbeta_pos : 0 < auxBeta σMin α M R₂ κ := auxBeta_pos hα hM hR₂ hκ_nonneg hκ_int
  have ht1 :
      (auxXi σMin α M R₁ κ / 4) * (∫ s in (0 : ℝ)..min r₁ R₁, (auxVarphi σMin α M κ s)⁻¹) ≤
        (auxXi σMin α M R₁ κ / 4) * (∫ s in (0 : ℝ)..min r₂ R₁, (auxVarphi σMin α M κ s)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have ht2 :
      (auxBeta σMin α M R₂ κ / 4) *
          (∫ s in (0 : ℝ)..min r₁ R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s) ≤
        (auxBeta σMin α M R₂ κ / 4) *
          (∫ s in (0 : ℝ)..min r₂ R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Continuity of `auxG σMin α M R₁ R₂ κ` on `[0, ∞)`. -/
theorem continuousOn_auxG (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    ContinuousOn (auxG σMin α M R₁ R₂ κ) (Set.Ici 0) := by
  rw [auxG_def]
  have hprim1 := continuousOn_primitive_Ici fun _ hr ↦
    intervalIntegrable_auxVarphi_inv (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hr
  have hprim2 := continuousOn_primitive_Ici fun _ hr ↦
    intervalIntegrable_auxPhi_div_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hr
  have hcomp1 : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..min r R₁, (auxVarphi σMin α M κ s)⁻¹)
      (Set.Ici 0) :=
    hprim1.comp (continuous_id.min continuous_const).continuousOn (fun r hr ↦ le_min hr hR₁)
  have hcomp2 :
      ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..min r R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s)
        (Set.Ici 0) :=
    hprim2.comp (continuous_id.min continuous_const).continuousOn (fun r hr ↦ le_min hr hR₂)
  exact (continuousOn_const.sub (continuousOn_const.mul hcomp1)).sub
    (continuousOn_const.mul hcomp2)

end AuxiliaryWeights

end Papers.arxiv_2109_12198
