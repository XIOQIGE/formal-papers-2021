module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Li, Chung-Wei Liang, Chun-Yen Shen, "A
   weak type estimate for regular fractional sparse operators", arXiv:2109.01977,
   https://arxiv.org/abs/2109.01977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Bounds
public import PaperLib.MeasureTheory.Function.OrliczWeight
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import TauCeti.MeasureTheory.Covering.Vitali

/-!
# Superlinear Young Functions, Orlicz Maximal Averages, and Fractional Maximal Bounds

This module develops, under standard Lean axioms, the analytic Orlicz and fractional maximal
foundations for the endpoint weak-type theory of regular fractional sparse operators:

1. **Superlinear Young functions (`IsPaperYoungFunction`)**: real-valued convex monotone profiles
   `φ : ℝ → ℝ` on `[0, ∞)` satisfying `φ(0) = 0` and `lim_{t → ∞} φ(t) / t = ∞`, together with
   nonnegativity, coercivity, continuity on `[0, ∞)`, and compatibility with extended Young
   functions via `MeasureTheory.ofRealYoung`.
2. **Complementary Young functions (`complementaryYoung`)**: the Legendre–Fenchel conjugate
   `ψ(s) = sup_{t > 0} (s * t - φ(t))`, proving finiteness (`BddAbove`), Young-function closure
   `IsPaperYoungFunction (complementaryYoung φ)`, Young's inequality, and exact agreement with
   `MeasureTheory.youngComplement` under `MeasureTheory.ofRealYoung`.
3. **Positive-axis inverse (`youngInv`) and double-exponential series (`youngDoubleExpConst`)**:
   unique invertibility of Young functions on `(0, ∞)`, convexity submultiplicativity
   `θ * ψ⁻¹(y) ≤ ψ⁻¹(θ * y)` for `0 < θ ≤ 1`, the Domingo-Salazar–Lacey–Rey series
   `c_φ = ∑_{k=1}^∞ 1 / ψ⁻¹(2^{2^k})`, comparison of `1 / ψ⁻¹(1)` against `4 * c_φ`, and the
   canonical quadratic benchmark `φ(t) = t^2` with `c_φ < ∞`.
4. **Normalized Luxemburg set averages (`orliczSetNorm`) and Orlicz maximal operator
   (`orliczMaximalFunction`)**: subset measure-ratio scaling via star-shaped convexity and the
   localized Orlicz–Hölder density estimate on measurable subsets `E' ⊆ Q`.
5. **Euclidean fractional maximal estimates**: lower semicontinuity and Borel measurability of
   `orliczMaximalFunction`, the Fefferman–Stein weighted weak-type `(1, 1)` inequality for
   `MeasureTheory.fractionalMaximalFunction`, pointwise domination of `M_α w` by
   `2^(d + 3) * c_φ * M_α(M_φ w)`, and domination of cube-localized Orlicz averages by
   `M_α(M_φ w)` on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2109_01977.IsPaperYoungFunction`,
  `Papers.arxiv_2109_01977.IsPaperYoungFunction.continuousOn_Ici`,
  `Papers.arxiv_2109_01977.IsPaperYoungFunction.isYoungFunction_ofRealYoung`.
* `Papers.arxiv_2109_01977.complementaryYoung`,
  `Papers.arxiv_2109_01977.IsPaperYoungFunction.complementaryYoung`,
  `Papers.arxiv_2109_01977.IsPaperYoungFunction.ofRealYoung_complementaryYoung`.
* `Papers.arxiv_2109_01977.youngInv`,
  `Papers.arxiv_2109_01977.IsPaperYoungFunction.existsUnique_eq_of_pos`,
  `Papers.arxiv_2109_01977.IsPaperYoungFunction.mul_youngInv_le_of_le_one`,
  `Papers.arxiv_2109_01977.youngDoubleExpConst`,
  `Papers.arxiv_2109_01977.isPaperYoungFunction_sq`,
  `Papers.arxiv_2109_01977.youngDoubleExpConst_sq_lt_top`.
* `Papers.arxiv_2109_01977.orliczSetNorm`, `Papers.arxiv_2109_01977.orliczMaximalFunction`,
  `Papers.arxiv_2109_01977.IsPaperYoungFunction.orliczSetNorm_subset_le`,
  `Papers.arxiv_2109_01977.IsPaperYoungFunction.setLIntegral_div_le_youngInv_mul_orliczSetNorm`.
* `Papers.arxiv_2109_01977.lowerSemicontinuous_orliczMaximalFunction`,
  `Papers.arxiv_2109_01977.measurable_orliczMaximalFunction`,
  `Papers.arxiv_2109_01977.mul_withDensity_lt_fractionalMaximalFunction_le`,
  `Papers.arxiv_2109_01977.fractionalMaximalFunction_le_const_mul_orlicz`,
  `Papers.arxiv_2109_01977.cubeOrliczDomConst`,
  `Papers.arxiv_2109_01977.rpow_volume_mul_orliczSetNorm_le_fractionalMaximalFunction`.

## Source correspondence

Corresponds to `main.tex`:
* Lines 119–124 (Section 1): superlinear Young functions `φ`, positive-axis inverse `φ⁻¹`, and
  complementary Young function `ψ(s) = sup_{t > 0} {s t - φ(t)}`.
* Lines 127–135, 151–153 (Section 1, Theorem 1.1): double-exponential constant `c_φ`, Luxemburg
  ball-average Orlicz maximal operator `M_φ`, and comparison between `M_α w` and `M_α(M_φ w)`.
* Lines 217–231, 295–298 (Section 3, proof of Theorem 1.1 and Lemma 3.1): Fefferman–Stein weighted
  weak-type `(1, 1)` bound `(3.1)` for `M_α` and localized Orlicz–Hölder domination on sparse cube
  remainders.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2109_01977

/-! ### 1. Superlinear Young Functions on `[0, ∞)` -/

section PaperYoungFunctions

/-- A real-valued profile `φ : ℝ → ℝ` is a superlinear *Young function* on `[0, ∞)` if `φ 0 = 0`,
`φ` is convex and monotone increasing on `[0, ∞)`, and `φ t / t → ∞` as `t → ∞`. -/
def IsPaperYoungFunction (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) φ ∧ MonotoneOn φ (Set.Ici 0) ∧
    Filter.Tendsto (fun t ↦ φ t / t) Filter.atTop Filter.atTop

/-- Unfolding equivalence for `IsPaperYoungFunction`. -/
@[simp, grind =] theorem isPaperYoungFunction_iff {φ : ℝ → ℝ} :
    IsPaperYoungFunction φ ↔ φ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) φ ∧ MonotoneOn φ (Set.Ici 0) ∧
      Filter.Tendsto (fun t ↦ φ t / t) Filter.atTop Filter.atTop := by rfl

/-- Every `IsPaperYoungFunction` vanishes at `0`. -/
theorem IsPaperYoungFunction.map_zero {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) : φ 0 = 0 := hφ.1
/-- Convexity of `IsPaperYoungFunction` on `[0, ∞)`. -/
theorem IsPaperYoungFunction.convexOn {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) :
    ConvexOn ℝ (Set.Ici 0) φ := hφ.2.1
/-- Monotonicity of `IsPaperYoungFunction` on `[0, ∞)`. -/
theorem IsPaperYoungFunction.monotoneOn {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) :
    MonotoneOn φ (Set.Ici 0) := hφ.2.2.1
/-- Superlinear growth `φ t / t → ∞` as `t → ∞` for `IsPaperYoungFunction`. -/
theorem IsPaperYoungFunction.tendsto_div_atTop {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) :
    Filter.Tendsto (fun t ↦ φ t / t) Filter.atTop Filter.atTop := hφ.2.2.2

/-- Nonnegativity of `φ t` on `[0, ∞)` for a Young function `φ`. -/
theorem IsPaperYoungFunction.nonneg {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ φ t :=
  hφ.map_zero ▸ hφ.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

/-- Star-shaped convexity bound `φ (θ * t) ≤ θ * φ t` for `0 ≤ θ ≤ 1` and `0 ≤ t`. -/
theorem IsPaperYoungFunction.map_mul_le_of_le_one {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) : φ (θ * t) ≤ θ * φ t := by
  have hc := hφ.convexOn.2 (mem_Ici.2 le_rfl) (mem_Ici.2 ht)
    (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel 1 θ)
  simpa [smul_eq_mul, hφ.map_zero] using hc

/-- Coercivity `φ t → ∞` as `t → ∞` for any superlinear Young function `φ`. -/
theorem IsPaperYoungFunction.tendsto_atTop {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) :
    Filter.Tendsto φ Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono' atTop ?_ hφ.tendsto_div_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact div_le_self (hφ.nonneg (zero_le_one.trans ht)) ht

/-- Every `IsPaperYoungFunction` is continuous on `[0, ∞)`. -/
theorem IsPaperYoungFunction.continuousOn_Ici {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) :
    ContinuousOn φ (Set.Ici 0) := by
  refine hφ.convexOn.continuousOn_Ici ?_
  rw [ContinuousWithinAt, hφ.map_zero]
  have hlin : Tendsto (fun x : ℝ ↦ x * φ 1) (𝓝[≥] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ x * φ 1) := continuous_id.mul continuous_const
    simpa using (hcont.continuousWithinAt (s := Ici 0) (x := 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx using hφ.nonneg hx
  · filter_upwards [Ico_mem_nhdsGE zero_lt_one] with x hx
    simpa using hφ.map_mul_le_of_le_one hx.1 hx.2.le zero_le_one

/-- Lifting an `IsPaperYoungFunction` via `MeasureTheory.ofRealYoung` produces an extended Young
function `MeasureTheory.IsYoungFunction`. -/
theorem IsPaperYoungFunction.isYoungFunction_ofRealYoung {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) :
    MeasureTheory.IsYoungFunction (MeasureTheory.ofRealYoung φ) :=
  MeasureTheory.isYoungFunction_ofRealYoung_of_superlinear hφ.map_zero hφ.convexOn
    hφ.continuousOn_Ici (fun _ ht ↦ hφ.nonneg ht) hφ.tendsto_div_atTop

end PaperYoungFunctions

/-! ### 2. Complementary Young Functions (`complementaryYoung`) -/

section ComplementaryYoung

/-- The Legendre–Fenchel complementary Young function
`ψ(s) = sup_{t > 0} (s * t - φ(t))` of `φ : ℝ → ℝ`. -/
noncomputable def complementaryYoung (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ s * t - φ t) '' Set.Ioi 0)

/-- Definitional unfolding of `complementaryYoung`. -/
theorem complementaryYoung_def (φ : ℝ → ℝ) :
    complementaryYoung φ = fun s : ℝ ↦ sSup ((fun t : ℝ ↦ s * t - φ t) '' Set.Ioi 0) := by rfl

/-- Pointwise evaluation of `complementaryYoung`. -/
@[simp, grind =] theorem complementaryYoung_apply (φ : ℝ → ℝ) (s : ℝ) :
    complementaryYoung φ s = sSup ((fun t : ℝ ↦ s * t - φ t) '' Set.Ioi 0) := by rfl

private lemma complementaryYoung_set_nonempty (φ : ℝ → ℝ) (s : ℝ) :
    ((fun t : ℝ ↦ s * t - φ t) '' Set.Ioi 0).Nonempty := ⟨s * 1 - φ 1, 1, zero_lt_one, rfl⟩

/-- Superlinearity of `φ` guarantees that `{s * t - φ t | t > 0}` is bounded above for every
`s : ℝ`, so `complementaryYoung φ` is finite-valued everywhere. -/
theorem IsPaperYoungFunction.bddAbove_complementaryYoung_set {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) (s : ℝ) :
    BddAbove ((fun t : ℝ ↦ s * t - φ t) '' Set.Ioi 0) := by
  obtain ⟨T₀, hTs⟩ :=
    eventually_atTop.1 (hφ.tendsto_div_atTop.eventually (eventually_ge_atTop |s|))
  let T : ℝ := max 1 T₀
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 T₀)
  refine ⟨|s| * T, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t T with hle | hgt
  · have h1 : s * t ≤ |s| * T := (le_abs_self (s * t)).trans ((abs_mul s t).trans_le
      (by rw [abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hle (abs_nonneg s)))
    linarith [hφ.nonneg ht.le]
  · have hdiv : |s| ≤ φ t / t := hTs t ((le_max_right 1 T₀).trans hgt.le)
    have hmul : s * t ≤ φ t :=
      (mul_le_mul_of_nonneg_right (le_abs_self s) ht.le).trans ((le_div_iff₀ ht).1 hdiv)
    linarith [mul_nonneg (abs_nonneg s) hT0.le]

/-- Monotonicity of `complementaryYoung φ` on `ℝ` for a superlinear Young function `φ`. -/
theorem IsPaperYoungFunction.monotone_complementaryYoung {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) : Monotone (complementaryYoung φ) := by
  intro s₁ s₂ hs; rw [complementaryYoung_apply]
  refine csSup_le (complementaryYoung_set_nonempty φ s₁) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hs ht.le) (φ t)).trans
    (le_csSup (hφ.bddAbove_complementaryYoung_set s₂) ⟨t, ht, rfl⟩)

/-- At `0`, the complementary Young function vanishes: `complementaryYoung φ 0 = 0`. -/
theorem IsPaperYoungFunction.complementaryYoung_zero {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) :
    complementaryYoung φ 0 = 0 := by
  refine le_antisymm ?_ (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  · rw [complementaryYoung_apply]
    refine csSup_le (complementaryYoung_set_nonempty φ 0) ?_
    rintro _ ⟨t, ht, rfl⟩; linarith [hφ.nonneg ht.le]
  · have hcont : ContinuousWithinAt φ (Ioi 0) 0 :=
      (hφ.continuousOn_Ici 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
    rw [ContinuousWithinAt, hφ.map_zero] at hcont
    obtain ⟨t, ht_lt, ht_pos⟩ :=
      ((hcont.eventually (Iio_mem_nhds hε)).and self_mem_nhdsWithin).exists
    have hmem : 0 * t - φ t ≤ complementaryYoung φ 0 :=
      le_csSup (hφ.bddAbove_complementaryYoung_set 0) ⟨t, ht_pos, rfl⟩
    linarith [mem_Iio.1 ht_lt]

/-- Nonnegativity of `complementaryYoung φ s` for `0 ≤ s`. -/
theorem IsPaperYoungFunction.complementaryYoung_nonneg {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ complementaryYoung φ s :=
  hφ.complementaryYoung_zero ▸ hφ.monotone_complementaryYoung hs

/-- Young's inequality `s * t ≤ φ t + complementaryYoung φ s` for `0 ≤ s` and `0 ≤ t`. -/
theorem IsPaperYoungFunction.mul_le_add_complementaryYoung {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s * t ≤ φ t + complementaryYoung φ s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [mul_zero, hφ.map_zero, zero_add]; exact hφ.complementaryYoung_nonneg hs
  · have hmem : s * t - φ t ≤ complementaryYoung φ s :=
      le_csSup (hφ.bddAbove_complementaryYoung_set s) ⟨t, ht_pos, rfl⟩
    linarith

/-- The complementary function `complementaryYoung φ` of any `IsPaperYoungFunction φ` is itself an
`IsPaperYoungFunction`. -/
theorem IsPaperYoungFunction.complementaryYoung {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) :
    IsPaperYoungFunction (Papers.arxiv_2109_01977.complementaryYoung φ) := by
  refine ⟨hφ.complementaryYoung_zero, ⟨convex_Ici 0, ?_⟩,
    hφ.monotone_complementaryYoung.monotoneOn _, ?_⟩
  · intro s₁ _ s₂ _ a b ha hb hab; simp only [smul_eq_mul]; rw [complementaryYoung_apply]
    refine csSup_le (complementaryYoung_set_nonempty φ (a * s₁ + b * s₂)) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := le_csSup (hφ.bddAbove_complementaryYoung_set s₁) ⟨t, ht, rfl⟩
    have h2 := le_csSup (hφ.bddAbove_complementaryYoung_set s₂) ⟨t, ht, rfl⟩
    have hid : (a * s₁ + b * s₂) * t - φ t = a * (s₁ * t - φ t) + b * (s₂ * t - φ t) := by
      calc (a * s₁ + b * s₂) * t - φ t
          = (a * s₁ + b * s₂) * t - (a + b) * φ t := by rw [hab, one_mul]
        _ = a * (s₁ * t - φ t) + b * (s₂ * t - φ t) := by ring
    dsimp only; rw [hid]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · rw [tendsto_atTop_atTop]; intro B
    let t : ℝ := max 1 (B + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htB : B + 1 ≤ t := le_max_right _ _
    refine ⟨max 1 (φ t), fun s hs ↦ ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs)
    have hφt_le : φ t ≤ s := (le_max_right _ _).trans hs
    rw [le_div_iff₀ hs_pos]
    exact (by nlinarith : B * s ≤ s * t - φ t).trans
      (le_csSup (hφ.bddAbove_complementaryYoung_set s) ⟨t, ht_pos, rfl⟩)

/-- Lifting `complementaryYoung φ` via `MeasureTheory.ofRealYoung` agrees identically with the
extended Legendre–Fenchel conjugate
`MeasureTheory.youngComplement (MeasureTheory.ofRealYoung φ)`. -/
theorem IsPaperYoungFunction.ofRealYoung_complementaryYoung {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) :
    MeasureTheory.ofRealYoung (Papers.arxiv_2109_01977.complementaryYoung φ) =
      MeasureTheory.youngComplement (MeasureTheory.ofRealYoung φ) := by
  ext s; rw [MeasureTheory.ofRealYoung_apply, MeasureTheory.youngComplement_apply]
  refine le_antisymm ?_ (iSup_le fun u ↦ ?_)
  · rcases eq_or_lt_of_le (hφ.complementaryYoung_nonneg s.coe_nonneg) with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero]; exact zero_le
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set δ : ℝ := min (ε : ℝ) (Papers.arxiv_2109_01977.complementaryYoung φ (s : ℝ) / 2)
      have hδ_pos : 0 < δ := lt_min (NNReal.coe_pos.2 hε) (half_pos hpos)
      obtain ⟨_, ⟨t, ht, rfl⟩, ht_gt⟩ := (lt_csSup_iff (hφ.bddAbove_complementaryYoung_set s)
        (complementaryYoung_set_nonempty φ s)).1 (sub_lt_self _ hδ_pos)
      dsimp only at ht_gt; rw [← complementaryYoung_apply] at ht_gt
      have hval_pos : 0 < (s : ℝ) * t - φ t := by
        linarith [min_le_right (ε : ℝ)
          (Papers.arxiv_2109_01977.complementaryYoung φ (s : ℝ) / 2)]
      let u : ℝ≥0 := ⟨t, ht.le⟩
      have hterm_le : ENNReal.ofReal ((s : ℝ) * t - φ t) ≤
          ⨆ v : ℝ≥0, ((v : ℝ≥0∞) * (s : ℝ≥0∞) - MeasureTheory.ofRealYoung φ v) := by
        have heq : ENNReal.ofReal ((s : ℝ) * t - φ t) =
            (u : ℝ≥0∞) * (s : ℝ≥0∞) - MeasureTheory.ofRealYoung φ u := by
          rw [MeasureTheory.ofRealYoung_apply, ENNReal.ofReal_sub _ (hφ.nonneg ht.le),
            mul_comm (s : ℝ) t, ENNReal.ofReal_mul ht.le, show (t : ℝ) = (u : ℝ) from rfl,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
        exact heq ▸ le_iSup
          (fun v : ℝ≥0 ↦ (v : ℝ≥0∞) * (s : ℝ≥0∞) - MeasureTheory.ofRealYoung φ v) u
      calc ENNReal.ofReal (Papers.arxiv_2109_01977.complementaryYoung φ (s : ℝ))
          ≤ ENNReal.ofReal (((s : ℝ) * t - φ t) + δ) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal ((s : ℝ) * t - φ t) + ENNReal.ofReal δ :=
            ENNReal.ofReal_add hval_pos.le hδ_pos.le
        _ ≤ (⨆ v : ℝ≥0, ((v : ℝ≥0∞) * (s : ℝ≥0∞) - MeasureTheory.ofRealYoung φ v)) +
              (ε : ℝ≥0∞) :=
            add_le_add hterm_le ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq
              ENNReal.ofReal_coe_nnreal)
  · rw [MeasureTheory.ofRealYoung_apply, tsub_le_iff_left]
    calc (u : ℝ≥0∞) * (s : ℝ≥0∞) = ENNReal.ofReal ((s : ℝ) * (u : ℝ)) := by
          rw [mul_comm (s : ℝ) (u : ℝ), ENNReal.ofReal_mul u.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (φ (u : ℝ) + Papers.arxiv_2109_01977.complementaryYoung φ (s : ℝ)) :=
          ENNReal.ofReal_le_ofReal (hφ.mul_le_add_complementaryYoung s.coe_nonneg u.coe_nonneg)
      _ = ENNReal.ofReal (φ (u : ℝ)) +
            ENNReal.ofReal (Papers.arxiv_2109_01977.complementaryYoung φ (s : ℝ)) :=
          ENNReal.ofReal_add (hφ.nonneg u.coe_nonneg) (hφ.complementaryYoung_nonneg s.coe_nonneg)

end ComplementaryYoung

/-! ### 3. Exact Inverse on `(0, ∞)` and the Double-Exponential Constant `youngDoubleExpConst` -/

section YoungInverseAndDoubleExpConst

/-- Every `IsPaperYoungFunction` attains each positive value `y > 0` at a unique `s ≥ 0`. -/
theorem IsPaperYoungFunction.existsUnique_eq_of_pos {ψ : ℝ → ℝ} (hψ : IsPaperYoungFunction ψ)
    {y : ℝ} (hy : 0 < y) : ∃! s : ℝ, 0 ≤ s ∧ ψ s = y := by
  have hstrict : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ < s₂ → ψ s₁ = y → ψ s₂ = y → False := by
    intro s₁ s₂ hs₁ hs₁₂ heq₁ heq₂
    have hs₂_pos : 0 < s₂ := hs₁.trans_lt hs₁₂
    have hθ1 : s₁ / s₂ < 1 := (div_lt_one hs₂_pos).2 hs₁₂
    have hconv := hψ.map_mul_le_of_le_one (div_nonneg hs₁ hs₂_pos.le) hθ1.le hs₂_pos.le
    rw [div_mul_cancel₀ s₁ hs₂_pos.ne', heq₁, heq₂] at hconv
    linarith [mul_lt_mul_of_pos_right hθ1 hy]
  obtain ⟨b, hb0, hby⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hψ.tendsto_atTop.eventually (eventually_ge_atTop y))).exists
  obtain ⟨s, hs_mem, hψs⟩ :=
    intermediate_value_Icc hb0 (hψ.continuousOn_Ici.mono Icc_subset_Ici_self)
      ⟨by rw [hψ.map_zero]; exact hy.le, hby⟩
  refine ⟨s, ⟨hs_mem.1, hψs⟩, fun s' ⟨hs'0, hψs'⟩ ↦ ?_⟩
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · exact (hstrict hs'0 hlt hψs' hψs).elim
  · rfl
  · exact (hstrict hs_mem.1 hgt hψs hψs').elim

/-- The positive-axis inverse `youngInv ψ y` of a Young function `ψ`, equal to
`inf {s ≥ 0 | y ≤ ψ s}` for `y > 0` and `0` for `y ≤ 0`. -/
noncomputable def youngInv (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then sInf {s : ℝ | 0 ≤ s ∧ y ≤ ψ s} else 0

/-- Definitional unfolding of `youngInv`. -/
theorem youngInv_def (ψ : ℝ → ℝ) (y : ℝ) :
    youngInv ψ y = if 0 < y then sInf {s : ℝ | 0 ≤ s ∧ y ≤ ψ s} else 0 := by rfl

/-- For `y ≤ 0`, `youngInv ψ y = 0`. -/
theorem youngInv_of_nonpos {ψ : ℝ → ℝ} {y : ℝ} (hy : y ≤ 0) : youngInv ψ y = 0 := by
  rw [youngInv_def, ite_eq_right_iff]; exact fun hpos ↦ (not_lt_of_ge hy hpos).elim

/-- At `0`, `youngInv ψ 0 = 0`. -/
@[simp, grind =] theorem youngInv_zero (ψ : ℝ → ℝ) : youngInv ψ 0 = 0 :=
  youngInv_of_nonpos le_rfl

private lemma setOf_le_eq_Ici_of_pos {ψ : ℝ → ℝ} (hψ : IsPaperYoungFunction ψ) {y s₀ : ℝ}
    (hy : 0 < y) (hs₀ : 0 ≤ s₀) (heq : ψ s₀ = y) :
    {s : ℝ | 0 ≤ s ∧ y ≤ ψ s} = Set.Ici s₀ := by
  obtain ⟨_, _, huniq⟩ := hψ.existsUnique_eq_of_pos hy
  ext s; simp only [mem_ofPred_eq, mem_Ici]
  refine ⟨fun ⟨hs, hys⟩ ↦ ?_, fun hle ↦
    ⟨hs₀.trans hle, heq ▸ hψ.monotoneOn (mem_Ici.2 hs₀) (mem_Ici.2 (hs₀.trans hle)) hle⟩⟩
  by_contra! hlt
  obtain ⟨u, hu_mem, hψu⟩ :=
    intermediate_value_Icc hs (hψ.continuousOn_Ici.mono Icc_subset_Ici_self)
      ⟨by rw [hψ.map_zero]; exact hy.le, hys⟩
  linarith [hu_mem.2, (huniq u ⟨hu_mem.1, hψu⟩).trans (huniq s₀ ⟨hs₀, heq⟩).symm]

/-- Inversion characterization on `(0, ∞)`: for `0 < y` and `0 ≤ s`,
`youngInv ψ y = s ↔ ψ s = y`. -/
theorem IsPaperYoungFunction.youngInv_eq_iff {ψ : ℝ → ℝ} (hψ : IsPaperYoungFunction ψ) {y s : ℝ}
    (hy : 0 < y) (hs : 0 ≤ s) : youngInv ψ y = s ↔ ψ s = y := by
  obtain ⟨s₀, ⟨hs₀_nn, hs₀_eq⟩, huniq⟩ := hψ.existsUnique_eq_of_pos hy
  have hinv_eq : youngInv ψ y = s₀ := by
    rw [youngInv_def, ite_eq_left_iff.2 fun h ↦ (h hy).elim,
      setOf_le_eq_Ici_of_pos hψ hy hs₀_nn hs₀_eq, csInf_Ici]
  rw [hinv_eq]; exact ⟨fun h ↦ h ▸ hs₀_eq, fun h ↦ (huniq s ⟨hs, h⟩).symm⟩

/-- Right-inverse identity `ψ (youngInv ψ y) = y` for all `y ≥ 0`. -/
theorem IsPaperYoungFunction.apply_youngInv {ψ : ℝ → ℝ} (hψ : IsPaperYoungFunction ψ) {y : ℝ}
    (hy : 0 ≤ y) : ψ (youngInv ψ y) = y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [hψ.map_zero]
  · obtain ⟨s₀, ⟨hs₀_nn, hs₀_eq⟩, _⟩ := hψ.existsUnique_eq_of_pos hy_pos
    rw [(hψ.youngInv_eq_iff hy_pos hs₀_nn).2 hs₀_eq, hs₀_eq]

/-- Strict positivity `0 < youngInv ψ y` for `0 < y`. -/
theorem IsPaperYoungFunction.youngInv_pos {ψ : ℝ → ℝ} (hψ : IsPaperYoungFunction ψ) {y : ℝ}
    (hy : 0 < y) : 0 < youngInv ψ y := by
  obtain ⟨s₀, ⟨hs₀_nn, hs₀_eq⟩, _⟩ := hψ.existsUnique_eq_of_pos hy
  rw [(hψ.youngInv_eq_iff hy hs₀_nn).2 hs₀_eq]
  refine lt_of_le_of_ne hs₀_nn fun h0 ↦ hy.ne ?_
  rw [← h0, hψ.map_zero] at hs₀_eq; exact hs₀_eq

/-- Nonnegativity `0 ≤ youngInv ψ y` for all `y : ℝ`. -/
theorem IsPaperYoungFunction.youngInv_nonneg {ψ : ℝ → ℝ} (hψ : IsPaperYoungFunction ψ) (y : ℝ) :
    0 ≤ youngInv ψ y := by
  rcases le_or_gt y 0 with hy | hy
  · simp [youngInv_of_nonpos hy]
  · exact (hψ.youngInv_pos hy).le

/-- Strict monotonicity of `youngInv ψ` on `(0, ∞)`. -/
theorem IsPaperYoungFunction.strictMonoOn_youngInv_Ioi {ψ : ℝ → ℝ}
    (hψ : IsPaperYoungFunction ψ) : StrictMonoOn (youngInv ψ) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂; by_contra! hle
  have hmono := hψ.monotoneOn (mem_Ici.2 (hψ.youngInv_nonneg y₂))
    (mem_Ici.2 (hψ.youngInv_nonneg y₁)) hle
  rw [hψ.apply_youngInv (mem_Ioi.1 hy₂).le, hψ.apply_youngInv (mem_Ioi.1 hy₁).le] at hmono
  exact (not_le_of_gt hy₁₂) hmono

/-- Monotonicity of `youngInv ψ` on `[0, ∞)`. -/
theorem IsPaperYoungFunction.monotoneOn_youngInv_Ici {ψ : ℝ → ℝ}
    (hψ : IsPaperYoungFunction ψ) : MonotoneOn (youngInv ψ) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ _ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le (mem_Ici.1 hy₁) with rfl | hy₁_pos
    · simpa using hψ.youngInv_nonneg y₂
    · exact (hψ.strictMonoOn_youngInv_Ioi hy₁_pos (hy₁_pos.trans hlt) hlt).le

/-- Upper-bound characterization: if `0 < y`, `0 ≤ s`, and `ψ s ≤ y`, then `s ≤ youngInv ψ y`. -/
theorem IsPaperYoungFunction.le_youngInv_of_apply_le {ψ : ℝ → ℝ} (hψ : IsPaperYoungFunction ψ)
    {y s : ℝ} (hy : 0 < y) (hs : 0 ≤ s) (hle : ψ s ≤ y) : s ≤ youngInv ψ y := by
  by_contra! hgt
  have hge := hψ.monotoneOn (mem_Ici.2 (hψ.youngInv_nonneg y)) (mem_Ici.2 hs) hgt.le
  rw [hψ.apply_youngInv hy.le] at hge
  exact hgt.ne ((hψ.youngInv_eq_iff hy hs).2 (le_antisymm hle hge))

/-- Submultiplicative lower bound for `youngInv ψ` under contraction: for `0 < θ ≤ 1` and `0 < y`,
`θ * youngInv ψ y ≤ youngInv ψ (θ * y)`. -/
theorem IsPaperYoungFunction.mul_youngInv_le_of_le_one {ψ : ℝ → ℝ} (hψ : IsPaperYoungFunction ψ)
    {θ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hy : 0 < y) :
    θ * youngInv ψ y ≤ youngInv ψ (θ * y) :=
  hψ.le_youngInv_of_apply_le (mul_pos hθ0 hy) (mul_nonneg hθ0.le (hψ.youngInv_nonneg y)) <|
    (hψ.map_mul_le_of_le_one hθ0.le hθ1 (hψ.youngInv_nonneg y)).trans_eq
      (by rw [hψ.apply_youngInv hy.le])

/-- The Domingo-Salazar–Lacey–Rey double-exponential Young series
`c_φ = ∑_{k=1}^∞ 1 / ψ⁻¹(2^{2^k})`, indexed on `k : ℕ` via `k + 1`. -/
noncomputable def youngDoubleExpConst (φ : ℝ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1))))

/-- Definitional unfolding of `youngDoubleExpConst`. -/
theorem youngDoubleExpConst_def (φ : ℝ → ℝ) :
    youngDoubleExpConst φ =
      ∑' k : ℕ, ENNReal.ofReal (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) := by
  rfl

/-- Each `k`-th summand of `youngDoubleExpConst φ` is bounded above by `youngDoubleExpConst φ`. -/
theorem term_le_youngDoubleExpConst (φ : ℝ → ℝ) (k : ℕ) :
    ENNReal.ofReal (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) ≤
      youngDoubleExpConst φ := by
  rw [youngDoubleExpConst_def]
  exact le_tsum
    (fun j : ℕ ↦ ENNReal.ofReal (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (j + 1))))) k

/-- Dot-notation summand bound for `IsPaperYoungFunction` in reciprocal `ENNReal.ofReal` form. -/
theorem IsPaperYoungFunction.term_le_youngDoubleExpConst {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) (k : ℕ) :
    (ENNReal.ofReal (youngInv (Papers.arxiv_2109_01977.complementaryYoung φ)
      ((2 : ℝ) ^ (2 ^ (k + 1)))))⁻¹ ≤ youngDoubleExpConst φ := by
  rw [← ENNReal.ofReal_inv_of_pos (hφ.complementaryYoung.youngInv_pos (by positivity)), ← one_div]
  exact Papers.arxiv_2109_01977.term_le_youngDoubleExpConst φ k

/-- Strict positivity `0 < youngDoubleExpConst φ` for any `IsPaperYoungFunction φ`. -/
theorem IsPaperYoungFunction.youngDoubleExpConst_pos {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) :
    0 < youngDoubleExpConst φ :=
  (ENNReal.ofReal_pos.2 (one_div_pos.2
    (hφ.complementaryYoung.youngInv_pos (by positivity)))).trans_le
      (Papers.arxiv_2109_01977.term_le_youngDoubleExpConst φ 0)

/-- Comparing `1 / ψ⁻¹(1)` against the `k = 0` (`2^(2^1) = 4`) summand of `youngDoubleExpConst φ`
yields `ENNReal.ofReal (1 / ψ⁻¹(1)) ≤ 4 * youngDoubleExpConst φ`. -/
theorem IsPaperYoungFunction.inv_youngInv_one_le_four_mul_youngDoubleExpConst {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) :
    ENNReal.ofReal (1 / youngInv (Papers.arxiv_2109_01977.complementaryYoung φ) 1) ≤
      4 * youngDoubleExpConst φ := by
  let ψ := Papers.arxiv_2109_01977.complementaryYoung φ
  have hψ : IsPaperYoungFunction ψ := hφ.complementaryYoung
  have h1_pos : 0 < youngInv ψ 1 := hψ.youngInv_pos one_pos
  have h4_pos : 0 < youngInv ψ 4 := hψ.youngInv_pos (by norm_num)
  have hsub : (1 / 4 : ℝ) * youngInv ψ 4 ≤ youngInv ψ 1 := by
    simpa using hψ.mul_youngInv_le_of_le_one (θ := 1 / 4) (y := 4)
      (by norm_num) (by norm_num) (by norm_num)
  have hdiv : 1 / youngInv ψ 1 ≤ 4 * (1 / youngInv ψ 4) := by
    rw [div_le_iff₀ h1_pos]
    have hmul : 1 ≤ (4 / youngInv ψ 4) * youngInv ψ 1 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h4_pos]; linarith
    linarith [show 4 * (1 / youngInv ψ 4) * youngInv ψ 1 = (4 / youngInv ψ 4) * youngInv ψ 1
      by ring]
  calc ENNReal.ofReal (1 / youngInv ψ 1)
      ≤ ENNReal.ofReal (4 * (1 / youngInv ψ 4)) := ENNReal.ofReal_le_ofReal hdiv
    _ = 4 * ENNReal.ofReal (1 / youngInv ψ ((2 : ℝ) ^ (2 ^ (0 + 1)))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; norm_num
    _ ≤ 4 * youngDoubleExpConst φ :=
        mul_le_mul_of_nonneg_left (Papers.arxiv_2109_01977.term_le_youngDoubleExpConst φ 0)
          zero_le

/-- Finiteness of `youngDoubleExpConst φ` is equivalent to real summability of
`k ↦ 1 / ψ⁻¹(2^(2^(k + 1)))`. -/
theorem IsPaperYoungFunction.youngDoubleExpConst_lt_top_iff_summable {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) :
    youngDoubleExpConst φ < ∞ ↔
      Summable (fun k : ℕ ↦ 1 / youngInv (Papers.arxiv_2109_01977.complementaryYoung φ)
        ((2 : ℝ) ^ (2 ^ (k + 1)))) := by
  let f : ℕ → ℝ := fun k ↦
    1 / youngInv (Papers.arxiv_2109_01977.complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ one_div_nonneg.2 (hφ.complementaryYoung.youngInv_nonneg _)
  refine ⟨fun hlt ↦ ?_, Summable.tsum_ofReal_lt_top⟩
  rw [youngDoubleExpConst_def] at hlt
  exact (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hlt.ne)).congr fun k ↦
    Real.coe_toNNReal (f k) (hf_nn k)

/-- Benchmark Young function: the quadratic profile `t ↦ t ^ 2` satisfies `IsPaperYoungFunction`. -/
theorem isPaperYoungFunction_sq : IsPaperYoungFunction (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨by norm_num, convexOn_pow 2, fun a ha b _ hab ↦ pow_le_pow_left₀ ha hab 2,
    tendsto_id.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [id_eq]; rw [sq, mul_div_cancel_right₀ t ht.ne']

/-- Explicit Legendre–Fenchel complement of `t ↦ t ^ 2` on `[0, ∞)`:
`complementaryYoung (fun t ↦ t ^ 2) s = s ^ 2 / 4`. -/
theorem complementaryYoung_sq_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    complementaryYoung (fun t : ℝ ↦ t ^ 2) s = s ^ 2 / 4 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [isPaperYoungFunction_sq.complementaryYoung_zero]; norm_num
  · refine le_antisymm ?_ ?_
    · rw [complementaryYoung_apply]
      refine csSup_le (complementaryYoung_set_nonempty _ s) ?_
      rintro _ ⟨t, _, rfl⟩; nlinarith [sq_nonneg (t - s / 2)]
    · have hmem : s * (s / 2) - (s / 2) ^ 2 ≤ complementaryYoung (fun t : ℝ ↦ t ^ 2) s :=
        le_csSup (isPaperYoungFunction_sq.bddAbove_complementaryYoung_set s)
          ⟨s / 2, half_pos hs_pos, rfl⟩
      linarith

/-- Explicit positive-axis inverse of `complementaryYoung (fun t ↦ t ^ 2)`:
`youngInv (complementaryYoung (fun t ↦ t ^ 2)) y = 2 * √y` for `0 < y`. -/
theorem youngInv_complementaryYoung_sq_of_pos {y : ℝ} (hy : 0 < y) :
    youngInv (complementaryYoung (fun t : ℝ ↦ t ^ 2)) y = 2 * Real.sqrt y := by
  rw [isPaperYoungFunction_sq.complementaryYoung.youngInv_eq_iff hy (by positivity),
    complementaryYoung_sq_of_nonneg (by positivity)]
  calc (2 * Real.sqrt y) ^ 2 / 4 = (Real.sqrt y) ^ 2 := by ring
    _ = y := Real.sq_sqrt hy.le

/-- Benchmark finiteness: `youngDoubleExpConst (fun t ↦ t ^ 2) < ∞`. -/
theorem youngDoubleExpConst_sq_lt_top : youngDoubleExpConst (fun t : ℝ ↦ t ^ 2) < ∞ := by
  rw [isPaperYoungFunction_sq.youngDoubleExpConst_lt_top_iff_summable]
  refine Summable.of_nonneg_of_le
    (fun k ↦ one_div_nonneg.2 (isPaperYoungFunction_sq.complementaryYoung.youngInv_nonneg _))
    (fun k ↦ ?_) summable_geometric_two
  rw [youngInv_complementaryYoung_sq_of_pos (by positivity)]
  have hsq : ((2 : ℝ) ^ (2 ^ (k + 1))) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by
    rw [← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring]
  rw [hsq, Real.sqrt_sq (by positivity), one_div_pow,
    one_div_le_one_div (by positivity) (by positivity)]
  have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ k) :=
    pow_le_pow_right₀ one_le_two (Nat.lt_two_pow_self (n := k)).le
  linarith [pow_pos (two_pos : (0 : ℝ) < 2) (2 ^ k)]

end YoungInverseAndDoubleExpConst

/-! ### 4. Normalized Luxemburg Set Averages and the Orlicz Maximal Operator -/

section OrliczMaximal

/-- The normalized Luxemburg `φ`-average `‖w‖_{φ, S}` of `w : X → ℝ` on `S : Set X` with respect
to the normalized restricted measure `(μ S)⁻¹ • μ.restrict S`. -/
noncomputable def orliczSetNorm {X : Type*} [MeasurableSpace X] (μ : Measure X) (φ : ℝ → ℝ)
    (w : X → ℝ) (S : Set X) : ℝ≥0∞ :=
  MeasureTheory.eLuxemburgNorm (MeasureTheory.ofRealYoung φ) w ((μ S)⁻¹ • μ.restrict S)

/-- Definitional unfolding of `orliczSetNorm`. -/
theorem orliczSetNorm_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (φ : ℝ → ℝ)
    (w : X → ℝ) (S : Set X) :
    orliczSetNorm μ φ w S =
      MeasureTheory.eLuxemburgNorm (MeasureTheory.ofRealYoung φ) w ((μ S)⁻¹ • μ.restrict S) := by
  rfl

/-- The centered Orlicz maximal operator `M_φ w(x) = sup_{r > 0} ‖w‖_{φ, B(x, r)}` on a
pseudometric measure space `(X, μ)`. -/
noncomputable def orliczMaximalFunction {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (φ : ℝ → ℝ) (w : X → ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), orliczSetNorm μ φ w (Metric.ball x r)

/-- Definitional unfolding of `orliczMaximalFunction`. -/
theorem orliczMaximalFunction_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (φ : ℝ → ℝ) (w : X → ℝ) (x : X) :
    orliczMaximalFunction μ φ w x =
      ⨆ (r : ℝ) (_ : 0 < r), orliczSetNorm μ φ w (Metric.ball x r) := by rfl

/-- Every open-ball Luxemburg average `orliczSetNorm μ φ w (ball x r)` (`0 < r`) is bounded above
by `orliczMaximalFunction μ φ w x`. -/
theorem orliczSetNorm_ball_le_orliczMaximalFunction {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (φ : ℝ → ℝ) (w : X → ℝ) (x : X) {r : ℝ} (hr : 0 < r) :
    orliczSetNorm μ φ w (Metric.ball x r) ≤ orliczMaximalFunction μ φ w x :=
  le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) ↦ orliczSetNorm μ φ w (Metric.ball x s)) r hr

/-- Least-upper-bound elimination rule for `orliczMaximalFunction`. -/
theorem orliczMaximalFunction_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {φ : ℝ → ℝ} {w : X → ℝ} {x : X} {a : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → orliczSetNorm μ φ w (Metric.ball x r) ≤ a) :
    orliczMaximalFunction μ φ w x ≤ a := iSup₂_le h

/-- On the zero function, `orliczSetNorm` vanishes whenever `φ 0 = 0`. -/
@[simp, grind =] theorem orliczSetNorm_zero_of_map_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {φ : ℝ → ℝ} (h0 : φ 0 = 0) (S : Set X) :
    orliczSetNorm μ φ (0 : X → ℝ) S = 0 := by
  rw [orliczSetNorm_def]; exact MeasureTheory.eLuxemburgNorm_zero_of_map_zero (by simp [h0]) _

/-- On the zero function, `orliczMaximalFunction` vanishes whenever `φ 0 = 0`. -/
@[simp, grind =] theorem orliczMaximalFunction_zero_of_map_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {φ : ℝ → ℝ} (h0 : φ 0 = 0) (x : X) :
    orliczMaximalFunction μ φ (0 : X → ℝ) x = 0 :=
  le_antisymm (orliczMaximalFunction_le fun _ _ ↦ by simp [orliczSetNorm_zero_of_map_zero μ h0])
    zero_le

/-- Monotonicity of `orliczSetNorm` under almost-everywhere norm bounds on `S`. -/
theorem IsPaperYoungFunction.orliczSetNorm_mono_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) {w₁ w₂ : X → ℝ} {S : Set X}
    (h : ∀ᵐ z ∂μ.restrict S, ‖w₁ z‖₊ ≤ ‖w₂ z‖₊) :
    orliczSetNorm μ φ w₁ S ≤ orliczSetNorm μ φ w₂ S := by
  refine MeasureTheory.eLuxemburgNorm_mono_ae hφ.isYoungFunction_ofRealYoung.monotone ?_
  rw [Filter.Eventually, mem_ae_iff] at h ⊢; simp [h]

/-- Monotonicity of `orliczMaximalFunction` under `μ`-almost-everywhere norm bounds. -/
theorem IsPaperYoungFunction.orliczMaximalFunction_mono_ae {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) {w₁ w₂ : X → ℝ}
    (h : ∀ᵐ z ∂μ, ‖w₁ z‖₊ ≤ ‖w₂ z‖₊) (x : X) :
    orliczMaximalFunction μ φ w₁ x ≤ orliczMaximalFunction μ φ w₂ x :=
  orliczMaximalFunction_le fun _ hr ↦
    (hφ.orliczSetNorm_mono_ae (ae_restrict_of_ae h)).trans
      (orliczSetNorm_ball_le_orliczMaximalFunction μ φ w₂ x hr)

/-- **Subset measure-ratio scaling for `orliczSetNorm`**: if `Q ⊆ B`, `0 < μ Q`, and `μ B ≠ ∞`,
then `orliczSetNorm μ φ w Q ≤ (μ B / μ Q) * orliczSetNorm μ φ w B`, requiring no measurability
assumptions on `w` or `Q`. -/
theorem IsPaperYoungFunction.orliczSetNorm_subset_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) (w : X → ℝ) {Q B : Set X}
    (hQB : Q ⊆ B) (hQ0 : 0 < μ Q) (hBtop : μ B ≠ ∞) :
    orliczSetNorm μ φ w Q ≤ (μ B / μ Q) * orliczSetNorm μ φ w B := by
  have hΦ := hφ.isYoungFunction_ofRealYoung
  have hQB_le : μ Q ≤ μ B := measure_mono hQB
  have hQtop : μ Q ≠ ∞ := ne_top_of_le_ne_top hBtop hQB_le
  have hB0 : μ B ≠ 0 := (hQ0.trans_le hQB_le).ne'
  have hratio_pos : 0 < μ Q / μ B := ENNReal.div_pos hQ0.ne' hBtop
  have hratio_le : μ Q / μ B ≤ 1 :=
    (ENNReal.div_le_iff_le_mul (.inl hB0) (.inl hBtop)).2 (by simpa using hQB_le)
  have hratio_top : μ Q / μ B ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hratio_le
  let θ : ℝ≥0 := (μ Q / μ B).toNNReal
  have hθ_coe : (θ : ℝ≥0∞) = μ Q / μ B := ENNReal.coe_toNNReal hratio_top
  have hθ0 : 0 < θ := ENNReal.coe_pos.1 (hθ_coe.symm ▸ hratio_pos)
  have hθ1 : θ ≤ 1 := ENNReal.coe_le_one_iff.1 (hθ_coe.symm ▸ hratio_le)
  have ha_eq : ((θ⁻¹ : ℝ≥0) : ℝ≥0∞) = μ B / μ Q := by
    rw [ENNReal.coe_inv hθ0.ne', hθ_coe, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.2 hBtop)) (.inl (ENNReal.inv_ne_top.2 hB0)),
      inv_inv, ENNReal.div_eq_inv_mul, mul_comm]
  rw [← ha_eq, ← ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 (inv_ne_zero hθ0.ne'))
    ENNReal.coe_ne_top, orliczSetNorm_def μ φ w B, MeasureTheory.eLuxemburgNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
  let c' : ℝ≥0 := θ⁻¹ * c
  have hc'0 : 0 < c' := mul_pos (inv_pos.2 hθ0) hc
  have hint' : ∫⁻ x, MeasureTheory.ofRealYoung φ (‖w x‖₊ / c') ∂((μ Q)⁻¹ • μ.restrict Q) ≤ 1 := by
    have hpt : ∀ x, MeasureTheory.ofRealYoung φ (‖w x‖₊ / c') ≤
        (θ : ℝ≥0∞) * MeasureTheory.ofRealYoung φ (‖w x‖₊ / c) := fun x ↦ by
      have hdiv : ‖w x‖₊ / c' = θ * (‖w x‖₊ / c) := by dsimp only [c']; field_simp [hθ0.ne', hc.ne']
      exact hdiv ▸ hΦ.map_mul_le hθ1 (‖w x‖₊ / c)
    calc ∫⁻ x, MeasureTheory.ofRealYoung φ (‖w x‖₊ / c') ∂((μ Q)⁻¹ • μ.restrict Q)
        = (μ Q)⁻¹ * ∫⁻ x in Q, MeasureTheory.ofRealYoung φ (‖w x‖₊ / c') ∂μ := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ (μ Q)⁻¹ * ∫⁻ x in Q, (θ : ℝ≥0∞) * MeasureTheory.ofRealYoung φ (‖w x‖₊ / c) ∂μ :=
          mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
      _ = (μ Q)⁻¹ * ((θ : ℝ≥0∞) * ∫⁻ x in Q, MeasureTheory.ofRealYoung φ (‖w x‖₊ / c) ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      _ ≤ (μ Q)⁻¹ * ((θ : ℝ≥0∞) * ∫⁻ x in B, MeasureTheory.ofRealYoung φ (‖w x‖₊ / c) ∂μ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (lintegral_mono_set hQB) zero_le) zero_le
      _ = (μ B)⁻¹ * ∫⁻ x in B, MeasureTheory.ofRealYoung φ (‖w x‖₊ / c) ∂μ := by
          rw [← mul_assoc, hθ_coe, ENNReal.div_eq_inv_mul, mul_comm (μ B)⁻¹, ← mul_assoc,
            ENNReal.inv_mul_cancel hQ0.ne' hQtop, one_mul]
      _ = ∫⁻ x, MeasureTheory.ofRealYoung φ (‖w x‖₊ / c) ∂((μ B)⁻¹ • μ.restrict B) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ 1 := hint
  have hle_norm : orliczSetNorm μ φ w Q ≤ (c' : ℝ≥0∞) := by
    rw [orliczSetNorm_def, MeasureTheory.eLuxemburgNorm_def]
    exact iInf₂_le_of_le c' hc'0 (iInf_le _ hint')
  refine (mul_le_mul_of_nonneg_left hle_norm zero_le).trans_eq ?_
  dsimp only [c']; rw [ENNReal.coe_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (inv_ne_zero hθ0.ne')) ENNReal.coe_ne_top,
    one_mul]

/-- **Localized Orlicz–Hölder density estimate**: for any measurable subset `E' ⊆ Q` satisfying
`ENNReal.ofReal M * μ E' ≤ μ Q` (`0 < M`) and any `w` almost-everywhere strongly measurable on `Q`,
`(∫⁻ z in E', ‖w z‖ₑ ∂μ) / μ Q ≤ ENNReal.ofReal (2 / ψ⁻¹(M)) * orliczSetNorm μ φ w Q`. -/
theorem IsPaperYoungFunction.setLIntegral_div_le_youngInv_mul_orliczSetNorm
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {Q E' : Set X} (hE' : MeasurableSet E') (hE'Q : E' ⊆ Q) (hQ0 : 0 < μ Q) (hQtop : μ Q ≠ ∞)
    {w : X → ℝ} (hw : AEStronglyMeasurable w (μ.restrict Q)) {M : ℝ} (hM : 0 < M)
    (hME' : ENNReal.ofReal M * μ E' ≤ μ Q) :
    (∫⁻ z in E', ‖w z‖ₑ ∂μ) / μ Q ≤
      ENNReal.ofReal (2 / youngInv (Papers.arxiv_2109_01977.complementaryYoung φ) M) *
        orliczSetNorm μ φ w Q := by
  let μ_Q : Measure X := (μ Q)⁻¹ • μ.restrict Q
  let ψ := Papers.arxiv_2109_01977.complementaryYoung φ
  have hψ : IsPaperYoungFunction ψ := hφ.complementaryYoung
  let g : X → ℝ := E'.indicator fun _ ↦ (1 : ℝ)
  have hg_meas : AEStronglyMeasurable g μ_Q := (measurable_const.indicator hE').aestronglyMeasurable
  have hlhs : (∫⁻ z in E', ‖w z‖ₑ ∂μ) / μ Q = ∫⁻ z, ‖w z‖ₑ * ‖g z‖ₑ ∂μ_Q := by
    have hpt : (fun z ↦ ‖w z‖ₑ * ‖g z‖ₑ) = E'.indicator fun z ↦ ‖w z‖ₑ := by
      ext z; by_cases hz : z ∈ E' <;> simp [g, hz]
    rw [hpt, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hE',
      Measure.restrict_restrict hE', inter_eq_self_of_subset_left hE'Q, ENNReal.div_eq_inv_mul]
  let s : ℝ := youngInv ψ M
  have hs_pos : 0 < s := hψ.youngInv_pos hM
  let c : ℝ≥0 := ⟨1 / s, by positivity⟩
  have hc_pos : 0 < c := NNReal.coe_pos.1 (one_div_pos.2 hs_pos)
  have hg_norm : MeasureTheory.eLuxemburgNorm (MeasureTheory.ofRealYoung ψ) g μ_Q ≤ (c : ℝ≥0∞) := by
    rw [MeasureTheory.eLuxemburgNorm_le_coe_iff hψ.isYoungFunction_ofRealYoung hg_meas hc_pos]
    have hpt : (fun z ↦ MeasureTheory.ofRealYoung ψ (‖g z‖₊ / c)) =
        E'.indicator fun _ ↦ ENNReal.ofReal M := by
      ext z; by_cases hz : z ∈ E'
      · have hdiv : ((‖g z‖₊ / c : ℝ≥0) : ℝ) = s := by
          simp only [g, hz, indicator_of_mem, nnNorm_one, NNReal.coe_div, NNReal.coe_one]
          exact one_div_one_div s
        rw [MeasureTheory.ofRealYoung_apply, indicator_of_mem hz, hdiv, hψ.apply_youngInv hM.le]
      · simp [g, hz, MeasureTheory.ofRealYoung_apply, hψ.map_zero]
    rw [hpt, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hE',
      Measure.restrict_restrict hE', inter_eq_self_of_subset_left hE'Q, setLIntegral_const]
    exact (mul_le_mul_of_nonneg_left hME' zero_le).trans_eq (ENNReal.inv_mul_cancel hQ0.ne' hQtop)
  have hholder := MeasureTheory.lintegral_enorm_mul_le_two_mul_eLuxemburgNorm
    hφ.isYoungFunction_ofRealYoung (hw.smul_measure (μ Q)⁻¹) hg_meas
  rw [← hφ.ofRealYoung_complementaryYoung] at hholder
  have hc_eq : 2 * (c : ℝ≥0∞) = ENNReal.ofReal (2 / s) := by
    rw [← ENNReal.ofReal_coe_nnreal, show (c : ℝ) = 1 / s from rfl,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
      mul_one_div]
  calc (∫⁻ z in E', ‖w z‖ₑ ∂μ) / μ Q = ∫⁻ z, ‖w z‖ₑ * ‖g z‖ₑ ∂μ_Q := hlhs
    _ ≤ 2 * orliczSetNorm μ φ w Q *
          MeasureTheory.eLuxemburgNorm (MeasureTheory.ofRealYoung ψ) g μ_Q := hholder
    _ ≤ 2 * orliczSetNorm μ φ w Q * (c : ℝ≥0∞) := mul_le_mul_of_nonneg_left hg_norm zero_le
    _ = ENNReal.ofReal (2 / s) * orliczSetNorm μ φ w Q := by rw [← hc_eq]; ring

end OrliczMaximal

/-! ### 5. Euclidean Weighted Fractional Maximal Inequality and Cube-to-Orlicz Domination -/

section EuclideanFractionalOrlicz

private lemma volume_ball_mul_pos {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) :
    volume (Metric.ball y (c * r)) = ENNReal.ofReal (c ^ d) * volume (Metric.ball x r) := by
  rw [Measure.addHaar_ball_of_pos volume y (mul_pos hc hr), Measure.addHaar_ball_of_pos volume x hr,
    finrank_euclideanSpace_fin, mul_pow, ENNReal.ofReal_mul (pow_nonneg hc.le d), mul_assoc]

/-- On `EuclideanSpace ℝ (Fin d)` equipped with `volume`, `orliczMaximalFunction volume φ w` is
lower semicontinuous for every superlinear Young function `φ` and every
`w : EuclideanSpace ℝ (Fin d) → ℝ` (requiring no measurability assumption on `w`). -/
theorem lowerSemicontinuous_orliczMaximalFunction {d : ℕ} {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    LowerSemicontinuous (orliczMaximalFunction volume φ w) := by
  intro x t ht
  change t < orliczMaximalFunction volume φ w x at ht
  rw [orliczMaximalFunction_def, lt_iSup_iff] at ht
  obtain ⟨r, ht⟩ := ht; rw [lt_iSup_iff] at ht; obtain ⟨hr, hlt⟩ := ht
  have hcont_pow : ContinuousAt (fun s : ℝ ↦ ENNReal.ofReal ((s / r) ^ d)) r :=
    (ENNReal.continuous_ofReal.tendsto _).comp (((continuousAt_id.div_const r).pow d).tendsto)
  have h1 : ENNReal.ofReal ((r / r) ^ d) = 1 := by rw [div_self hr.ne', one_pow, ENNReal.ofReal_one]
  have hcont : Tendsto (fun s : ℝ ↦ ENNReal.ofReal ((s / r) ^ d) * t) (𝓝 r) (𝓝 t) := by
    have hne : (fun s : ℝ ↦ ENNReal.ofReal ((s / r) ^ d)) r ≠ 0 := by
      dsimp only; rw [h1]; exact one_ne_zero
    simpa [h1] using ENNReal.Tendsto.mul_const hcont_pow (.inl hne)
  have hev : ∀ᶠ s : ℝ in 𝓝[>] r,
      ENNReal.ofReal ((s / r) ^ d) * t < orliczSetNorm volume φ w (Metric.ball x r) :=
    (hcont.mono_left nhdsWithin_le_nhds).eventually_lt_const hlt
  obtain ⟨s, hs, hrs⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs_pos : 0 < s := hr.trans hrs
  filter_upwards [ball_mem_nhds x (sub_pos.2 hrs)] with z hz
  have hsub : Metric.ball x r ⊆ Metric.ball z s := fun y hy ↦ by
    rw [mem_ball] at hy hz ⊢; linarith [dist_triangle y x z, dist_comm z x]
  have hvol_ratio : volume (Metric.ball z s) / volume (Metric.ball x r) =
      ENNReal.ofReal ((s / r) ^ d) := by
    conv_lhs => rw [(div_mul_cancel₀ s hr.ne').symm,
      volume_ball_mul_pos x z (div_pos hs_pos hr) hr]
    exact ENNReal.mul_div_cancel_right (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hscale := hφ.orliczSetNorm_subset_le w hsub (measure_ball_pos volume x hr)
    measure_ball_lt_top.ne
  rw [hvol_ratio] at hscale
  have hlt_z : t < orliczSetNorm volume φ w (Metric.ball z s) := by
    by_contra! hge
    exact (hs.trans_le hscale).not_ge (mul_le_mul_of_nonneg_left hge zero_le)
  exact hlt_z.trans_le (orliczSetNorm_ball_le_orliczMaximalFunction volume φ w z hs_pos)

/-- Borel measurability of `orliczMaximalFunction volume φ w` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop] theorem measurable_orliczMaximalFunction {d : ℕ} {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (orliczMaximalFunction volume φ w) :=
  (lowerSemicontinuous_orliczMaximalFunction hφ w).measurable

/-- **Fefferman–Stein weighted weak-type `(1, 1)` inequality for `fractionalMaximalFunction`** on
`EuclideanSpace ℝ (Fin d)`: for every `α : ℝ`, every `f : EuclideanSpace ℝ (Fin d) → F`, every
nonnegative weight `u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞`, and every threshold `t : ℝ≥0∞`,
`t * (volume.withDensity u) {x | t < M_α f x} ≤ 5 ^ (d - α) * ∫⁻ y, ‖f y‖ₑ * M_α u y`. -/
theorem mul_withDensity_lt_fractionalMaximalFunction_le {d : ℕ} (α : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (t : ℝ≥0∞) :
    t * (volume.withDensity u) {x | t < MeasureTheory.fractionalMaximalFunction volume α f x} ≤
      ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) *
        ∫⁻ y, ‖f y‖ₑ * MeasureTheory.fractionalMaximalFunction volume α u y ∂volume := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun N ↦
    {x | ∃ r ∈ Ioc 0 (N : ℝ), t * volume (Metric.ball x r) <
      ENNReal.ofReal (r ^ α) * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume}
  have hS : {x | t < MeasureTheory.fractionalMaximalFunction volume α f x} = ⋃ N, S N := by
    ext x; simp only [S, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨N, r, hr, hlt⟩ ↦ ?_⟩
    · obtain ⟨r, hr, hlt⟩ := MeasureTheory.lt_fractionalMaximalFunction_iff.mp hx
      obtain ⟨N, hN⟩ := exists_nat_ge r
      rw [setLAverage_eq, ← mul_div_assoc] at hlt
      exact ⟨N, r, ⟨hr, hN⟩, ENNReal.mul_lt_of_lt_div hlt⟩
    · refine MeasureTheory.lt_fractionalMaximalFunction_iff.mpr ⟨r, hr.1, ?_⟩
      rw [setLAverage_eq, ← mul_div_assoc]
      exact (ENNReal.lt_div_iff_mul_lt (.inl (measure_ball_pos volume x hr.1).ne')
        (.inl measure_ball_lt_top.ne)).2 hlt
  have hmono : Monotone S := fun N N' h x ⟨r, hr, hlt⟩ ↦
    ⟨r, ⟨hr.1, hr.2.trans (by exact_mod_cast h)⟩, hlt⟩
  rw [hS, hmono.measure_iUnion, ENNReal.mul_iSup,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine iSup_le fun N ↦
    TauCeti.mul_measure_le_lintegral_of_forall_exists_ball fun x ⟨r, hr, hlt⟩ ↦ ⟨r, hr, ?_⟩
  have hB0 : volume (Metric.ball x r) ≠ 0 := (measure_ball_pos volume x hr.1).ne'
  have hBtop : volume (Metric.ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have hball_u : ∀ y ∈ Metric.ball x r,
      ENNReal.ofReal (r ^ α) * ∫⁻ z in Metric.closedBall x (4 * r), u z ∂volume ≤
        ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) * volume (Metric.ball x r) *
          MeasureTheory.fractionalMaximalFunction volume α u y := by
    intro y hy
    have h5r : 0 < 5 * r := mul_pos (by norm_num) hr.1
    have hsub : Metric.closedBall x (4 * r) ⊆ Metric.ball y (5 * r) := fun z hz ↦ by
      rw [mem_closedBall] at hz; rw [mem_ball] at hy ⊢
      linarith [dist_triangle z x y, dist_comm x y]
    have hrα : ENNReal.ofReal (r ^ α) =
        ENNReal.ofReal ((5 : ℝ) ^ (-α)) * ENNReal.ofReal ((5 * r) ^ α) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        Real.mul_rpow (by norm_num) hr.1.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
        neg_add_cancel, Real.rpow_zero, one_mul]
    have hexp : ENNReal.ofReal ((5 : ℝ) ^ (-α)) * ENNReal.ofReal ((5 : ℝ) ^ d) =
        ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) := by
      rw [← Real.rpow_natCast (5 : ℝ) d, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_add (by norm_num), show -α + (d : ℝ) = (d : ℝ) - α by ring]
    calc ENNReal.ofReal (r ^ α) * ∫⁻ z in Metric.closedBall x (4 * r), u z ∂volume
        ≤ ENNReal.ofReal (r ^ α) * ∫⁻ z in Metric.ball y (5 * r), u z ∂volume :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le
      _ = ENNReal.ofReal ((5 : ℝ) ^ (-α)) * volume (Metric.ball y (5 * r)) *
            (ENNReal.ofReal ((5 * r) ^ α) * ⨍⁻ z in Metric.ball y (5 * r), u z ∂volume) := by
          rw [hrα, ← measure_mul_setLAverage _ measure_ball_lt_top.ne]; ring
      _ ≤ ENNReal.ofReal ((5 : ℝ) ^ (-α)) * volume (Metric.ball y (5 * r)) *
            MeasureTheory.fractionalMaximalFunction volume α u y := by
          gcongr
          simpa only [eNorm_eq_self] using
            MeasureTheory.mul_setLAverage_le_fractionalMaximalFunction volume α u y h5r
      _ = ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) * volume (Metric.ball x r) *
            MeasureTheory.fractionalMaximalFunction volume α u y := by
          rw [volume_ball_mul_pos x y (by norm_num : (0 : ℝ) < 5) hr.1, ← mul_assoc, hexp]
  rw [withDensity_apply' u, ← ENNReal.mul_le_mul_iff_left hB0 hBtop]
  calc t * (∫⁻ z in Metric.closedBall x (4 * r), u z ∂volume) * volume (Metric.ball x r)
      = (t * volume (Metric.ball x r)) * ∫⁻ z in Metric.closedBall x (4 * r), u z ∂volume := by ring
    _ ≤ (ENNReal.ofReal (r ^ α) * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume) *
          ∫⁻ z in Metric.closedBall x (4 * r), u z ∂volume :=
        mul_le_mul_of_nonneg_right hlt.le zero_le
    _ = (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume) *
          (ENNReal.ofReal (r ^ α) * ∫⁻ z in Metric.closedBall x (4 * r), u z ∂volume) := by ring
    _ ≤ ∫⁻ y in Metric.ball x r, ‖f y‖ₑ *
          (ENNReal.ofReal (r ^ α) * ∫⁻ z in Metric.closedBall x (4 * r), u z ∂volume) ∂volume :=
        lintegral_mul_const_le _ _
    _ ≤ ∫⁻ y in Metric.ball x r, volume (Metric.ball x r) *
          (ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) *
            (‖f y‖ₑ * MeasureTheory.fractionalMaximalFunction volume α u y)) ∂volume :=
        setLIntegral_mono' measurableSet_ball fun y hy ↦
          (mul_le_mul_of_nonneg_left (hball_u y hy) zero_le).trans_eq (by ring)
    _ = (∫⁻ y in Metric.ball x r, ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) *
          (‖f y‖ₑ * MeasureTheory.fractionalMaximalFunction volume α u y) ∂volume) *
          volume (Metric.ball x r) := by rw [lintegral_const_mul' _ _ hBtop, mul_comm]

/-- **Pointwise domination of `M_α w` by `c_φ * M_α(M_φ w)`**: for any superlinear Young function
`φ` and any `volume`-almost-everywhere strongly measurable weight
`w : EuclideanSpace ℝ (Fin d) → ℝ`,
`M_α w(x) ≤ 2 ^ (d + 3) * youngDoubleExpConst φ * M_α(orliczMaximalFunction volume φ w)(x)`. -/
theorem fractionalMaximalFunction_le_const_mul_orlicz {d : ℕ} (α : ℝ) {φ : ℝ → ℝ}
    (hφ : IsPaperYoungFunction φ) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : AEStronglyMeasurable w volume) (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.fractionalMaximalFunction volume α w x ≤
      (2 ^ (d + 3)) * youngDoubleExpConst φ *
        MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w) x := by
  refine MeasureTheory.fractionalMaximalFunction_le fun r hr ↦ ?_
  have hB0 : volume (Metric.ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBtop : volume (Metric.ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have hpt : ∀ y ∈ Metric.ball x r, ⨍⁻ z in Metric.ball x r, ‖w z‖ₑ ∂volume ≤
      (2 ^ (d + 3)) * youngDoubleExpConst φ * orliczMaximalFunction volume φ w y := by
    intro y hy
    have h2r : 0 < 2 * r := mul_pos two_pos hr
    have hsub : Metric.ball x r ⊆ Metric.ball y (2 * r) := fun z hz ↦ by
      rw [mem_ball] at hy hz ⊢; linarith [dist_triangle z x y, dist_comm x y]
    have hvol2 : volume (Metric.ball y (2 * r)) = (2 ^ d : ℝ≥0∞) * volume (Metric.ball x r) := by
      rw [volume_ball_mul_pos x y two_pos hr, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have h2d_ne0 : (2 ^ d : ℝ≥0∞) ≠ 0 := pow_ne_zero d two_ne_zero
    have h2d_top : (2 ^ d : ℝ≥0∞) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have havg2 : (∫⁻ z in Metric.ball y (2 * r), ‖w z‖ₑ ∂volume) / volume (Metric.ball y (2 * r)) ≤
        8 * youngDoubleExpConst φ * orliczMaximalFunction volume φ w y := by
      have hloc := hφ.setLIntegral_div_le_youngInv_mul_orliczSetNorm measurableSet_ball
        Subset.rfl (measure_ball_pos volume y h2r) measure_ball_lt_top.ne hw.restrict
        one_pos (by simp)
      have hc1 : ENNReal.ofReal (2 / youngInv (complementaryYoung φ) 1) ≤
          8 * youngDoubleExpConst φ := by
        rw [show (2 : ℝ) / youngInv (complementaryYoung φ) 1 =
          2 * (1 / youngInv (complementaryYoung φ) 1) by ring,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          show (8 : ℝ≥0∞) * youngDoubleExpConst φ = 2 * (4 * youngDoubleExpConst φ) by ring]
        exact mul_le_mul_of_nonneg_left hφ.inv_youngInv_one_le_four_mul_youngDoubleExpConst zero_le
      exact hloc.trans (mul_le_mul hc1
        (orliczSetNorm_ball_le_orliczMaximalFunction volume φ w y h2r) zero_le zero_le)
    calc ⨍⁻ z in Metric.ball x r, ‖w z‖ₑ ∂volume
        = (∫⁻ z in Metric.ball x r, ‖w z‖ₑ ∂volume) / volume (Metric.ball x r) := by
          rw [setLAverage_eq]
      _ ≤ (∫⁻ z in Metric.ball y (2 * r), ‖w z‖ₑ ∂volume) / volume (Metric.ball x r) :=
          ENNReal.div_le_div_right (lintegral_mono_set hsub) _
      _ = (2 ^ d : ℝ≥0∞) *
            ((∫⁻ z in Metric.ball y (2 * r), ‖w z‖ₑ ∂volume) / volume (Metric.ball y (2 * r))) := by
          rw [hvol2, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (.inl h2d_ne0) (.inl h2d_top), ← mul_assoc,
            ← mul_assoc (2 ^ d : ℝ≥0∞), ENNReal.mul_inv_cancel h2d_ne0 h2d_top, one_mul]
      _ ≤ (2 ^ d : ℝ≥0∞) * (8 * youngDoubleExpConst φ * orliczMaximalFunction volume φ w y) :=
          mul_le_mul_of_nonneg_left havg2 zero_le
      _ = (2 ^ (d + 3)) * youngDoubleExpConst φ * orliczMaximalFunction volume φ w y := by
          rw [pow_add, show (2 : ℝ≥0∞) ^ 3 = 8 by norm_num]; ring
  have havg_le : ⨍⁻ z in Metric.ball x r, ‖w z‖ₑ ∂volume ≤ (2 ^ (d + 3)) * youngDoubleExpConst φ *
      ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume := by
    rw [← ENNReal.mul_le_mul_iff_left hB0 hBtop,
      ← setLIntegral_const (Metric.ball x r) (⨍⁻ z in Metric.ball x r, ‖w z‖ₑ ∂volume)]
    refine (setLIntegral_mono' measurableSet_ball hpt).trans_eq ?_
    rw [lintegral_const_mul _ (measurable_orliczMaximalFunction hφ w),
      ← measure_mul_setLAverage _ hBtop]; ring
  calc ENNReal.ofReal (r ^ α) * ⨍⁻ z in Metric.ball x r, ‖w z‖ₑ ∂volume
      ≤ ENNReal.ofReal (r ^ α) * ((2 ^ (d + 3)) * youngDoubleExpConst φ *
          ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume) :=
        mul_le_mul_of_nonneg_left havg_le zero_le
    _ = (2 ^ (d + 3)) * youngDoubleExpConst φ * (ENNReal.ofReal (r ^ α) *
          ⨍⁻ y in Metric.ball x r, ‖orliczMaximalFunction volume φ w y‖ₑ ∂volume) := by
        simp only [eNorm_eq_self]; ring
    _ ≤ (2 ^ (d + 3)) * youngDoubleExpConst φ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) x := by
        exact mul_le_mul_of_nonneg_left
          (MeasureTheory.mul_setLAverage_le_fractionalMaximalFunction volume α _ x hr) zero_le

/-- Combined weighted weak-type `(1, 1)` bound for `fractionalMaximalFunction` against `‖w ·‖ₑ` in
terms of `youngDoubleExpConst φ` and `M_α(M_φ w)` when `youngDoubleExpConst φ < ∞`. -/
theorem mul_withDensity_enorm_lt_fractionalMaximalFunction_le_orlicz {d : ℕ} (α : ℝ)
    {F : Type*} [ENorm F] {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    (hcφ : youngDoubleExpConst φ < ∞) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : AEStronglyMeasurable w volume) (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ))
        {x | t < MeasureTheory.fractionalMaximalFunction volume α f x} ≤
      ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) * (2 ^ (d + 3)) * youngDoubleExpConst φ *
        ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w) y
          ∂volume := by
  have hc_top : (2 ^ (d + 3) : ℝ≥0∞) * youngDoubleExpConst φ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hcφ.ne
  refine (mul_withDensity_lt_fractionalMaximalFunction_le α f (fun x ↦ ‖w x‖ₑ) t).trans ?_
  rw [MeasureTheory.fractionalMaximalFunction_enorm]
  have hdom : ∫⁻ y, ‖f y‖ₑ * MeasureTheory.fractionalMaximalFunction volume α w y ∂volume ≤
      (2 ^ (d + 3)) * youngDoubleExpConst φ * ∫⁻ y, ‖f y‖ₑ *
        MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w) y
        ∂volume := by
    calc ∫⁻ y, ‖f y‖ₑ * MeasureTheory.fractionalMaximalFunction volume α w y ∂volume
        ≤ ∫⁻ y, (2 ^ (d + 3) * youngDoubleExpConst φ) * (‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume α
              (orliczMaximalFunction volume φ w) y) ∂volume :=
          lintegral_mono fun y ↦
            (mul_le_mul_of_nonneg_left (fractionalMaximalFunction_le_const_mul_orlicz α hφ hw y)
              zero_le).trans_eq (by ring)
      _ = _ := lintegral_const_mul' _ _ hc_top
  exact (mul_le_mul_of_nonneg_left hdom zero_le).trans_eq (by ring)

/-- Explicit dimensional constant governing domination of dyadic cube Orlicz averages by
`M_α(M_φ w)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cubeOrliczDomConst (d : ℕ) (α : ℝ) : ℝ :=
  (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (Real.sqrt d + 1) ^ d) ^ 2 *
    (Real.sqrt d + 1) ^ (-α)

/-- Definitional unfolding of `cubeOrliczDomConst`. -/
theorem cubeOrliczDomConst_def (d : ℕ) (α : ℝ) :
    cubeOrliczDomConst d α =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (Real.sqrt d + 1) ^ d) ^ 2 *
        (Real.sqrt d + 1) ^ (-α) := by rfl

/-- Strict positivity of `cubeOrliczDomConst d α`. -/
theorem cubeOrliczDomConst_pos (d : ℕ) (α : ℝ) : 0 < cubeOrliczDomConst d α := by
  rw [cubeOrliczDomConst_def]
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hs : 0 < Real.sqrt d + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg d) one_pos
  positivity

/-- **Cube-to-Orlicz-fractional domination**: if `0 ≤ α < d` and `Q ⊆ EuclideanSpace ℝ (Fin d)` is a
measurable set of volume `(2 ^ k) ^ d` (`k : ℤ`) contained in `ball y ((√d + 1) * 2 ^ k)` for every
`y ∈ Q`, then at every `x ∈ Q`,
`(volume Q) ^ (α / d) * orliczSetNorm volume φ w Q ≤ cubeOrliczDomConst d α * M_α(M_φ w)(x)`. -/
theorem rpow_volume_mul_orliczSetNorm_le_fractionalMaximalFunction {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < (d : ℝ)) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQm : MeasurableSet Q) {k : ℤ} (hQvol : volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d))
    (hQball : ∀ y ∈ Q, Q ⊆ Metric.ball y ((Real.sqrt d + 1) * (2 : ℝ) ^ k))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Q) :
    (volume Q) ^ (α / (d : ℝ)) * orliczSetNorm volume φ w Q ≤
      ENNReal.ofReal (cubeOrliczDomConst d α) *
        MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w) x := by
  have hd_pos : 0 < (d : ℝ) := hα0.trans_lt hαd
  have h2k_pos : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hs_pos : 0 < Real.sqrt d + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg d) one_pos
  let r : ℝ := (Real.sqrt d + 1) * (2 : ℝ) ^ k
  have hr_pos : 0 < r := mul_pos hs_pos h2k_pos
  have hQ0 : 0 < volume Q := hQvol ▸ ENNReal.ofReal_pos.2 (pow_pos h2k_pos d)
  have hQtop : volume Q ≠ ∞ := hQvol ▸ ENNReal.ofReal_ne_top
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hω_ofReal : ENNReal.ofReal ω = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let C₁ : ℝ := ω * (Real.sqrt d + 1) ^ d
  have hC₁_pos : 0 < C₁ := mul_pos hω_pos (pow_pos hs_pos d)
  have hball_vol : ∀ z : EuclideanSpace ℝ (Fin d),
      volume (Metric.ball z r) = ENNReal.ofReal C₁ * volume Q := fun z ↦ by
    rw [Measure.addHaar_ball_of_pos volume z hr_pos, finrank_euclideanSpace_fin, ← hω_ofReal,
      hQvol, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le d), ← ENNReal.ofReal_mul hC₁_pos.le]
    congr 1; dsimp only [r, C₁]; rw [mul_pow]; ring
  have hpt : ∀ y ∈ Q,
      orliczSetNorm volume φ w Q ≤ ENNReal.ofReal C₁ * orliczMaximalFunction volume φ w y := by
    intro y hy
    have hsub := hφ.orliczSetNorm_subset_le w (hQball y hy) hQ0 measure_ball_lt_top.ne
    rw [hball_vol y, ENNReal.mul_div_cancel_right hQ0.ne' hQtop] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left
      (orliczSetNorm_ball_le_orliczMaximalFunction volume φ w y hr_pos) zero_le)
  have hnorm_le_avg : orliczSetNorm volume φ w Q ≤ ENNReal.ofReal (C₁ ^ 2) *
      ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume := by
    rw [← ENNReal.mul_le_mul_iff_left hQ0.ne' hQtop,
      ← setLIntegral_const Q (orliczSetNorm volume φ w Q)]
    refine (setLIntegral_mono' hQm hpt).trans ?_
    calc ∫⁻ y in Q, ENNReal.ofReal C₁ * orliczMaximalFunction volume φ w y ∂volume
        ≤ ∫⁻ y in Metric.ball x r,
            ENNReal.ofReal C₁ * orliczMaximalFunction volume φ w y ∂volume :=
          lintegral_mono_set (hQball x hx)
      _ = ENNReal.ofReal C₁ * (volume (Metric.ball x r) *
            ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            measure_mul_setLAverage _ measure_ball_lt_top.ne]
      _ = (ENNReal.ofReal (C₁ ^ 2) *
            ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume) * volume Q := by
          rw [hball_vol x, sq, ENNReal.ofReal_mul hC₁_pos.le]; ring
  have hrpow_Q : (volume Q) ^ (α / (d : ℝ)) =
      ENNReal.ofReal ((Real.sqrt d + 1) ^ (-α)) * ENNReal.ofReal (r ^ α) := by
    rw [hQvol, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg h2k_pos.le d) (div_nonneg hα0 hd_pos.le),
      ← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_mul h2k_pos.le,
      mul_div_cancel₀ α hd_pos.ne', ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _)]
    congr 1; dsimp only [r]
    rw [Real.mul_rpow hs_pos.le h2k_pos.le, ← mul_assoc, ← Real.rpow_add hs_pos,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hconst_eq : ENNReal.ofReal (C₁ ^ 2) * ENNReal.ofReal ((Real.sqrt d + 1) ^ (-α)) =
      ENNReal.ofReal (cubeOrliczDomConst d α) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg C₁), cubeOrliczDomConst_def]
  calc (volume Q) ^ (α / (d : ℝ)) * orliczSetNorm volume φ w Q
      ≤ (volume Q) ^ (α / (d : ℝ)) * (ENNReal.ofReal (C₁ ^ 2) *
          ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume) :=
        mul_le_mul_of_nonneg_left hnorm_le_avg zero_le
    _ = (ENNReal.ofReal (C₁ ^ 2) * ENNReal.ofReal ((Real.sqrt d + 1) ^ (-α))) *
          (ENNReal.ofReal (r ^ α) *
            ⨍⁻ y in Metric.ball x r, ‖orliczMaximalFunction volume φ w y‖ₑ ∂volume) := by
        rw [hrpow_Q]; simp only [eNorm_eq_self]; ring
    _ ≤ ENNReal.ofReal (cubeOrliczDomConst d α) *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) x := by
        rw [hconst_eq]
        exact mul_le_mul_of_nonneg_left
          (MeasureTheory.mul_setLAverage_le_fractionalMaximalFunction volume α _ x hr_pos) zero_le

/-- Combined localized Orlicz–Hölder + cube-to-fractional-maximal domination for sparse remainder
subsets `E' ⊆ Q`: if `ENNReal.ofReal M * volume E' ≤ volume Q` (`0 < M`), then at every `x ∈ Q`,
`(volume Q) ^ (α / d) * ((∫⁻ z in E', ‖w z‖ₑ) / volume Q) ≤
ENNReal.ofReal (2 * cubeOrliczDomConst d α / ψ⁻¹(M)) * M_α(M_φ w)(x)`. -/
theorem rpow_volume_mul_setLIntegral_div_le_fractionalMaximalFunction {d : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w volume)
    {Q E' : Set (EuclideanSpace ℝ (Fin d))} (hQm : MeasurableSet Q) (hE'm : MeasurableSet E')
    (hE'Q : E' ⊆ Q) {k : ℤ} (hQvol : volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d))
    (hQball : ∀ y ∈ Q, Q ⊆ Metric.ball y ((Real.sqrt d + 1) * (2 : ℝ) ^ k))
    {M : ℝ} (hM : 0 < M) (hME' : ENNReal.ofReal M * volume E' ≤ volume Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Q) :
    (volume Q) ^ (α / (d : ℝ)) * ((∫⁻ z in E', ‖w z‖ₑ ∂volume) / volume Q) ≤
      ENNReal.ofReal (2 * cubeOrliczDomConst d α) *
        ENNReal.ofReal (1 / youngInv (complementaryYoung φ) M) *
        MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w) x := by
  have hQ0 : 0 < volume Q := hQvol ▸ ENNReal.ofReal_pos.2 (pow_pos (zpow_pos two_pos k) d)
  have hQtop : volume Q ≠ ∞ := hQvol ▸ ENNReal.ofReal_ne_top
  have hloc := hφ.setLIntegral_div_le_youngInv_mul_orliczSetNorm hE'm hE'Q hQ0 hQtop
    hw.restrict hM hME'
  have hcube := rpow_volume_mul_orliczSetNorm_le_fractionalMaximalFunction hα0 hαd hφ w hQm
    hQvol hQball hx
  have h2div : ENNReal.ofReal (2 / youngInv (complementaryYoung φ) M) *
      ENNReal.ofReal (cubeOrliczDomConst d α) =
      ENNReal.ofReal (2 * cubeOrliczDomConst d α) *
        ENNReal.ofReal (1 / youngInv (complementaryYoung φ) M) := by
    rw [show (2 : ℝ) / youngInv (complementaryYoung φ) M =
      2 * (1 / youngInv (complementaryYoung φ) M) by ring,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two]
    ring
  calc (volume Q) ^ (α / (d : ℝ)) * ((∫⁻ z in E', ‖w z‖ₑ ∂volume) / volume Q)
      ≤ (volume Q) ^ (α / (d : ℝ)) *
          (ENNReal.ofReal (2 / youngInv (complementaryYoung φ) M) *
            orliczSetNorm volume φ w Q) := mul_le_mul_of_nonneg_left hloc zero_le
    _ = ENNReal.ofReal (2 / youngInv (complementaryYoung φ) M) *
          ((volume Q) ^ (α / (d : ℝ)) * orliczSetNorm volume φ w Q) := by ring
    _ ≤ ENNReal.ofReal (2 / youngInv (complementaryYoung φ) M) *
          (ENNReal.ofReal (cubeOrliczDomConst d α) *
            MeasureTheory.fractionalMaximalFunction volume α
              (orliczMaximalFunction volume φ w) x) := mul_le_mul_of_nonneg_left hcube zero_le
    _ = ENNReal.ofReal (2 * cubeOrliczDomConst d α) *
          ENNReal.ofReal (1 / youngInv (complementaryYoung φ) M) *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) x := by rw [← mul_assoc, h2div]

end EuclideanFractionalOrlicz

end Papers.arxiv_2109_01977
