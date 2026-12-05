module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Minimal-Speed Fisher--KPP Front and Logarithmic-Derivative Decay Bound

This module instantiates the minimal-speed Fisher--KPP traveling-front theory for the classical
logistic reaction `logisticReaction s = s * (1 - s)`, proves the uniform negative
logarithmic-derivative bound on `[0, ∞)` for the canonical speed-2 front `fkppFront`, and deduces
uniqueness up to translation together with the corresponding logarithmic-derivative upper bound at
`0` for any normalized speed-2 Fisher--KPP profile taking values in `(0, 1]`.

## Main declarations

* `logisticReaction`: the classical logistic reaction `s ↦ s * (1 - s)`.
* `isFisherKPP_logistic`: `logisticReaction` satisfies `TauCeti.PDE.IsFisherKPP`.
* `kppMinimalSpeed_logistic`: the minimal spreading speed of `logisticReaction`
  equals `2`.
* `fkppFront`: canonical minimal-speed Fisher--KPP traveling front normalized by
  `fkppFront 0 = 1 / 2`, with regularity, monotonicity, range, derivative-sign, limit, and ODE API.
* `fkppDecayRate`: canonical positive decay constant `μ ∈ (0, 1 / 4]` satisfying
  `deriv fkppFront x / fkppFront x ≤ -(4 * fkppDecayRate)` for all `x ≥ 0`.
* `fkpp_solution_logDeriv_zero_le`: any `C²` solution `U : ℝ → (0, 1]` of
  `-2 U' = U'' + U (1 - U)` with `U 0 = θ ∈ (0, 1 / 4)`, `U(-∞) = 1`, and `U(+∞) = 0` is a
  strictly decreasing positive translate of `fkppFront` and satisfies
  `deriv U 0 / U 0 ≤ -(4 * fkppDecayRate)`.

## Source correspondence

* Step 2 of Lemma `\label{l:exponential_decay}` in `negative_chemo.tex` (arXiv:2102.06065):
  canonical speed-2 Fisher--KPP front `fkppFront`, uniform negative logarithmic-derivative constant
  `fkppDecayRate`, and `fkpp_solution_logDeriv_zero_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter Set
open scoped NNReal Topology

/-! ### Classical logistic reaction and canonical speed-2 front -/

/-- The classical logistic reaction nonlinearity `s ↦ s * (1 - s)`. -/
def logisticReaction (s : ℝ) : ℝ :=
  s * (1 - s)

theorem logisticReaction_def : logisticReaction = fun s : ℝ ↦ s * (1 - s) := by
  rfl

@[simp]
theorem logisticReaction_apply (s : ℝ) : logisticReaction s = s * (1 - s) := by
  rfl

/-- The classical logistic reaction `logisticReaction` satisfies the Fisher--KPP condition. -/
theorem isFisherKPP_logistic : TauCeti.PDE.IsFisherKPP logisticReaction :=
  TauCeti.PDE.isFisherKPP_logistic

/-- The minimal spreading speed of `logisticReaction` is `2`. -/
theorem kppMinimalSpeed_logistic : TauCeti.PDE.kppMinimalSpeed logisticReaction = 2 :=
  TauCeti.PDE.kppMinimalSpeed_logistic

/-- Canonical speed-2 Fisher--KPP traveling front for `logisticReaction`, normalized by
`fkppFront 0 = 1 / 2`. -/
noncomputable def fkppFront : ℝ → ℝ :=
  TauCeti.PDE.kppFront logisticReaction

theorem fkppFront_def : fkppFront = TauCeti.PDE.kppFront logisticReaction := by
  rfl

/-- `fkppFront` is a speed-2 traveling front for `logisticReaction`. -/
theorem isTravelingFront_fkppFront :
    TauCeti.PDE.IsTravelingFront logisticReaction 2 fkppFront := by
  rw [fkppFront_def, ← kppMinimalSpeed_logistic]
  exact TauCeti.PDE.isTravelingFront_kppFront isFisherKPP_logistic

/-- Normalization of the canonical speed-2 front: `fkppFront 0 = 1 / 2`. -/
theorem fkppFront_zero : fkppFront 0 = 1 / 2 :=
  TauCeti.PDE.kppFront_zero isFisherKPP_logistic

/-- The canonical speed-2 front is of class `C²` on `ℝ`. -/
theorem contDiff_fkppFront : ContDiff ℝ 2 fkppFront :=
  isTravelingFront_fkppFront.contDiff

/-- The canonical speed-2 front is strictly decreasing on `ℝ`. -/
theorem strictAnti_fkppFront : StrictAnti fkppFront :=
  isTravelingFront_fkppFront.strictAnti

/-- The canonical speed-2 front takes values strictly inside `(0, 1)`. -/
theorem fkppFront_mem_Ioo (x : ℝ) : fkppFront x ∈ Ioo 0 1 :=
  isTravelingFront_fkppFront.mem_Ioo x

/-- The derivative of `fkppFront` is strictly negative everywhere on `ℝ`. -/
theorem deriv_fkppFront_neg (x : ℝ) : deriv fkppFront x < 0 :=
  isTravelingFront_fkppFront.deriv_neg isFisherKPP_logistic x

/-- Left-hand asymptotic limit `fkppFront x → 1` as `x → -∞`. -/
theorem tendsto_fkppFront_atBot : Tendsto fkppFront atBot (𝓝 1) :=
  isTravelingFront_fkppFront.tendsto_atBot

/-- Right-hand asymptotic limit `fkppFront x → 0` as `x → +∞`. -/
theorem tendsto_fkppFront_atTop : Tendsto fkppFront atTop (𝓝 0) :=
  isTravelingFront_fkppFront.tendsto_atTop

/-- The canonical speed-2 front satisfies `φ'' + 2 φ' + φ (1 - φ) = 0` everywhere on `ℝ`. -/
theorem fkppFront_ode (x : ℝ) :
    deriv (deriv fkppFront) x + 2 * deriv fkppFront x +
      fkppFront x * (1 - fkppFront x) = 0 := by
  have hode := isTravelingFront_fkppFront.ode x
  rwa [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (fkppFront_mem_Ioo x))] at hode

/-! ### Uniform negative logarithmic-derivative bound on `[0, ∞)` -/

/-- The logarithmic derivative `q x = fkppFront' x / fkppFront x` satisfies the Riccati ODE
`q' = -(q + 1)² + fkppFront`. -/
private theorem hasDerivAt_logDeriv_fkppFront (x : ℝ) :
    HasDerivAt (fun t ↦ deriv fkppFront t / fkppFront t)
      (-((deriv fkppFront x / fkppFront x + 1) ^ 2) + fkppFront x) x := by
  have hdiff : Differentiable ℝ fkppFront := isTravelingFront_fkppFront.differentiable
  have hdiff' : Differentiable ℝ (deriv fkppFront) :=
    isTravelingFront_fkppFront.differentiable_deriv
  have hpos : 0 < fkppFront x := (fkppFront_mem_Ioo x).1
  have hdiv := (hdiff' x).hasDerivAt.div (hdiff x).hasDerivAt hpos.ne'
  convert hdiv using 1
  have hode := fkppFront_ode x
  field_simp [hpos.ne']
  nlinarith [hode]

/-- On any ray `[X₀, ∞)` where `fkppFront ≤ 1 / 4`, the logarithmic derivative `q` eventually
drops below `-1 / 3`. -/
private theorem exists_logDeriv_fkppFront_le_neg_third {X₀ : ℝ}
    (hX₀ : ∀ x ≥ X₀, fkppFront x ≤ 1 / 4) :
    ∃ x₁ ≥ X₀, deriv fkppFront x₁ / fkppFront x₁ ≤ -(1 / 3 : ℝ) := by
  let q : ℝ → ℝ := fun t ↦ deriv fkppFront t / fkppFront t
  by_contra hnot
  push Not at hnot
  have hq_neg : ∀ x, q x < 0 := fun x ↦
    div_neg_of_neg_of_pos (deriv_fkppFront_neg x) (fkppFront_mem_Ioo x).1
  have hq_deriv_le : ∀ x ≥ X₀, -((q x + 1) ^ 2) + fkppFront x ≤ -(7 / 36 : ℝ) := by
    intro x hx
    have hgt : -(1 / 3 : ℝ) < q x := hnot x hx
    have hsq : (2 / 3 : ℝ) ^ 2 ≤ (q x + 1) ^ 2 := by nlinarith
    linarith [hX₀ x hx]
  set T := X₀ + 2
  have hT_gt : X₀ < T := by dsimp only [T]; linarith
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope q
    (fun t ↦ -((q t + 1) ^ 2) + fkppFront t) hT_gt
    (fun s _ ↦ (hasDerivAt_logDeriv_fkppFront s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_logDeriv_fkppFront s)
  have hslope : (q T - q X₀) / (T - X₀) ≤ -(7 / 36 : ℝ) :=
    hξeq ▸ hq_deriv_le ξ hξ.1.le
  rw [div_le_iff₀ (sub_pos.mpr hT_gt)] at hslope
  have hT_ge : X₀ ≤ T := hT_gt.le
  have hqT_gt : -(1 / 3 : ℝ) < q T := hnot T hT_ge
  have hqX₀_neg : q X₀ < 0 := hq_neg X₀
  dsimp only [T] at hslope
  linarith

/-- Once `q x₁ ≤ -1 / 3` inside `{x ≥ X₀ | fkppFront x ≤ 1 / 4}`, the logarithmic derivative
remains `≤ -1 / 3` for all `x ≥ x₁`. -/
private theorem logDeriv_fkppFront_le_neg_third_of_le {X₀ x₁ : ℝ}
    (hX₀ : ∀ x ≥ X₀, fkppFront x ≤ 1 / 4) (hx₁ : X₀ ≤ x₁)
    (hq₁ : deriv fkppFront x₁ / fkppFront x₁ ≤ -(1 / 3 : ℝ)) :
    ∀ x ≥ x₁, deriv fkppFront x / fkppFront x ≤ -(1 / 3 : ℝ) := by
  let q : ℝ → ℝ := fun t ↦ deriv fkppFront t / fkppFront t
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_logDeriv_fkppFront t).continuousAt
  intro x hx
  by_contra hgt
  push Not at hgt
  let S : Set ℝ := Icc x₁ x ∩ q ⁻¹' Iic (-(1 / 3 : ℝ))
  have hSne : S.Nonempty := ⟨x₁, left_mem_Icc.mpr hx, hq₁⟩
  have hSbdd : BddAbove S := ⟨x, fun t ht ↦ ht.1.2⟩
  have hSclosed : IsClosed S :=
    hq_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ := sSup S
  have ht₀ : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_lt : t₀ < x := lt_of_le_of_ne ht₀.1.2 fun heq ↦ by
    have : q x ≤ -(1 / 3 : ℝ) := heq ▸ ht₀.2
    linarith
  have hgt_after : ∀ s ∈ Ioc t₀ x, -(1 / 3 : ℝ) < q s := by
    intro s hs
    by_contra hle
    push Not at hle
    exact not_le_of_gt hs.1 (le_csSup hSbdd ⟨⟨ht₀.1.1.trans hs.1.le, hs.2⟩, hle⟩)
  have hqt₀_ge : -(1 / 3 : ℝ) ≤ q t₀ := ge_of_tendsto
    (hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_lt] with s hs; exact (hgt_after s hs).le)
  have hqt₀_eq : q t₀ = -(1 / 3 : ℝ) := le_antisymm ht₀.2 hqt₀_ge
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope q
    (fun t ↦ -((q t + 1) ^ 2) + fkppFront t) ht₀_lt
    (fun s _ ↦ (hasDerivAt_logDeriv_fkppFront s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_logDeriv_fkppFront s)
  have hqξ_gt : -(1 / 3 : ℝ) < q ξ := hgt_after ξ ⟨hξ.1, hξ.2.le⟩
  have hξ_ge : X₀ ≤ ξ := hx₁.trans (ht₀.1.1.trans hξ.1.le)
  have hderiv_neg : -((q ξ + 1) ^ 2) + fkppFront ξ < 0 := by
    have hsq : (2 / 3 : ℝ) ^ 2 < (q ξ + 1) ^ 2 := by nlinarith
    linarith [hX₀ ξ hξ_ge]
  have hslope_pos : 0 < (q x - q t₀) / (x - t₀) :=
    div_pos (by linarith [hqt₀_eq]) (sub_pos.mpr ht₀_lt)
  linarith

/-- There exists `μ ∈ (0, 1 / 4]` such that `deriv fkppFront x / fkppFront x ≤ -(4 * μ)` for all
`x ≥ 0`. -/
theorem exists_fkppDecayRate :
    ∃ μ ∈ Ioc (0 : ℝ) (1 / 4 : ℝ),
      ∀ x ≥ 0, deriv fkppFront x / fkppFront x ≤ -(4 * μ) := by
  let q : ℝ → ℝ := fun t ↦ deriv fkppFront t / fkppFront t
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_logDeriv_fkppFront t).continuousAt
  have hev := tendsto_fkppFront_atTop.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  rw [eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  set X₀ := max X 0
  have hX₀_nn : 0 ≤ X₀ := le_max_right X 0
  have hX₀ : ∀ x ≥ X₀, fkppFront x ≤ 1 / 4 := fun x hx ↦
    (hX x ((le_max_left X 0).trans hx)).le
  obtain ⟨x₁, hx₁_ge, hq₁⟩ := exists_logDeriv_fkppFront_le_neg_third hX₀
  have hx₁_nn : 0 ≤ x₁ := hX₀_nn.trans hx₁_ge
  have htail := logDeriv_fkppFront_le_neg_third_of_le hX₀ hx₁_ge hq₁
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hx₁_nn⟩
    hq_cont.continuousOn
  have hqx₀_neg : q x₀ < 0 :=
    div_neg_of_neg_of_pos (deriv_fkppFront_neg x₀) (fkppFront_mem_Ioo x₀).1
  set M := max (q x₀) (-(1 / 3 : ℝ))
  have hM_neg : M < 0 := max_lt hqx₀_neg (by norm_num)
  set μ := min (1 / 4 : ℝ) (-M / 4)
  have hμ_pos : 0 < μ := lt_min (by norm_num) (by linarith)
  refine ⟨μ, ⟨hμ_pos, min_le_left _ _⟩, fun x hx ↦ ?_⟩
  have hq_le_M : q x ≤ M := by
    rcases le_total x x₁ with hle | hge
    · exact (hmax ⟨hx, hle⟩).trans (le_max_left _ _)
    · exact (htail x hge).trans (le_max_right _ _)
  have hμ_le : μ ≤ -M / 4 := min_le_right _ _
  linarith

/-- Canonical uniform exponential decay rate `μ ∈ (0, 1 / 4]` of the speed-2 Fisher--KPP front
`fkppFront` on `[0, ∞)`, satisfying `fkppFront' / fkppFront ≤ -4 μ`. -/
noncomputable def fkppDecayRate : ℝ :=
  Classical.choose exists_fkppDecayRate

/-- Positivity of the canonical Fisher--KPP decay rate `fkppDecayRate`. -/
theorem fkppDecayRate_pos : 0 < fkppDecayRate :=
  (Classical.choose_spec exists_fkppDecayRate).1.1

/-- Upper bound `fkppDecayRate ≤ 1 / 4`. -/
theorem fkppDecayRate_le_quarter : fkppDecayRate ≤ 1 / 4 :=
  (Classical.choose_spec exists_fkppDecayRate).1.2

/-- Uniform negative logarithmic-derivative bound on `[0, ∞)` for the canonical speed-2
Fisher--KPP traveling front `fkppFront`. -/
theorem deriv_div_fkppFront_le {x : ℝ} (hx : 0 ≤ x) :
    deriv fkppFront x / fkppFront x ≤ -(4 * fkppDecayRate) :=
  (Classical.choose_spec exists_fkppDecayRate).2 x hx

/-! ### Uniqueness and slope bound for normalized speed-2 Fisher--KPP solutions -/

/-- The globally Lipschitz planar vector field `(u, v) ↦ (v, -2 v - kppExt logisticReaction u)`
associated with the second-order ODE `U'' + 2 U' + U (1 - U) = 0`. -/
private noncomputable def logisticPhaseField (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -(2 * p.2) - TauCeti.PDE.kppExt logisticReaction p.1)

private theorem exists_lipschitzWith_logisticPhaseField :
    ∃ K : ℝ≥0, LipschitzWith K logisticPhaseField := by
  obtain ⟨L, hL⟩ := isFisherKPP_logistic.exists_lipschitzWith_kppExt
  refine ⟨L + 3, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  have hm : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_of_le_left dist_nonneg
  have h1 : dist p.2 q.2 ≤ ((L : ℝ) + 3) * max (dist p.1 q.1) (dist p.2 q.2) := by
    have hle : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
    nlinarith [L.coe_nonneg]
  have hL' : |TauCeti.PDE.kppExt logisticReaction p.1 -
      TauCeti.PDE.kppExt logisticReaction q.1| ≤ (L : ℝ) * dist p.1 q.1 := by
    simpa [Real.dist_eq] using hL.dist_le_mul p.1 q.1
  have h2 : dist (-(2 * p.2) - TauCeti.PDE.kppExt logisticReaction p.1)
      (-(2 * q.2) - TauCeti.PDE.kppExt logisticReaction q.1) ≤
      ((L : ℝ) + 3) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [Real.dist_eq]
    have hsub :
        (-(2 * p.2) - TauCeti.PDE.kppExt logisticReaction p.1) -
          (-(2 * q.2) - TauCeti.PDE.kppExt logisticReaction q.1) =
          -(2 * (p.2 - q.2)) -
            (TauCeti.PDE.kppExt logisticReaction p.1 -
              TauCeti.PDE.kppExt logisticReaction q.1) := by ring
    rw [hsub]
    calc |-(2 * (p.2 - q.2)) -
            (TauCeti.PDE.kppExt logisticReaction p.1 -
              TauCeti.PDE.kppExt logisticReaction q.1)|
        ≤ |-(2 * (p.2 - q.2))| +
            |TauCeti.PDE.kppExt logisticReaction p.1 -
              TauCeti.PDE.kppExt logisticReaction q.1| := abs_sub _ _
      _ = 2 * dist p.2 q.2 +
            |TauCeti.PDE.kppExt logisticReaction p.1 -
              TauCeti.PDE.kppExt logisticReaction q.1| := by
          rw [abs_neg, abs_mul, abs_of_pos two_pos, Real.dist_eq]
      _ ≤ 2 * dist p.2 q.2 + (L : ℝ) * dist p.1 q.1 := by linarith
      _ ≤ 2 * max (dist p.1 q.1) (dist p.2 q.2) +
            (L : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) := by
          gcongr <;> [exact le_max_right _ _; exact le_max_left _ _]
      _ ≤ ((L : ℝ) + 3) * max (dist p.1 q.1) (dist p.2 q.2) := by nlinarith
  simpa [logisticPhaseField, NNReal.coe_add, NNReal.coe_ofNat] using max_le h1 h2

/-- A `C²` solution `U : ℝ → (0, 1]` of `-2 U' = U'' + U (1 - U)` with `U 0 < 1` must satisfy
`U x < 1` everywhere on `ℝ`. -/
private theorem lt_one_of_fkpp_ode {U : ℝ → ℝ} (hcd : ContDiff ℝ 2 U)
    (hpos : ∀ x, 0 < U x) (hle : ∀ x, U x ≤ 1) (h0 : U 0 < 1)
    (hode : ∀ x, -(2 * deriv U x) = deriv (deriv U) x + U x * (1 - U x)) :
    ∀ x, U x < 1 := by
  have hdiff : Differentiable ℝ U := hcd.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv U) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) U := by exact_mod_cast hcd
    exact (contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)
  intro x₀
  refine lt_of_le_of_ne (hle x₀) fun hx₀ ↦ ?_
  have hmax : IsLocalMax U x₀ := Eventually.of_forall fun t ↦ (hle t).trans_eq hx₀.symm
  have hd0 : deriv U x₀ = 0 := hmax.deriv_eq_zero
  obtain ⟨K, hK⟩ := exists_lipschitzWith_logisticPhaseField
  have hU_sol : ∀ t, HasDerivAt (fun s ↦ (U s, deriv U s))
      (logisticPhaseField (U t, deriv U t)) t := fun t ↦ by
    have h1 : HasDerivAt U (logisticPhaseField (U t, deriv U t)).1 t :=
      (hdiff t).hasDerivAt
    have h2 : HasDerivAt (deriv U) (logisticPhaseField (U t, deriv U t)).2 t := by
      convert (hdiff' t).hasDerivAt using 1
      have hmem : U t ∈ Icc (0 : ℝ) 1 := ⟨(hpos t).le, hle t⟩
      rw [logisticPhaseField, TauCeti.PDE.kppExt_of_mem_Icc hmem, logisticReaction_apply]
      linarith [hode t]
    exact h1.prodMk h2
  have hconst_sol : ∀ t, HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ)))
      (logisticPhaseField (1, 0)) t := fun t ↦ by
    have hval : logisticPhaseField (1, 0) = (0, 0) := by
      simp [logisticPhaseField]
    rw [hval]
    exact hasDerivAt_const t ((1 : ℝ), (0 : ℝ))
  have heq : (fun s ↦ (U s, deriv U s)) = fun _ ↦ ((1 : ℝ), (0 : ℝ)) :=
    ODE_solution_unique_univ (v := fun _ p ↦ logisticPhaseField p) (s := fun _ ↦ univ) (t₀ := x₀)
      (fun _ ↦ hK.lipschitzOnWith) (fun t ↦ ⟨hU_sol t, trivial⟩)
      (fun t ↦ ⟨hconst_sol t, trivial⟩) (Prod.ext hx₀ hd0)
  have hU0 : U 0 = 1 := congrArg Prod.fst (congrFun heq 0)
  linarith

/-- A `C²` solution `U : ℝ → (0, 1)` of `-2 U' = U'' + U (1 - U)` with `U(-∞) = 1` is strictly
decreasing on `ℝ`. -/
private theorem strictAnti_of_fkpp_ode {U : ℝ → ℝ} (hcd : ContDiff ℝ 2 U)
    (hmem : ∀ x, U x ∈ Ioo (0 : ℝ) 1) (hbot : Tendsto U atBot (𝓝 1))
    (hode : ∀ x, -(2 * deriv U x) = deriv (deriv U) x + U x * (1 - U x)) :
    StrictAnti U := by
  have hdiff : Differentiable ℝ U := hcd.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv U) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) U := by exact_mod_cast hcd
    exact (contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)
  have hno_min : ∀ a b, a < b → ∀ x ∈ Ioo a b, ¬ IsMinOn U (Icc a b) x := by
    intro a b _ x hx hmin
    have hloc : IsLocalMin U x := hmin.isLocalMin (Icc_mem_nhds hx.1 hx.2)
    have hd1 : deriv U x = 0 := hloc.deriv_eq_zero
    have hd2_neg : deriv (deriv U) x < 0 := by
      have hprod : 0 < U x * (1 - U x) := mul_pos (hmem x).1 (sub_pos.mpr (hmem x).2)
      linarith [hode x]
    have hslope1 : Tendsto (fun t ↦ (deriv U t - deriv U x) / (t - x)) (𝓝[>] x)
        (𝓝 (deriv (deriv U) x)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hdiff' x).hasDerivAt
      exact (h.mono_left (nhdsWithin_mono x fun t ht ↦ ne_of_gt ht)).congr fun t ↦
        slope_def_field _ _ _
    have hev_neg : ∀ᶠ t in 𝓝[>] x, deriv U t < 0 := by
      filter_upwards [hslope1.eventually (Iio_mem_nhds hd2_neg), self_mem_nhdsWithin]
        with t ht hgt
      rw [hd1, sub_zero] at ht
      have hmul := (div_lt_iff₀ (sub_pos.mpr hgt)).mp ht
      linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg)
    set y := min b (x + δ / 2)
    have hxy : x < y := lt_min hx.2 (by linarith)
    have hstrict : U y < U x := by
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope U (deriv U) hxy
        hcd.continuous.continuousOn (fun s _ ↦ (hdiff s).hasDerivAt)
      have hξ_dist : dist ξ x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
        linarith [hξ.2, min_le_right b (x + δ / 2)]
      have hneg : (U y - U x) / (y - x) < 0 := hξeq ▸ hball hξ_dist hξ.1
      have hmul := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hneg
      linarith
    have hy_mem : y ∈ Icc a b := ⟨hx.1.le.trans hxy.le, min_le_left b (x + δ / 2)⟩
    have hle_min : U x ≤ U y := hmin hy_mem
    linarith
  have hanti : Antitone U := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · by_contra hgt
      push Not at hgt
      have hev := hbot.eventually (Ioi_mem_nhds (hmem b).2)
      rw [eventually_atBot] at hev
      obtain ⟨M, hM⟩ := hev
      set c := min M (a - 1)
      have hca : c < a := (min_le_right M (a - 1)).trans_lt (by linarith)
      have hUc : U b < U c := hM c (min_le_left M (a - 1))
      obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        ⟨a, ⟨hca.le, hlt.le⟩⟩ hcd.continuous.continuousOn
      have hmin_a : U x₀ ≤ U a := hmin ⟨hca.le, hlt.le⟩
      have hx₀_ne_c : x₀ ≠ c := fun h ↦ by rw [h] at hmin_a; linarith
      have hx₀_ne_b : x₀ ≠ b := fun h ↦ by rw [h] at hmin_a; linarith
      have hx₀_oo : x₀ ∈ Ioo c b :=
        ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_ne_c), lt_of_le_of_ne hx₀.2 hx₀_ne_b⟩
      exact hno_min c b (hca.trans hlt) x₀ hx₀_oo hmin
  have hderiv_nonpos : ∀ x, deriv U x ≤ 0 := fun x ↦ by
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hdiff x).hasDerivAt
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp ht) with hlt | hgt
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hanti hlt.le)) (sub_nonpos.mpr hlt.le)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hgt.le)) (sub_nonneg.mpr hgt.le)
  refine strictAnti_of_deriv_neg fun x ↦ lt_of_le_of_ne (hderiv_nonpos x) fun hzero ↦ ?_
  have hmax : IsLocalMax (deriv U) x :=
    Eventually.of_forall fun t ↦ (hderiv_nonpos t).trans_eq hzero.symm
  have hd2 : deriv (deriv U) x = 0 := hmax.deriv_eq_zero
  have hprod : 0 < U x * (1 - U x) := mul_pos (hmem x).1 (sub_pos.mpr (hmem x).2)
  linarith [hode x]

/-- **Uniqueness and logarithmic-derivative upper bound at `0` for normalized speed-2 Fisher--KPP
profiles.** Any `C²` solution `U : ℝ → (0, 1]` of `-2 U' = U'' + U (1 - U)` normalized by
`U 0 = θ ∈ (0, 1 / 4)` with `U(-∞) = 1` and `U(+∞) = 0` is a positive translate of `fkppFront`
and satisfies `deriv U 0 / U 0 ≤ -(4 * fkppDecayRate)`. -/
theorem fkpp_solution_logDeriv_zero_le {U : ℝ → ℝ} {θ : ℝ}
    (hcd : ContDiff ℝ 2 U) (hpos : ∀ x, 0 < U x) (hle : ∀ x, U x ≤ 1)
    (h0 : U 0 = θ) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 4))
    (hbot : Tendsto U atBot (𝓝 1)) (htop : Tendsto U atTop (𝓝 0))
    (hode : ∀ x, -(2 * deriv U x) = deriv (deriv U) x + U x * (1 - U x)) :
    deriv U 0 / U 0 ≤ -(4 * fkppDecayRate) := by
  have hlt1 : ∀ x, U x < 1 := lt_one_of_fkpp_ode hcd hpos hle (by linarith [hθ.2]) hode
  have hmem : ∀ x, U x ∈ Ioo (0 : ℝ) 1 := fun x ↦ ⟨hpos x, hlt1 x⟩
  have hanti : StrictAnti U := strictAnti_of_fkpp_ode hcd hmem hbot hode
  have hfront : TauCeti.PDE.IsTravelingFront logisticReaction 2 U := by
    rw [TauCeti.PDE.isTravelingFront_iff]
    refine ⟨hcd, hmem, hanti, hbot, htop, fun x ↦ ?_⟩
    rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hmem x)), logisticReaction_apply]
    linarith [hode x]
  have hhalf_mem : (1 / 2 : ℝ) ∈ range U := by
    rw [hfront.range_eq_Ioo]
    norm_num
  obtain ⟨r₀, hr₀⟩ := hhalf_mem
  have hfront' : TauCeti.PDE.IsTravelingFront logisticReaction
      (TauCeti.PDE.kppMinimalSpeed logisticReaction) U := by
    rwa [kppMinimalSpeed_logistic]
  have hshift : ∀ x, U x = fkppFront (x - r₀) := fun x ↦ by
    have h := TauCeti.PDE.eq_shift_kppFront_of_isTravelingFront isFisherKPP_logistic
      hfront' hr₀ (x - r₀)
    simpa [sub_add_cancel, fkppFront_def] using h
  set s₀ := -r₀
  have hU_eq : U = fun x ↦ fkppFront (x + s₀) := funext fun x ↦ by
    simpa [s₀, sub_eq_add_neg] using hshift x
  have hs₀_pos : 0 < s₀ := by
    by_contra hnot
    push Not at hnot
    have hle_half : fkppFront 0 ≤ fkppFront s₀ := strictAnti_fkppFront.antitone hnot
    have hfs₀ : fkppFront s₀ = θ := by
      have := congrFun hU_eq 0
      simpa [h0] using this.symm
    rw [fkppFront_zero, hfs₀] at hle_half
    linarith [hθ.2]
  have hderiv_zero : deriv U 0 = deriv fkppFront s₀ := by
    rw [hU_eq]
    have h := (isTravelingFront_fkppFront.differentiable (0 + s₀)).hasDerivAt.comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).add_const s₀)
    simpa [Function.comp_def] using h.deriv
  have hval_zero : U 0 = fkppFront s₀ := by
    rw [hU_eq]; simp
  rw [hderiv_zero, hval_zero]
  exact deriv_div_fkppFront_le hs₀_pos.le

end Papers.arxiv_2102_06065
