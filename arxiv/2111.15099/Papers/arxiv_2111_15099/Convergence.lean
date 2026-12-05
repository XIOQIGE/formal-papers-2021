module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Milne, Étienne Bilocq, Adrian
   Nachman, "Trust the Critics: Generatorless and Multipurpose WGANs with Initial Convergence
   Guarantees", arXiv:2111.15099 (v1), https://arxiv.org/abs/2111.15099. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15099.Basic
public import Papers.arxiv_2111_15099.SingleStep

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Initial Geometric Convergence of Trust the Critics (TTC)

This module formalizes the multi-step initial geometric convergence theorem for Trust the Critics
(TTC) from Milne, Bilocq, and Nachman (`arXiv:2111.15099v1`), proved in Lean with standard
axioms:

1. **Convergence horizon `ttcHorizon`**: `ttcHorizon θ ℓ₀ W₁` formalizes the natural-number
   horizon `N(θ) = ⌈log_{1 - θ}(1 - ℓ₀ / W₁)⌉ - 1`, together with its ceiling bounds
   (`coe_ttcHorizon_eq_ceil_sub_one`, `ttcHorizon_lt_log_div_log`,
   `log_div_log_le_ttcHorizon_add_one`), its exact geometric-power equivalence
   `le_ttcHorizon_iff_mul_one_sub_pow_lt`, and the terminal contraction inequality
   `pow_ttcHorizon_add_one_le`.
2. **Iterated optimal transport maps**: `ttcIterOptimalMap`, recursively composing `T₀` with the
   inverse TTC maps `ttcInvMap u₀ (ηseq k)` along a trajectory.
3. **Inductive invariants and initial geometric convergence (`ttc_geometric_convergence`)**: for
   every `n ≤ ttcHorizon θ (minTransportLength Ω μ₀ T₀) (TauCeti.wassersteinEDist 1 μ₀ ν).toReal`,
   `u₀` remains a `1`-Wasserstein Kantorovich potential for `(μseq n, ν)`,
   `W₁(μseq n, ν) = (1 - θ) ^ n * W₁(μ₀, ν)`, `μseq n` remains concentrated on `Ω` and absolutely
   continuous with respect to `volume`, `ttcIterOptimalMap` produces an optimal transport map `T_n`
   with `minTransportLength Ω (μseq n) T_n ≥ ℓ₀ - W₁ * (1 - (1 - θ) ^ n)`, and at the horizon
   `N := ttcHorizon θ ℓ₀ W₁` we have `W₁(μseq N, ν) ≤ (W₁ - ℓ₀) / (1 - θ)`.
4. **Uniform-length boundary regime (`ttc_geometric_convergence_of_minTransportLength_eq`)**: when
   `0 < minTransportLength Ω μ₀ T₀ = W₁(μ₀, ν)`, the geometric decay
   `W₁(μseq n, ν) = (1 - θ) ^ n * W₁(μ₀, ν)` holds for all `n : ℕ`.
5. **Concrete non-vacuity and horizon-sharpness witnesses on `ℝ`**: explicit evaluation
   `ttcHorizon (1 / 4) 1 2 = 2` together with a two-interval transport witness on `[0, 6]` where
   geometric decay holds for `n = 0, 1, 2` (`W₁(μ₂, ν) = 9 / 8 ≤ 4 / 3`) and breaks at `n = 3`.

## Main declarations

- `Papers.arxiv_2111_15099.ttcHorizon`,
  `Papers.arxiv_2111_15099.ttcHorizon_def`,
  `Papers.arxiv_2111_15099.coe_ttcHorizon_eq_ceil_sub_one`,
  `Papers.arxiv_2111_15099.ttcHorizon_lt_log_div_log`,
  `Papers.arxiv_2111_15099.log_div_log_le_ttcHorizon_add_one`,
  `Papers.arxiv_2111_15099.le_ttcHorizon_iff_one_sub_div_lt_pow`,
  `Papers.arxiv_2111_15099.le_ttcHorizon_iff_mul_one_sub_pow_lt`,
  `Papers.arxiv_2111_15099.pow_ttcHorizon_add_one_le`.
- `Papers.arxiv_2111_15099.ttcIterOptimalMap`,
  `Papers.arxiv_2111_15099.ttcIterOptimalMap_zero`,
  `Papers.arxiv_2111_15099.ttcIterOptimalMap_succ`.
- `Papers.arxiv_2111_15099.isTTCSequence_inductive_properties`,
  `Papers.arxiv_2111_15099.ttc_geometric_convergence`,
  `Papers.arxiv_2111_15099.ttc_wassersteinEDist_horizon_le`,
  `Papers.arxiv_2111_15099.ttc_geometric_convergence_of_minTransportLength_eq`.
- `Papers.arxiv_2111_15099.ttcHorizon_quarter_one_two`,
  `Papers.arxiv_2111_15099.twoBlock_ttc_convergence_and_sharpness_witness`.

## Source correspondence

- `TTC.tex` (`arXiv:2111.15099v1`):
  - Theorem 2 (`TTC.tex:363-377`, proof in Appendix A,
    `TTC.tex:823-894`):
    - Horizon formula `N(θ)`: `ttcHorizon`, `coe_ttcHorizon_eq_ceil_sub_one`,
      `ttcHorizon_lt_log_div_log`, `log_div_log_le_ttcHorizon_add_one`.
    - Inductive claims (i)–(iv) (`TTC.tex:826-840`): `isTTCSequence_inductive_properties`,
      `ttcIterOptimalMap`.
    - Geometric rate and horizon bound (`TTC.tex:366-375`):
      `ttc_geometric_convergence`, `ttc_wassersteinEDist_horizon_le`,
      `ttc_geometric_convergence_of_minTransportLength_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Gradient

namespace Papers.arxiv_2111_15099

/-! ### 1. Convergence horizon index and logarithmic ceiling estimates -/

section Horizon

/-- Natural-number convergence horizon `N(θ) = ⌈log_{1 - θ}(1 - ℓ₀ / W₁)⌉ - 1` up to which
geometric decay of `W₁(μ_n, ν)` is guaranteed. -/
def ttcHorizon (θ ℓ₀ W₁ : ℝ) : ℕ :=
  (⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ - 1).toNat

/-- Equational unfolding of `ttcHorizon`. -/
theorem ttcHorizon_def (θ ℓ₀ W₁ : ℝ) :
    ttcHorizon θ ℓ₀ W₁ = (⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ - 1).toNat :=
  rfl

/-- In the non-degenerate regime `0 < θ < 1` and `0 < ℓ₀ < W₁`, the real horizon ratio
`log (1 - ℓ₀ / W₁) / log (1 - θ)` is strictly positive. -/
theorem log_div_log_pos {θ ℓ₀ W₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hℓ₀ : 0 < ℓ₀)
    (hℓW : ℓ₀ < W₁) :
    0 < Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ) := by
  have hW_pos : 0 < W₁ := hℓ₀.trans hℓW
  have hdiv_pos : 0 < ℓ₀ / W₁ := div_pos hℓ₀ hW_pos
  have hdiv_lt : ℓ₀ / W₁ < 1 := (div_lt_one hW_pos).2 hℓW
  have hnum_neg : Real.log (1 - ℓ₀ / W₁) < 0 :=
    Real.log_neg (sub_pos.2 hdiv_lt) (sub_lt_self 1 hdiv_pos)
  have hden_neg : Real.log (1 - θ) < 0 :=
    Real.log_neg (sub_pos.2 hθ₁) (sub_lt_self 1 hθ₀)
  exact div_pos_of_neg_of_neg hnum_neg hden_neg

private lemma one_le_ceil_log_div_log {θ ℓ₀ W₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hℓ₀ : 0 < ℓ₀)
    (hℓW : ℓ₀ < W₁) :
    (1 : ℤ) ≤ ⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ :=
  Int.one_le_ceil_iff.2 (log_div_log_pos hθ₀ hθ₁ hℓ₀ hℓW)

/-- Exact integer identity `(ttcHorizon θ ℓ₀ W₁ : ℤ) = ⌈log (1 - ℓ₀ / W₁) / log (1 - θ)⌉ - 1`. -/
theorem coe_ttcHorizon_eq_ceil_sub_one {θ ℓ₀ W₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hℓ₀ : 0 < ℓ₀)
    (hℓW : ℓ₀ < W₁) :
    (ttcHorizon θ ℓ₀ W₁ : ℤ) = ⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ - 1 := by
  have h1 := one_le_ceil_log_div_log hθ₀ hθ₁ hℓ₀ hℓW
  rw [ttcHorizon_def, Int.toNat_of_nonneg (by omega)]

/-- Strict upper bound `(ttcHorizon θ ℓ₀ W₁ : ℝ) < log (1 - ℓ₀ / W₁) / log (1 - θ)`. -/
theorem ttcHorizon_lt_log_div_log {θ ℓ₀ W₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hℓ₀ : 0 < ℓ₀)
    (hℓW : ℓ₀ < W₁) :
    (ttcHorizon θ ℓ₀ W₁ : ℝ) < Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ) := by
  have hceil : Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ) ≤
      (⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ : ℝ) :=
    Int.le_ceil _
  have hlt : (⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ : ℝ) - 1 <
      Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ) := by
    have h2 := Int.ceil_lt_add_one (Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ))
    linarith
  have hcast : ((ttcHorizon θ ℓ₀ W₁ : ℕ) : ℝ) =
      (⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ : ℝ) - 1 := by
    have h := congrArg (Int.cast : ℤ → ℝ) (coe_ttcHorizon_eq_ceil_sub_one hθ₀ hθ₁ hℓ₀ hℓW)
    simpa [Int.cast_natCast, Int.cast_sub, Int.cast_one] using h
  rw [hcast]
  exact hlt

/-- Ceiling upper bound `log (1 - ℓ₀ / W₁) / log (1 - θ) ≤ ttcHorizon θ ℓ₀ W₁ + 1`. -/
theorem log_div_log_le_ttcHorizon_add_one {θ ℓ₀ W₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hℓ₀ : 0 < ℓ₀) (hℓW : ℓ₀ < W₁) :
    Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ) ≤ (ttcHorizon θ ℓ₀ W₁ : ℝ) + 1 := by
  have hcast : ((ttcHorizon θ ℓ₀ W₁ : ℤ) : ℝ) =
      (⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ : ℝ) - 1 := by
    have h := congrArg (Int.cast : ℤ → ℝ) (coe_ttcHorizon_eq_ceil_sub_one hθ₀ hθ₁ hℓ₀ hℓW)
    simpa [Int.cast_sub, Int.cast_one] using h
  have hceil := Int.le_ceil (Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ))
  rw [← Int.cast_natCast, hcast]
  linarith

/-- Equivalence between `n ≤ ttcHorizon θ ℓ₀ W₁` and `1 - ℓ₀ / W₁ < (1 - θ) ^ n`. -/
theorem le_ttcHorizon_iff_one_sub_div_lt_pow {θ ℓ₀ W₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hℓ₀ : 0 < ℓ₀) (hℓW : ℓ₀ < W₁) (n : ℕ) :
    n ≤ ttcHorizon θ ℓ₀ W₁ ↔ 1 - ℓ₀ / W₁ < (1 - θ) ^ n := by
  have hW_pos : 0 < W₁ := hℓ₀.trans hℓW
  have hdiv_lt : ℓ₀ / W₁ < 1 := (div_lt_one hW_pos).2 hℓW
  have hbase_pos : 0 < 1 - θ := sub_pos.2 hθ₁
  have hden_neg : Real.log (1 - θ) < 0 := Real.log_neg hbase_pos (sub_lt_self 1 hθ₀)
  have hceil_iff :
      n ≤ ttcHorizon θ ℓ₀ W₁ ↔ (n : ℝ) < Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ) := by
    rw [← Int.ofNat_le, coe_ttcHorizon_eq_ceil_sub_one hθ₀ hθ₁ hℓ₀ hℓW]
    constructor
    · intro hle
      have h1 : (n : ℤ) + 1 ≤ ⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ := by omega
      have h2 : (n : ℝ) + 1 ≤ (⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ : ℝ) := by
        exact_mod_cast h1
      have h3 := Int.ceil_lt_add_one (Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ))
      linarith
    · intro hlt
      have hlt_int : (n : ℤ) < ⌈Real.log (1 - ℓ₀ / W₁) / Real.log (1 - θ)⌉ :=
        Int.lt_ceil.2 hlt
      omega
  rw [hceil_iff, lt_div_iff_of_neg hden_neg, ← Real.log_pow]
  constructor
  · intro hlog
    have hexp := Real.exp_lt_exp.2 hlog
    rwa [Real.exp_log (pow_pos hbase_pos n), Real.exp_log (sub_pos.2 hdiv_lt)] at hexp
  · intro hpow
    exact Real.log_lt_log (sub_pos.2 hdiv_lt) hpow

/-- Equivalence between `n ≤ ttcHorizon θ ℓ₀ W₁` and `W₁ * (1 - (1 - θ) ^ n) < ℓ₀`. -/
theorem le_ttcHorizon_iff_mul_one_sub_pow_lt {θ ℓ₀ W₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hℓ₀ : 0 < ℓ₀) (hℓW : ℓ₀ < W₁) (n : ℕ) :
    n ≤ ttcHorizon θ ℓ₀ W₁ ↔ W₁ * (1 - (1 - θ) ^ n) < ℓ₀ := by
  have hW_pos : 0 < W₁ := hℓ₀.trans hℓW
  rw [le_ttcHorizon_iff_one_sub_div_lt_pow hθ₀ hθ₁ hℓ₀ hℓW n]
  constructor
  · intro h
    have hmul : W₁ * (1 - ℓ₀ / W₁) < W₁ * (1 - θ) ^ n := mul_lt_mul_of_pos_left h hW_pos
    have hsimp : W₁ * (1 - ℓ₀ / W₁) = W₁ - ℓ₀ := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hW_pos.ne']
    linarith
  · intro h
    have hmul : W₁ * (1 - ℓ₀ / W₁) < W₁ * (1 - θ) ^ n := by
      have hsimp : W₁ * (1 - ℓ₀ / W₁) = W₁ - ℓ₀ := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hW_pos.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul hW_pos.le

/-- Terminal contraction inequality `(1 - θ) ^ (ttcHorizon θ ℓ₀ W₁ + 1) ≤ 1 - ℓ₀ / W₁`. -/
theorem pow_ttcHorizon_add_one_le {θ ℓ₀ W₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hℓ₀ : 0 < ℓ₀)
    (hℓW : ℓ₀ < W₁) :
    (1 - θ) ^ (ttcHorizon θ ℓ₀ W₁ + 1) ≤ 1 - ℓ₀ / W₁ := by
  have hW_pos : 0 < W₁ := hℓ₀.trans hℓW
  have hdiv_lt : ℓ₀ / W₁ < 1 := (div_lt_one hW_pos).2 hℓW
  have hbase_pos : 0 < 1 - θ := sub_pos.2 hθ₁
  have hden_neg : Real.log (1 - θ) < 0 := Real.log_neg hbase_pos (sub_lt_self 1 hθ₀)
  have hle1 := log_div_log_le_ttcHorizon_add_one hθ₀ hθ₁ hℓ₀ hℓW
  have hlog : (((ttcHorizon θ ℓ₀ W₁ + 1 : ℕ) : ℝ)) * Real.log (1 - θ) ≤ Real.log (1 - ℓ₀ / W₁) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_le_iff_of_neg hden_neg).1 hle1
  rw [← Real.log_pow] at hlog
  have hexp := Real.exp_le_exp.2 hlog
  rwa [Real.exp_log (pow_pos hbase_pos _), Real.exp_log (sub_pos.2 hdiv_lt)] at hexp

end Horizon

/-! ### 2. Iterated optimal transport maps -/

section IterOptimalMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Recursively constructed optimal transport maps `T_n = T_{n-1} ∘ ttcInvMap u₀ (ηseq (n - 1))`
along a TTC trajectory. -/
def ttcIterOptimalMap (u₀ : E → ℝ) (ηseq : ℕ → ℝ) (T₀ : E → E) : ℕ → E → E
  | 0 => T₀
  | n + 1 => ttcIterOptimalMap u₀ ηseq T₀ n ∘ ttcInvMap u₀ (ηseq n)

/-- At index `0`, `ttcIterOptimalMap` is `T₀`. -/
@[simp]
theorem ttcIterOptimalMap_zero (u₀ : E → ℝ) (ηseq : ℕ → ℝ) (T₀ : E → E) :
    ttcIterOptimalMap u₀ ηseq T₀ 0 = T₀ :=
  rfl

/-- Successive step relation for `ttcIterOptimalMap`. -/
@[simp]
theorem ttcIterOptimalMap_succ (u₀ : E → ℝ) (ηseq : ℕ → ℝ) (T₀ : E → E) (n : ℕ) :
    ttcIterOptimalMap u₀ ηseq T₀ (n + 1) =
      ttcIterOptimalMap u₀ ηseq T₀ n ∘ ttcInvMap u₀ (ηseq n) :=
  rfl

end IterOptimalMap

/-! ### 3. Initial geometric convergence of TTC -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Inductive invariants of TTC up to the horizon `N(θ)`**: for every `n ≤ ttcHorizon θ ℓ₀ W₁`
(where `ℓ₀ = minTransportLength Ω μ₀ T₀` and `W₁ = (TauCeti.wassersteinEDist 1 μ₀ ν).toReal`),
1. `useq 0` is a `1`-Wasserstein Kantorovich potential for `(μseq n, ν)`,
2. `(TauCeti.wassersteinEDist 1 (μseq n) ν).toReal = (1 - θ) ^ n * W₁`,
3. `(μseq n) Ωᶜ = 0` and `μseq n ≪ volume`, and
4. `T_n := ttcIterOptimalMap (useq 0) (fun k ↦ θ * (TauCeti.wassersteinEDist 1 (μseq k) ν).toReal)
   T₀ n` is a Kantorovich-optimal transport map from `μseq n` to `ν` with
   `ℓ₀ - W₁ * (1 - (1 - θ) ^ n) ≤ minTransportLength Ω (μseq n) T_n`. -/
theorem isTTCSequence_inductive_properties {Ω : Set E} {μ₀ ν : Measure E}
    [IsProbabilityMeasure μ₀] {T₀ : E → E} {θ : ℝ} {μseq : ℕ → Measure E} {useq : ℕ → E → ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hμ₀_Ω : μ₀ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0)
    (hμ₀_ac : μ₀ ≪ volume)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ₀ ν T₀)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (htc : IsTTCSequence μ₀ ν θ μseq useq)
    (hℓ_pos : 0 < minTransportLength Ω μ₀ T₀)
    (hℓ_lt : minTransportLength Ω μ₀ T₀ < (TauCeti.wassersteinEDist 1 μ₀ ν).toReal)
    {n : ℕ}
    (hn :
      n ≤ ttcHorizon θ (minTransportLength Ω μ₀ T₀) (TauCeti.wassersteinEDist 1 μ₀ ν).toReal) :
    let ℓ₀ : ℝ := minTransportLength Ω μ₀ T₀
    let W₁ : ℝ := (TauCeti.wassersteinEDist 1 μ₀ ν).toReal
    let ηseq : ℕ → ℝ := fun k ↦ θ * (TauCeti.wassersteinEDist 1 (μseq k) ν).toReal
    let Tn : E → E := ttcIterOptimalMap (useq 0) ηseq T₀ n
    IsOneWassersteinKantorovichPotential (μseq n) ν (useq 0) ∧
      (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal = (1 - θ) ^ n * W₁ ∧
      (μseq n) Ωᶜ = 0 ∧
      μseq n ≪ volume ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) (μseq n) ν Tn ∧
      ℓ₀ - W₁ * (1 - (1 - θ) ^ n) ≤ minTransportLength Ω (μseq n) Tn := by
  intro ℓ₀ W₁ ηseq Tn
  have : IsProbabilityMeasure ν := by
    rw [← hT₀.map_eq]
    infer_instance
  induction n with
  | zero =>
    have hμ_eq : μseq 0 = μ₀ := htc.1
    have hu₀ : IsOneWassersteinKantorovichPotential (μseq 0) ν (useq 0) := (htc.2 0).1
    have hW0 : (TauCeti.wassersteinEDist 1 (μseq 0) ν).toReal = (1 - θ) ^ 0 * W₁ := by
      simp [hμ_eq, W₁]
    have hΩ0 : (μseq 0) Ωᶜ = 0 := hμ_eq ▸ hμ₀_Ω
    have hac0 : μseq 0 ≪ volume := hμ_eq ▸ hμ₀_ac
    have hT0' :
        TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) (μseq 0) ν
          (ttcIterOptimalMap (useq 0) ηseq T₀ 0) := by
      simpa only [ttcIterOptimalMap_zero, hμ_eq] using hT₀
    have hℓ0 :
        ℓ₀ - W₁ * (1 - (1 - θ) ^ 0) ≤
          minTransportLength Ω (μseq 0) (ttcIterOptimalMap (useq 0) ηseq T₀ 0) := by
      simp [hμ_eq, ℓ₀]
    exact ⟨hu₀, hW0, hΩ0, hac0, hT0', hℓ0⟩
  | succ k ih =>
    obtain ⟨hu₀_k, hWk, hΩk, hack, hTk, hℓk⟩ := ih (Nat.le_of_succ_le hn)
    have : IsProbabilityMeasure (μseq k) := htc.isProbabilityMeasure k
    have hμk_mom : TauCeti.HasFiniteMoment 1 (μseq k) :=
      hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hΩk
    have hν_mom : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hνΩ
    have hW₁_pos : 0 < W₁ := hℓ_pos.trans hℓ_lt
    have hbound_succ : W₁ * (1 - (1 - θ) ^ (k + 1)) < ℓ₀ :=
      (le_ttcHorizon_iff_mul_one_sub_pow_lt hθ₀ hθ₁ hℓ_pos hℓ_lt (k + 1)).1 hn
    have hηk_eq : ηseq k = θ * ((1 - θ) ^ k * W₁) := by
      dsimp [ηseq]
      rw [hWk]
    have hηk_nn : 0 ≤ ηseq k := by
      rw [hηk_eq]
      have h1 : 0 ≤ (1 - θ) ^ k := pow_nonneg (sub_nonneg.2 hθ₁.le) k
      positivity
    have hηk_lt_rem : ηseq k < ℓ₀ - W₁ * (1 - (1 - θ) ^ k) := by
      rw [hηk_eq]
      have hid : W₁ * (1 - (1 - θ) ^ k) + θ * ((1 - θ) ^ k * W₁) =
          W₁ * (1 - (1 - θ) ^ (k + 1)) := by
        rw [pow_succ]
        ring
      linarith
    have hηk_lt_len :
        ηseq k < minTransportLength Ω (μseq k) (ttcIterOptimalMap (useq 0) ηseq T₀ k) :=
      hηk_lt_rem.trans_le hℓk
    have hℓk_pos :
        0 < minTransportLength Ω (μseq k) (ttcIterOptimalMap (useq 0) ηseq T₀ k) :=
      hηk_nn.trans_lt hηk_lt_len
    have hstep_eq :
        μseq (k + 1) = (μseq k).map (ttcStepMap (useq 0) (ηseq k)) := by
      rw [(htc.2 k).2]
      exact map_ttcStepMap_eq_of_minTransportLength_pos hack hμk_mom hν_mom hΩk hTk hℓk_pos
        hu₀_k (htc.2 k).1 (ηseq k)
    have hu₀_succ : IsOneWassersteinKantorovichPotential (μseq (k + 1)) ν (useq 0) := by
      rw [hstep_eq]
      exact isOneWassersteinKantorovichPotential_map_ttcStepMap hΩ_comp hΩ_conv hΩk hνΩ hack
        hu₀_k hTk hηk_nn hηk_lt_len
    have hW_succ :
        (TauCeti.wassersteinEDist 1 (μseq (k + 1)) ν).toReal = (1 - θ) ^ (k + 1) * W₁ := by
      rw [hstep_eq,
        wassersteinEDist_map_ttcStepMap_toReal_eq hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k hTk hηk_nn
          hηk_lt_len,
        hWk, hηk_eq, pow_succ]
      ring
    have hΩ_succ : (μseq (k + 1)) Ωᶜ = 0 := by
      rw [hstep_eq]
      exact map_ttcStepMap_compl_eq_zero hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k hTk hηk_nn hηk_lt_len
    have hac_succ : μseq (k + 1) ≪ volume := by
      rw [hstep_eq]
      exact map_ttcStepMap_absolutelyContinuous hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k hTk hηk_nn
        hηk_lt_len
    have hT_succ :
        TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) (μseq (k + 1)) ν
          (ttcIterOptimalMap (useq 0) ηseq T₀ (k + 1)) := by
      rw [hstep_eq, ttcIterOptimalMap_succ]
      exact isKantorovichOptimalTransportMap_map_ttcStepMap hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k
        hTk hηk_nn hηk_lt_len
    have hℓ_succ :
        ℓ₀ - W₁ * (1 - (1 - θ) ^ (k + 1)) ≤
          minTransportLength Ω (μseq (k + 1)) (ttcIterOptimalMap (useq 0) ηseq T₀ (k + 1)) := by
      have hsub_step :=
        minTransportLength_sub_le_map_ttcStepMap hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k hTk hηk_nn
          hηk_lt_len
      rw [hstep_eq, ttcIterOptimalMap_succ]
      calc ℓ₀ - W₁ * (1 - (1 - θ) ^ (k + 1))
          = (ℓ₀ - W₁ * (1 - (1 - θ) ^ k)) - ηseq k := by rw [hηk_eq, pow_succ]; ring
        _ ≤ minTransportLength Ω (μseq k) (ttcIterOptimalMap (useq 0) ηseq T₀ k) - ηseq k :=
            sub_le_sub_right hℓk _
        _ ≤ minTransportLength Ω (Measure.map (ttcStepMap (useq 0) (ηseq k)) (μseq k))
              (ttcIterOptimalMap (useq 0) ηseq T₀ k ∘ ttcInvMap (useq 0) (ηseq k)) :=
            hsub_step
    exact ⟨hu₀_succ, hW_succ, hΩ_succ, hac_succ, hT_succ, hℓ_succ⟩

/-- **Initial geometric convergence of TTC**: for a TTC sequence `(μseq, useq)` starting at `μ₀`
toward `ν` with step factor `θ ∈ (0, 1)`, if `0 < ℓ₀ := minTransportLength Ω μ₀ T₀` and
`ℓ₀ < W₁ := (TauCeti.wassersteinEDist 1 μ₀ ν).toReal`, then for all
`n ≤ N(θ) := ttcHorizon θ ℓ₀ W₁`, `W₁(μseq n, ν) = (1 - θ) ^ n * W₁(μ₀, ν)`, and at `n = N(θ)` we
have `W₁(μseq N(θ), ν) ≤ (W₁(μ₀, ν) - ℓ₀) / (1 - θ)`. -/
theorem ttc_geometric_convergence {Ω : Set E} {μ₀ ν : Measure E} [IsProbabilityMeasure μ₀]
    {T₀ : E → E} {θ : ℝ} {μseq : ℕ → Measure E} {useq : ℕ → E → ℝ} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hμ₀_Ω : μ₀ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ₀_ac : μ₀ ≪ volume)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ₀ ν T₀)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (htc : IsTTCSequence μ₀ ν θ μseq useq)
    (hℓ_pos : 0 < minTransportLength Ω μ₀ T₀)
    (hℓ_lt : minTransportLength Ω μ₀ T₀ < (TauCeti.wassersteinEDist 1 μ₀ ν).toReal) :
    let ℓ₀ : ℝ := minTransportLength Ω μ₀ T₀
    let W₁ : ℝ := (TauCeti.wassersteinEDist 1 μ₀ ν).toReal
    let N : ℕ := ttcHorizon θ ℓ₀ W₁
    (∀ n ≤ N, (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal = (1 - θ) ^ n * W₁) ∧
      (TauCeti.wassersteinEDist 1 (μseq N) ν).toReal ≤ (W₁ - ℓ₀) / (1 - θ) := by
  intro ℓ₀ W₁ N
  have hrate : ∀ n ≤ N, (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal = (1 - θ) ^ n * W₁ :=
    fun n hn ↦
      (isTTCSequence_inductive_properties hΩ_comp hΩ_conv hμ₀_Ω hνΩ hμ₀_ac hT₀ hθ₀ hθ₁ htc
        hℓ_pos hℓ_lt hn).2.1
  refine ⟨hrate, ?_⟩
  have hW₁_pos : 0 < W₁ := hℓ_pos.trans hℓ_lt
  have hbase_pos : 0 < 1 - θ := sub_pos.2 hθ₁
  have hWN : (TauCeti.wassersteinEDist 1 (μseq N) ν).toReal = (1 - θ) ^ N * W₁ :=
    hrate N le_rfl
  have hpow := pow_ttcHorizon_add_one_le hθ₀ hθ₁ hℓ_pos hℓ_lt
  have hmul : (1 - θ) ^ (N + 1) * W₁ ≤ W₁ - ℓ₀ := by
    have h1 := mul_le_mul_of_nonneg_right hpow hW₁_pos.le
    have h2 : (1 - ℓ₀ / W₁) * W₁ = W₁ - ℓ₀ := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hW₁_pos.ne']
    rwa [h2] at h1
  rw [hWN, le_div_iff₀ hbase_pos]
  calc (1 - θ) ^ N * W₁ * (1 - θ) = (1 - θ) ^ (N + 1) * W₁ := by rw [pow_succ]; ring
    _ ≤ W₁ - ℓ₀ := hmul

/-- Terminal horizon bound extracted from `ttc_geometric_convergence`. -/
theorem ttc_wassersteinEDist_horizon_le {Ω : Set E} {μ₀ ν : Measure E} [IsProbabilityMeasure μ₀]
    {T₀ : E → E} {θ : ℝ} {μseq : ℕ → Measure E} {useq : ℕ → E → ℝ} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hμ₀_Ω : μ₀ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ₀_ac : μ₀ ≪ volume)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ₀ ν T₀)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (htc : IsTTCSequence μ₀ ν θ μseq useq)
    (hℓ_pos : 0 < minTransportLength Ω μ₀ T₀)
    (hℓ_lt : minTransportLength Ω μ₀ T₀ < (TauCeti.wassersteinEDist 1 μ₀ ν).toReal) :
    let ℓ₀ : ℝ := minTransportLength Ω μ₀ T₀
    let W₁ : ℝ := (TauCeti.wassersteinEDist 1 μ₀ ν).toReal
    let N : ℕ := ttcHorizon θ ℓ₀ W₁
    (TauCeti.wassersteinEDist 1 (μseq N) ν).toReal ≤ (W₁ - ℓ₀) / (1 - θ) :=
  (ttc_geometric_convergence hΩ_comp hΩ_conv hμ₀_Ω hνΩ hμ₀_ac hT₀ hθ₀ hθ₁ htc hℓ_pos hℓ_lt).2

/-- **Uniform-transport-length boundary regime**: when `0 < minTransportLength Ω μ₀ T₀ = W₁(μ₀, ν)`
(so all transport distances equal the mean `W₁(μ₀, ν)`), the geometric decay
`W₁(μseq n, ν) = (1 - θ) ^ n * W₁(μ₀, ν)` holds for **every** `n : ℕ`. -/
theorem ttc_geometric_convergence_of_minTransportLength_eq {Ω : Set E} {μ₀ ν : Measure E}
    [IsProbabilityMeasure μ₀] {T₀ : E → E} {θ : ℝ} {μseq : ℕ → Measure E} {useq : ℕ → E → ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hμ₀_Ω : μ₀ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0)
    (hμ₀_ac : μ₀ ≪ volume)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ₀ ν T₀)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (htc : IsTTCSequence μ₀ ν θ μseq useq)
    (hℓ_pos : 0 < minTransportLength Ω μ₀ T₀)
    (hℓ_eq : minTransportLength Ω μ₀ T₀ = (TauCeti.wassersteinEDist 1 μ₀ ν).toReal) (n : ℕ) :
    let W₁ : ℝ := (TauCeti.wassersteinEDist 1 μ₀ ν).toReal
    let ηseq : ℕ → ℝ := fun k ↦ θ * (TauCeti.wassersteinEDist 1 (μseq k) ν).toReal
    let Tn : E → E := ttcIterOptimalMap (useq 0) ηseq T₀ n
    IsOneWassersteinKantorovichPotential (μseq n) ν (useq 0) ∧
      (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal = (1 - θ) ^ n * W₁ ∧
      (μseq n) Ωᶜ = 0 ∧
      μseq n ≪ volume ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) (μseq n) ν Tn ∧
      (1 - θ) ^ n * W₁ ≤ minTransportLength Ω (μseq n) Tn := by
  intro W₁ ηseq Tn
  have : IsProbabilityMeasure ν := by
    rw [← hT₀.map_eq]
    infer_instance
  induction n with
  | zero =>
    have hμ_eq : μseq 0 = μ₀ := htc.1
    refine ⟨(htc.2 0).1, by simp [hμ_eq, W₁], hμ_eq ▸ hμ₀_Ω, hμ_eq ▸ hμ₀_ac, ?_, ?_⟩
    · dsimp [Tn]
      rw [hμ_eq]
      exact hT₀
    · dsimp [Tn]
      simp [hμ_eq, W₁, ← hℓ_eq]
  | succ k ih =>
    obtain ⟨hu₀_k, hWk, hΩk, hack, hTk, hℓk⟩ := ih
    have : IsProbabilityMeasure (μseq k) := htc.isProbabilityMeasure k
    have hμk_mom : TauCeti.HasFiniteMoment 1 (μseq k) :=
      hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hΩk
    have hν_mom : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hνΩ
    have hW₁_pos : 0 < W₁ := by
      dsimp [W₁]
      rw [← hℓ_eq]
      exact hℓ_pos
    have hpow_pos : 0 < (1 - θ) ^ k := pow_pos (sub_pos.2 hθ₁) k
    have hηk_eq : ηseq k = θ * ((1 - θ) ^ k * W₁) := by
      dsimp [ηseq]
      rw [hWk]
    have hηk_nn : 0 ≤ ηseq k := by
      rw [hηk_eq]
      positivity
    have hηk_lt :
        ηseq k < minTransportLength Ω (μseq k) (ttcIterOptimalMap (useq 0) ηseq T₀ k) := by
      have hlt : θ * ((1 - θ) ^ k * W₁) < (1 - θ) ^ k * W₁ := by
        nlinarith [mul_pos hpow_pos hW₁_pos]
      rw [hηk_eq]
      exact hlt.trans_le hℓk
    have hℓk_pos :
        0 < minTransportLength Ω (μseq k) (ttcIterOptimalMap (useq 0) ηseq T₀ k) :=
      hηk_nn.trans_lt hηk_lt
    have hstep_eq : μseq (k + 1) = (μseq k).map (ttcStepMap (useq 0) (ηseq k)) := by
      rw [(htc.2 k).2]
      exact map_ttcStepMap_eq_of_minTransportLength_pos hack hμk_mom hν_mom hΩk hTk hℓk_pos
        hu₀_k (htc.2 k).1 (ηseq k)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep_eq]
      exact isOneWassersteinKantorovichPotential_map_ttcStepMap hΩ_comp hΩ_conv hΩk hνΩ hack
        hu₀_k hTk hηk_nn hηk_lt
    · rw [hstep_eq,
        wassersteinEDist_map_ttcStepMap_toReal_eq hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k hTk hηk_nn
          hηk_lt,
        hWk, hηk_eq, pow_succ]
      ring
    · rw [hstep_eq]
      exact map_ttcStepMap_compl_eq_zero hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k hTk hηk_nn hηk_lt
    · rw [hstep_eq]
      exact map_ttcStepMap_absolutelyContinuous hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k hTk hηk_nn
        hηk_lt
    · dsimp [Tn]
      rw [hstep_eq]
      exact isKantorovichOptimalTransportMap_map_ttcStepMap hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k
        hTk hηk_nn hηk_lt
    · have hsub_step :=
        minTransportLength_sub_le_map_ttcStepMap hΩ_comp hΩ_conv hΩk hνΩ hack hu₀_k hTk hηk_nn
          hηk_lt
      dsimp [Tn]
      rw [hstep_eq]
      calc (1 - θ) ^ (k + 1) * W₁
          = (1 - θ) ^ k * W₁ - ηseq k := by rw [hηk_eq, pow_succ]; ring
        _ ≤ minTransportLength Ω (μseq k) (ttcIterOptimalMap (useq 0) ηseq T₀ k) - ηseq k :=
            sub_le_sub_right hℓk _
        _ ≤ minTransportLength Ω (Measure.map (ttcStepMap (useq 0) (ηseq k)) (μseq k))
              (ttcIterOptimalMap (useq 0) ηseq T₀ k ∘ ttcInvMap (useq 0) (ηseq k)) :=
            hsub_step

end Convergence

/-! ### 4. Concrete non-vacuity and horizon-sharpness witnesses on `ℝ` -/

section Witnesses

/-- Exact horizon evaluation `ttcHorizon (1 / 4) 1 2 = 2`, since
`(3 / 4) ^ 3 < 1 / 2 < (3 / 4) ^ 2`. -/
theorem ttcHorizon_quarter_one_two : ttcHorizon (1 / 4 : ℝ) 1 2 = 2 := by
  have hθ₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hθ₁ : (1 / 4 : ℝ) < 1 := by norm_num
  have hℓ₀ : (0 : ℝ) < 1 := by norm_num
  have hℓW : (1 : ℝ) < 2 := by norm_num
  have hge2 : 2 ≤ ttcHorizon (1 / 4 : ℝ) 1 2 :=
    (le_ttcHorizon_iff_one_sub_div_lt_pow hθ₀ hθ₁ hℓ₀ hℓW 2).2 (by norm_num)
  have hnot3 : ¬ (3 ≤ ttcHorizon (1 / 4 : ℝ) 1 2) := by
    rw [le_ttcHorizon_iff_one_sub_div_lt_pow hθ₀ hθ₁ hℓ₀ hℓW 3]
    norm_num
  omega

private lemma setIntegral_id_Icc (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Icc a b, x = (b ^ 2 - a ^ 2) / 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦ by
    convert (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2) using 2
    · simp
    · simp only [id_eq, one_mul, mul_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)]
  ring

private lemma gradient_neg_id_real (x : ℝ) : ∇ (fun y : ℝ ↦ -y) x = -1 := by
  rw [gradient_eq_deriv']
  exact (hasDerivAt_neg x).deriv

private lemma ttcStepMap_neg_id_real (η x : ℝ) :
    ttcStepMap (fun y : ℝ ↦ -y) η x = x + η := by
  rw [ttcStepMap_eq_sub, gradient_neg_id_real, smul_eq_mul]
  ring

private lemma map_add_const_restrict_Icc_real (c a b : ℝ) :
    ((volume : Measure ℝ).restrict (Icc a b)).map (fun x : ℝ ↦ x + c) =
      (volume : Measure ℝ).restrict (Icc (a + c) (b + c)) := by
  have hm : Measurable (fun x : ℝ ↦ x + c) := measurable_id.add_const c
  have hvol : (volume : Measure ℝ).map (fun x : ℝ ↦ x + c) = volume :=
    map_add_right_eq_self volume c
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' s ∩ Icc a b =
      (fun x : ℝ ↦ x + c) ⁻¹' (s ∩ Icc (a + c) (b + c)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨hxs, hxa, hxb⟩
      exact ⟨hxs, by linarith, by linarith⟩
    · rintro ⟨hxs, hxa, hxb⟩
      exact ⟨hxs, by linarith, by linarith⟩
  rw [hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc), hvol]

private lemma wasserstein_twoBlock_shift (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let μ : Measure ℝ :=
      ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc s (s + 1))) +
        ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (s + 2) (s + 3)))
    let ν : Measure ℝ :=
      ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (1 : ℝ) 2)) +
        ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (5 : ℝ) 6))
    IsProbabilityMeasure μ ∧
      IsOneWassersteinKantorovichPotential μ ν (fun x : ℝ ↦ -x) ∧
      (TauCeti.wassersteinEDist 1 μ ν).toReal = 2 - s := by
  intro μ ν
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
      add_sub_cancel_left, show s + 3 - (s + 2) = 1 by ring,
      ENNReal.ofReal_one, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_two_add_inv_two
  let T : ℝ → ℝ := fun x ↦ if x ≤ s + 1 then x + (1 - s) else x + (3 - s)
  have hT_meas : Measurable T :=
    Measurable.ite measurableSet_Iic (measurable_id.add_const _) (measurable_id.add_const _)
  have hT_law : ProbabilityTheory.HasLaw T ν μ := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    have hmap1 : ((volume : Measure ℝ).restrict (Icc s (s + 1))).map T =
        (volume : Measure ℝ).restrict (Icc (1 : ℝ) 2) := by
      have hcongr : T =ᵐ[(volume : Measure ℝ).restrict (Icc s (s + 1))]
          fun x ↦ x + (1 - s) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        refine .of_forall fun x hx ↦ ?_
        simp [T, hx.2]
      rw [Measure.map_congr hcongr, map_add_const_restrict_Icc_real]
      congr 2 <;> ring
    have hmap2 : ((volume : Measure ℝ).restrict (Icc (s + 2) (s + 3))).map T =
        (volume : Measure ℝ).restrict (Icc (5 : ℝ) 6) := by
      have hcongr : T =ᵐ[(volume : Measure ℝ).restrict (Icc (s + 2) (s + 3))]
          fun x ↦ x + (3 - s) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        refine .of_forall fun x hx ↦ ?_
        have hnot : ¬ x ≤ s + 1 := by linarith [hx.1]
        simp [T, hnot]
      rw [Measure.map_congr hcongr, map_add_const_restrict_Icc_real]
      congr 2 <;> ring
    dsimp [μ, ν]
    rw [Measure.map_add _ _ hT_meas, Measure.map_smul, Measure.map_smul, hmap1, hmap2]
    all_goals exact hT_meas.aemeasurable
  have hμ_supp : μ (Icc (0 : ℝ) 6)ᶜ = 0 := by
    have h1 : (Icc (0 : ℝ) 6)ᶜ ∩ Icc s (s + 1) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩; exact hnot ⟨by linarith, by linarith⟩
    have h2 : (Icc (0 : ℝ) 6)ᶜ ∩ Icc (s + 2) (s + 3) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩; exact hnot ⟨by linarith, by linarith⟩
    simp [μ, Measure.restrict_apply measurableSet_Icc.compl, h1, h2]
  have hν_supp : ν (Icc (0 : ℝ) 6)ᶜ = 0 := by
    have h1 : (Icc (0 : ℝ) 6)ᶜ ∩ Icc (1 : ℝ) 2 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩; exact hnot ⟨by linarith, by linarith⟩
    have h2 : (Icc (0 : ℝ) 6)ᶜ ∩ Icc (5 : ℝ) 6 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩; exact hnot ⟨by linarith, by linarith⟩
    simp [ν, Measure.restrict_apply measurableSet_Icc.compl, h1, h2]
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ :=
    hasFiniteMoment_one_of_isCompact_ae_mem isCompact_Icc hμ_supp
  have hν_mom : TauCeti.HasFiniteMoment 1 ν :=
    hasFiniteMoment_one_of_isCompact_ae_mem isCompact_Icc hν_supp
  have hsub : ∀ᵐ z ∂TauCeti.graphPlan T μ, (-z.1) - (-z.2) = dist z.1 z.2 := by
    have hle_ae : ∀ᵐ x ∂μ, x ≤ T x := by
      have hnull : μ {x | ¬ x ≤ T x} = 0 := by
        have h1 : {x | ¬ x ≤ T x} ∩ Icc s (s + 1) = ∅ := by
          ext x; simp only [mem_inter_iff, mem_ofPred_eq, not_le, mem_Icc, mem_empty_iff_false,
            iff_false, T]
          rintro ⟨hlt, hx1, hx2⟩; simp [hx2] at hlt; linarith
        have h2 : {x | ¬ x ≤ T x} ∩ Icc (s + 2) (s + 3) = ∅ := by
          ext x; simp only [mem_inter_iff, mem_ofPred_eq, not_le, mem_Icc, mem_empty_iff_false,
            iff_false, T]
          rintro ⟨hlt, hx1, hx2⟩
          have hnot : ¬ x ≤ s + 1 := by linarith
          simp [hnot] at hlt; linarith
        have hmeas : MeasurableSet {x | ¬ x ≤ T x} :=
          (measurableSet_le measurable_id hT_meas).compl
        simp only [μ, add_apply, smul_apply, Measure.restrict_apply hmeas, h1, h2,
          measure_empty, smul_zero, add_zero]
      exact ae_iff.2 hnull
    have hfst : ∀ᵐ z ∂TauCeti.graphPlan T μ, z.1 ≤ T z.1 :=
      (TauCeti.isCoupling_graphPlan hT_law).measurePreserving_fst.quasiMeasurePreserving.ae hle_ae
    filter_upwards [TauCeti.ae_snd_eq_graphPlan hT_law.aemeasurable, hfst] with z hz hle
    rw [hz, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle)]
    ring
  obtain ⟨_, hu₀⟩ :=
    (TauCeti.isCoupling_graphPlan hT_law).isOptimalCoupling_edist_of_ae_sub_eq_dist hμ_mom hν_mom
      LipschitzWith.id.neg hsub
  have hW_val : (TauCeti.wassersteinEDist 1 μ ν).toReal = 2 - s := by
    have hc_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    have hμ_int : ∫ x, (-x) ∂μ = -(s + 3 / 2) := by
      have hi1 : IntegrableOn (fun x : ℝ ↦ -x) (Icc s (s + 1)) volume :=
        continuous_neg.integrableOn_Icc
      have hi2 : IntegrableOn (fun x : ℝ ↦ -x) (Icc (s + 2) (s + 3)) volume :=
        continuous_neg.integrableOn_Icc
      dsimp [μ]
      rw [integral_add_measure (hi1.smul_measure hc_top) (hi2.smul_measure hc_top),
        integral_smul_measure, integral_smul_measure,
        MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        setIntegral_id_Icc s (s + 1) (by linarith),
        setIntegral_id_Icc (s + 2) (s + 3) (by linarith)]
      ring
    have hν_int : ∫ y, (-y) ∂ν = -(7 / 2 : ℝ) := by
      have hi1 : IntegrableOn (fun x : ℝ ↦ -x) (Icc (1 : ℝ) 2) volume :=
        continuous_neg.integrableOn_Icc
      have hi2 : IntegrableOn (fun x : ℝ ↦ -x) (Icc (5 : ℝ) 6) volume :=
        continuous_neg.integrableOn_Icc
      dsimp [ν]
      rw [integral_add_measure (hi1.smul_measure hc_top) (hi2.smul_measure hc_top),
        integral_smul_measure, integral_smul_measure,
        MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        setIntegral_id_Icc (1 : ℝ) 2 (by norm_num),
        setIntegral_id_Icc (5 : ℝ) 6 (by norm_num)]
      norm_num
    rw [← hu₀.2]
    dsimp [id]
    rw [hμ_int, hν_int]
    ring
  exact ⟨hμ_prob, hu₀, hW_val⟩

/-- **Non-vacuity and horizon-sharpness witness on `ℝ`**: for the two-block source
`μ₀ = (1/2) vol|_{[0, 1]} + (1/2) vol|_{[2, 3]}` and target
`ν = (1/2) vol|_{[1, 2]} + (1/2) vol|_{[5, 6]}` on `Ω = [0, 6]` with `θ = 1 / 4`, we have
`ℓ₀(T₀) = 1 < 2 = W₁(μ₀, ν)` and `N(1 / 4) = 2`; geometric decay
`W₁(μ_n, ν) = (3 / 4) ^ n * 2` holds for `n = 0, 1, 2` with
`W₁(μ₂, ν) = 9 / 8 ≤ (2 - 1) / (3 / 4) = 4 / 3`, while at `n = 3 = N(1 / 4) + 1` the first block
overshoots `[1, 2]` and `W₁(μ₃, ν) ≠ (3 / 4) ^ 3 * 2`. -/
theorem twoBlock_ttc_convergence_and_sharpness_witness :
    let Ω : Set ℝ := Icc (0 : ℝ) 6
    let μ₀ : Measure ℝ :=
      ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) +
        ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (2 : ℝ) 3))
    let ν : Measure ℝ :=
      ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (1 : ℝ) 2)) +
        ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (5 : ℝ) 6))
    let T₀ : ℝ → ℝ := fun x ↦ if x ≤ 1 then x + 1 else x + 3
    let u₀ : ℝ → ℝ := fun x ↦ -x
    let s : ℕ → ℝ := fun n ↦ 2 * (1 - (3 / 4 : ℝ) ^ n)
    let μseq : ℕ → Measure ℝ := fun n ↦
      ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (s n) (s n + 1))) +
        ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (s n + 2) (s n + 3)))
    IsProbabilityMeasure μ₀ ∧ IsCompact Ω ∧ Convex ℝ Ω ∧
      μ₀ Ωᶜ = 0 ∧ ν Ωᶜ = 0 ∧ μ₀ ≪ volume ∧
      IsOneWassersteinKantorovichPotential μ₀ ν u₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ₀ ν T₀ ∧
      minTransportLength Ω μ₀ T₀ = 1 ∧
      (TauCeti.wassersteinEDist 1 μ₀ ν).toReal = 2 ∧
      ttcHorizon (1 / 4 : ℝ) (minTransportLength Ω μ₀ T₀)
        (TauCeti.wassersteinEDist 1 μ₀ ν).toReal = 2 ∧
      (∀ n ≤ 2,
        (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal =
          (1 - (1 / 4 : ℝ)) ^ n * (TauCeti.wassersteinEDist 1 μ₀ ν).toReal) ∧
      (TauCeti.wassersteinEDist 1 (μseq 2) ν).toReal ≤
        ((TauCeti.wassersteinEDist 1 μ₀ ν).toReal - minTransportLength Ω μ₀ T₀) /
          (1 - (1 / 4 : ℝ)) ∧
      ((μseq 2).map
        (ttcStepMap u₀ ((1 / 4 : ℝ) * (TauCeti.wassersteinEDist 1 (μseq 2) ν).toReal))) =
        μseq 3 ∧
      (TauCeti.wassersteinEDist 1 (μseq 3) ν).toReal ≠
        (1 - (1 / 4 : ℝ)) ^ 3 * (TauCeti.wassersteinEDist 1 μ₀ ν).toReal := by
  intro Ω μ₀ ν T₀ u₀ s μseq
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s 1 = 1 / 2 := by norm_num [s]
  have hs2 : s 2 = 7 / 8 := by norm_num [s]
  have hs3 : s 3 = 37 / 32 := by norm_num [s]
  obtain ⟨hμ₀_prob_raw, hu₀, hW₀⟩ := wasserstein_twoBlock_shift 0 le_rfl zero_le_one
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    simpa [μ₀] using hμ₀_prob_raw
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_two_add_inv_two
  have hW₀' : (TauCeti.wassersteinEDist 1 μ₀ ν).toReal = 2 := by
    simpa [μ₀, ν] using hW₀
  have hu₀' : IsOneWassersteinKantorovichPotential μ₀ ν u₀ := by
    simpa [μ₀, ν, u₀] using hu₀
  have hμ₀_ac : μ₀ ≪ volume :=
    Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ by
      simp [μ₀, Measure.restrict_apply hA, measure_mono_null Set.inter_subset_left hvol]
  have hμ₀_Ω : μ₀ Ωᶜ = 0 := by
    have h1 : Ωᶜ ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩; exact hnot ⟨by linarith, by linarith⟩
    have h2 : Ωᶜ ∩ Icc (2 : ℝ) 3 = ∅ := by
      ext x; simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩; exact hnot ⟨by linarith, by linarith⟩
    simp [μ₀, h1, h2]
  have hνΩ : ν Ωᶜ = 0 := by
    have h1 : Ωᶜ ∩ Icc (1 : ℝ) 2 = ∅ := by
      ext x; simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩; exact hnot ⟨by linarith, by linarith⟩
    have h2 : Ωᶜ ∩ Icc (5 : ℝ) 6 = ∅ := by
      ext x; simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩; exact hnot ⟨by linarith, by linarith⟩
    simp [ν, h1, h2]
  have hT₀_meas : Measurable T₀ :=
    Measurable.ite measurableSet_Iic (measurable_id.add_const _) (measurable_id.add_const _)
  have hT₀_law : ProbabilityTheory.HasLaw T₀ ν μ₀ := by
    refine ⟨hT₀_meas.aemeasurable, ?_⟩
    have hmap1 : ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).map T₀ =
        (volume : Measure ℝ).restrict (Icc (1 : ℝ) 2) := by
      have hcongr : T₀ =ᵐ[(volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)] fun x ↦ x + 1 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        refine .of_forall fun x hx ↦ ?_
        simp [T₀, hx.2]
      rw [Measure.map_congr hcongr, map_add_const_restrict_Icc_real]
      congr 2 <;> norm_num
    have hmap2 : ((volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)).map T₀ =
        (volume : Measure ℝ).restrict (Icc (5 : ℝ) 6) := by
      have hcongr : T₀ =ᵐ[(volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)] fun x ↦ x + 3 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        refine .of_forall fun x hx ↦ ?_
        have hnot : ¬ x ≤ 1 := by linarith [hx.1]
        simp [T₀, hnot]
      rw [Measure.map_congr hcongr, map_add_const_restrict_Icc_real]
      congr 2 <;> norm_num
    dsimp [μ₀, ν]
    rw [Measure.map_add _ _ hT₀_meas, Measure.map_smul, Measure.map_smul, hmap1, hmap2]
    all_goals exact hT₀_meas.aemeasurable
  have hμ₀_mom : TauCeti.HasFiniteMoment 1 μ₀ :=
    hasFiniteMoment_one_of_isCompact_ae_mem isCompact_Icc hμ₀_Ω
  have hν_mom : TauCeti.HasFiniteMoment 1 ν :=
    hasFiniteMoment_one_of_isCompact_ae_mem isCompact_Icc hνΩ
  have hsub₀ : ∀ᵐ z ∂TauCeti.graphPlan T₀ μ₀, u₀ z.1 - u₀ z.2 = dist z.1 z.2 := by
    have hle_ae : ∀ᵐ x ∂μ₀, x ≤ T₀ x := by
      have hnull : μ₀ {x | ¬ x ≤ T₀ x} = 0 := by
        have h1 : {x | ¬ x ≤ T₀ x} ∩ Icc (0 : ℝ) 1 = ∅ := by
          ext x; simp only [mem_inter_iff, mem_ofPred_eq, not_le, mem_Icc, mem_empty_iff_false,
            iff_false, T₀]
          rintro ⟨hlt, hx1, hx2⟩; simp [hx2] at hlt; linarith
        have h2 : {x | ¬ x ≤ T₀ x} ∩ Icc (2 : ℝ) 3 = ∅ := by
          ext x; simp only [mem_inter_iff, mem_ofPred_eq, not_le, mem_Icc, mem_empty_iff_false,
            iff_false, T₀]
          rintro ⟨hlt, hx1, hx2⟩
          have hnot : ¬ x ≤ 1 := by linarith
          simp [hnot] at hlt; linarith
        have hmeas : MeasurableSet {x | ¬ x ≤ T₀ x} :=
          (measurableSet_le measurable_id hT₀_meas).compl
        simp only [μ₀, add_apply, smul_apply, Measure.restrict_apply hmeas, h1, h2,
          measure_empty, smul_zero, add_zero]
      exact ae_iff.2 hnull
    have hfst : ∀ᵐ z ∂TauCeti.graphPlan T₀ μ₀, z.1 ≤ T₀ z.1 :=
      (TauCeti.isCoupling_graphPlan hT₀_law).measurePreserving_fst.quasiMeasurePreserving.ae hle_ae
    filter_upwards [TauCeti.ae_snd_eq_graphPlan hT₀_law.aemeasurable, hfst] with z hz hle
    simp only [u₀]
    rw [hz, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle)]
    ring
  obtain ⟨hopt₀, _⟩ :=
    (TauCeti.isCoupling_graphPlan hT₀_law).isOptimalCoupling_edist_of_ae_sub_eq_dist hμ₀_mom hν_mom
      LipschitzWith.id.neg hsub₀
  have hT₀_opt :
      TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ₀ ν T₀ :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT₀_law
      measurable_edist.aemeasurable).2 hopt₀
  have hlen₀ : minTransportLength Ω μ₀ T₀ = 1 := by
    have hμΩ_ne : μ₀ Ω ≠ 0 := by
      have huniv : μ₀ Ω + μ₀ Ωᶜ = μ₀ univ := measure_add_measure_compl measurableSet_Icc
      rw [hμ₀_Ω, add_zero, measure_univ] at huniv
      rw [huniv]
      exact one_ne_zero
    have hle1 : 1 ≤ minTransportLength Ω μ₀ T₀ := by
      refine le_minTransportLength hμΩ_ne ?_
      have h1 : {x ∈ Ω | dist x (T₀ x) < 1} ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false,
          T₀, Real.dist_eq]
        rintro ⟨⟨_, hlt⟩, _, hx2⟩; simp [hx2] at hlt
      have h2 : {x ∈ Ω | dist x (T₀ x) < 1} ∩ Icc (2 : ℝ) 3 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false,
          T₀, Real.dist_eq]
        rintro ⟨⟨_, hlt⟩, hx1, _⟩
        have hnot : ¬ x ≤ 1 := by linarith
        simp [hnot] at hlt
      have hmeas : MeasurableSet {x ∈ Ω | dist x (T₀ x) < 1} :=
        measurableSet_Icc.inter (measurableSet_lt (measurable_id.dist hT₀_meas) measurable_const)
      simp only [μ₀, add_apply, smul_apply, Measure.restrict_apply hmeas, h1, h2,
        measure_empty, smul_zero, add_zero]
    have hge1 : minTransportLength Ω μ₀ T₀ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      let r : ℝ := (1 + minTransportLength Ω μ₀ T₀) / 2
      have hr1 : 1 < r := by dsimp [r]; linarith
      have hr2 : r < minTransportLength Ω μ₀ T₀ := by dsimp [r]; linarith
      have hnull := measure_lt_eq_zero_of_lt_minTransportLength hr2
      have hsub : Icc (0 : ℝ) 1 ⊆ {x ∈ Ω | dist x (T₀ x) < r} := by
        intro x hx
        refine ⟨⟨hx.1, by linarith [hx.2]⟩, ?_⟩
        simp only [T₀, hx.2, ↓reduceIte, Real.dist_eq, show x - (x + 1) = -1 by ring, abs_neg,
          abs_one]
        exact hr1
      have hzero : μ₀ (Icc (0 : ℝ) 1) = 0 := measure_mono_null hsub hnull
      have hpos : μ₀ (Icc (0 : ℝ) 1) ≠ 0 := by
        have hge :
            (1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ≤
              μ₀ (Icc (0 : ℝ) 1) := le_self_add
        have hval :
            (1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) =
              1 / 2 := by
          rw [Measure.restrict_apply_self, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
            smul_eq_mul, mul_one]
        intro h0
        rw [h0, hval] at hge
        norm_num at hge
      exact hpos hzero
    exact le_antisymm hge1 hle1
  have hW1 : (TauCeti.wassersteinEDist 1 (μseq 1) ν).toReal = 3 / 2 := by
    obtain ⟨_, _, hw⟩ := wasserstein_twoBlock_shift (1 / 2) (by norm_num) (by norm_num)
    have heq : μseq 1 =
        ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (1 / 2 : ℝ) (1 / 2 + 1))) +
          ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (1 / 2 + 2) (1 / 2 + 3))) := by
      simp [μseq, hs1]
    rw [heq]
    linarith
  have hW2 : (TauCeti.wassersteinEDist 1 (μseq 2) ν).toReal = 9 / 8 := by
    obtain ⟨_, _, hw⟩ := wasserstein_twoBlock_shift (7 / 8) (by norm_num) (by norm_num)
    have heq : μseq 2 =
        ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (7 / 8 : ℝ) (7 / 8 + 1))) +
          ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (7 / 8 + 2) (7 / 8 + 3))) := by
      simp [μseq, hs2]
    rw [heq]
    linarith
  have hstep2 :
      ((μseq 2).map
        (ttcStepMap u₀ ((1 / 4 : ℝ) * (TauCeti.wassersteinEDist 1 (μseq 2) ν).toReal))) =
        μseq 3 := by
    have hη2 : (1 / 4 : ℝ) * (TauCeti.wassersteinEDist 1 (μseq 2) ν).toReal = 9 / 32 := by
      rw [hW2]; norm_num
    have hfun : ttcStepMap u₀ (9 / 32) = fun x : ℝ ↦ x + 9 / 32 :=
      funext fun x ↦ ttcStepMap_neg_id_real (9 / 32) x
    have hm9 : Measurable (fun x : ℝ ↦ x + 9 / 32) := measurable_id.add_const (9 / 32)
    rw [hη2, hfun]
    dsimp [μseq]
    rw [Measure.map_add _ _ hm9, Measure.map_smul, Measure.map_smul,
      map_add_const_restrict_Icc_real, map_add_const_restrict_Icc_real, hs2, hs3]
    · have h1 : (7 / 8 : ℝ) + 9 / 32 = 37 / 32 := by norm_num
      have h2 : (7 / 8 : ℝ) + 1 + 9 / 32 = 37 / 32 + 1 := by norm_num
      have h3 : (7 / 8 : ℝ) + 2 + 9 / 32 = 37 / 32 + 2 := by norm_num
      have h4 : (7 / 8 : ℝ) + 3 + 9 / 32 = 37 / 32 + 3 := by norm_num
      rw [h1, h2, h3, h4]
    · exact hm9.aemeasurable
    · exact hm9.aemeasurable
  have hW3_ne :
      (TauCeti.wassersteinEDist 1 (μseq 3) ν).toReal ≠
        (1 - (1 / 4 : ℝ)) ^ 3 * (TauCeti.wassersteinEDist 1 μ₀ ν).toReal := by
    rw [hW₀']
    intro heq
    have hval3 : (TauCeti.wassersteinEDist 1 (μseq 3) ν).toReal = 27 / 32 := by linarith
    have hμ3_prob : IsProbabilityMeasure (μseq 3) := by
      refine ⟨?_⟩
      simp only [μseq, add_apply, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
        add_sub_cancel_left, show s 3 + 3 - (s 3 + 2) = 1 by ring,
        ENNReal.ofReal_one, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1
    have hμ3_Ω : (μseq 3) Ωᶜ = 0 := by
      have h1 : Ωᶜ ∩ Icc (s 3) (s 3 + 1) = ∅ := by
        ext x; simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨hnot, hx1, hx2⟩; rw [hs3] at hx1 hx2; exact hnot ⟨by linarith, by linarith⟩
      have h2 : Ωᶜ ∩ Icc (s 3 + 2) (s 3 + 3) = ∅ := by
        ext x; simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨hnot, hx1, hx2⟩; rw [hs3] at hx1 hx2; exact hnot ⟨by linarith, by linarith⟩
      simp [μseq, h1, h2]
    have hμ3_mom : TauCeti.HasFiniteMoment 1 (μseq 3) :=
      hasFiniteMoment_one_of_isCompact_ae_mem isCompact_Icc hμ3_Ω
    -- Test Kantorovich-Rubinstein duality against the `1`-Lipschitz potential `φ(x) = -|x - 3|`.
    let φ : ℝ → ℝ := fun x ↦ -|x - 3|
    have hφ_lip : LipschitzWith 1 φ :=
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [Real.dist_eq, NNReal.coe_one, one_mul]
        calc |(|x - 3| - |y - 3|)| ≤ |(x - 3) - (y - 3)| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |x - y| := by congr 1; ring).neg
    have hc_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    have hc_φ : Continuous φ := (continuous_abs.comp (continuous_id.sub continuous_const)).neg
    have hkr : ENNReal.ofReal (∫ x, φ x ∂(μseq 3) - ∫ y, φ y ∂ν) ≤
        TauCeti.wassersteinEDist 1 (μseq 3) ν :=
      TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hφ_lip
        (hμ3_mom.integrable_of_lipschitzWith hφ_lip)
        (hν_mom.integrable_of_lipschitzWith hφ_lip)
    have hW3_ne_top : TauCeti.wassersteinEDist 1 (μseq 3) ν ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hμ3_mom).1 hν_mom
    have hkr_real : ∫ x, φ x ∂(μseq 3) - ∫ y, φ y ∂ν ≤ 27 / 32 := by
      rw [← hval3]
      exact (ENNReal.ofReal_le_iff_le_toReal hW3_ne_top).1 hkr
    -- Compute `∫ x, (-|x - 3|) dμ₃ - ∫ y, (-|y - 3|) dν = 1 > 27 / 32`.
    have hint_sub3 : ∀ a b : ℝ, a ≤ b →
        ∫ x in Icc a b, (x - 3) = (b ^ 2 - a ^ 2) / 2 - 3 * (b - a) := by
      intro a b hab
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t * t / 2 - 3 * t) (x - 3) x :=
        fun x _ ↦ by
          convert (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2).sub
            ((hasDerivAt_id x).const_mul 3) using 1
          · ext t
            simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
          · simp only [id_eq]
            ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable a b)]
      ring
    have hint_3_sub : ∀ a b : ℝ, a ≤ b →
        ∫ x in Icc a b, (3 - x) = 3 * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
      intro a b hab
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ 3 * t - t * t / 2) (3 - x) x :=
        fun x _ ↦ by
          convert ((hasDerivAt_id x).const_mul 3).sub
            (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2) using 1
          · ext t
            simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
          · simp only [id_eq]
            ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable a b)]
      ring
    have hφ_int_μ3 : ∫ x, φ x ∂(μseq 3) = -1 := by
      dsimp [μseq]
      rw [integral_add_measure (hc_φ.integrableOn_Icc.smul_measure hc_top)
        (hc_φ.integrableOn_Icc.smul_measure hc_top),
        integral_smul_measure, integral_smul_measure]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      have hi_left : ∫ x in Icc (s 3) (s 3 + 1), φ x = -(43 / 32) := by
        have ha : ∫ x in Icc (s 3) (s 3 + 1), φ x =
            ∫ x in Icc (s 3) (s 3 + 1), (x - 3) := by
          refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
          rw [hs3] at hx
          have hle : x - 3 ≤ 0 := by linarith [hx.2]
          simp only [φ, abs_of_nonpos hle, neg_neg]
        rw [ha, hint_sub3 (s 3) (s 3 + 1) (by linarith), hs3]
        norm_num
      have hi_right : ∫ x in Icc (s 3 + 2) (s 3 + 3), φ x = -(21 / 32) := by
        have hb : ∫ x in Icc (s 3 + 2) (s 3 + 3), φ x =
            ∫ x in Icc (s 3 + 2) (s 3 + 3), (3 - x) := by
          refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
          rw [hs3] at hx
          have hge : 0 ≤ x - 3 := by linarith [hx.1]
          simp only [φ, abs_of_nonneg hge, neg_sub]
        rw [hb, hint_3_sub (s 3 + 2) (s 3 + 3) (by linarith), hs3]
        norm_num
      rw [hi_left, hi_right]
      norm_num
    have hφ_int_ν : ∫ y, φ y ∂ν = -2 := by
      dsimp [ν]
      rw [integral_add_measure (hc_φ.integrableOn_Icc.smul_measure hc_top)
        (hc_φ.integrableOn_Icc.smul_measure hc_top),
        integral_smul_measure, integral_smul_measure]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      have hi_left : ∫ y in Icc (1 : ℝ) 2, φ y = -(3 / 2) := by
        have ha : ∫ y in Icc (1 : ℝ) 2, φ y = ∫ y in Icc (1 : ℝ) 2, (y - 3) := by
          refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
          have hle : y - 3 ≤ 0 := by linarith [hy.2]
          simp only [φ, abs_of_nonpos hle, neg_neg]
        rw [ha, hint_sub3 1 2 (by norm_num)]
        norm_num
      have hi_right : ∫ y in Icc (5 : ℝ) 6, φ y = -(5 / 2) := by
        have hb : ∫ y in Icc (5 : ℝ) 6, φ y = ∫ y in Icc (5 : ℝ) 6, (3 - y) := by
          refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
          have hge : 0 ≤ y - 3 := by linarith [hy.1]
          simp only [φ, abs_of_nonneg hge, neg_sub]
        rw [hb, hint_3_sub 5 6 (by norm_num)]
        norm_num
      rw [hi_left, hi_right]
      norm_num
    linarith
  have hμseq0 : μseq 0 = μ₀ := by simp [μseq, μ₀, hs0]
  refine ⟨hμ₀_prob, isCompact_Icc, convex_Icc 0 6, hμ₀_Ω, hνΩ, hμ₀_ac, hu₀', hT₀_opt, hlen₀,
    hW₀', ?_, ?_, ?_, hstep2, hW3_ne⟩
  · rw [hlen₀, hW₀']
    exact ttcHorizon_quarter_one_two
  · intro n hn
    interval_cases n
    · rw [hμseq0]; simp
    · rw [hW₀', hW1]; norm_num
    · rw [hW₀', hW2]; norm_num
  · rw [hW2, hW₀', hlen₀]
    norm_num

end Witnesses

end Papers.arxiv_2111_15099
