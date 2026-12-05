module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Li, Mohamad Assaad, "Distributed
   Zeroth-Order Stochastic Optimization in Time-varying Networks", arXiv:2105.12597 (v1),
   https://arxiv.org/abs/2105.12597. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Distributed Zeroth-Order Stochastic Optimization: Objectives and Eroded Feasible Sets

Core objective functionals, Nedić–Ozdaglar mixing constants, Minkowski-eroded feasible sets, and
the single-point zeroth-order gradient estimator for Wenjie Li and Mohamad Assaad,
*Distributed Zeroth-Order Stochastic Optimization in Time-varying Networks* (`arXiv:2105.12597v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_12597.expectedLocalCost`, `Papers.arxiv_2105_12597.globalCost`
* `Papers.arxiv_2105_12597.smoothedLocalCost`, `Papers.arxiv_2105_12597.smoothedGlobalCost`
* `Papers.arxiv_2105_12597.inner_gradient_sub_nonneg_of_isMinOn`,
  `Papers.arxiv_2105_12597.gradient_eq_zero_of_isMinOn_of_mem_erodedSet`
* `Papers.arxiv_2105_12597.nedicRho`, `Papers.arxiv_2105_12597.nedicEta`
* `Papers.arxiv_2105_12597.perturbationBox`, `Papers.arxiv_2105_12597.erodedSet`,
  `Papers.arxiv_2105_12597.ballErodedSet`
* `Papers.arxiv_2105_12597.singlePointGradEst`,
  `Papers.arxiv_2105_12597.norm_singlePointGradEst_le`

## Source correspondence

* Problem setting & Assumptions A1–A5 (`arxiv_siam.tex`, lines 210–309):
  `expectedLocalCost`, `globalCost`, `nedicRho`, `nedicEta`.
* Section III.A, single-point estimator & ball-smoothed objective (`arxiv_siam.tex`, lines 316–388):
  `perturbationBox`, `singlePointGradEst`, `smoothedLocalCost`, `smoothedGlobalCost`.
* Section III.B, eroded feasible sets (`arxiv_siam.tex`, lines 391–406, 627, 829):
  `erodedSet`, `ballErodedSet`.

## Formalization Notes

* In Section III.B (`arxiv_siam.tex`, line 398), the single-ray shift `{x | x + β_t V 1 ∈ K}` does
  not guarantee `x + β_t ν ∈ K` for general `ν ∈ [-V, V]^M` or `K_t ⊆ K_{t+1}` (line 829);
  `erodedSet K V β_t` models the intended Minkowski box erosion.
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2105_12597

/-! ### 1. Expected Objectives and Nedić–Ozdaglar Constants -/

section ObjectivesAndConstants

/-- Expected local cost `f_i(θ) = ∫ x, F_i(θ; x) ∂(μξ i)` at node `i`
(`arxiv_siam.tex`, line 235). -/
def expectedLocalCost {N M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ) (μξ : Fin N → Measure Ξ)
    (i : Fin N) (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∫ x, F i θ x ∂(μξ i)

/-- Definitional unfolding of `expectedLocalCost`. -/
theorem expectedLocalCost_def {N M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ) (μξ : Fin N → Measure Ξ) :
    expectedLocalCost F μξ = fun i θ ↦ ∫ x, F i θ x ∂(μξ i) := by rfl

@[simp, grind =]
theorem expectedLocalCost_apply {N M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ) (μξ : Fin N → Measure Ξ)
    (i : Fin N) (θ : EuclideanSpace ℝ (Fin M)) :
    expectedLocalCost F μξ i θ = ∫ x, F i θ x ∂(μξ i) := by rfl

/-- Average global objective `f(θ) = N⁻¹ * ∑ i, f_i(θ)` across `N` nodes
(`arxiv_siam.tex`, line 239). -/
def globalCost {N M : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, f i θ

/-- Definitional unfolding of `globalCost`. -/
theorem globalCost_def {N M : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ) :
    globalCost f = fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, f i θ := by rfl

@[simp, grind =]
theorem globalCost_apply {N M : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    globalCost f θ = (N : ℝ)⁻¹ * ∑ i : Fin N, f i θ := by rfl

/-- Randomized unit-ball smoothed local objective
`f̃_i(θ) = ∫ w, f_i(θ + β • w) ∂uniformBallMeasure 0 1` (`arxiv_siam.tex`, line 376). -/
def smoothedLocalCost {M : ℕ} (β : ℝ) (f_i : EuclideanSpace ℝ (Fin M) → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  NonsmoothOptimization.ballSmoothedFun β f_i θ

/-- Definitional unfolding of `smoothedLocalCost`. -/
theorem smoothedLocalCost_def {M : ℕ} (β : ℝ) (f_i : EuclideanSpace ℝ (Fin M) → ℝ) :
    smoothedLocalCost β f_i = NonsmoothOptimization.ballSmoothedFun β f_i := by rfl

@[simp, grind =]
theorem smoothedLocalCost_apply {M : ℕ} (β : ℝ) (f_i : EuclideanSpace ℝ (Fin M) → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    smoothedLocalCost β f_i θ =
      ∫ w, f_i (θ + β • w) ∂TauCeti.Probability.uniformBallMeasure 0 1 := by
  exact NonsmoothOptimization.ballSmoothedFun_def β f_i θ

/-- Average ball-smoothed global objective `f̃(θ) = N⁻¹ * ∑ i, f̃_i(θ)`
(`arxiv_siam.tex`, line 646). -/
def smoothedGlobalCost {N M : ℕ} (β : ℝ) (f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  globalCost (fun i ↦ smoothedLocalCost β (f i)) θ

/-- Definitional unfolding of `smoothedGlobalCost`. -/
theorem smoothedGlobalCost_def {N M : ℕ} (β : ℝ) (f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ) :
    smoothedGlobalCost β f = globalCost (fun i ↦ smoothedLocalCost β (f i)) := by rfl

@[simp, grind =]
theorem smoothedGlobalCost_apply {N M : ℕ} (β : ℝ) (f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    smoothedGlobalCost β f θ = (N : ℝ)⁻¹ * ∑ i : Fin N, smoothedLocalCost β (f i) θ := by
  simp [smoothedGlobalCost_def]

/-- Convexity of every local cost `f i` on `s` implies convexity of `globalCost f` on `s`. -/
theorem convexOn_globalCost {N M : ℕ} {s : Set (EuclideanSpace ℝ (Fin M))}
    (hs : Convex ℝ s) {f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ}
    (hconv : ∀ i, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (globalCost f) := by
  have hsum : ConvexOn ℝ s (fun θ ↦ ∑ i : Fin N, f i θ) := by
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [Finset.mul_sum, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hconv i).2 hx hy ha hb hab
  simpa [globalCost_def] using hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Differentiability of `globalCost f` at `θ` from differentiability of all `f i` at `θ`. -/
theorem differentiableAt_globalCost {N M : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ}
    {θ : EuclideanSpace ℝ (Fin M)} (hf : ∀ i, DifferentiableAt ℝ (f i) θ) :
    DifferentiableAt ℝ (globalCost f) θ := by
  rw [globalCost_def]
  exact (DifferentiableAt.fun_sum fun i _ ↦ hf i).const_mul (N : ℝ)⁻¹

/-- Gradient of `globalCost f` as the node average of local gradients. -/
theorem gradient_globalCost {N M : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ}
    {θ : EuclideanSpace ℝ (Fin M)} (hf : ∀ i, DifferentiableAt ℝ (f i) θ) :
    gradient (globalCost f) θ = (N : ℝ)⁻¹ • ∑ i : Fin N, gradient (f i) θ := by
  have hhas : HasGradientAt (globalCost f) ((N : ℝ)⁻¹ • ∑ i : Fin N, gradient (f i) θ) θ := by
    have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin N, f i x)
        (∑ i : Fin N, (InnerProductSpace.toDual ℝ _) (gradient (f i) θ)) θ := by
      simpa using HasFDerivAt.fun_sum (fun i _ ↦
        hasGradientAt_iff_hasFDerivAt.mp (hf i).hasGradientAt)
    have hmul : HasFDerivAt (globalCost f)
        ((N : ℝ)⁻¹ • ∑ i : Fin N, (InnerProductSpace.toDual ℝ _) (gradient (f i) θ)) θ := by
      rw [globalCost_def]
      exact hsum.const_mul (N : ℝ)⁻¹
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
    exact hmul
  exact hhas.gradient

/-- First-order variational inequality `0 ≤ ⟪gradient g θ_star, x - θ_star⟫` for a minimizer
`θ_star` of `g` on a convex set `K` (`arxiv_siam.tex`, line 981). -/
theorem inner_gradient_sub_nonneg_of_isMinOn {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))}
    (hK : Convex ℝ K) {g : EuclideanSpace ℝ (Fin M) → ℝ} {θ_star x : EuclideanSpace ℝ (Fin M)}
    (hθ : θ_star ∈ K) (hx : x ∈ K) (hmin : IsMinOn g K θ_star)
    (hdiff : DifferentiableAt ℝ g θ_star) :
    0 ≤ ⟪gradient g θ_star, x - θ_star⟫ := by
  have hγ : HasDerivAt (fun s : ℝ ↦ θ_star + s • (x - θ_star)) (x - θ_star) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - θ_star)).const_add θ_star
  have hfg : HasFDerivAt g
      ((InnerProductSpace.toDual ℝ _) (gradient g θ_star))
      (θ_star + (0 : ℝ) • (x - θ_star)) := by
    simpa using hdiff.hasGradientAt.hasFDerivAt
  have hline := hfg.comp_hasDerivAt 0 hγ
  rw [InnerProductSpace.toDual_apply_apply] at hline
  have hslope := hline.tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
    s hs₀ hs₁
  simp only [Set.mem_Ioi, Set.mem_Iio] at hs₀ hs₁
  have hmem : θ_star + s • (x - θ_star) ∈ K := by
    rw [show θ_star + s • (x - θ_star) = (1 - s) • θ_star + s • x by
      rw [sub_smul, one_smul, smul_sub]; abel]
    exact hK hθ hx (sub_nonneg.mpr hs₁.le) hs₀.le (sub_add_cancel 1 s)
  have hge : g θ_star ≤ g (θ_star + s • (x - θ_star)) := hmin hmem
  simp only [Function.comp_apply, zero_smul, add_zero, zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs₀.le) (sub_nonneg.mpr hge)

/-- Nedić–Ozdaglar prefactor `ρ = 2 * (1 + a ^ ((N - 1) * τ)) / (1 - a ^ ((N - 1) * τ))`
(`arxiv_siam.tex`, line 461). -/
def nedicRho (N τ : ℕ) (a : ℝ) : ℝ :=
  2 * (1 + a ^ ((N - 1) * τ)) / (1 - a ^ ((N - 1) * τ))

/-- Definitional unfolding of `nedicRho`. -/
theorem nedicRho_def (N τ : ℕ) (a : ℝ) :
    nedicRho N τ a = 2 * (1 + a ^ ((N - 1) * τ)) / (1 - a ^ ((N - 1) * τ)) := by rfl

/-- Nedić–Ozdaglar geometric decay rate
`η = (1 - a ^ ((N - 1) * τ)) ^ ((((N - 1) * τ : ℕ) : ℝ)⁻¹)` (`arxiv_siam.tex`, line 462). -/
def nedicEta (N τ : ℕ) (a : ℝ) : ℝ :=
  (1 - a ^ ((N - 1) * τ)) ^ ((((N - 1) * τ : ℕ) : ℝ)⁻¹)

/-- Definitional unfolding of `nedicEta`. -/
theorem nedicEta_def (N τ : ℕ) (a : ℝ) :
    nedicEta N τ a = (1 - a ^ ((N - 1) * τ)) ^ ((((N - 1) * τ : ℕ) : ℝ)⁻¹) := by rfl

private lemma pow_block_pos_lt_one {N τ : ℕ} {a : ℝ} (hN : 2 ≤ N) (hτ : 1 ≤ τ)
    (ha₀ : 0 < a) (ha₁ : a < 1) :
    1 ≤ (N - 1) * τ ∧ 0 < a ^ ((N - 1) * τ) ∧ a ^ ((N - 1) * τ) < 1 := by
  have hB : 1 ≤ (N - 1) * τ := Nat.mul_pos (by omega) hτ
  exact ⟨hB, pow_pos ha₀ _, pow_lt_one₀ ha₀.le ha₁ (by omega)⟩

/-- Positivity of `nedicEta N τ a` for `2 ≤ N`, `1 ≤ τ`, and `a ∈ (0, 1)`. -/
theorem nedicEta_pos {N τ : ℕ} {a : ℝ} (hN : 2 ≤ N) (hτ : 1 ≤ τ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    0 < nedicEta N τ a := by
  obtain ⟨_, _, hlt⟩ := pow_block_pos_lt_one hN hτ ha₀ ha₁
  rw [nedicEta_def]
  exact Real.rpow_pos_of_pos (sub_pos.mpr hlt) _

/-- Strict sub-unit bound `nedicEta N τ a < 1` for `2 ≤ N`, `1 ≤ τ`, and `a ∈ (0, 1)`. -/
theorem nedicEta_lt_one {N τ : ℕ} {a : ℝ} (hN : 2 ≤ N) (hτ : 1 ≤ τ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    nedicEta N τ a < 1 := by
  obtain ⟨hB, hpos, hlt⟩ := pow_block_pos_lt_one hN hτ ha₀ ha₁
  have hexp : 0 < ((((N - 1) * τ : ℕ) : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hB)
  rw [nedicEta_def]
  exact Real.rpow_lt_one (sub_nonneg.mpr hlt.le) (sub_lt_self 1 hpos) hexp

/-- Positivity of `nedicRho N τ a` for `2 ≤ N`, `1 ≤ τ`, and `a ∈ (0, 1)`. -/
theorem nedicRho_pos {N τ : ℕ} {a : ℝ} (hN : 2 ≤ N) (hτ : 1 ≤ τ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    0 < nedicRho N τ a := by
  obtain ⟨_, _, hlt⟩ := pow_block_pos_lt_one hN hτ ha₀ ha₁
  rw [nedicRho_def]
  exact div_pos (by positivity) (sub_pos.mpr hlt)

/-- Comparison `(1 - a ^ ((N - 1) * τ))⁻¹ ≤ nedicRho N τ a` for `2 ≤ N`, `1 ≤ τ`, and
`a ∈ (0, 1)`. -/
theorem inv_one_sub_pow_le_nedicRho {N τ : ℕ} {a : ℝ} (hN : 2 ≤ N) (hτ : 1 ≤ τ)
    (ha₀ : 0 < a) (ha₁ : a < 1) :
    (1 - a ^ ((N - 1) * τ))⁻¹ ≤ nedicRho N τ a := by
  obtain ⟨_, _, hlt⟩ := pow_block_pos_lt_one hN hτ ha₀ ha₁
  rw [nedicRho_def, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hlt).le

end ObjectivesAndConstants

/-! ### 2. Eroded Feasible Sets and Single-Point Zeroth-Order Estimator -/

section ErodedSetsAndEstimator

/-- Coordinatewise perturbation box `[-V, V]^M` in `EuclideanSpace ℝ (Fin M)`. -/
def perturbationBox (M : ℕ) (V : ℝ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {ν | ∀ m : Fin M, ν m ∈ Set.Icc (-V) V}

/-- Definitional unfolding of `perturbationBox`. -/
theorem perturbationBox_def (M : ℕ) (V : ℝ) :
    perturbationBox M V = {ν | ∀ m : Fin M, ν m ∈ Set.Icc (-V) V} := by rfl

@[simp, grind =]
theorem mem_perturbationBox_iff {M : ℕ} {V : ℝ} {ν : EuclideanSpace ℝ (Fin M)} :
    ν ∈ perturbationBox M V ↔ ∀ m : Fin M, ν m ∈ Set.Icc (-V) V := by rfl

/-- `0` lies in `perturbationBox M V` whenever `0 ≤ V`. -/
theorem zero_mem_perturbationBox {M : ℕ} {V : ℝ} (hV : 0 ≤ V) :
    (0 : EuclideanSpace ℝ (Fin M)) ∈ perturbationBox M V := by
  rw [mem_perturbationBox_iff]
  exact fun _ ↦ ⟨by simpa using neg_nonpos.mpr hV, by simpa using hV⟩

/-- Every vector in `perturbationBox M V` (`0 ≤ V`) has Euclidean norm at most `√M * V`. -/
theorem norm_le_sqrt_mul_of_mem_perturbationBox {M : ℕ} {V : ℝ} (hV : 0 ≤ V)
    {ν : EuclideanSpace ℝ (Fin M)} (hν : ν ∈ perturbationBox M V) :
    ‖ν‖ ≤ Real.sqrt M * V := by
  rw [mem_perturbationBox_iff] at hν
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hV, ← Real.sqrt_mul (Nat.cast_nonneg M)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ m : Fin M, ‖ν m‖ ^ 2 ≤ ∑ _m : Fin M, V ^ 2 := Finset.sum_le_sum fun m _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hν m)) 2
    _ = (M : ℝ) * V ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Minkowski-eroded feasible set `{x ∈ K | ∀ ν ∈ perturbationBox M V, x + β • ν ∈ K}`. -/
def erodedSet {M : ℕ} (K : Set (EuclideanSpace ℝ (Fin M))) (V β : ℝ) :
    Set (EuclideanSpace ℝ (Fin M)) :=
  {x ∈ K | ∀ ν ∈ perturbationBox M V, x + β • ν ∈ K}

/-- Definitional unfolding of `erodedSet`. -/
theorem erodedSet_def {M : ℕ} (K : Set (EuclideanSpace ℝ (Fin M))) (V β : ℝ) :
    erodedSet K V β = {x ∈ K | ∀ ν ∈ perturbationBox M V, x + β • ν ∈ K} := by rfl

@[simp, grind =]
theorem mem_erodedSet_iff {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} {V β : ℝ}
    {x : EuclideanSpace ℝ (Fin M)} :
    x ∈ erodedSet K V β ↔ x ∈ K ∧ ∀ ν ∈ perturbationBox M V, x + β • ν ∈ K := by rfl

/-- `erodedSet K V β` is always contained in `K`. -/
theorem erodedSet_subset {M : ℕ} (K : Set (EuclideanSpace ℝ (Fin M))) (V β : ℝ) :
    erodedSet K V β ⊆ K := fun _ hx ↦ (mem_erodedSet_iff.mp hx).1

/-- Perturbed query feasibility `x + β • ν ∈ K` for `x ∈ erodedSet K V β` and
`ν ∈ perturbationBox M V`. -/
theorem add_smul_mem_of_mem_erodedSet {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} {V β : ℝ}
    {x ν : EuclideanSpace ℝ (Fin M)} (hx : x ∈ erodedSet K V β) (hν : ν ∈ perturbationBox M V) :
    x + β • ν ∈ K :=
  (mem_erodedSet_iff.mp hx).2 ν hν

/-- Convexity of `K` implies convexity of `erodedSet K V β`. -/
theorem convex_erodedSet {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} (hK : Convex ℝ K)
    (V β : ℝ) : Convex ℝ (erodedSet K V β) := by
  intro x hx y hy a b ha hb hab
  rw [mem_erodedSet_iff] at hx hy ⊢
  refine ⟨hK hx.1 hy.1 ha hb hab, fun ν hν ↦ ?_⟩
  rw [show (a • x + b • y) + β • ν = a • (x + β • ν) + b • (y + β • ν) by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
  exact hK (hx.2 ν hν) (hy.2 ν hν) ha hb hab

/-- Closedness of `K` implies closedness of `erodedSet K V β`. -/
theorem isClosed_erodedSet {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} (hK : IsClosed K)
    (V β : ℝ) : IsClosed (erodedSet K V β) := by
  rw [show erodedSet K V β =
      K ∩ ⋂ ν ∈ perturbationBox M V, (fun x : EuclideanSpace ℝ (Fin M) ↦ x + β • ν) ⁻¹' K by
    ext x; simp]
  exact hK.inter (isClosed_biInter fun ν _ ↦ hK.preimage (continuous_id.add continuous_const))

/-- Antitonicity of `erodedSet K V β` with respect to `0 ≤ β₁ ≤ β₂`: shrinking `β` enlarges the
eroded feasible set (`K_t ⊆ K_{t+1}` when `0 ≤ β_{t+1} ≤ β_t`). -/
theorem erodedSet_antitone_beta {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} {V β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    erodedSet K V β₂ ⊆ erodedSet K V β₁ := by
  intro x hx
  rw [mem_erodedSet_iff] at hx ⊢
  refine ⟨hx.1, fun ν hν ↦ ?_⟩
  rcases eq_or_lt_of_le (hβ₁.trans hβ) with hβ₂0 | hβ₂_pos
  · have hβ₁0 : β₁ = 0 := le_antisymm (hβ.trans hβ₂0.symm.le) hβ₁
    simpa [hβ₁0] using hx.1
  · let c := β₁ / β₂
    have hc₀ : 0 ≤ c := div_nonneg hβ₁ hβ₂_pos.le
    have hc₁ : c ≤ 1 := (div_le_one hβ₂_pos).mpr hβ
    have hcν : c • ν ∈ perturbationBox M V := by
      rw [mem_perturbationBox_iff] at hν ⊢
      intro m
      obtain ⟨hl, hu⟩ := hν m
      have hV : 0 ≤ V := by linarith
      simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
      exact ⟨by nlinarith, by nlinarith⟩
    rw [show x + β₁ • ν = x + β₂ • (c • ν) by
      rw [smul_smul]; dsimp only [c]; rw [mul_div_cancel₀ _ hβ₂_pos.ne']]
    exact hx.2 (c • ν) hcν

/-- If `θ_star ∈ erodedSet K V β₀` with `0 < V` and `0 < β₀`, then `closedBall θ_star (β₀ * V) ⊆ K`,
so any minimizer `θ_star` of `g` on `K` satisfies `gradient g θ_star = 0`. -/
theorem gradient_eq_zero_of_isMinOn_of_mem_erodedSet {M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin M))} {V β₀ : ℝ} (hV : 0 < V) (hβ₀ : 0 < β₀)
    {g : EuclideanSpace ℝ (Fin M) → ℝ} {θ_star : EuclideanSpace ℝ (Fin M)}
    (hθ : θ_star ∈ erodedSet K V β₀) (hmin : IsMinOn g K θ_star)
    (hdiff : DifferentiableAt ℝ g θ_star) :
    gradient g θ_star = 0 := by
  have hsub : Metric.closedBall θ_star (β₀ * V) ⊆ K := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    let ν : EuclideanSpace ℝ (Fin M) := β₀⁻¹ • (y - θ_star)
    have hν : ν ∈ perturbationBox M V := by
      rw [mem_perturbationBox_iff]
      intro m
      have hcoord : |y m - θ_star m| ≤ ‖y - θ_star‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - θ_star) m
      have hle : |ν m| ≤ V := by
        simp only [ν, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hβ₀)]
        exact (inv_mul_le_iff₀ hβ₀).mpr (hcoord.trans hy)
      exact abs_le.mp hle
    have hy_eq : θ_star + β₀ • ν = y := by
      simp [ν, smul_inv_smul₀ hβ₀.ne']
    exact hy_eq ▸ add_smul_mem_of_mem_erodedSet hθ hν
  have hnhds : K ∈ 𝓝 θ_star :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds θ_star (mul_pos hβ₀ hV)) hsub
  have hloc : IsLocalMin g θ_star := hmin.isLocalMin hnhds
  have hf0 : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) θ_star := by
    have hfg := hdiff.hasFDerivAt
    rwa [hloc.hasFDerivAt_eq_zero hfg] at hfg
  have hg0 : HasGradientAt g 0 θ_star := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hf0
  exact hg0.gradient

/-- Unit-sphere eroded feasible set `{θ ∈ K | ∀ v, ‖v‖ = 1 → θ + β • v ∈ K}` (`arxiv_siam.tex`,
line 627). -/
def ballErodedSet {M : ℕ} (K : Set (EuclideanSpace ℝ (Fin M))) (β : ℝ) :
    Set (EuclideanSpace ℝ (Fin M)) :=
  {θ ∈ K | ∀ v : EuclideanSpace ℝ (Fin M), ‖v‖ = 1 → θ + β • v ∈ K}

/-- Definitional unfolding of `ballErodedSet`. -/
theorem ballErodedSet_def {M : ℕ} (K : Set (EuclideanSpace ℝ (Fin M))) (β : ℝ) :
    ballErodedSet K β = {θ ∈ K | ∀ v : EuclideanSpace ℝ (Fin M), ‖v‖ = 1 → θ + β • v ∈ K} := by
  rfl

@[simp, grind =]
theorem mem_ballErodedSet_iff {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} {β : ℝ}
    {θ : EuclideanSpace ℝ (Fin M)} :
    θ ∈ ballErodedSet K β ↔ θ ∈ K ∧ ∀ v : EuclideanSpace ℝ (Fin M), ‖v‖ = 1 → θ + β • v ∈ K := by
  rfl

/-- `ballErodedSet K β` is contained in `K`. -/
theorem ballErodedSet_subset {M : ℕ} (K : Set (EuclideanSpace ℝ (Fin M))) (β : ℝ) :
    ballErodedSet K β ⊆ K := fun _ hθ ↦ (mem_ballErodedSet_iff.mp hθ).1

/-- Unit-sphere query feasibility `θ + β • v ∈ K` for `θ ∈ ballErodedSet K β` and `‖v‖ = 1`. -/
theorem add_smul_mem_of_mem_ballErodedSet {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} {β : ℝ}
    {θ v : EuclideanSpace ℝ (Fin M)} (hθ : θ ∈ ballErodedSet K β) (hv : ‖v‖ = 1) :
    θ + β • v ∈ K :=
  (mem_ballErodedSet_iff.mp hθ).2 v hv

/-- Convexity of `K` implies convexity of `ballErodedSet K β`. -/
theorem convex_ballErodedSet {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} (hK : Convex ℝ K)
    (β : ℝ) : Convex ℝ (ballErodedSet K β) := by
  intro x hx y hy a b ha hb hab
  rw [mem_ballErodedSet_iff] at hx hy ⊢
  refine ⟨hK hx.1 hy.1 ha hb hab, fun v hv ↦ ?_⟩
  rw [show (a • x + b • y) + β • v = a • (x + β • v) + b • (y + β • v) by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
  exact hK (hx.2 v hv) (hy.2 v hv) ha hb hab

/-- Closedness of `K` implies closedness of `ballErodedSet K β`. -/
theorem isClosed_ballErodedSet {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} (hK : IsClosed K)
    (β : ℝ) : IsClosed (ballErodedSet K β) := by
  rw [show ballErodedSet K β =
      K ∩ ⋂ v ∈ {v : EuclideanSpace ℝ (Fin M) | ‖v‖ = 1},
        (fun θ : EuclideanSpace ℝ (Fin M) ↦ θ + β • v) ⁻¹' K by ext θ; simp]
  exact hK.inter (isClosed_biInter fun v _ ↦ hK.preimage (continuous_id.add continuous_const))

/-- For convex `K`, `θ ∈ ballErodedSet K β` implies `θ + β • w ∈ K` for every `‖w‖ ≤ 1`. -/
theorem add_smul_mem_of_mem_ballErodedSet_of_norm_le_one {M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin M))} (hK : Convex ℝ K) {β : ℝ}
    {θ w : EuclideanSpace ℝ (Fin M)} (hθ : θ ∈ ballErodedSet K β) (hw : ‖w‖ ≤ 1) :
    θ + β • w ∈ K := by
  rw [mem_ballErodedSet_iff] at hθ
  rcases eq_or_ne w 0 with rfl | hw0
  · simpa using hθ.1
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let v := ‖w‖⁻¹ • w
    have hv1 : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hcomb : θ + β • w = (1 - ‖w‖) • θ + ‖w‖ • (θ + β • v) := by
      dsimp only [v]
      rw [smul_add, sub_smul, one_smul, smul_comm ‖w‖ β, smul_inv_smul₀ hr_pos.ne']
      abel
    rw [hcomb]
    exact hK hθ.1 (hθ.2 v hv1) (sub_nonneg.mpr hw) hr_pos.le (sub_add_cancel 1 ‖w‖)

/-- Equality `ballErodedSet K β = {θ ∈ K | ∀ w, ‖w‖ ≤ 1 → θ + β • w ∈ K}` for convex `K`. -/
theorem ballErodedSet_eq_forall_norm_le_one {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))}
    (hK : Convex ℝ K) (β : ℝ) :
    ballErodedSet K β = {θ ∈ K | ∀ w : EuclideanSpace ℝ (Fin M), ‖w‖ ≤ 1 → θ + β • w ∈ K} := by
  ext θ
  exact ⟨fun hθ ↦ ⟨(mem_ballErodedSet_iff.mp hθ).1,
      fun w hw ↦ add_smul_mem_of_mem_ballErodedSet_of_norm_le_one hK hθ hw⟩,
    fun hθ ↦ mem_ballErodedSet_iff.mpr ⟨hθ.1, fun v hv ↦ hθ.2 v hv.le⟩⟩

/-- For convex `K` and `0 ≤ β`, `θ ∈ ballErodedSet K β` if and only if
`Metric.closedBall θ β ⊆ K`. -/
theorem mem_ballErodedSet_iff_closedBall_subset {M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin M))} (hK : Convex ℝ K) {β : ℝ} (hβ : 0 ≤ β)
    {θ : EuclideanSpace ℝ (Fin M)} :
    θ ∈ ballErodedSet K β ↔ Metric.closedBall θ β ⊆ K := by
  constructor
  · intro hθ z hz
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · have hz0 : z = θ := Metric.mem_closedBall.mp hz |> le_antisymm dist_nonneg |>
        fun h ↦ dist_eq_zero.mp h.symm
      rw [hz0]; exact (mem_ballErodedSet_iff.mp hθ).1
    · let w := β⁻¹ • (z - θ)
      have hw : ‖w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ), ← dist_eq_norm]
        exact (inv_mul_le_iff₀ hβ_pos).mpr (by simpa [mul_one] using Metric.mem_closedBall.mp hz)
      simpa [w, smul_inv_smul₀ hβ_pos.ne'] using
        add_smul_mem_of_mem_ballErodedSet_of_norm_le_one hK hθ hw
  · intro hsub
    rw [mem_ballErodedSet_iff]
    refine ⟨hsub (Metric.mem_closedBall_self hβ), fun v hv ↦ hsub ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hβ, hv, mul_one]

/-- Single-point zeroth-order gradient estimator `(F_i (θ + β • ν) ξ / β) • ν` (`arxiv_siam.tex`,
line 322). -/
def singlePointGradEst {M : ℕ} {Ξ : Type*} (F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (β : ℝ) (θ ν : EuclideanSpace ℝ (Fin M)) (ξ : Ξ) : EuclideanSpace ℝ (Fin M) :=
  (F_i (θ + β • ν) ξ / β) • ν

/-- Definitional unfolding of `singlePointGradEst`. -/
theorem singlePointGradEst_def {M : ℕ} {Ξ : Type*} (F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (β : ℝ) (θ ν : EuclideanSpace ℝ (Fin M)) (ξ : Ξ) :
    singlePointGradEst F_i β θ ν ξ = (F_i (θ + β • ν) ξ / β) • ν := by rfl

@[simp, grind =]
theorem singlePointGradEst_coord {M : ℕ} {Ξ : Type*} (F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (β : ℝ) (θ ν : EuclideanSpace ℝ (Fin M)) (ξ : Ξ) (m : Fin M) :
    singlePointGradEst F_i β θ ν ξ m = (F_i (θ + β • ν) ξ / β) * ν m := by rfl

/-- Euclidean norm bound `‖singlePointGradEst F_i β θ ν ξ‖ ≤ (C / β) * ‖ν‖` for `0 < β` and
`|F_i (θ + β • ν) ξ| ≤ C`. -/
theorem norm_singlePointGradEst_le {M : ℕ} {Ξ : Type*} {F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    {β C : ℝ} {θ ν : EuclideanSpace ℝ (Fin M)} {ξ : Ξ} (hβ : 0 < β)
    (hF : |F_i (θ + β • ν) ξ| ≤ C) :
    ‖singlePointGradEst F_i β θ ν ξ‖ ≤ (C / β) * ‖ν‖ := by
  rw [singlePointGradEst_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hβ]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hF hβ.le) (norm_nonneg ν)

end ErodedSetsAndEstimator

end Papers.arxiv_2105_12597
