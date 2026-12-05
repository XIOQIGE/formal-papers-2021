module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Quenched Configurations and Weighted Sequence Hilbert Scale $S_\alpha^\gamma$

This file formalizes the configuration geometry and weighted sequence spaces from Section 7
of `arXiv:2107.11875v2`:
- **Configuration & polynomial density condition (Section 7)**:
  `LocallyFiniteConfiguration`, `neighborCount`, Condition 21
  (`HasPolynomialDensityBound`), the logarithmic-bound remark
  (`hasPolynomialDensityBound_of_log_bound`), and weighted degree-squared summability
  (`summable_neighborCount_sq_mul_exp`).
- **Weighted sequence Hilbert scale $X_\alpha = S_\alpha^\gamma$ and noise space
  $\mathcal{H} = S_0^\gamma$ (Section 7.1)**: `spinWeightMeasure`, `SpinSpace`,
  `SpinNoiseSpace`, `spinNoiseHilbertBasis`, `spinSpaceHilbertBasis`, `spinHilbertScale`, and
  coordinate evaluation `spinCoordCLM`.

## Main declarations

- `Papers.arxiv_2107_11875.LocallyFiniteConfiguration`, `Papers.arxiv_2107_11875.neighborSet`,
  `Papers.arxiv_2107_11875.neighborCount`, `Papers.arxiv_2107_11875.neighborFinset`,
  `Papers.arxiv_2107_11875.HasPolynomialDensityBound`,
  `Papers.arxiv_2107_11875.hasPolynomialDensityBound_of_log_bound`,
  `Papers.arxiv_2107_11875.summable_neighborCount_sq_mul_exp`.
- `Papers.arxiv_2107_11875.spinWeightMeasure`, `Papers.arxiv_2107_11875.SpinSpace`,
  `Papers.arxiv_2107_11875.SpinNoiseSpace`, `Papers.arxiv_2107_11875.ofSummableSpinSpace`,
  `Papers.arxiv_2107_11875.ofSummableSpinNoiseSpace`,
  `Papers.arxiv_2107_11875.spinNoiseHilbertBasis`,
  `Papers.arxiv_2107_11875.spinSpaceHilbertBasis`, `Papers.arxiv_2107_11875.spinCoordCLM`,
  `Papers.arxiv_2107_11875.spinHilbertScale`.

## Source correspondence

- Section 7: `LocallyFiniteConfiguration`,
  `neighborCount`, Condition 21 (`HasPolynomialDensityBound`), Remark 22
  (`hasPolynomialDensityBound_of_log_bound`), `summable_neighborCount_sq_mul_exp`.
- Section 7.1: `spinWeightMeasure`, `SpinSpace`, `SpinNoiseSpace`,
  `spinNoiseHilbertBasis`, `spinHilbertScale`, `spinCoordCLM`.

## Formalization notes

None (see `SpinInteractions.lean` for the Definition 23 / Lemma 24 zero-value bound note).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11875

/-! ### 1. Quenched Configurations and Polynomial Density Condition -/

section ConfigurationDensity

/-- A countable locally finite configuration $\gamma \subset \mathbb{R}^d$:
`γ` is countable and meets every open ball `{y | dist x y < r}` in a finite set. -/
def LocallyFiniteConfiguration {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Countable γ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), Finite {y : γ // dist x y.1 < r}

/-- Definitional unfolding of `LocallyFiniteConfiguration`. -/
theorem locallyFiniteConfiguration_def {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) :
    LocallyFiniteConfiguration γ =
      (Countable γ ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), Finite {y : γ // dist x y.1 < r}) := by
  unfold LocallyFiniteConfiguration; rfl

@[simp, grind =]
theorem locallyFiniteConfiguration_iff {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) :
    LocallyFiniteConfiguration γ ↔
      Countable γ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), Finite {y : γ // dist x y.1 < r} :=
  Iff.rfl

theorem LocallyFiniteConfiguration.countable {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) : Countable γ := hγ.1

theorem LocallyFiniteConfiguration.finite_ball {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Finite {y : γ // dist x y.1 < r} := hγ.2 x r

/-- The neighbor set $\gamma_{x, r} = \{y \in \gamma : |x - y| < r\}$. -/
def neighborSet {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set γ :=
  {y : γ | dist x y.1 < r}

/-- The neighbor count $n_{x, r}(\gamma) = \#\{y \in \gamma : |x - y| < r\}$. -/
noncomputable def neighborCount {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  Nat.card {y : γ // dist x y.1 < r}

/-- Definitional unfolding of `neighborCount`. -/
theorem neighborCount_def {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    neighborCount γ r x = Nat.card {y : γ // dist x y.1 < r} := by
  unfold neighborCount; rfl

/-- Under `LocallyFiniteConfiguration γ`, the finite set of neighbors of `x` within radius `r`. -/
noncomputable def neighborFinset {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Finset γ :=
  let : Fintype {y : γ // dist x y.1 < r} := @Fintype.ofFinite _ (hγ.finite_ball x r)
  (Finset.univ : Finset {y : γ // dist x y.1 < r}).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
theorem mem_neighborFinset_iff {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : γ) :
    y ∈ neighborFinset hγ r x ↔ dist x y.1 < r := by
  simp [neighborFinset]

theorem card_neighborFinset {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (neighborFinset hγ r x).card = neighborCount γ r x := by
  let : Fintype {y : γ // dist x y.1 < r} := @Fintype.ofFinite _ (hγ.finite_ball x r)
  rw [neighborFinset, Finset.card_map, Finset.card_univ, neighborCount_def]
  exact (@Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ (hγ.finite_ball x r))).symm

theorem neighborFinset_symm {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) (r : ℝ) (x y : γ) :
    y ∈ neighborFinset hγ r x.1 ↔ x ∈ neighborFinset hγ r y.1 := by
  simp only [mem_neighborFinset_iff, dist_comm]

/-- Polynomial density growth condition for a configuration `γ`: there exist `q > 2` and `a_γ > 0`
such that `n_{x, r}(γ) ≤ a_γ (1 + ‖x‖)^(1 / q)` for all `x ∈ ℝ^d`. -/
def HasPolynomialDensityBound {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r q a_γ : ℝ) : Prop :=
  2 < q ∧ 0 < a_γ ∧
    ∀ x : EuclideanSpace ℝ (Fin d),
      (neighborCount γ r x : ℝ) ≤ a_γ * (1 + ‖x‖) ^ (1 / q)

/-- Definitional unfolding of `HasPolynomialDensityBound`. -/
theorem hasPolynomialDensityBound_def {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r q a_γ : ℝ) :
    HasPolynomialDensityBound γ r q a_γ =
      (2 < q ∧ 0 < a_γ ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          (neighborCount γ r x : ℝ) ≤ a_γ * (1 + ‖x‖) ^ (1 / q)) := by
  unfold HasPolynomialDensityBound; rfl

@[simp, grind =]
theorem hasPolynomialDensityBound_iff {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r q a_γ : ℝ) :
    HasPolynomialDensityBound γ r q a_γ ↔
      2 < q ∧ 0 < a_γ ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          (neighborCount γ r x : ℝ) ≤ a_γ * (1 + ‖x‖) ^ (1 / q) :=
  Iff.rfl

/-- A logarithmic growth bound `n_{x, r}(γ) ≤ c * (1 + log (1 + ‖x‖)) * r ^ d` implies
`HasPolynomialDensityBound γ r q (c * r ^ d * max 1 q)` for every `q > 2`. -/
theorem hasPolynomialDensityBound_of_log_bound {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    {r c q : ℝ} (hr : 0 < r) (hc : 0 < c) (hq : 2 < q)
    (hlog : ∀ x : EuclideanSpace ℝ (Fin d),
      (neighborCount γ r x : ℝ) ≤ c * (1 + Real.log (1 + ‖x‖)) * r ^ d) :
    HasPolynomialDensityBound γ r q (c * r ^ d * max 1 q) := by
  refine ⟨hq, by positivity, fun x ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hx_pos : 0 < 1 + ‖x‖ := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg hx1
  have hexp_bound : 1 + (1 / q) * Real.log (1 + ‖x‖) ≤ (1 + ‖x‖) ^ (1 / q) := by
    calc 1 + (1 / q) * Real.log (1 + ‖x‖)
        = (1 / q) * Real.log (1 + ‖x‖) + 1 := add_comm _ _
      _ ≤ Real.exp ((1 / q) * Real.log (1 + ‖x‖)) := Real.add_one_le_exp _
      _ = (Real.exp (Real.log (1 + ‖x‖))) ^ (1 / q) := by rw [mul_comm, Real.exp_mul]
      _ = (1 + ‖x‖) ^ (1 / q) := by rw [Real.exp_log hx_pos]
  have hlog_rpow : 1 + Real.log (1 + ‖x‖) ≤ max 1 q * (1 + ‖x‖) ^ (1 / q) := by
    rcases le_or_gt 1 q with hq1 | hq1
    · have h1 : (1 / q) * (1 + Real.log (1 + ‖x‖)) ≤ 1 + (1 / q) * Real.log (1 + ‖x‖) := by
        nlinarith [(div_le_one hq0).mpr hq1]
      have h2 : 1 + Real.log (1 + ‖x‖) ≤ q * (1 + ‖x‖) ^ (1 / q) := by
        have := mul_le_mul_of_nonneg_left (h1.trans hexp_bound) hq0.le
        have hcancel : q * ((1 / q) * (1 + Real.log (1 + ‖x‖))) = 1 + Real.log (1 + ‖x‖) := by
          field_simp [hq0.ne']
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 q)
        (Real.rpow_nonneg hx_pos.le _))
    · have h1 : 1 + Real.log (1 + ‖x‖) ≤ 1 + (1 / q) * Real.log (1 + ‖x‖) := by
        nlinarith [(one_le_div hq0).mpr hq1.le]
      have h2 := mul_le_mul_of_nonneg_right (le_max_left 1 q) (Real.rpow_nonneg hx_pos.le (1 / q))
      rw [one_mul] at h2
      exact (h1.trans hexp_bound).trans h2
  calc (neighborCount γ r x : ℝ)
      ≤ c * (1 + Real.log (1 + ‖x‖)) * r ^ d := hlog x
    _ ≤ c * (max 1 q * (1 + ‖x‖) ^ (1 / q)) * r ^ d := by gcongr
    _ = c * r ^ d * max 1 q * (1 + ‖x‖) ^ (1 / q) := by ring

private lemma euclideanSpace_dist_le_sum_abs {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    dist u v ≤ ∑ i : Fin d, |u.ofLp i - v.ofLp i| := by
  rw [EuclideanSpace.dist_eq]
  have h1 : ∑ i : Fin d, dist (u.ofLp i) (v.ofLp i) ^ 2 ≤
      (∑ i : Fin d, |u.ofLp i - v.ofLp i|) ^ 2 := by
    simpa only [Real.dist_eq, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i : Fin d ↦ |u.ofLp i - v.ofLp i|) fun _ _ ↦ abs_nonneg _
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

private lemma card_ball_lt_nat_le {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ : ℝ} (hr : 0 < r)
    (hdens : HasPolynomialDensityBound γ r q a_γ) (k : ℕ) :
    (Nat.card {x : γ // dist 0 x.1 < (k + 1 : ℝ)} : ℝ) ≤
      ((2 * (Nat.ceil ((k + 1 : ℝ) / (r / (d + 2 : ℝ))) + 1) + 1 : ℕ) : ℝ) ^ d *
        (a_γ * (1 + (d : ℝ) * ((Nat.ceil ((k + 1 : ℝ) / (r / (d + 2 : ℝ))) + 1 : ℕ) : ℝ) *
          (r / (d + 2 : ℝ))) ^ (1 / q)) := by
  let : Fintype {x : γ // dist 0 x.1 < (k + 1 : ℝ)} :=
    @Fintype.ofFinite _ (hγ.finite_ball 0 (k + 1 : ℝ))
  have hq : 0 < q := by linarith [hdens.1]
  have ha : 0 < a_γ := hdens.2.1
  let s : ℝ := r / (d + 2 : ℝ)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  let N : ℕ := Nat.ceil ((k + 1 : ℝ) / s) + 1
  let box : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let grid : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ box
  let center : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ WithLp.toLp 2 (fun i ↦ (m i : ℝ) * s)
  let cell : (Fin d → ℤ) → Finset γ := fun m ↦ neighborFinset hγ r (center m)
  let ballSet : Finset γ :=
    (Finset.univ : Finset {x : γ // dist 0 x.1 < (k + 1 : ℝ)}).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hcover : ballSet ⊆ grid.biUnion cell := by
    intro x hx
    simp only [ballSet, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Subtype.exists, exists_prop, exists_eq_right, dist_zero_left] at hx
    let m : Fin d → ℤ := fun i ↦ ⌊x.1.ofLp i / s⌋
    have hm_grid : m ∈ grid := by
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      have hcoord : |x.1.ofLp i| ≤ ‖x.1‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 i
      have hdiv_lt : |x.1.ofLp i / s| < (N : ℝ) := by
        rw [abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]
        have hN : (k + 1 : ℝ) < (N : ℝ) * s := by
          dsimp only [N]; push_cast
          have h1 := (div_le_iff₀ hs_pos).mp (Nat.le_ceil ((k + 1 : ℝ) / s))
          linarith
        linarith
      rw [abs_lt] at hdiv_lt
      refine ⟨Int.le_floor.mpr (by push_cast; linarith), ?_⟩
      exact_mod_cast (lt_of_le_of_lt (Int.floor_le _) hdiv_lt.2).le
    rw [Finset.mem_biUnion]
    refine ⟨m, hm_grid, (mem_neighborFinset_iff hγ r _ _).mpr ?_⟩
    have hterm : ∀ i : Fin d, |(m i : ℝ) * s - x.1.ofLp i| ≤ s := fun i ↦ by
      have h1 : (m i : ℝ) * s ≤ x.1.ofLp i := (le_div_iff₀ hs_pos).mp (Int.floor_le _)
      have h2 : x.1.ofLp i < ((m i : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one _)
      rw [abs_le]; constructor <;> linarith
    calc dist (center m) x.1
        ≤ ∑ i : Fin d, |(m i : ℝ) * s - x.1.ofLp i| := euclideanSpace_dist_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, s := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d : ℝ) * s := by simp
      _ < (d + 2 : ℝ) * s := by nlinarith
      _ = r := by dsimp only [s]; field_simp [(by positivity : (d + 2 : ℝ) ≠ 0)]
  have hcard_le : (ballSet.card : ℝ) ≤ ∑ m ∈ grid, (neighborCount γ r (center m) : ℝ) := by
    have h1 : ballSet.card ≤ ∑ m ∈ grid, (cell m).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast h1.trans (Finset.sum_le_sum fun m _ ↦ le_of_eq (card_neighborFinset hγ r _))
  have hcenter_norm : ∀ m ∈ grid, 1 + ‖center m‖ ≤ 1 + (d : ℝ) * (N : ℝ) * s := by
    intro m hm; rw [Fintype.mem_piFinset] at hm
    have hdist0 : ‖center m‖ ≤ ∑ i : Fin d, |(m i : ℝ) * s| := by
      simpa only [dist_zero_right, WithLp.ofLp_zero, Pi.zero_apply, sub_zero] using
        euclideanSpace_dist_le_sum_abs (center m) 0
    have hterm : ∀ i : Fin d, |(m i : ℝ) * s| ≤ (N : ℝ) * s := fun i ↦ by
      have hi := Finset.mem_Icc.mp (hm i)
      rw [abs_mul, abs_of_pos hs_pos]
      have habs : |(m i : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]; constructor
        · exact_mod_cast hi.1
        · exact_mod_cast hi.2
      exact mul_le_mul_of_nonneg_right habs hs_pos.le
    calc 1 + ‖center m‖ ≤ 1 + ∑ _i : Fin d, ((N : ℝ) * s) :=
          by linarith [hdist0.trans (Finset.sum_le_sum fun i _ ↦ hterm i)]
      _ = 1 + (d : ℝ) * (N : ℝ) * s := by simp [mul_assoc]
  have hgrid_card : (grid.card : ℝ) = ((2 * N + 1 : ℕ) : ℝ) ^ d := by
    have hc : grid.card = (2 * N + 1) ^ d := by
      rw [Fintype.card_piFinset]
      have hbox : box.card = 2 * N + 1 := by dsimp only [box]; rw [Int.card_Icc]; omega
      simp [hbox]
    exact_mod_cast hc
  have hball_eq : (Nat.card {x : γ // dist 0 x.1 < (k + 1 : ℝ)} : ℝ) = (ballSet.card : ℝ) := by
    have h : Nat.card {x : γ // dist 0 x.1 < (k + 1 : ℝ)} = ballSet.card := by
      dsimp only [ballSet]; rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]
    exact_mod_cast h
  rw [hball_eq]
  refine hcard_le.trans ?_
  calc ∑ m ∈ grid, (neighborCount γ r (center m) : ℝ)
      ≤ ∑ m ∈ grid, a_γ * (1 + ‖center m‖) ^ (1 / q) :=
        Finset.sum_le_sum fun m _ ↦ hdens.2.2 (center m)
    _ ≤ ∑ _m ∈ grid, a_γ * (1 + (d : ℝ) * (N : ℝ) * s) ^ (1 / q) :=
        Finset.sum_le_sum fun m hm ↦ by have h1 := hcenter_norm m hm; gcongr
    _ = ((2 * N + 1 : ℕ) : ℝ) ^ d * (a_γ * (1 + (d : ℝ) * (N : ℝ) * s) ^ (1 / q)) := by
        simp [hgrid_card, mul_assoc]

/-- Under `LocallyFiniteConfiguration γ` and `HasPolynomialDensityBound γ r q a_γ` (`r > 0`),
the exponentially weighted sum `∑' x : γ, (neighborCount γ r x.1)^2 * exp (-a * ‖x.1‖)` is finite
for every `a > 0`. -/
theorem summable_neighborCount_sq_mul_exp {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ a : ℝ} (hr : 0 < r)
    (hdens : HasPolynomialDensityBound γ r q a_γ) (ha : 0 < a) :
    Summable (fun x : γ ↦ (neighborCount γ r x.1 : ℝ) ^ 2 * Real.exp (-a * ‖x.1‖)) := by
  have hq2 : 2 < q := hdens.1
  have hq : 0 < q := by linarith
  have haγ : 0 < a_γ := hdens.2.1
  let s : ℝ := r / (d + 2 : ℝ)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  let boundK : ℕ → ℝ := fun k ↦
    ((2 * (Nat.ceil ((k + 1 : ℝ) / s) + 1) + 1 : ℕ) : ℝ) ^ d *
      (a_γ * (1 + (d : ℝ) * ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) * s) ^ (1 / q)) *
      (a_γ ^ 2 * ((k + 2 : ℝ)) ^ (2 / q) * Real.exp (-a * (k : ℝ)))
  let C_poly : ℝ :=
    (2 / s + 5) ^ d * (a_γ * (1 + (d : ℝ) * (1 / s + 2) * s)) * (a_γ ^ 2 * 2)
  have hboundK_le_poly : ∀ k : ℕ,
      boundK k ≤ C_poly * ((k + 1 : ℝ)) ^ (d + 2) * Real.exp (-a * (k : ℝ)) := by
    intro k
    have hk1_ge : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hN_le : ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) ≤ (1 / s + 2) * (k + 1 : ℝ) := by
      push_cast
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k + 1 : ℝ) / s)).le
      have hdiv : (k + 1 : ℝ) / s = (1 / s) * (k + 1 : ℝ) := by ring
      nlinarith
    have hA_le : ((2 * (Nat.ceil ((k + 1 : ℝ) / s) + 1) + 1 : ℕ) : ℝ) ≤
        (2 / s + 5) * (k + 1 : ℝ) := by
      push_cast
      have h2 : 2 * ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) + 1 ≤
          2 * ((1 / s + 2) * (k + 1 : ℝ)) + (k + 1 : ℝ) := by linarith
      push_cast at h2
      linarith [show 2 * ((1 / s + 2) * ((k : ℝ) + 1)) + ((k : ℝ) + 1) =
        (2 / s + 5) * ((k : ℝ) + 1) by ring]
    have hB_le : (1 + (d : ℝ) * ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) * s) ^ (1 / q) ≤
        (1 + (d : ℝ) * (1 / s + 2) * s) * (k + 1 : ℝ) := by
      have hbase1 : 1 ≤ 1 + (d : ℝ) * ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) * s := by
        have : 0 ≤ (d : ℝ) * ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) * s := by positivity
        linarith
      have hexp_le1 : 1 / q ≤ 1 := (div_le_one hq).mpr (by linarith)
      have hrpow := Real.rpow_le_rpow_of_exponent_le hbase1 hexp_le1
      rw [Real.rpow_one] at hrpow
      refine hrpow.trans ?_
      have hmul : (d : ℝ) * ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) * s ≤
          (d : ℝ) * ((1 / s + 2) * (k + 1 : ℝ)) * s := by gcongr
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (1 / s + 2) * s by positivity]
    have hC_le : ((k + 2 : ℝ)) ^ (2 / q) ≤ 2 * (k + 1 : ℝ) := by
      have hexp_le1 : 2 / q ≤ 1 := (div_le_one hq).mpr hq2.le
      have hrpow := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ k + 2) hexp_le1
      rw [Real.rpow_one] at hrpow; linarith
    dsimp only [boundK, C_poly]
    have hAd : ((2 * (Nat.ceil ((k + 1 : ℝ) / s) + 1) + 1 : ℕ) : ℝ) ^ d ≤
        (2 / s + 5) ^ d * (k + 1 : ℝ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hA_le d
    calc ((2 * (Nat.ceil ((k + 1 : ℝ) / s) + 1) + 1 : ℕ) : ℝ) ^ d *
          (a_γ * (1 + (d : ℝ) * ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) * s) ^ (1 / q)) *
          (a_γ ^ 2 * ((k + 2 : ℝ)) ^ (2 / q) * Real.exp (-a * (k : ℝ)))
        ≤ ((2 / s + 5) ^ d * (k + 1 : ℝ) ^ d) *
            (a_γ * ((1 + (d : ℝ) * (1 / s + 2) * s) * (k + 1 : ℝ))) *
            (a_γ ^ 2 * (2 * (k + 1 : ℝ)) * Real.exp (-a * (k : ℝ))) := by gcongr
      _ = C_poly * ((k + 1 : ℝ)) ^ (d + 2) * Real.exp (-a * (k : ℝ)) := by
          dsimp only [C_poly]; rw [pow_add, pow_two]; ring
  have hpoly_summable :
      Summable (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (d + 2) * Real.exp (-a * (k : ℝ))) := by
    refine summable_of_ratio_test_tendsto_lt_one (l := Real.exp (-a))
      (Real.exp_lt_one_iff.mpr (by linarith)) (Eventually.of_forall fun _ ↦ by positivity) ?_
    have hlim_base : Tendsto (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine (by simpa using (hlim_base.pow (d + 2)).mul_const (Real.exp (-a)) :
      Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1)) ^ (d + 2)) * Real.exp (-a))
        atTop (𝓝 (Real.exp (-a)))).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-a * ((k + 1 : ℕ) : ℝ)) = Real.exp (-a * (k : ℝ)) * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_ne : Real.exp (-a * (k : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hexp]; push_cast
    have hbase : 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) := by
      field_simp [hk1_ne]
    rw [hbase, div_pow]
    field_simp [hexp_ne, pow_ne_zero (d + 2) hk1_ne]
  have hboundK_summable : Summable boundK :=
    (hpoly_summable.mul_left C_poly).of_nonneg_of_le
      (fun _ ↦ by dsimp only [boundK]; positivity)
      (fun k ↦ (hboundK_le_poly k).trans_eq (by ring))
  let shell : γ → ℕ := fun x ↦ Nat.floor ‖x.1‖
  have hfiber : ∀ k : ℕ,
      Summable (fun y : {x : γ // shell x = k} ↦
        (neighborCount γ r y.1.1 : ℝ) ^ 2 * Real.exp (-a * ‖y.1.1‖)) ∧
      (∑' y : {x : γ // shell x = k},
        (neighborCount γ r y.1.1 : ℝ) ^ 2 * Real.exp (-a * ‖y.1.1‖)) ≤ boundK k := by
    intro k
    let hfin_ball : Finite {x : γ // dist 0 x.1 < (k + 1 : ℝ)} := hγ.finite_ball 0 (k + 1 : ℝ)
    let inj : {x : γ // shell x = k} → {x : γ // dist 0 x.1 < (k + 1 : ℝ)} :=
      fun y ↦ ⟨y.1, by
        rw [dist_zero_left]
        have hfloor : (Nat.floor ‖y.1.1‖ : ℝ) = (k : ℝ) := by exact_mod_cast y.2
        linarith [Nat.lt_floor_add_one ‖y.1.1‖]⟩
    have hinj : Function.Injective inj := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : {x : γ // dist 0 x.1 < (k + 1 : ℝ)} → γ) h)
    let : Fintype {x : γ // shell x = k} :=
      @Fintype.ofFinite _ (Finite.of_injective inj hinj)
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    have hcard_shell : (Nat.card {x : γ // shell x = k} : ℝ) ≤
        (Nat.card {x : γ // dist 0 x.1 < (k + 1 : ℝ)} : ℝ) :=
      Nat.cast_le.mpr (Nat.card_le_card_of_injective inj hinj)
    have hterm_le : ∀ y : {x : γ // shell x = k},
        (neighborCount γ r y.1.1 : ℝ) ^ 2 * Real.exp (-a * ‖y.1.1‖) ≤
          a_γ ^ 2 * ((k + 2 : ℝ)) ^ (2 / q) * Real.exp (-a * (k : ℝ)) := by
      intro y
      have hfloor : (Nat.floor ‖y.1.1‖ : ℝ) = (k : ℝ) := by exact_mod_cast y.2
      have hk_le : (k : ℝ) ≤ ‖y.1.1‖ := hfloor ▸ Nat.floor_le (norm_nonneg y.1.1)
      have hlt_k1 : ‖y.1.1‖ < (k + 1 : ℝ) := by linarith [Nat.lt_floor_add_one ‖y.1.1‖]
      have hnx : (neighborCount γ r y.1.1 : ℝ) ^ 2 ≤ a_γ ^ 2 * ((k + 2 : ℝ)) ^ (2 / q) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdens.2.2 y.1.1) 2
        rw [mul_pow, ← Real.rpow_natCast ((1 + ‖y.1.1‖) ^ (1 / q)) 2,
          ← Real.rpow_mul (by positivity)] at h1
        push_cast at h1
        have hexp_eq : (1 / q) * (2 : ℝ) = 2 / q := by ring
        rw [hexp_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) (sq_nonneg a_γ))
      exact mul_le_mul hnx (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (by positivity)
    calc ∑ y : {x : γ // shell x = k},
          (neighborCount γ r y.1.1 : ℝ) ^ 2 * Real.exp (-a * ‖y.1.1‖)
        ≤ ∑ _y : {x : γ // shell x = k},
            a_γ ^ 2 * ((k + 2 : ℝ)) ^ (2 / q) * Real.exp (-a * (k : ℝ)) :=
          Finset.sum_le_sum fun y _ ↦ hterm_le y
      _ = (Nat.card {x : γ // shell x = k} : ℝ) *
            (a_γ ^ 2 * ((k + 2 : ℝ)) ^ (2 / q) * Real.exp (-a * (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
      _ ≤ boundK k := by
          have hball := card_ball_lt_nat_le hγ hr hdens k
          change (Nat.card {x : γ // dist 0 x.1 < (k + 1 : ℝ)} : ℝ) ≤
            ((2 * (Nat.ceil ((k + 1 : ℝ) / s) + 1) + 1 : ℕ) : ℝ) ^ d *
              (a_γ * (1 + (d : ℝ) * ((Nat.ceil ((k + 1 : ℝ) / s) + 1 : ℕ) : ℝ) * s) ^ (1 / q))
            at hball
          dsimp only [boundK]
          exact mul_le_mul_of_nonneg_right (hcard_shell.trans hball) (by positivity)
  have hsigma : Summable (fun p : Σ k : ℕ, {x : γ // shell x = k} ↦
      (neighborCount γ r p.2.1.1 : ℝ) ^ 2 * Real.exp (-a * ‖p.2.1.1‖)) :=
    (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun k ↦ (hfiber k).1, hboundK_summable.of_nonneg_of_le
        (fun k ↦ tsum_nonneg fun _ ↦ by positivity) (fun k ↦ (hfiber k).2)⟩
  exact (Equiv.sigmaFiberEquiv shell).summable_iff.mp hsigma

end ConfigurationDensity

/-! ### 2. Weighted Sequence Hilbert Scale $S_\alpha^\gamma$ and Noise Space $\mathcal{H}$ -/

section WeightedSpinSpaces

/-- The exponentially weighted counting measure `∑_{x ∈ γ} exp (-α * ‖x‖) δ_x` on `γ`. -/
@[expose] noncomputable def spinWeightMeasure {d : ℕ}
    (γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) : Measure γ :=
  Measure.count.withDensity (fun x : γ ↦ ENNReal.ofReal (Real.exp (-α * ‖x.1‖)))

/-- Definitional unfolding of `spinWeightMeasure`. -/
theorem spinWeightMeasure_def {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    spinWeightMeasure γ α =
      Measure.count.withDensity (fun x : γ ↦ ENNReal.ofReal (Real.exp (-α * ‖x.1‖))) := rfl

/-- The weighted sequence Hilbert space $X_\alpha = S_\alpha^\gamma$. -/
abbrev SpinSpace {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) : Type _ :=
  MeasureTheory.Lp ℝ 2 (spinWeightMeasure γ α)

/-- The noise Hilbert space $\mathcal{H} = S_0^\gamma = \ell^2(\gamma)$. -/
abbrev SpinNoiseSpace {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) : Type _ :=
  MeasureTheory.Lp ℝ 2 (Measure.count : Measure γ)

theorem ae_spinWeightMeasure_eq {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    ae (spinWeightMeasure γ α) = ae (Measure.count : Measure γ) := by
  ext s
  change (∀ᵐ x ∂spinWeightMeasure γ α, x ∈ s) ↔ ∀ᵐ x ∂(Measure.count : Measure γ), x ∈ s
  rw [spinWeightMeasure, ae_withDensity_iff' (by fun_prop)]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp [(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']

theorem spinSpace_add_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u v : SpinSpace γ α) (x : γ) :
    ((u + v : SpinSpace γ α) : γ → ℝ) x = (u : γ → ℝ) x + (v : γ → ℝ) x := by
  have hae := Lp.coeFn_add u v
  rw [ae_spinWeightMeasure_eq] at hae; dsimp only [Filter.EventuallyEq] at hae
  rw [Measure.ae_count_iff] at hae; exact hae x

theorem spinSpace_sub_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u v : SpinSpace γ α) (x : γ) :
    ((u - v : SpinSpace γ α) : γ → ℝ) x = (u : γ → ℝ) x - (v : γ → ℝ) x := by
  have hae := Lp.coeFn_sub u v
  rw [ae_spinWeightMeasure_eq] at hae; dsimp only [Filter.EventuallyEq] at hae
  rw [Measure.ae_count_iff] at hae; exact hae x

theorem spinSpace_smul_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (c : ℝ) (u : SpinSpace γ α) (x : γ) :
    ((c • u : SpinSpace γ α) : γ → ℝ) x = c * (u : γ → ℝ) x := by
  have hae := Lp.coeFn_smul c u
  rw [ae_spinWeightMeasure_eq] at hae; dsimp only [Filter.EventuallyEq] at hae
  rw [Measure.ae_count_iff] at hae; exact hae x

theorem spinWeightMeasure_mono {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    {α β : ℝ} (h : α ≤ β) :
    spinWeightMeasure γ β ≤ spinWeightMeasure γ α :=
  withDensity_mono (Eventually.of_forall fun x : γ ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (norm_nonneg x.1))))

theorem memLp_spinWeightMeasure_iff {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (α : ℝ) (f : γ → ℝ) :
    MemLp f 2 (spinWeightMeasure γ α) ↔
      Summable (fun x : γ ↦ (f x) ^ 2 * Real.exp (-α * ‖x.1‖)) := by
  have hf_ae : AEStronglyMeasurable f (spinWeightMeasure γ α) :=
    (measurable_of_countable f).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hf_ae (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, spinWeightMeasure,
    integrable_withDensity_iff (by fun_prop) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integrable_count_iff]
  constructor
  · intro hs
    refine hs.norm.congr fun x ↦ ?_
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.rpow_two, sq_abs,
      abs_of_nonneg (by positivity : 0 ≤ f x ^ 2 * Real.exp (-α * ‖x.1‖))]
  · intro hs
    refine (hs.congr fun x ↦ ?_).norm
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.rpow_two, sq_abs]

theorem norm_sq_spinSpace_eq_tsum {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] {α : ℝ} (u : SpinSpace γ α) :
    ‖u‖ ^ 2 = ∑' x : γ, ((u : γ → ℝ) x) ^ 2 * Real.exp (-α * ‖x.1‖) := by
  have hsum := (memLp_spinWeightMeasure_iff α (u : γ → ℝ)).mp (Lp.memLp u)
  have hmeas_exp : Measurable (fun x : γ ↦ ENNReal.ofReal (Real.exp (-α * ‖x.1‖))) := by
    fun_prop
  let fn : γ → ℝ := (u : γ → ℝ)
  have hmeas_u : AEMeasurable (fun x : γ ↦ ‖fn x‖ₑ ^ (2 : ℝ)) Measure.count :=
    (measurable_of_countable _).aemeasurable
  have hlint : ∫⁻ (x : γ), ‖(u : γ → ℝ) x‖ₑ ^ (2 : ℝ) ∂spinWeightMeasure γ α =
      ∫⁻ (x : γ), ‖(u : γ → ℝ) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (Real.exp (-α * ‖x.1‖))
        ∂Measure.count := by
    change ∫⁻ (x : γ), ‖fn x‖ₑ ^ (2 : ℝ) ∂spinWeightMeasure γ α =
      ∫⁻ (x : γ), ‖fn x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (Real.exp (-α * ‖x.1‖)) ∂Measure.count
    rw [spinWeightMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ (μ := Measure.count) hmeas_exp.aemeasurable hmeas_u]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have h_enn : ENNReal.ofReal (‖u‖ ^ 2) =
      ENNReal.ofReal (∑' x : γ, ((u : γ → ℝ) x) ^ 2 * Real.exp (-α * ‖x.1‖)) := by
    rw [ENNReal.ofReal_pow (norm_nonneg u) 2, Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable u),
      ENNReal.toReal_ofNat, one_div, ← ENNReal.toReal_rpow,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg ENNReal.toReal_nonneg _) 2,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      ENNReal.ofReal_toReal (by
        have hne := Lp.eLpNorm_ne_top u
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat, one_div] at hne
        exact fun h ↦ hne (by rw [h]; simp)),
      hlint, MeasureTheory.lintegral_count,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    refine tsum_congr fun x ↦ ?_
    simp only [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two]
    rw [← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hreal := congrArg ENNReal.toReal h_enn
  rwa [ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)] at hreal

theorem norm_sq_spinNoiseSpace_eq_tsum {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (u : SpinNoiseSpace γ) :
    ‖u‖ ^ 2 = ∑' x : γ, ((u : γ → ℝ) x) ^ 2 := by
  have h0 : (Measure.count : Measure γ) = spinWeightMeasure γ 0 := by simp [spinWeightMeasure]
  have hmem : MemLp (u : γ → ℝ) 2 (spinWeightMeasure γ 0) := by rw [← h0]; exact Lp.memLp u
  have hnorm : ‖u‖ ^ 2 = ‖hmem.toLp (u : γ → ℝ)‖ ^ 2 := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp, ← h0]
  rw [hnorm, norm_sq_spinSpace_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  have hae := hmem.coeFn_toLp
  rw [ae_spinWeightMeasure_eq] at hae; dsimp only [Filter.EventuallyEq] at hae
  rw [Measure.ae_count_iff] at hae
  rw [hae x]; simp

theorem apply_sq_le_norm_sq_spinNoiseSpace {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (u : SpinNoiseSpace γ) (x : γ) :
    ((u : γ → ℝ) x) ^ 2 ≤ ‖u‖ ^ 2 := by
  have h0 : (Measure.count : Measure γ) = spinWeightMeasure γ 0 := by simp [spinWeightMeasure]
  have hmem : MemLp (u : γ → ℝ) 2 (spinWeightMeasure γ 0) := by rw [← h0]; exact Lp.memLp u
  have hsum : Summable (fun y : γ ↦ ((u : γ → ℝ) y) ^ 2) := by
    simpa using (memLp_spinWeightMeasure_iff 0 (u : γ → ℝ)).mp hmem
  rw [norm_sq_spinNoiseSpace_eq_tsum]; exact hsum.le_tsum x (fun _ _ ↦ sq_nonneg _)

/-- Package a square-summable coordinate family `f : γ → ℝ` into `SpinSpace γ α`. -/
noncomputable def ofSummableSpinSpace {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (α : ℝ) (f : γ → ℝ)
    (hf : Summable (fun x : γ ↦ (f x) ^ 2 * Real.exp (-α * ‖x.1‖))) :
    SpinSpace γ α :=
  ((memLp_spinWeightMeasure_iff α f).mpr hf).toLp f

theorem ofSummableSpinSpace_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (α : ℝ) (f : γ → ℝ)
    (hf : Summable (fun x : γ ↦ (f x) ^ 2 * Real.exp (-α * ‖x.1‖))) (x : γ) :
    (ofSummableSpinSpace α f hf : γ → ℝ) x = f x := by
  have hae := ((memLp_spinWeightMeasure_iff α f).mpr hf).coeFn_toLp
  rw [ae_spinWeightMeasure_eq] at hae; dsimp only [Filter.EventuallyEq] at hae
  rw [Measure.ae_count_iff] at hae; exact hae x

/-- Package a square-summable coordinate family `f : γ → ℝ` into `SpinNoiseSpace γ`. -/
noncomputable def ofSummableSpinNoiseSpace {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (f : γ → ℝ) (hf : Summable (fun x : γ ↦ (f x) ^ 2)) :
    SpinNoiseSpace γ :=
  (by
    have h0 : (Measure.count : Measure γ) = spinWeightMeasure γ 0 := by simp [spinWeightMeasure]
    rw [h0, memLp_spinWeightMeasure_iff]
    simpa using hf : MemLp f 2 (Measure.count : Measure γ)).toLp f

theorem ofSummableSpinNoiseSpace_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (f : γ → ℝ) (hf : Summable (fun x : γ ↦ (f x) ^ 2)) (x : γ) :
    (ofSummableSpinNoiseSpace f hf : γ → ℝ) x = f x := by
  have hae := (by
    have h0 : (Measure.count : Measure γ) = spinWeightMeasure γ 0 := by simp [spinWeightMeasure]
    rw [h0, memLp_spinWeightMeasure_iff]
    simpa using hf : MemLp f 2 (Measure.count : Measure γ)).coeFn_toLp
  dsimp only [Filter.EventuallyEq] at hae; rw [Measure.ae_count_iff] at hae; exact hae x

private noncomputable def spinNoiseBasisVec {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (x : γ) : SpinNoiseSpace γ :=
  ofSummableSpinNoiseSpace (Set.indicator {x} (fun _ ↦ (1 : ℝ)))
    (summable_of_ne_finset_zero (f := fun y : γ ↦ (Set.indicator {x} (fun _ ↦ (1 : ℝ)) y) ^ 2)
      (s := {x}) fun y hy ↦ by
        simp only [Finset.mem_singleton] at hy
        simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hy)])

private lemma spinNoiseBasisVec_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (x y : γ) :
    (spinNoiseBasisVec x : γ → ℝ) y = if y = x then 1 else 0 := by
  unfold spinNoiseBasisVec; rw [ofSummableSpinNoiseSpace_apply]; simp [Set.indicator]

private lemma inner_spinNoiseSpace_eq_tsum {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (u v : SpinNoiseSpace γ) :
    Inner.inner ℝ u v = ∑' x : γ, (u : γ → ℝ) x * (v : γ → ℝ) x := by
  rw [L2.inner_def]
  have hint :
      Integrable (fun x : γ ↦ Inner.inner ℝ ((u : γ → ℝ) x) ((v : γ → ℝ) x)) Measure.count := by
    rw [integrable_count_iff]
    have h0 : (Measure.count : Measure γ) = spinWeightMeasure γ 0 := by simp [spinWeightMeasure]
    have hu : Summable (fun x : γ ↦ ((u : γ → ℝ) x) ^ 2) := by
      simpa using (memLp_spinWeightMeasure_iff 0 (u : γ → ℝ)).mp (h0 ▸ Lp.memLp u)
    have hv : Summable (fun x : γ ↦ ((v : γ → ℝ) x) ^ 2) := by
      simpa using (memLp_spinWeightMeasure_iff 0 (v : γ → ℝ)).mp (h0 ▸ Lp.memLp v)
    refine Summable.of_norm_bounded (hu.add hv) fun x ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_abs, abs_mul]
    nlinarith [sq_nonneg (|(u : γ → ℝ) x| - |(v : γ → ℝ) x|),
      sq_nonneg |(u : γ → ℝ) x|, sq_nonneg |(v : γ → ℝ) x|,
      sq_abs ((u : γ → ℝ) x), sq_abs ((v : γ → ℝ) x)]
  rw [integral_countable hint]; exact tsum_congr fun x ↦ by simp [mul_comm]

/-- Canonical orthonormal Hilbert basis of $\mathcal{H} = S_0^\gamma$ indexed by `x : γ`. -/
noncomputable def spinNoiseHilbertBasis {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    [Countable γ] : HilbertBasis γ ℝ (SpinNoiseSpace γ) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := spinNoiseBasisVec)
    (by
      rw [orthonormal_iff_ite]; intro x y
      rw [inner_spinNoiseSpace_eq_tsum]; simp_rw [spinNoiseBasisVec_apply]
      by_cases hxy : x = y
      · subst hxy; simp [tsum_ite_eq]
      · simp only [hxy, ↓reduceIte]
        have hzero : (fun z : γ ↦ (if z = x then (1 : ℝ) else 0) *
            (if z = y then (1 : ℝ) else 0)) = 0 := by
          ext z; by_cases hzx : z = x
          · subst hzx; simp [hxy]
          · simp [hzx]
        rw [hzero]; exact tsum_zero)
    (by
      rw [Submodule.eq_bot_iff]; intro u hu; rw [Submodule.mem_orthogonal] at hu
      rw [Lp.ext_iff]; dsimp only [Filter.EventuallyEq]; rw [Measure.ae_count_iff]; intro x
      have hx0 : Inner.inner ℝ (spinNoiseBasisVec x) u = 0 :=
        hu (spinNoiseBasisVec x) (Submodule.subset_span ⟨x, rfl⟩)
      rw [inner_spinNoiseSpace_eq_tsum] at hx0; simp_rw [spinNoiseBasisVec_apply] at hx0
      have hterm : (fun z : γ ↦ (if z = x then (1 : ℝ) else 0) * (u : γ → ℝ) z) =
          fun z : γ ↦ if z = x then (u : γ → ℝ) x else 0 := by
        ext z; by_cases hzx : z = x
        · subst hzx; simp
        · simp [hzx]
      rw [hterm, tsum_ite_eq] at hx0
      have hae0 := Lp.coeFn_zero ℝ 2 (Measure.count : Measure γ)
      dsimp only [Filter.EventuallyEq] at hae0; rw [Measure.ae_count_iff] at hae0
      rw [hae0 x]; simpa using hx0)

theorem spinNoiseHilbertBasis_apply {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    [Countable γ] (x y : γ) :
    (spinNoiseHilbertBasis γ x : γ → ℝ) y = if y = x then 1 else 0 := by
  unfold spinNoiseHilbertBasis; rw [HilbertBasis.coe_mkOfOrthogonalEqBot, spinNoiseBasisVec_apply]

private noncomputable def spinSpaceBasisVec {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (α : ℝ) (x : γ) : SpinSpace γ α :=
  ofSummableSpinSpace α (fun y : γ ↦ if y = x then Real.exp (α * ‖x.1‖ / 2) else 0)
    (summable_of_ne_finset_zero
      (f := fun y : γ ↦
        (if y = x then Real.exp (α * ‖x.1‖ / 2) else 0) ^ 2 * Real.exp (-α * ‖y.1‖))
      (s := {x}) fun y hy ↦ by
        simp only [Finset.mem_singleton] at hy
        simp [hy])

private lemma spinSpaceBasisVec_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (α : ℝ) (x y : γ) :
    (spinSpaceBasisVec α x : γ → ℝ) y = if y = x then Real.exp (α * ‖x.1‖ / 2) else 0 := by
  unfold spinSpaceBasisVec; rw [ofSummableSpinSpace_apply]

private lemma inner_spinSpace_eq_tsum {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] (α : ℝ) (u v : SpinSpace γ α) :
    Inner.inner ℝ u v = ∑' x : γ, (u : γ → ℝ) x * (v : γ → ℝ) x * Real.exp (-α * ‖x.1‖) := by
  let _ : MeasurableSingletonClass γ :=
    ⟨fun x ↦ by
      have h : ({x} : Set γ) = Subtype.val ⁻¹' {x.1} := by ext y; simp [Subtype.ext_iff]
      rw [h]; exact (measurableSet_singleton x.1).preimage measurable_subtype_coe⟩
  rw [L2.inner_def]
  have hu := (memLp_spinWeightMeasure_iff α (u : γ → ℝ)).mp (Lp.memLp u)
  have hv := (memLp_spinWeightMeasure_iff α (v : γ → ℝ)).mp (Lp.memLp v)
  have hint_count :
      Integrable (fun x : γ ↦
        (Real.exp (-α * ‖x.1‖)).toNNReal • Inner.inner ℝ ((u : γ → ℝ) x) ((v : γ → ℝ) x))
        Measure.count := by
    rw [integrable_count_iff]
    refine Summable.of_norm_bounded (hu.add hv) fun x ↦ ?_
    have h1 : |(v : γ → ℝ) x| * |(u : γ → ℝ) x| ≤ ((u : γ → ℝ) x) ^ 2 + ((v : γ → ℝ) x) ^ 2 := by
      nlinarith [sq_nonneg (|(u : γ → ℝ) x| - |(v : γ → ℝ) x|),
        sq_nonneg |(u : γ → ℝ) x|, sq_nonneg |(v : γ → ℝ) x|,
        sq_abs ((u : γ → ℝ) x), sq_abs ((v : γ → ℝ) x)]
    have h2 :
        |(v : γ → ℝ) x| * |(u : γ → ℝ) x| * Real.exp (-α * ‖x.1‖) ≤
          (((u : γ → ℝ) x) ^ 2 + ((v : γ → ℝ) x) ^ 2) * Real.exp (-α * ‖x.1‖) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hnorm_smul :
        ‖(Real.exp (-α * ‖x.1‖)).toNNReal • Inner.inner ℝ ((u : γ → ℝ) x) ((v : γ → ℝ) x)‖ =
          |(v : γ → ℝ) x| * |(u : γ → ℝ) x| * Real.exp (-α * ‖x.1‖) := by
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), RCLike.inner_apply, conj_trivial,
        abs_mul]
      ring
    rw [hnorm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  change (∫ x : γ, Inner.inner ℝ ((u : γ → ℝ) x) ((v : γ → ℝ) x)
      ∂(Measure.count.withDensity fun x : γ ↦ ↑(Real.toNNReal (Real.exp (-α * ‖x.1‖))))) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop), integral_countable hint_count]
  refine tsum_congr fun x ↦ ?_
  rw [Measure.real, Measure.count_singleton' (measurableSet_singleton x), ENNReal.toReal_one,
    one_smul, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Canonical orthonormal Hilbert basis of $S_\alpha^\gamma$ indexed by `x : γ`. -/
noncomputable def spinSpaceHilbertBasis {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    [Countable γ] (α : ℝ) : HilbertBasis γ ℝ (SpinSpace γ α) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := spinSpaceBasisVec α)
    (by
      rw [orthonormal_iff_ite]; intro x y
      rw [inner_spinSpace_eq_tsum]; simp_rw [spinSpaceBasisVec_apply]
      by_cases hxy : x = y
      · subst hxy
        have hterm : (fun z : γ ↦ (if z = x then Real.exp (α * ‖x.1‖ / 2) else 0) *
            (if z = x then Real.exp (α * ‖x.1‖ / 2) else 0) * Real.exp (-α * ‖z.1‖)) =
            fun z : γ ↦ if z = x then 1 else 0 := by
          ext z; by_cases hzx : z = x
          · subst hzx; simp only [↓reduceIte, ← Real.exp_add]
            have : α * ‖z.1‖ / 2 + α * ‖z.1‖ / 2 + -α * ‖z.1‖ = 0 := by ring
            rw [this, Real.exp_zero]
          · simp [hzx]
        rw [hterm, tsum_ite_eq]; simp
      · simp only [hxy, ↓reduceIte]
        have hzero : (fun z : γ ↦ (if z = x then Real.exp (α * ‖x.1‖ / 2) else 0) *
            (if z = y then Real.exp (α * ‖y.1‖ / 2) else 0) * Real.exp (-α * ‖z.1‖)) = 0 := by
          ext z; by_cases hzx : z = x
          · subst hzx; simp [hxy]
          · simp [hzx]
        rw [hzero]; exact tsum_zero)
    (by
      rw [Submodule.eq_bot_iff]; intro u hu; rw [Submodule.mem_orthogonal] at hu
      rw [Lp.ext_iff, ae_spinWeightMeasure_eq]; dsimp only [Filter.EventuallyEq]
      rw [Measure.ae_count_iff]; intro x
      have hx0 : Inner.inner ℝ (spinSpaceBasisVec α x) u = 0 :=
        hu (spinSpaceBasisVec α x) (Submodule.subset_span ⟨x, rfl⟩)
      rw [inner_spinSpace_eq_tsum] at hx0; simp_rw [spinSpaceBasisVec_apply] at hx0
      have hterm : (fun z : γ ↦ (if z = x then Real.exp (α * ‖x.1‖ / 2) else 0) *
          (u : γ → ℝ) z * Real.exp (-α * ‖z.1‖)) =
          fun z : γ ↦ if z = x then Real.exp (α * ‖x.1‖ / 2) * (u : γ → ℝ) x *
            Real.exp (-α * ‖x.1‖) else 0 := by
        ext z; by_cases hzx : z = x
        · subst hzx; simp
        · simp [hzx]
      rw [hterm, tsum_ite_eq] at hx0
      have hne : Real.exp (α * ‖x.1‖ / 2) * Real.exp (-α * ‖x.1‖) ≠ 0 := by positivity
      have hux : (u : γ → ℝ) x = 0 := by
        have hmul : (Real.exp (α * ‖x.1‖ / 2) * Real.exp (-α * ‖x.1‖)) * (u : γ → ℝ) x = 0 := by
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left hne
      have hae0 := Lp.coeFn_zero ℝ 2 (spinWeightMeasure γ α)
      rw [ae_spinWeightMeasure_eq] at hae0; dsimp only [Filter.EventuallyEq] at hae0
      rw [Measure.ae_count_iff] at hae0
      rw [hae0 x]; simpa using hux)

theorem spinSpaceHilbertBasis_apply {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    [Countable γ] (α : ℝ) (x y : γ) :
    (spinSpaceHilbertBasis γ α x : γ → ℝ) y =
      if y = x then Real.exp (α * ‖x.1‖ / 2) else 0 := by
  unfold spinSpaceHilbertBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot, spinSpaceBasisVec_apply]

theorem spinNoiseSpace_separable {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) [Countable γ] :
    TopologicalSpace.SeparableSpace (SpinNoiseSpace γ) := by
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : γ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  exact (spinNoiseHilbertBasis γ).repr.symm.surjective.denseRange.separableSpace
    (spinNoiseHilbertBasis γ).repr.symm.continuous

theorem spinSpace_separable {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d))) [Countable γ]
    (α : ℝ) : TopologicalSpace.SeparableSpace (SpinSpace γ α) := by
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : γ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  exact (spinSpaceHilbertBasis γ α).repr.symm.surjective.denseRange.separableSpace
    (spinSpaceHilbertBasis γ α).repr.symm.continuous

/-- Continuous coordinate evaluation `u ↦ (u : γ → ℝ) x : SpinSpace γ α →L[ℝ] ℝ`. -/
noncomputable def spinCoordCLM {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    [Countable γ] (α : ℝ) (x : γ) : SpinSpace γ α →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u : γ → ℝ) x
      map_add' := fun u v ↦ spinSpace_add_apply u v x
      map_smul' := fun c u ↦ spinSpace_smul_apply c u x }
    (Real.exp (α * ‖x.1‖ / 2))
    fun u ↦ by
      have hsum := (memLp_spinWeightMeasure_iff α (u : γ → ℝ)).mp (Lp.memLp u)
      have hle_tsum : ((u : γ → ℝ) x) ^ 2 * Real.exp (-α * ‖x.1‖) ≤ ‖u‖ ^ 2 := by
        rw [norm_sq_spinSpace_eq_tsum]; exact hsum.le_tsum x (fun _ _ ↦ by positivity)
      have hmul := mul_le_mul_of_nonneg_right hle_tsum (Real.exp_pos (α * ‖x.1‖)).le
      have hexp1 : Real.exp (-α * ‖x.1‖) * Real.exp (α * ‖x.1‖) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp2 : Real.exp (α * ‖x.1‖) = (Real.exp (α * ‖x.1‖ / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_assoc, hexp1, mul_one, hexp2, mul_comm (‖u‖ ^ 2), ← mul_pow] at hmul
      have hsqrt := Real.sqrt_le_sqrt hmul
      rw [Real.sqrt_sq_eq_abs,
        Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg u))] at hsqrt
      simpa [Real.norm_eq_abs] using hsqrt

@[simp, grind =]
theorem spinCoordCLM_apply {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    [Countable γ] (α : ℝ) (x : γ) (u : SpinSpace γ α) :
    spinCoordCLM γ α x u = (u : γ → ℝ) x := by
  simp [spinCoordCLM]

/-- Continuous inclusion `SpinSpace γ α →L[ℝ] SpinSpace γ β` for `α ≤ β`. -/
@[expose] noncomputable def spinLpEmbed {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    {α β : ℝ} (h : α ≤ β) :
    SpinSpace γ α →L[ℝ] SpinSpace γ β :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_measure (spinWeightMeasure_mono γ h)).toLp u
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff, ae_spinWeightMeasure_eq γ β]
        have h1 := ((Lp.memLp (u + v)).mono_measure (spinWeightMeasure_mono γ h)).coeFn_toLp
        have h2 := ((Lp.memLp u).mono_measure (spinWeightMeasure_mono γ h)).coeFn_toLp
        have h3 := ((Lp.memLp v).mono_measure (spinWeightMeasure_mono γ h)).coeFn_toLp
        have hadd := Lp.coeFn_add u v
        have hadd' := Lp.coeFn_add
          (((Lp.memLp u).mono_measure (spinWeightMeasure_mono γ h)).toLp u)
          (((Lp.memLp v).mono_measure (spinWeightMeasure_mono γ h)).toLp v)
        rw [ae_spinWeightMeasure_eq γ α] at hadd
        rw [ae_spinWeightMeasure_eq γ β] at h1 h2 h3 hadd'
        exact h1.trans (hadd.trans (hadd'.trans (h2.add h3)).symm)
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff, RingHom.id_apply, ae_spinWeightMeasure_eq γ β]
        have h1 := ((Lp.memLp (c • u)).mono_measure (spinWeightMeasure_mono γ h)).coeFn_toLp
        have h2 := ((Lp.memLp u).mono_measure (spinWeightMeasure_mono γ h)).coeFn_toLp
        have hsm := Lp.coeFn_smul c u
        have hsm' := Lp.coeFn_smul c
          (((Lp.memLp u).mono_measure (spinWeightMeasure_mono γ h)).toLp u)
        rw [ae_spinWeightMeasure_eq γ α] at hsm
        rw [ae_spinWeightMeasure_eq γ β] at h1 h2 hsm'
        exact h1.trans (hsm.trans (hsm'.trans (h2.mono fun _ hx ↦ by simp [hx])).symm) }
    1
    fun u ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def, LinearMap.coe_mk, AddHom.coe_mk]
      have hae := ((Lp.memLp u).mono_measure (spinWeightMeasure_mono γ h)).coeFn_toLp
      rw [eLpNorm_congr_ae hae]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_mono_measure _ (spinWeightMeasure_mono γ h))

private lemma spinLpEmbed_ae {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    {α β : ℝ} (h : α ≤ β) (u : SpinSpace γ α) :
    (spinLpEmbed γ h u : γ → ℝ) =ᵐ[Measure.count] (u : γ → ℝ) := by
  rw [← ae_spinWeightMeasure_eq γ β]
  exact ((Lp.memLp u).mono_measure (spinWeightMeasure_mono γ h)).coeFn_toLp

/-- The Hilbert scale $\mathfrak{X} = (S_\alpha^\gamma)_{\alpha \in [a, b]}$. -/
@[expose] noncomputable def spinHilbertScale {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) : NormedSpace.HilbertScale a b where
  space α := SpinSpace γ α.1
  normedAddCommGroup _ := inferInstance
  innerProductSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed h := spinLpEmbed γ (Subtype.coe_le_coe.mpr h)
  embed_refl α := by
    rw [ContinuousLinearMap.ext_iff]; intro u
    rw [Lp.ext_iff]; rw [ae_spinWeightMeasure_eq γ α.1]
    exact spinLpEmbed_ae γ le_rfl u
  embed_comp {α β δ} h₁ h₂ := by
    rw [ContinuousLinearMap.ext_iff]; intro u
    rw [Lp.ext_iff]; rw [ae_spinWeightMeasure_eq γ δ.1, ContinuousLinearMap.comp_apply]
    exact (spinLpEmbed_ae γ (Subtype.coe_le_coe.mpr h₂) _).trans
      ((spinLpEmbed_ae γ (Subtype.coe_le_coe.mpr h₁) u).trans
        (spinLpEmbed_ae γ (Subtype.coe_le_coe.mpr (h₁.trans h₂)) u).symm)
  embed_injective {α _} h u v huv := by
    rw [Lp.ext_iff]; rw [ae_spinWeightMeasure_eq γ α.1]
    have h1 : (spinLpEmbed γ (Subtype.coe_le_coe.mpr h) u : γ → ℝ) =ᵐ[Measure.count]
        spinLpEmbed γ (Subtype.coe_le_coe.mpr h) v := by rw [huv]
    exact (spinLpEmbed_ae γ _ u).symm.trans (h1.trans (spinLpEmbed_ae γ _ v))
  norm_embed_le h u := by
    rw [Lp.norm_def, Lp.norm_def, spinLpEmbed, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk,
      eLpNorm_congr_ae ((Lp.memLp u).mono_measure
        (spinWeightMeasure_mono γ (Subtype.coe_le_coe.mpr h))).coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
      (eLpNorm_mono_measure _ (spinWeightMeasure_mono γ (Subtype.coe_le_coe.mpr h)))

@[simp]
theorem spinHilbertScale_space {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) (α : Set.Icc a b) :
    (spinHilbertScale γ a b).space α = SpinSpace γ α.1 := rfl

theorem spinHilbertScale_embed_apply {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    {a b : ℝ} {α β : Set.Icc a b} (h : α ≤ β)
    (u : SpinSpace γ α.1) (x : γ) :
    ((spinLpEmbed γ (Subtype.coe_le_coe.mpr h) u : γ → ℝ) x) = (u : γ → ℝ) x := by
  have hae := spinLpEmbed_ae γ (Subtype.coe_le_coe.mpr h) u
  dsimp only [Filter.EventuallyEq] at hae; rw [Measure.ae_count_iff] at hae; exact hae x

end WeightedSpinSpaces

end Papers.arxiv_2107_11875

end
