module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Fefferman, "Invariant Curves for
   Degenerate Hyperbolic Maps of the Plane", arXiv:2108.04887, https://arxiv.org/abs/2108.04887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04887.HigherCurveBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Approximately Invariant Curves and Passing to the Limit (Assertions 6–8)

Formalizes Sections 2.4 (``) and 2.5 (``, ``) of Charles
Fefferman, *Invariant Curves for Degenerate Hyperbolic Maps of the Plane* (`arXiv:2108.04887`).

## Main declarations

- `Papers.arxiv_2108_04887.iteratedApproxCurve`: inductive construction of the finite sequence
  of smooth curves `(xmax_ν, F_ν)` from `Γ_ρ^0 = {(x, 0) : x ∈ [0, ρ]}` under `Φ`.
- `Papers.arxiv_2108_04887.assertion6`: Section 2.4, Assertion 6 (``), proving
  existence of `ν̄`, curve bounds up to `N - 10`, and approximate `Φ`-invariance with error
  `O(ρ ^ (N - 11))` via the iterated shadowing lemma.
- `Papers.arxiv_2108_04887.assertion7`: Section 2.5, Assertion 7 (``), extracting a
  `C^{N - 11}` invariant curve in normal-form coordinates via Arzelà–Ascoli on `C^0`–`C^{N - 11}`
  jets and closedness of the derivative graph (`TauCeti`).
- `Papers.arxiv_2108_04887.assertion8`: Section 2.5, Assertion 8 (``), pulling back
  Assertion 7 along the cubic-vanishing polynomial shear from `exists_poly_conjugacy_normalForm`
  to obtain `F_N ∈ C^N([0, δ_N])` with `|F_N(x)| ≤ C_N * x ^ 3` and invariance in original
  coordinates.

## Source correspondence

Corresponds to `main1.tex`:
- Section 2.4, Assertion 6 (``): `assertion6`.
- Section 2.5, Assertion 7 (``): `assertion7`.
- Section 2.5, Assertion 8 (``): `assertion8`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2108_04887

/-! ### Section 2.4: Approximately Invariant Curves (Assertion 6) -/

/-- Uniform growth and graph-membership induction along a finite sequence of iterates of `Φ`
starting from `f₀ = 0` on `[0, ρ]`. Each step preserves `SatisfiesCurveBounds N (N - 10) K`
and grows the right endpoint by at least `xmax + xmax ^ 2 / 2`. -/
private lemma approxCurve_iterate_step {Φ : ℝ × ℝ → ℝ × ℝ}
    {N : ℕ} {K : ℕ → ℝ} {C δ : ℝ}
    (hstep : ∀ {xmax : ℝ} {f : ℝ → ℝ}, 0 < xmax → xmax ≤ δ →
      SatisfiesCurveBounds N (N - 10) K xmax f →
      0 < (Φ (xmax, f xmax)).1 ∧
      |(Φ (xmax, f xmax)).1 - (xmax + xmax ^ 2)| ≤ C * xmax ^ 3 ∧
      ∃ F : ℝ → ℝ, Φ '' graphOn f xmax = graphOn F (Φ (xmax, f xmax)).1 ∧
        SatisfiesCurveBounds N (N - 10) K (Φ (xmax, f xmax)).1 F)
    (hCδ : C * δ ≤ 1 / 2)
    {xmax : ℝ} {f : ℝ → ℝ} (hxmax_pos : 0 < xmax) (hxmax_le : xmax ≤ δ)
    (hf : SatisfiesCurveBounds N (N - 10) K xmax f) :
    ∃ (Xmax : ℝ) (F : ℝ → ℝ),
      xmax + xmax ^ 2 / 2 ≤ Xmax ∧
      Xmax ≤ xmax + xmax ^ 2 + C * xmax ^ 3 ∧
      Φ '' graphOn f xmax = graphOn F Xmax ∧
      SatisfiesCurveBounds N (N - 10) K Xmax F := by
  obtain ⟨_, hXerr, F, hgr, hFbnd⟩ := hstep hxmax_pos hxmax_le hf
  have herr := abs_sub_le_iff.mp hXerr
  have hCx3 : C * xmax ^ 3 ≤ xmax ^ 2 / 2 := by
    have hCx : C * xmax ≤ 1 / 2 := by
      have hC0 : 0 ≤ C := by
        have h3 : 0 < xmax ^ 3 := pow_pos hxmax_pos 3
        have hnn : 0 ≤ C * xmax ^ 3 := (abs_nonneg _).trans hXerr
        exact nonneg_of_mul_nonneg_left hnn h3
      exact (mul_le_mul_of_nonneg_left hxmax_le hC0).trans hCδ
    calc C * xmax ^ 3 = (C * xmax) * xmax ^ 2 := by ring
      _ ≤ (1 / 2) * xmax ^ 2 := mul_le_mul_of_nonneg_right hCx (sq_nonneg xmax)
      _ = xmax ^ 2 / 2 := by ring
  refine ⟨(Φ (xmax, f xmax)).1, F, ?_, ?_, hgr, hFbnd⟩ <;> linarith

/-- Termination bound: if a sequence `x_ν` satisfies `0 < x_0` and
`x_{ν+1} ≥ x_ν + x_ν ^ 2 / 2` as long as `x_ν ≤ δ`, then eventually `x_ν > δ`, so a least
stopping index `ν̄` exists with `δ < x_{ν̄}` and `x_k ≤ δ` for all `k < ν̄`. -/
private lemma exists_least_exceeding_delta {δ ρ : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ δ)
    {xseq : ℕ → ℝ} (hx0 : xseq 0 = ρ)
    (hx_step : ∀ k, xseq k ≤ δ → xseq k + (xseq k) ^ 2 / 2 ≤ xseq (k + 1)) :
    ∃ nBar : ℕ, 0 < nBar ∧ δ < xseq nBar ∧ ∀ k < nBar, xseq k ≤ δ := by
  by_contra hnot
  have hle : ∀ n : ℕ, xseq n ≤ δ ∧ ρ + (n : ℝ) * (ρ ^ 2 / 2) ≤ xseq n := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx0 ▸ hρδ, ?_⟩
      simp [hx0]
    | succ k ih =>
      have hk_le : xseq k ≤ δ := ih.1
      have hge_rho : ρ ≤ xseq k := by
        have hkn : (0 : ℝ) ≤ (k : ℝ) * (ρ ^ 2 / 2) := by positivity
        linarith [ih.2]
      have hk1_ge : xseq k + (xseq k) ^ 2 / 2 ≤ xseq (k + 1) := hx_step k hk_le
      have hsq : ρ ^ 2 / 2 ≤ (xseq k) ^ 2 / 2 := by
        have := pow_le_pow_left₀ hρ.le hge_rho 2
        linarith
      have hk1_rho : ρ + ((k + 1 : ℕ) : ℝ) * (ρ ^ 2 / 2) ≤ xseq (k + 1) := by
        push_cast
        linarith [ih.2]
      have hk1_le : xseq (k + 1) ≤ δ := by
        by_contra hgt
        push Not at hgt
        have hex : ∃ m, δ < xseq m := ⟨k + 1, hgt⟩
        classical
        let m := Nat.find hex
        have hm_gt : δ < xseq m := Nat.find_spec hex
        have hm_min : ∀ j < m, xseq j ≤ δ := fun j hj ↦ not_lt.mp (Nat.find_min hex hj)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          rw [hm_eq, hx0] at hm_gt
          linarith
        exact hnot ⟨m, hm_pos, hm_gt, hm_min⟩
      exact ⟨hk1_le, hk1_rho⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((δ - ρ) / (ρ ^ 2 / 2))
  have h1 := (div_lt_iff₀ (by positivity : 0 < ρ ^ 2 / 2)).mp hn
  have h2 := hle n
  linarith [h2.1, h2.2]

/-- **Assertion 6** (Section 2.4, ``): Fix `N ≥ 100` and let `Φ` be in normal
form of order `N + 100` on `U` with `lam > 0`. Then there exist constants `K : ℕ → ℝ` (with
`K 0 = 1` and `K m ≥ 1`), `C ≥ 1`, and `δ > 0` such that for every sufficiently small `ρ > 0`,
there exists a curve `F_ρ` on `[0, δ]` (namely the restriction of the `ν̄`-th iterate
`Φ^[ν̄](Γ_ρ^0)` to `[0, δ]`) which is `C^∞` on `[0, δ]`, satisfies
`SatisfiesCurveBounds N (N - 10) K δ F_ρ`, and is approximately invariant: for every
`x̄ ∈ [0, δ / 2]`, there exists `x̂ ∈ [0, δ]` with `x̂ ≤ x̄ + C * ρ ^ (N - 11)` and
`‖(x̄, F_ρ x̄) - Φ (x̂, F_ρ x̂)‖ ≤ C * ρ ^ (N - 11)`. -/
theorem assertion6 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsNormalForm Φ U lam (N + 100)) :
    ∃ (K : ℕ → ℝ) (C δ : ℝ),
      K 0 = 1 ∧ (∀ m, 1 ≤ m → m ≤ N - 10 → 1 ≤ K m) ∧ 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧
      Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ) ⊆ U ∧
      ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
        ∃ F : ℝ → ℝ,
          SatisfiesCurveBounds N (N - 10) K δ F ∧
          ∀ xBar ∈ Icc 0 (δ / 2), ∃ xHat ∈ Icc 0 δ,
            xHat ≤ xBar + C * ρ ^ (N - 11) ∧
            ‖(xBar, F xBar) - Φ (xHat, F xHat)‖ ≤ C * ρ ^ (N - 11) := by
  classical
  obtain ⟨K, C₅, δ₅, hK0, hK1, hC5_1, hδ₅, hball₅, hA5⟩ := assertion5 hN hΦ
  obtain ⟨δ₀, hδ₀, _, hsh⟩ := shadowing_lemma hN hΦ
  obtain ⟨r₀, M, θA, θB, θC, θD, θE, hr₀, hM1, hsub, _, _, _, _, _, hEq, hBnd, _⟩ :=
    exists_normalForm_lipschitz_bounds hΦ
  let δ : ℝ := min (min δ₅ δ₀) (min (r₀ / 20) (min (1 / (4 * C₅)) (min (1 / (4 * M)) (1 / 100))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_5 : δ ≤ δ₅ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have h20δ : 20 * δ ≤ r₀ := by
    have : δ ≤ r₀ / 20 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hC5δ : C₅ * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * C₅) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    calc C₅ * δ ≤ C₅ * (1 / (4 * C₅)) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 1 / 4 := by field_simp [show C₅ ≠ 0 by linarith]
  have hMδ : M * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * M) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_left _ _)
    calc M * δ ≤ M * (1 / (4 * M)) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 1 / 4 := by field_simp [show M ≠ 0 by linarith]
  have hδ_100 : δ ≤ 1 / 100 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  let C_fin : ℝ := max C₅ (2 * M + 4)
  have hCfin1 : 1 ≤ C_fin := le_trans hC5_1 (le_max_left _ _)
  let ρ₀ : ℝ := min (δ / 4) (min (δ / (4 * C_fin)) (1 / 100))
  have hρ₀_pos : 0 < ρ₀ := by positivity
  refine ⟨K, C_fin, δ, hK0, hK1, hCfin1, hδ_pos, hδ_100,
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball₅, ρ₀, hρ₀_pos, ?_⟩
  intro ρ hρ_pos hρ_le
  have hρδ : ρ ≤ δ / 4 := hρ_le.trans (min_le_left _ _)
  have hρ_Cfin : C_fin * ρ ≤ δ / 4 := by
    have h1 : ρ ≤ δ / (4 * C_fin) := (hρ_le.trans (min_le_right _ _)).trans (min_le_left _ _)
    calc C_fin * ρ ≤ C_fin * (δ / (4 * C_fin)) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = δ / 4 := by field_simp [show C_fin ≠ 0 by linarith]
  have hρ_100 : ρ ≤ 1 / 100 := (hρ_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hf0_bnd : SatisfiesCurveBounds N (N - 10) K ρ (fun _ ↦ 0) := by
    rw [satisfiesCurveBounds_def]
    refine ⟨contDiffOn_const, fun x hx ↦ by simp [pow_nonneg hx.1],
      fun m hm1 hmm x hx ↦ ?_⟩
    have hz : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 ρ) x = 0 := by
      rw [iteratedDerivWithin_const]; split_ifs <;> rfl
    rw [hz, abs_zero]
    exact mul_nonneg (by linarith [hK1 m hm1 hmm]) (pow_nonneg hx.1 _)
  have hA5_δ : ∀ {xmax : ℝ} {f : ℝ → ℝ}, 0 < xmax → xmax ≤ δ →
      SatisfiesCurveBounds N (N - 10) K xmax f →
      0 < (Φ (xmax, f xmax)).1 ∧
      |(Φ (xmax, f xmax)).1 - (xmax + xmax ^ 2)| ≤ C₅ * xmax ^ 3 ∧
      ∃ F : ℝ → ℝ, Φ '' graphOn f xmax = graphOn F (Φ (xmax, f xmax)).1 ∧
        SatisfiesCurveBounds N (N - 10) K (Φ (xmax, f xmax)).1 F :=
    fun hxp hxle hf ↦ hA5 hxp (hxle.trans hδ_5) hf
  have hstep_builder : ∀ (xmax : ℝ) (f : ℝ → ℝ),
      0 < xmax → xmax ≤ δ → SatisfiesCurveBounds N (N - 10) K xmax f →
      ∃ p : ℝ × (ℝ → ℝ),
        xmax + xmax ^ 2 / 2 ≤ p.1 ∧
        p.1 ≤ xmax + xmax ^ 2 + C₅ * xmax ^ 3 ∧
        Φ '' graphOn f xmax = graphOn p.2 p.1 ∧
        0 < p.1 ∧
        SatisfiesCurveBounds N (N - 10) K p.1 p.2 := by
    intro xmax f hxp hxle hf
    obtain ⟨Xmax, F, hXlo, hXhi, hgr, hFbnd⟩ :=
      approxCurve_iterate_step hA5_δ (by linarith) hxp hxle hf
    exact ⟨(Xmax, F), hXlo, hXhi, hgr, by linarith [sq_nonneg xmax], hFbnd⟩
  let nextPair : ℝ × (ℝ → ℝ) → ℝ × (ℝ → ℝ) := fun p ↦
    if h : 0 < p.1 ∧ p.1 ≤ δ ∧ SatisfiesCurveBounds N (N - 10) K p.1 p.2 then
      Classical.choose (hstep_builder p.1 p.2 h.1 h.2.1 h.2.2)
    else p
  let seq : ℕ → ℝ × (ℝ → ℝ) := fun k ↦ nextPair^[k] (ρ, fun _ ↦ 0)
  have hseq_succ : ∀ k, seq (k + 1) = nextPair (seq k) := fun k ↦ by
    dsimp only [seq]; exact Function.iterate_succ_apply' nextPair k _
  have hseq_prop : ∀ k : ℕ, 0 < (seq k).1 ∧
      ((∀ j < k, (seq j).1 ≤ δ) →
        SatisfiesCurveBounds N (N - 10) K (seq k).1 (seq k).2 ∧
        (0 < k →
          (seq (k - 1)).1 + (seq (k - 1)).1 ^ 2 / 2 ≤ (seq k).1 ∧
          (seq k).1 ≤ (seq (k - 1)).1 + (seq (k - 1)).1 ^ 2 + C₅ * (seq (k - 1)).1 ^ 3 ∧
          Φ '' graphOn (seq (k - 1)).2 (seq (k - 1)).1 = graphOn (seq k).2 (seq k).1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hρ_pos, fun _ ↦ ⟨hf0_bnd, fun h0 ↦ by omega⟩⟩
    | succ k ih =>
      obtain ⟨hk_pos, hk_rec⟩ := ih
      by_cases hprev : ∀ j < k, (seq j).1 ≤ δ
      · obtain ⟨hk_bnd, _⟩ := hk_rec hprev
        by_cases hk_le : (seq k).1 ≤ δ
        · have hcond : 0 < (seq k).1 ∧ (seq k).1 ≤ δ ∧
              SatisfiesCurveBounds N (N - 10) K (seq k).1 (seq k).2 :=
            ⟨hk_pos, hk_le, hk_bnd⟩
          have hseq_next : seq (k + 1) =
              Classical.choose (hstep_builder (seq k).1 (seq k).2 hk_pos hk_le hk_bnd) := by
            rw [hseq_succ]
            dsimp only [nextPair]
            split_ifs
            rfl
          have hspec := Classical.choose_spec
            (hstep_builder (seq k).1 (seq k).2 hk_pos hk_le hk_bnd)
          rw [hseq_next]
          refine ⟨hspec.2.2.2.1, fun _ ↦ ⟨hspec.2.2.2.2, fun _ ↦ ?_⟩⟩
          simpa [Nat.add_sub_cancel] using ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
        · have hcond : ¬ (0 < (seq k).1 ∧ (seq k).1 ≤ δ ∧
              SatisfiesCurveBounds N (N - 10) K (seq k).1 (seq k).2) := by
            intro h; exact hk_le h.2.1
          have hseq_next : seq (k + 1) = seq k := by
            rw [hseq_succ]
            simp only [nextPair, hcond, ↓reduceDIte]
          refine ⟨hseq_next ▸ hk_pos, fun hall ↦ ?_⟩
          exact absurd (hall k (Nat.lt_succ_self k)) hk_le
      · have hseq_next : seq (k + 1) = seq k ∨ 0 < (seq (k + 1)).1 := by
          by_cases hcond : 0 < (seq k).1 ∧ (seq k).1 ≤ δ ∧
              SatisfiesCurveBounds N (N - 10) K (seq k).1 (seq k).2
          · right
            have hseq_next : seq (k + 1) =
                Classical.choose
                  (hstep_builder (seq k).1 (seq k).2 hcond.1 hcond.2.1 hcond.2.2) := by
              rw [hseq_succ]
              dsimp only [nextPair]
              split_ifs
              rfl
            rw [hseq_next]
            exact (Classical.choose_spec
              (hstep_builder (seq k).1 (seq k).2 hcond.1 hcond.2.1 hcond.2.2)).2.2.2.1
          · left
            rw [hseq_succ]
            simp only [nextPair, hcond, ↓reduceDIte]
        have hk1_pos : 0 < (seq (k + 1)).1 := by
          rcases hseq_next with h | h
          · exact h ▸ hk_pos
          · exact h
        exact ⟨hk1_pos, fun hall ↦ absurd (fun j hj ↦ hall j (by omega)) hprev⟩
  have hx_step : ∀ k, (seq k).1 ≤ δ →
      (seq k).1 + (seq k).1 ^ 2 / 2 ≤ (seq (k + 1)).1 := by
    intro k hk_le
    by_cases hprev : ∀ j < k, (seq j).1 ≤ δ
    · have hhall : ∀ j < k + 1, (seq j).1 ≤ δ := fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hprev j hj'
        · exact hk_le
      exact ((hseq_prop (k + 1)).2 hhall).2 (Nat.succ_pos k) |>.1
    · exfalso
      have hfreeze : ∀ j, δ < (seq j).1 → ∀ m, j ≤ m → seq m = seq j := by
        intro j hj m hm
        induction m, hm using Nat.le_induction with
        | base => rfl
        | succ m hm ihm =>
          have hm_gt : δ < (seq m).1 := ihm ▸ hj
          have hcond : ¬ (0 < (seq m).1 ∧ (seq m).1 ≤ δ ∧
              SatisfiesCurveBounds N (N - 10) K (seq m).1 (seq m).2) := fun h ↦ by linarith
          have : seq (m + 1) = seq m := by
            rw [hseq_succ]
            simp only [nextPair, hcond, ↓reduceDIte]
          rw [this, ihm]
      push Not at hprev
      obtain ⟨j, hjk, hjgt⟩ := hprev
      have hkeq : (seq k).1 = (seq j).1 := congrArg Prod.fst (hfreeze j hjgt k hjk.le)
      linarith
  obtain ⟨nBar, hnBar_pos, hnBar_gt, hnBar_min⟩ :=
    exists_least_exceeding_delta hρ_pos (by linarith) (xseq := fun k ↦ (seq k).1) rfl hx_step
  have hnBar_bnd : SatisfiesCurveBounds N (N - 10) K (seq nBar).1 (seq nBar).2 :=
    ((hseq_prop nBar).2 hnBar_min).1
  have himage_iter : ∀ k ≤ nBar,
      (Φ^[k]) '' graphOn (fun _ ↦ 0) ρ = graphOn (seq k).2 (seq k).1 := by
    intro k hk
    induction k with
    | zero =>
      ext ⟨x, y⟩
      simp [seq, mem_graphOn_iff]
    | succ k ih =>
      rw [Function.iterate_succ', Set.image_comp, ih (by omega)]
      have hhall : ∀ j < k + 1, (seq j).1 ≤ δ := fun j hj ↦ hnBar_min j (by omega)
      exact ((hseq_prop (k + 1)).2 hhall).2 (Nat.succ_pos k) |>.2.2
  have hF_nBar_on_δ : SatisfiesCurveBounds N (N - 10) K δ (seq nBar).2 := by
    rw [satisfiesCurveBounds_def] at hnBar_bnd ⊢
    have hsub_δ : Icc 0 δ ⊆ Icc 0 (seq nBar).1 := Icc_subset_Icc_right hnBar_gt.le
    refine ⟨hnBar_bnd.1.mono hsub_δ, fun x hx ↦ hnBar_bnd.2.1 x (hsub_δ hx),
      fun m hm1 hmm x hx ↦ ?_⟩
    have hderiv_eq : iteratedDerivWithin m (seq nBar).2 (Icc 0 δ) x =
        iteratedDerivWithin m (seq nBar).2 (Icc 0 (seq nBar).1) x := by
      have hcd_m : ContinuousOn (iteratedDerivWithin m (seq nBar).2 (Icc 0 (seq nBar).1))
          (Icc 0 δ) :=
        (hnBar_bnd.1.continuousOn_iteratedDerivWithin (by simp)
          (uniqueDiffOn_Icc (hρ_pos.trans_le (by linarith)))).mono hsub_δ
      have hcd_m' : ContinuousOn (iteratedDerivWithin m (seq nBar).2 (Icc 0 δ)) (Icc 0 δ) :=
        (hnBar_bnd.1.mono hsub_δ).continuousOn_iteratedDerivWithin (by simp)
          (uniqueDiffOn_Icc hδ_pos)
      have hopen : EqOn (iteratedDerivWithin m (seq nBar).2 (Icc 0 δ))
          (iteratedDerivWithin m (seq nBar).2 (Icc 0 (seq nBar).1)) (Ioo 0 δ) := by
        intro t ht
        have h1 : iteratedDerivWithin m (seq nBar).2 (Icc 0 δ) t =
            iteratedDeriv m (seq nBar).2 t := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
            iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hδ_pos)
              (((hnBar_bnd.1.mono hsub_δ).contDiffAt (Icc_mem_nhds ht.1 ht.2)).of_le (by simp))
              (Ioo_subset_Icc_self ht)]
        have h2 : iteratedDerivWithin m (seq nBar).2 (Icc 0 (seq nBar).1) t =
            iteratedDeriv m (seq nBar).2 t := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
            iteratedFDerivWithin_eq_iteratedFDeriv
              (uniqueDiffOn_Icc (hρ_pos.trans_le (by linarith)))
              ((hnBar_bnd.1.contDiffAt (Icc_mem_nhds ht.1 (ht.2.trans hnBar_gt))).of_le (by simp))
              (hsub_δ (Ioo_subset_Icc_self ht))]
        rw [h1, h2]
      exact hopen.of_subset_closure hcd_m' hcd_m Ioo_subset_Icc_self
        (by rw [closure_Ioo hδ_pos.ne]) hx
    rw [hderiv_eq]
    exact hnBar_bnd.2.2 m hm1 hmm x (hsub_δ hx)
  refine ⟨(seq nBar).2, hF_nBar_on_δ, ?_⟩
  intro xBar hxBar
  have hxBar_in : xBar ∈ Icc 0 (seq nBar).1 := ⟨hxBar.1, hxBar.2.trans (by linarith)⟩
  have hpt_gr : (xBar, (seq nBar).2 xBar) ∈ graphOn (seq nBar).2 (seq nBar).1 :=
    mem_graphOn_iff.mpr ⟨hxBar_in, rfl⟩
  rw [← himage_iter nBar le_rfl] at hpt_gr
  obtain ⟨⟨x₀, y₀⟩, hx₀_gr, hx₀_img⟩ := hpt_gr
  have hx₀_mem : x₀ ∈ Icc 0 ρ := (mem_graphOn_iff.mp hx₀_gr).1
  have hy₀_eq : y₀ = 0 := (mem_graphOn_iff.mp hx₀_gr).2
  subst hy₀_eq
  rcases eq_or_lt_of_le hx₀_mem.1 with hx₀_0 | hx₀_pos
  · have hxBar_0 : xBar = 0 := by
      have h0 : (Φ^[nBar]) (0, 0) = (0, 0) :=
        Function.iterate_fixed (hΦ.map_zero (by omega)) nBar
      rw [← hx₀_0, h0] at hx₀_img
      exact (congrArg Prod.fst hx₀_img).symm
    refine ⟨0, ⟨le_rfl, hδ_pos.le⟩, ?_, ?_⟩
    · rw [hxBar_0]; positivity
    · have hF0 : (seq nBar).2 0 = 0 := by
        have := (satisfiesCurveBounds_def N (N - 10) K (seq nBar).1 (seq nBar).2).mp hnBar_bnd
        have h0 := this.2.1 0 ⟨le_rfl, (hρ_pos.trans_le (by linarith)).le⟩
        rw [zero_pow (by omega : N ≠ 0)] at h0
        exact abs_nonpos_iff.mp h0
      rw [hxBar_0, hF0, hΦ.map_zero (by omega), sub_self, norm_zero]
      positivity
  have hball_ρ : ∀ t ∈ Icc 0 ρ, (t, (0 : ℝ)) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    intro t ht
    rw [Metric.mem_closedBall, show dist (t, (0 : ℝ)) (0, 0) = ‖(t, (0 : ℝ))‖ from
      dist_zero_right _, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_zero, abs_of_nonneg ht.1]
    exact ⟨by linarith [ht.2, hρδ, h20δ], by linarith⟩
  have hΦ_x_cont : ContinuousOn (fun t : ℝ ↦ (Φ (t, 0)).1) (Icc 0 x₀) := by
    have hcd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (Φ (t, 0)).1) (Icc 0 x₀) :=
      contDiff_fst.comp_contDiffOn (hΦ.contDiffOn.comp (contDiffOn_id.prodMk contDiffOn_const)
        fun t ht ↦ hsub (hball_ρ t ⟨ht.1, ht.2.trans hx₀_mem.2⟩))
    exact hcd.continuousOn
  have hΦ_x_0 : (Φ (0, 0)).1 = 0 := by rw [hΦ.map_zero (by omega)]
  have hΦ_x_x0 : x₀ ≤ (Φ (x₀, 0)).1 := by
    have hpx₀_U : (x₀, (0 : ℝ)) ∈ U := hsub (hball_ρ x₀ hx₀_mem)
    have hx₀_ball : (x₀, (0 : ℝ)) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ :=
      hball_ρ x₀ hx₀_mem
    obtain ⟨hX_eq, _⟩ := hEq (x₀, 0) hpx₀_U
    obtain ⟨hA_b, _⟩ := hBnd (x₀, 0) hx₀_ball
    dsimp only at hX_eq
    have hMx : M * x₀ ≤ 1 / 2 := by
      have : M * x₀ ≤ M * δ :=
        mul_le_mul_of_nonneg_left (hx₀_mem.2.trans (by linarith)) (by linarith)
      linarith
    have h3 : |x₀ ^ 3 * θA (x₀, 0)| ≤ x₀ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx₀_pos.le 3)]
      have : x₀ ^ 3 * |θA (x₀, 0)| ≤ x₀ ^ 3 * M :=
        mul_le_mul_of_nonneg_left hA_b (pow_nonneg hx₀_pos.le 3)
      calc x₀ ^ 3 * |θA (x₀, 0)| ≤ x₀ ^ 3 * M := this
        _ = (M * x₀) * x₀ ^ 2 := by ring
        _ ≤ (1 / 2) * x₀ ^ 2 := mul_le_mul_of_nonneg_right hMx (sq_nonneg x₀)
        _ ≤ x₀ ^ 2 := by linarith [sq_nonneg x₀]
    linarith [(abs_le.mp h3).1, sq_nonneg x₀]
  obtain ⟨xt0, hxt0_mem, hxt0_eq⟩ := intermediate_value_Icc hx₀_pos.le hΦ_x_cont
    ⟨by rw [hΦ_x_0]; exact hx₀_pos.le, hΦ_x_x0⟩
  dsimp only at hxt0_eq
  have hΦ_xt0_mem : (xt0, (0 : ℝ)) ∈ U :=
    hsub (hball_ρ xt0 ⟨hxt0_mem.1, hxt0_mem.2.trans hx₀_mem.2⟩)
  have hΦ_xt0_ball : (xt0, (0 : ℝ)) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ :=
    hball_ρ xt0 ⟨hxt0_mem.1, hxt0_mem.2.trans hx₀_mem.2⟩
  obtain ⟨_, hY_xt0⟩ := hEq (xt0, 0) hΦ_xt0_mem
  obtain ⟨_, _, _, _, hE_xt0⟩ := hBnd (xt0, 0) hΦ_xt0_ball
  dsimp only at hY_xt0
  set yt0 : ℝ := (Φ (xt0, 0)).2
  have hxt0_lt1 : xt0 < 1 := by linarith [hxt0_mem.2, hx₀_mem.2, hρ_100]
  have hyt0_bnd : |yt0| ≤ x₀ ^ N := by
    have hMx : M * xt0 ^ 100 ≤ 1 := by
      have hx100 : xt0 ^ 100 ≤ xt0 :=
        (pow_le_pow_of_le_one hxt0_mem.1 hxt0_lt1.le (by omega : 1 ≤ 100)).trans_eq (pow_one xt0)
      have hxt0_le_δ : xt0 ≤ δ := hxt0_mem.2.trans (hx₀_mem.2.trans (by linarith))
      have hMx1 : M * xt0 ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hxt0_le_δ (by linarith : 0 ≤ M)).trans hMδ
      calc M * xt0 ^ 100 ≤ M * xt0 := mul_le_mul_of_nonneg_left hx100 (by linarith)
        _ ≤ 1 := by linarith
    have hy1 : |yt0| = xt0 ^ (N + 100) * |θE (xt0, 0)| := by
      rw [hY_xt0]
      simp only [neg_zero, zero_mul, zero_add, abs_mul, abs_of_nonneg (pow_nonneg hxt0_mem.1 _)]
    rw [hy1, pow_add]
    calc xt0 ^ N * xt0 ^ 100 * |θE (xt0, 0)|
        ≤ xt0 ^ N * (M * xt0 ^ 100) := by
          have : xt0 ^ 100 * |θE (xt0, 0)| ≤ M * xt0 ^ 100 := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hE_xt0 (pow_nonneg hxt0_mem.1 _)
          calc xt0 ^ N * xt0 ^ 100 * |θE (xt0, 0)|
              = xt0 ^ N * (xt0 ^ 100 * |θE (xt0, 0)|) := by ring
            _ ≤ xt0 ^ N * (M * xt0 ^ 100) :=
                mul_le_mul_of_nonneg_left this (pow_nonneg hxt0_mem.1 N)
      _ ≤ xt0 ^ N * 1 := mul_le_mul_of_nonneg_left hMx (pow_nonneg hxt0_mem.1 N)
      _ = xt0 ^ N := mul_one _
      _ ≤ x₀ ^ N := pow_le_pow_left₀ hxt0_mem.1 hxt0_mem.2 N
  have hsh0 : shadowDist (x₀, (0 : ℝ)) (Φ (xt0, 0)) ≤ x₀ ^ (N - 11) := by
    rw [shadowDist_def, hxt0_eq, sub_self, abs_zero, zero_add, zero_sub, abs_neg]
    have hx₀3_pos : 0 < x₀ ^ 3 := pow_pos hx₀_pos 3
    have hx₀8_pos : 0 < x₀ ^ 8 := pow_pos hx₀_pos 8
    rw [div_le_iff₀ hx₀8_pos]
    have hmul := mul_le_mul_of_nonneg_left hyt0_bnd (inv_nonneg.mpr hx₀3_pos.le)
    have hpow_split : (x₀ ^ 3)⁻¹ * x₀ ^ N = x₀ ^ (N - 11) * x₀ ^ 8 := by
      have hN11 : N = 3 + ((N - 11) + 8) := by omega
      conv_lhs => rw [hN11, pow_add, pow_add]
      rw [← mul_assoc, inv_mul_cancel₀ hx₀3_pos.ne', one_mul]
    exact hmul.trans_eq hpow_split
  have hx₀_N11_le_ρ : x₀ ^ (N - 11) ≤ ρ ^ (N - 11) :=
    pow_le_pow_left₀ hx₀_pos.le hx₀_mem.2 (N - 11)
  have hρ_N11_le1 : ρ ^ (N - 11) ≤ 1 := pow_le_one₀ hρ_pos.le (by linarith)
  have hsh0_le1 : shadowDist (x₀, (0 : ℝ)) (Φ (xt0, 0)) ≤ 1 :=
    hsh0.trans (hx₀_N11_le_ρ.trans hρ_N11_le1)
  have horbit_le : ∀ k < nBar, (Φ^[k] (x₀, (0 : ℝ))).1 ≤ δ₀ := by
    intro k hk
    have hk_in : Φ^[k] (x₀, (0 : ℝ)) ∈ (Φ^[k]) '' graphOn (fun _ ↦ 0) ρ :=
      ⟨(x₀, 0), hx₀_gr, rfl⟩
    rw [himage_iter k (by omega), mem_graphOn_iff] at hk_in
    exact (hk_in.1.2.trans (hnBar_min k hk)).trans hδ_0
  obtain ⟨hx_nBar_pos, _, hsh_nBar⟩ := shadowing_iterate hsh nBar hx₀_pos
    (by simpa using pow_nonneg hx₀_pos.le N) hsh0_le1 horbit_le
  have hsh_final : shadowDist (Φ^[nBar] (x₀, (0 : ℝ))) (Φ^[nBar] (Φ (xt0, 0))) ≤ ρ ^ (N - 11) :=
    hsh_nBar.trans (hsh0.trans hx₀_N11_le_ρ)
  have hpt_xHat : Φ^[nBar] (xt0, (0 : ℝ)) ∈ graphOn (seq nBar).2 (seq nBar).1 := by
    rw [← himage_iter nBar le_rfl]
    exact ⟨(xt0, 0), mem_graphOn_iff.mpr ⟨⟨hxt0_mem.1, hxt0_mem.2.trans hx₀_mem.2⟩, rfl⟩, rfl⟩
  set xHat : ℝ := (Φ^[nBar] (xt0, (0 : ℝ))).1
  have hxHat_in : xHat ∈ Icc 0 (seq nBar).1 := (mem_graphOn_iff.mp hpt_xHat).1
  have hyHat_eq : (Φ^[nBar] (xt0, (0 : ℝ))).2 = (seq nBar).2 xHat :=
    (mem_graphOn_iff.mp hpt_xHat).2
  have hPhi_xHat : Φ^[nBar] (Φ (xt0, (0 : ℝ))) = Φ (xHat, (seq nBar).2 xHat) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      show Φ^[nBar] (xt0, (0 : ℝ)) = (xHat, (seq nBar).2 xHat) from Prod.ext rfl hyHat_eq]
  rw [hx₀_img, hPhi_xHat] at hsh_final
  have hxBar_pos : 0 < xBar := by
    rw [hx₀_img] at hx_nBar_pos
    exact hx_nBar_pos
  have hxBar_lt1 : xBar < 1 := by linarith [hxBar.2, hδ_100]
  have hdiff_bnds : |xBar - (Φ (xHat, (seq nBar).2 xHat)).1| ≤ ρ ^ (N - 11) ∧
      |(seq nBar).2 xBar - (Φ (xHat, (seq nBar).2 xHat)).2| ≤ ρ ^ (N - 11) := by
    rw [shadowDist_def, div_le_iff₀ (pow_pos hxBar_pos 8)] at hsh_final
    have hxBar8_le1 : xBar ^ 8 ≤ 1 := pow_le_one₀ hxBar_pos.le hxBar_lt1.le
    have hxBar11_le1 : xBar ^ 11 ≤ 1 := pow_le_one₀ hxBar_pos.le hxBar_lt1.le
    have hnn1 : 0 ≤ (xBar ^ 3)⁻¹ * |(seq nBar).2 xBar - (Φ (xHat, (seq nBar).2 xHat)).2| := by
      positivity
    have h1 : |xBar - (Φ (xHat, (seq nBar).2 xHat)).1| ≤ ρ ^ (N - 11) * xBar ^ 8 := by linarith
    have h2 : |(seq nBar).2 xBar - (Φ (xHat, (seq nBar).2 xHat)).2| ≤ ρ ^ (N - 11) * xBar ^ 11 := by
      have ha : (xBar ^ 3)⁻¹ * |(seq nBar).2 xBar - (Φ (xHat, (seq nBar).2 xHat)).2| ≤
          ρ ^ (N - 11) * xBar ^ 8 := by
        linarith [abs_nonneg (xBar - (Φ (xHat, (seq nBar).2 xHat)).1)]
      have hm := mul_le_mul_of_nonneg_left ha (pow_nonneg hxBar_pos.le 3)
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hxBar_pos 3).ne', one_mul] at hm
      calc |(seq nBar).2 xBar - (Φ (xHat, (seq nBar).2 xHat)).2|
          ≤ xBar ^ 3 * (ρ ^ (N - 11) * xBar ^ 8) := hm
        _ = ρ ^ (N - 11) * xBar ^ 11 := by rw [show xBar ^ 11 = xBar ^ 3 * xBar ^ 8 by ring]; ring
    exact ⟨h1.trans (mul_le_of_le_one_right (by positivity) hxBar8_le1),
      h2.trans (mul_le_of_le_one_right (by positivity) hxBar11_le1)⟩
  have hnorm_le : ‖(xBar, (seq nBar).2 xBar) - Φ (xHat, (seq nBar).2 xHat)‖ ≤
      C_fin * ρ ^ (N - 11) := by
    rw [Prod.norm_def, max_le_iff]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    have h1C : (1 : ℝ) ≤ C_fin := hCfin1
    exact ⟨hdiff_bnds.1.trans (le_mul_of_one_le_left (by positivity) h1C),
      hdiff_bnds.2.trans (le_mul_of_one_le_left (by positivity) h1C)⟩
  have hxHat_le_Φ : xHat ≤ (Φ (xHat, (seq nBar).2 xHat)).1 := by
    have hnBar_prev_le : (seq (nBar - 1)).1 ≤ δ := hnBar_min (nBar - 1) (by omega)
    have hnBar_hi : (seq nBar).1 ≤ (seq (nBar - 1)).1 + (seq (nBar - 1)).1 ^ 2 +
        C₅ * (seq (nBar - 1)).1 ^ 3 :=
      ((hseq_prop nBar).2 hnBar_min).2 hnBar_pos |>.2.1
    have hseq_nBar_le2δ : (seq nBar).1 ≤ 2 * δ := by
      have hprev_pos : 0 < (seq (nBar - 1)).1 := (hseq_prop _).1
      have hsq : (seq (nBar - 1)).1 ^ 2 ≤ δ / 4 := by
        have h1 : (seq (nBar - 1)).1 ≤ 1 / 4 := hnBar_prev_le.trans (by linarith)
        calc (seq (nBar - 1)).1 ^ 2 = (seq (nBar - 1)).1 * (seq (nBar - 1)).1 := by ring
          _ ≤ (1 / 4) * δ := mul_le_mul h1 hnBar_prev_le hprev_pos.le (by norm_num)
          _ = δ / 4 := by ring
      have hcube : C₅ * (seq (nBar - 1)).1 ^ 3 ≤ δ / 4 := by
        have h1 : (seq (nBar - 1)).1 ≤ 1 := hnBar_prev_le.trans (by linarith)
        have hC5p : C₅ * (seq (nBar - 1)).1 ≤ 1 / 4 :=
          (mul_le_mul_of_nonneg_left hnBar_prev_le (by linarith)).trans hC5δ
        calc C₅ * (seq (nBar - 1)).1 ^ 3
            = (C₅ * (seq (nBar - 1)).1) * (seq (nBar - 1)).1 * (seq (nBar - 1)).1 := by ring
          _ ≤ (1 / 4) * δ * 1 :=
              mul_le_mul (mul_le_mul hC5p hnBar_prev_le hprev_pos.le (by norm_num)) h1
                hprev_pos.le (by positivity)
          _ = δ / 4 := by ring
      linarith
    have hxHat_2δ : xHat ≤ 2 * δ := hxHat_in.2.trans hseq_nBar_le2δ
    have hyHat_bnd : |(seq nBar).2 xHat| ≤ xHat ^ N :=
      ((satisfiesCurveBounds_def N (N - 10) K (seq nBar).1 (seq nBar).2).mp hnBar_bnd).2.1
        xHat hxHat_in
    have hxHat_lt1 : xHat < 1 := by linarith
    have hp_ball : (xHat, (seq nBar).2 xHat) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
      rw [Metric.mem_closedBall, show dist (xHat, (seq nBar).2 xHat) (0, 0) =
        ‖(xHat, (seq nBar).2 xHat)‖ from dist_zero_right _, Prod.norm_def, max_le_iff,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hxHat_in.1]
      have hxN : xHat ^ N ≤ xHat :=
        (pow_le_pow_of_le_one hxHat_in.1 hxHat_lt1.le (by omega : 1 ≤ N)).trans_eq (pow_one xHat)
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hX_eq, _⟩ := hEq (xHat, (seq nBar).2 xHat) (hsub hp_ball)
    obtain ⟨hA_b, hB_b, _, _, _⟩ := hBnd (xHat, (seq nBar).2 xHat) hp_ball
    dsimp only at hX_eq
    have hxN3 : xHat ^ N ≤ xHat ^ 3 := pow_le_pow_of_le_one hxHat_in.1 hxHat_lt1.le (by omega)
    have hMx : M * xHat ≤ 1 / 2 := by
      have : M * xHat ≤ M * (2 * δ) := mul_le_mul_of_nonneg_left hxHat_2δ (by linarith)
      linarith
    have hrem : |xHat ^ 3 * θA (xHat, (seq nBar).2 xHat) +
        (seq nBar).2 xHat * θB (xHat, (seq nBar).2 xHat)| ≤ xHat ^ 2 := by
      have h1 : |xHat ^ 3 * θA (xHat, (seq nBar).2 xHat)| ≤ xHat ^ 2 / 2 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hxHat_in.1 3)]
        calc xHat ^ 3 * |θA (xHat, (seq nBar).2 xHat)|
            ≤ xHat ^ 3 * M := mul_le_mul_of_nonneg_left hA_b (pow_nonneg hxHat_in.1 3)
          _ = (M * xHat) * xHat ^ 2 := by ring
          _ ≤ (1 / 2) * xHat ^ 2 := mul_le_mul_of_nonneg_right hMx (sq_nonneg xHat)
          _ = xHat ^ 2 / 2 := by ring
      have h2 : |(seq nBar).2 xHat * θB (xHat, (seq nBar).2 xHat)| ≤ xHat ^ 2 / 2 := by
        rw [abs_mul]
        calc |(seq nBar).2 xHat| * |θB (xHat, (seq nBar).2 xHat)|
            ≤ xHat ^ 3 * M := mul_le_mul (hyHat_bnd.trans hxN3) hB_b (abs_nonneg _)
                (pow_nonneg hxHat_in.1 3)
          _ = (M * xHat) * xHat ^ 2 := by ring
          _ ≤ (1 / 2) * xHat ^ 2 := mul_le_mul_of_nonneg_right hMx (sq_nonneg xHat)
          _ = xHat ^ 2 / 2 := by ring
      exact (abs_add_le _ _).trans (by linarith)
    linarith [(abs_le.mp hrem).1, sq_nonneg xHat]
  have hxHat_le_xBar : xHat ≤ xBar + C_fin * ρ ^ (N - 11) := by
    have hdiff := (abs_sub_le_iff.mp hdiff_bnds.1).2
    have h1 : ρ ^ (N - 11) ≤ C_fin * ρ ^ (N - 11) :=
      le_mul_of_one_le_left (by positivity) hCfin1
    linarith
  have hxHat_le_δ : xHat ≤ δ := by
    have h1 : C_fin * ρ ^ (N - 11) ≤ C_fin * ρ :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one hρ_pos.le (by linarith) (by omega : 1 ≤ N - 11)).trans_eq
          (pow_one ρ)) (by linarith)
    linarith [hxBar.2]
  exact ⟨xHat, ⟨hxHat_in.1, hxHat_le_δ⟩, hxHat_le_xBar, hnorm_le⟩

/-! ### Section 2.5: Passing to the Limit via Arzelà–Ascoli (Assertions 7 and 8) -/

/-- Uniform Lipschitz bound on `Icc 0 δ` for a function `g` satisfying `ContDiffOn ℝ 1 g (Icc 0 δ)`
and `|derivWithin g (Icc 0 δ) x| ≤ L` on `Icc 0 δ`. -/
private lemma lipschitz_on_Icc_of_derivWithin_bound {δ L : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 δ))
    (hbnd : ∀ x ∈ Icc 0 δ, |derivWithin g (Icc 0 δ) x| ≤ L) :
    ∀ x ∈ Icc 0 δ, ∀ y ∈ Icc 0 δ, |g y - g x| ≤ L * |y - x| := by
  intro x hx y hy
  have hmvt := (convex_Icc (0 : ℝ) δ).norm_image_sub_le_of_norm_derivWithin_le
    (hg.differentiableOn (by simp))
    (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hbnd z hz) hx hy
  simpa only [Real.norm_eq_abs] using hmvt

/-- Given a sequence of `C^1` functions `u j` on `[0, δ]` (`0 < δ`) with uniform bounds
`|u j x| ≤ B₀` and `|(u j)' x| ≤ B₁` on `[0, δ]`, there exists a strictly monotone subsequence `φ`
and a continuous limit `v` such that `u (φ k) → v` uniformly on `[0, δ]`. -/
private lemma exists_subseq_tendstoUniformlyOn_Icc {δ B₀ B₁ : ℝ} (hδ : 0 < δ)
    (u : ℕ → ℝ → ℝ) (hu : ∀ j, ContDiffOn ℝ 1 (u j) (Icc 0 δ))
    (hb0 : ∀ j, ∀ x ∈ Icc 0 δ, |u j x| ≤ B₀)
    (hb1 : ∀ j, ∀ x ∈ Icc 0 δ, |derivWithin (u j) (Icc 0 δ) x| ≤ B₁) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ ∧ ContinuousOn v (Icc 0 δ) ∧
      TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (Icc 0 δ) := by
  let I : Type := Icc (0 : ℝ) δ
  let G : ℕ → C(I, ℝ) := fun j ↦
    ⟨fun x : I ↦ u j x.1,
      (hu j).continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.2)⟩
  have hLip : ∀ j (x y : I), dist (G j x) (G j y) ≤ B₁ * dist x y := by
    intro j x y
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact lipschitz_on_Icc_of_derivWithin_bound (hu j) (hb1 j) y.1 y.2 x.1 x.2
  have hGeq : Equicontinuous fun j ↦ ⇑(G j) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ B₁ * t) ?_ _ fun x y j ↦ ?_
    · simpa using (tendsto_const_nhds (x := B₁)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    · exact hLip j x y
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hGeq fun x ↦
      ⟨Icc (-B₀) B₀, isCompact_Icc, fun j ↦ abs_le.mp (hb0 j x.1 x.2)⟩).tendsto_subseq
      (fun j ↦ subset_closure (mem_range_self j))
  have hunif : TendstoUniformly (fun k (x : I) ↦ G (φ k) x) g atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  let v : ℝ → ℝ := fun t ↦ g ⟨max 0 (min t δ), le_max_left _ _,
    max_le hδ.le (min_le_right t δ)⟩
  have hv_eq : ∀ x : I, v x.1 = g x := by
    intro x
    dsimp only [v]
    congr 1
    ext
    simp [min_eq_left x.2.2, max_eq_right x.2.1]
  have hv_cont : ContinuousOn v (Icc 0 δ) := by
    have hmap : Continuous (fun t : ℝ ↦ (⟨max 0 (min t δ), le_max_left _ _,
        max_le hδ.le (min_le_right t δ)⟩ : I)) :=
      Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
    exact (g.continuous.comp hmap).continuousOn
  refine ⟨φ, v, hφ, hv_cont, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at hunif
  intro ε hε
  filter_upwards [hunif ε hε] with k hk x hx
  simpa [G, hv_eq ⟨x, hx⟩] using hk ⟨x, hx⟩

/-- Restricting `TendstoUniformlyOn` along a strictly monotone subsequence `ψ : ℕ → ℕ`. -/
private lemma tendstoUniformlyOn_subseq {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    {ψ : ℕ → ℕ} (hF : TendstoUniformlyOn F f atTop s) (hψ : StrictMono ψ) :
    TendstoUniformlyOn (fun k ↦ F (ψ k)) f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  exact hψ.tendsto_atTop.eventually (hF ε hε)

/-- Simultaneous `C^m([0, δ])` convergent subsequence extraction for a sequence of `C^{m + 1}`
functions `f j` on `[0, δ]` (`0 < δ`) with uniform bounds `|(d/dx)^r (f j) x| ≤ B r` for
`0 ≤ r ≤ m + 1`. -/
private lemma exists_subseq_contDiffOn_Icc_convergent {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (B : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (f j) (Icc 0 δ))
    (hbnd : ∀ j, ∀ r ≤ m + 1, ∀ x ∈ Icc 0 δ, |iteratedDerivWithin r (f j) (Icc 0 δ) x| ≤ B r) :
    ∃ (φ : ℕ → ℕ) (F : ℝ → ℝ),
      StrictMono φ ∧ ContDiffOn ℝ (m : ℕ∞) F (Icc 0 δ) ∧
      ∀ r ≤ m, TendstoUniformlyOn
        (fun k ↦ iteratedDerivWithin r (f (φ k)) (Icc 0 δ))
        (iteratedDerivWithin r F (Icc 0 δ)) atTop (Icc 0 δ) := by
  induction m generalizing f with
  | zero =>
    have hf1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 δ) := fun j ↦ by
      simpa using hf j
    have hb0 : ∀ j, ∀ x ∈ Icc 0 δ, |f j x| ≤ B 0 := fun j x hx ↦ by
      simpa [iteratedDerivWithin_zero] using hbnd j 0 (by omega) x hx
    have hb1 : ∀ j, ∀ x ∈ Icc 0 δ, |derivWithin (f j) (Icc 0 δ) x| ≤ B 1 := fun j x hx ↦ by
      simpa [iteratedDerivWithin_one] using hbnd j 1 (by omega) x hx
    obtain ⟨φ, F, hφ, hFc, hlim⟩ :=
      exists_subseq_tendstoUniformlyOn_Icc hδ f hf1 hb0 hb1
    refine ⟨φ, F, hφ, contDiffOn_zero.mpr hFc, fun r hr ↦ ?_⟩
    obtain rfl : r = 0 := Nat.le_zero.mp hr
    simpa [iteratedDerivWithin_zero] using hlim
  | succ m ih =>
    have hfm : ∀ j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (f j) (Icc 0 δ) := fun j ↦
      (hf j).of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2))
    have hbm : ∀ j, ∀ r ≤ m + 1, ∀ x ∈ Icc 0 δ,
        |iteratedDerivWithin r (f j) (Icc 0 δ) x| ≤ B r :=
      fun j r hr x hx ↦ hbnd j r (by omega) x hx
    obtain ⟨φ₁, F, hφ₁, hF_m, hlim_m⟩ := ih f hfm hbm
    let g : ℕ → ℝ → ℝ := fun k ↦ iteratedDerivWithin (m + 1) (f (φ₁ k)) (Icc 0 δ)
    have huniq := uniqueDiffOn_Icc hδ
    have hg_cd : ∀ k, ContDiffOn ℝ 1 (g k) (Icc 0 δ) := by
      intro k
      have h1 : ContDiffOn ℝ ((m + 1 + 1 : ℕ) : ℕ∞ω) (f (φ₁ k)) (Icc 0 δ) := hf (φ₁ k)
      exact ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin huniq).mp h1).2
    have hg_hb0 : ∀ k, ∀ x ∈ Icc 0 δ, |g k x| ≤ B (m + 1) :=
      fun k x hx ↦ hbnd (φ₁ k) (m + 1) (by omega) x hx
    have hg_hb1 : ∀ k, ∀ x ∈ Icc 0 δ, |derivWithin (g k) (Icc 0 δ) x| ≤ B (m + 2) := by
      intro k x hx
      simpa only [g, ← iteratedDerivWithin_succ] using hbnd (φ₁ k) (m + 2) le_rfl x hx
    obtain ⟨ψ, G, hψ, hGc, hGlim⟩ := exists_subseq_tendstoUniformlyOn_Icc hδ
      g hg_cd hg_hb0 hg_hb1
    have hderiv_Fm : ∀ x ∈ Ioo 0 δ,
        HasDerivAt (iteratedDerivWithin m F (Icc 0 δ)) (G x) x := by
      intro x hx
      refine hasDerivAt_of_tendstoUniformlyOn
        (f := fun k ↦ iteratedDerivWithin m (f (φ₁ (ψ k))) (Icc 0 δ))
        isOpen_Ioo (hGlim.mono Ioo_subset_Icc_self) ?_ ?_ hx
      · filter_upwards [] with k t ht
        have hd_m1 : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞) (f (φ₁ (ψ k))) (Icc 0 δ) := hf (φ₁ (ψ k))
        have hd := hd_m1.hasDerivAt_iteratedDerivWithin
          (by exact_mod_cast (by omega : m < m + 2)) (Icc_mem_nhds ht.1 ht.2)
        simpa only [g, iteratedDerivWithin_succ,
          derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] using hd
      · intro t ht
        exact (tendstoUniformlyOn_subseq (hlim_m m le_rfl) hψ).tendsto_at
          (Ioo_subset_Icc_self ht)
    let J : ℕ → ℝ → ℝ := fun r ↦
      if r ≤ m then iteratedDerivWithin r F (Icc 0 δ) else G
    have hF_m1 : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) F (Icc 0 δ) := by
      refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := m + 1) (J := J) ?_ ?_ ?_
      · intro t _
        simp [J, iteratedDerivWithin_zero]
      · intro r hr
        dsimp only [J]
        split_ifs with hrm
        · exact hF_m.continuousOn_iteratedDerivWithin (by exact_mod_cast hrm) huniq
        · exact hGc
      · intro r hr t ht
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrm
        · simp only [J, le_rfl, ↓reduceIte, show ¬ (r + 1 ≤ r) by omega]
          exact hderiv_Fm t ht
        · have h1 : r ≤ m := by omega
          have h2 : r + 1 ≤ m := by omega
          simp only [J, h1, h2, ↓reduceIte]
          exact hF_m.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hrm)
            (Icc_mem_nhds ht.1 ht.2)
    have hFm1_eq : EqOn (iteratedDerivWithin (m + 1) F (Icc 0 δ)) G (Icc 0 δ) := by
      have hid := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hδ (n := m + 1) (J := J)
        (f := F) (fun t _ ↦ by simp [J, iteratedDerivWithin_zero])
        (fun r _ ↦ by
          dsimp only [J]; split_ifs with hrm
          · exact hF_m.continuousOn_iteratedDerivWithin (by exact_mod_cast hrm) huniq
          · exact hGc)
        (fun r hr t ht ↦ by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrm
          · simp only [J, le_rfl, ↓reduceIte, show ¬ (r + 1 ≤ r) by omega]
            exact hderiv_Fm t ht
          · simp only [J, show r ≤ m by omega, show r + 1 ≤ m by omega, ↓reduceIte]
            exact hF_m.hasDerivAt_iteratedDerivWithin (by exact_mod_cast (by omega : r < m))
              (Icc_mem_nhds ht.1 ht.2))
        le_rfl
      intro t ht
      have := hid ht
      simpa only [J, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte] using this
    refine ⟨φ₁ ∘ ψ, F, hφ₁.comp hψ, hF_m1, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by simpa using hr)) with rfl | hrm
    · exact hGlim.congr_right fun t ht ↦ (hFm1_eq ht).symm
    · exact tendstoUniformlyOn_subseq (hlim_m r (by omega)) hψ

/-- **Assertion 7** (Section 2.5, ``): Let `N ≥ 100` and suppose `Φ` is in normal form
of order `N + 100` on `U` with `lam > 0`. Then there exist `K : ℕ → ℝ` (with `K 0 = 1` and
`K m ≥ 1`), `δ > 0`, and a function `F ∈ C^{N - 11}([0, δ])` such that:
- `|F x| ≤ x ^ N` for all `x ∈ [0, δ]`,
- `|iteratedDerivWithin m F (Icc 0 δ) x| ≤ K m * x ^ (N - m)` for `1 ≤ m ≤ N - 11`, `x ∈ [0, δ]`,
- for every `x̄ ∈ [0, δ / 2]`, there exists `x̂ ∈ [0, x̄]` with `(x̄, F x̄) = Φ (x̂, F x̂)`
  and `(x̂, F x̂) ∈ U`. -/
theorem assertion7 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsNormalForm Φ U lam (N + 100)) :
    ∃ (K : ℕ → ℝ) (δ : ℝ) (F : ℝ → ℝ),
      K 0 = 1 ∧ (∀ m, 1 ≤ m → m ≤ N - 11 → 1 ≤ K m) ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧
      Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ) ⊆ U ∧
      ContDiffOn ℝ ((N - 11 : ℕ) : ℕ∞) F (Icc 0 δ) ∧
      (∀ x ∈ Icc 0 δ, |F x| ≤ x ^ N) ∧
      (∀ m, 1 ≤ m → m ≤ N - 11 → ∀ x ∈ Icc 0 δ,
        |iteratedDerivWithin m F (Icc 0 δ) x| ≤ K m * x ^ (N - m)) ∧
      (∀ xBar ∈ Icc 0 (δ / 2), ∃ xHat ∈ Icc 0 xBar,
        (xHat, F xHat) ∈ U ∧ (xBar, F xBar) = Φ (xHat, F xHat)) := by
  obtain ⟨K, C, δ, hK0, hK1, _, hδ, hδ_100, hball, ρ₀, hρ₀, hA6⟩ := assertion6 hN hΦ
  let ρseq : ℕ → ℝ := fun j ↦ ρ₀ / ((j : ℝ) + 1)
  have hρseq_pos : ∀ j, 0 < ρseq j := fun j ↦ div_pos hρ₀ (by positivity)
  have hρseq_le : ∀ j, ρseq j ≤ ρ₀ := fun j ↦
    div_le_self hρ₀.le (by linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j])
  have hF_choice := fun j ↦ hA6 (ρseq j) (hρseq_pos j) (hρseq_le j)
  let Fseq : ℕ → ℝ → ℝ := fun j ↦ Classical.choose (hF_choice j)
  have hFseq_bnd : ∀ j, SatisfiesCurveBounds N (N - 10) K δ (Fseq j) :=
    fun j ↦ (Classical.choose_spec (hF_choice j)).1
  have hFseq_inv : ∀ j, ∀ xBar ∈ Icc 0 (δ / 2), ∃ xHat ∈ Icc 0 δ,
      xHat ≤ xBar + C * (ρseq j) ^ (N - 11) ∧
      ‖(xBar, Fseq j xBar) - Φ (xHat, Fseq j xHat)‖ ≤ C * (ρseq j) ^ (N - 11) :=
    fun j ↦ (Classical.choose_spec (hF_choice j)).2
  let K' : ℕ → ℝ := fun r ↦ if r = 0 then 1 else K r
  let B : ℕ → ℝ := fun r ↦ K' r * max 1 δ ^ N
  have hf_cd : ∀ j, ContDiffOn ℝ (((N - 11) + 1 : ℕ) : ℕ∞) (Fseq j) (Icc 0 δ) := fun j ↦
    ((satisfiesCurveBounds_def N (N - 10) K δ (Fseq j)).mp (hFseq_bnd j)).1.of_le (by simp)
  have hf_bnd : ∀ j, ∀ r ≤ (N - 11) + 1, ∀ x ∈ Icc 0 δ,
      |iteratedDerivWithin r (Fseq j) (Icc 0 δ) x| ≤ B r := by
    intro j r hr x hx
    have hun := (satisfiesCurveBounds_def N (N - 10) K δ (Fseq j)).mp (hFseq_bnd j)
    have hmax1 : 1 ≤ max 1 δ := le_max_left _ _
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [iteratedDerivWithin_zero]
      have hxN : x ^ N ≤ max 1 δ ^ N := pow_le_pow_left₀ hx.1 (hx.2.trans (le_max_right 1 δ)) N
      simpa [B, K'] using (hun.2.1 x hx).trans hxN
    · have h1 := hun.2.2 r hr1 (by omega) x hx
      have hpow : x ^ (N - r) ≤ max 1 δ ^ N := by
        have h1 : x ^ (N - r) ≤ max 1 δ ^ (N - r) :=
          pow_le_pow_left₀ hx.1 (hx.2.trans (le_max_right 1 δ)) (N - r)
        exact h1.trans (pow_le_pow_right₀ hmax1 (Nat.sub_le N r))
      have hKr_nn : 0 ≤ K r := by linarith [hK1 r hr1 (by omega)]
      calc |iteratedDerivWithin r (Fseq j) (Icc 0 δ) x| ≤ K r * x ^ (N - r) := h1
        _ ≤ K r * max 1 δ ^ N := mul_le_mul_of_nonneg_left hpow hKr_nn
        _ = B r := by simp [B, K', show r ≠ 0 by omega]
  obtain ⟨φ, F, hφ, hF_cd, hF_lim⟩ :=
    exists_subseq_contDiffOn_Icc_convergent hδ (N - 11) B Fseq hf_cd hf_bnd
  have hF_val : ∀ x ∈ Icc 0 δ, |F x| ≤ x ^ N := by
    intro x hx
    have hpt : Tendsto (fun k ↦ |Fseq (φ k) x|) atTop (𝓝 |F x|) := by
      have hlim0 := (hF_lim 0 (Nat.zero_le _)).tendsto_at hx
      simpa only [iteratedDerivWithin_zero] using hlim0.abs
    refine le_of_tendsto hpt (Eventually.of_forall fun k ↦ ?_)
    exact ((satisfiesCurveBounds_def N (N - 10) K δ (Fseq (φ k))).mp (hFseq_bnd (φ k))).2.1 x hx
  have hF_der : ∀ m, 1 ≤ m → m ≤ N - 11 → ∀ x ∈ Icc 0 δ,
      |iteratedDerivWithin m F (Icc 0 δ) x| ≤ K m * x ^ (N - m) := by
    intro m hm1 hmm x hx
    have hpt : Tendsto (fun k ↦ |iteratedDerivWithin m (Fseq (φ k)) (Icc 0 δ) x|) atTop
        (𝓝 |iteratedDerivWithin m F (Icc 0 δ) x|) :=
      ((hF_lim m hmm).tendsto_at hx).abs
    refine le_of_tendsto hpt (Eventually.of_forall fun k ↦ ?_)
    exact ((satisfiesCurveBounds_def N (N - 10) K δ (Fseq (φ k))).mp
      (hFseq_bnd (φ k))).2.2 m hm1 (by omega) x hx
  have hF_inv : ∀ xBar ∈ Icc 0 (δ / 2), ∃ xHat ∈ Icc 0 xBar,
      (xHat, F xHat) ∈ U ∧ (xBar, F xBar) = Φ (xHat, F xHat) := by
    intro xBar hxBar
    let xHat_seq : ℕ → ℝ := fun k ↦ Classical.choose (hFseq_inv (φ k) xBar hxBar)
    have hxHat_mem : ∀ k, xHat_seq k ∈ Icc 0 δ :=
      fun k ↦ (Classical.choose_spec (hFseq_inv (φ k) xBar hxBar)).1
    have hxHat_ub : ∀ k, xHat_seq k ≤ xBar + C * (ρseq (φ k)) ^ (N - 11) :=
      fun k ↦ (Classical.choose_spec (hFseq_inv (φ k) xBar hxBar)).2.1
    have hxHat_err : ∀ k, ‖(xBar, Fseq (φ k) xBar) - Φ (xHat_seq k, Fseq (φ k) (xHat_seq k))‖ ≤
        C * (ρseq (φ k)) ^ (N - 11) :=
      fun k ↦ (Classical.choose_spec (hFseq_inv (φ k) xBar hxBar)).2.2
    obtain ⟨xHat, hxHat_cc, ψ, hψ, hxHat_lim⟩ := isCompact_Icc.tendsto_subseq hxHat_mem
    have hρ_tend : Tendsto (fun i ↦ C * (ρseq (φ (ψ i))) ^ (N - 11)) atTop (𝓝 0) := by
      have hρ_base : Tendsto (fun n : ℕ ↦ ρ₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := ρ₀)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hρ_sub : Tendsto (fun i ↦ ρseq (φ (ψ i))) atTop (𝓝 0) :=
        hρ_base.comp (hφ.comp hψ).tendsto_atTop
      have hpow : Tendsto (fun i ↦ (ρseq (φ (ψ i))) ^ (N - 11)) atTop (𝓝 (0 ^ (N - 11))) :=
        hρ_sub.pow (N - 11)
      rw [zero_pow (by omega : N - 11 ≠ 0)] at hpow
      simpa using tendsto_const_nhds.mul hpow
    have hxHat_le_xBar : xHat ≤ xBar := by
      have hlim_rhs : Tendsto (fun i ↦ xBar + C * (ρseq (φ (ψ i))) ^ (N - 11)) atTop (𝓝 xBar) := by
        simpa using tendsto_const_nhds.add hρ_tend
      exact le_of_tendsto_of_tendsto hxHat_lim hlim_rhs
        (Eventually.of_forall fun i ↦ hxHat_ub (ψ i))
    have hxHat_mem' : xHat ∈ Icc 0 xBar := ⟨hxHat_cc.1, hxHat_le_xBar⟩
    have hpt_ball : (xHat, F xHat) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ) := by
      rw [Metric.mem_closedBall, show dist (xHat, F xHat) (0, 0) = ‖(xHat, F xHat)‖ from
        dist_zero_right _, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hxHat_cc.1]
      have hxHat_val := hF_val xHat hxHat_cc
      have hxHat_lt1 : xHat < 1 := by linarith [hxHat_cc.2, hδ_100]
      have hpow : xHat ^ N ≤ xHat :=
        (pow_le_pow_of_le_one hxHat_cc.1 hxHat_lt1.le (by omega : 1 ≤ N)).trans_eq (pow_one xHat)
      exact ⟨by linarith [hxHat_cc.2], by linarith [hxHat_cc.2]⟩
    have hxHat_U : (xHat, F xHat) ∈ U := hball hpt_ball
    have hpair_lim : Tendsto (fun i ↦ (xHat_seq (ψ i), Fseq (φ (ψ i)) (xHat_seq (ψ i))))
        atTop (𝓝 (xHat, F xHat)) := by
      refine hxHat_lim.prodMk_nhds ?_
      have hunif0 : TendstoUniformlyOn (fun k ↦ Fseq (φ k)) F atTop (Icc 0 δ) := by
        simpa only [iteratedDerivWithin_zero] using hF_lim 0 (Nat.zero_le _)
      have hunif0_sub : TendstoUniformlyOn (fun i ↦ Fseq (φ (ψ i))) F atTop (Icc 0 δ) :=
        tendstoUniformlyOn_subseq (F := fun k ↦ Fseq (φ k)) hunif0 hψ
      have hsub_tend : Tendsto (fun i ↦ Fseq (φ (ψ i)) (xHat_seq (ψ i)) - F (xHat_seq (ψ i)))
          atTop (𝓝 0) := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif0_sub
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hunif0_sub ε hε] with i hi
        have h1 := hi (xHat_seq (ψ i)) (hxHat_mem (ψ i))
        rw [Real.dist_eq, abs_sub_comm] at h1
        rw [dist_zero_right, Real.norm_eq_abs]
        exact h1
      have hF_tend : Tendsto (fun i ↦ F (xHat_seq (ψ i))) atTop (𝓝 (F xHat)) := by
        have hcont_at : ContinuousWithinAt F (Icc 0 δ) xHat := hF_cd.continuousOn xHat hxHat_cc
        exact hcont_at.tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hxHat_lim, Eventually.of_forall fun i ↦ hxHat_mem (ψ i)⟩)
      simpa using hsub_tend.add hF_tend
    have hΦ_lim : Tendsto (fun i ↦ Φ (xHat_seq (ψ i), Fseq (φ (ψ i)) (xHat_seq (ψ i))))
        atTop (𝓝 (Φ (xHat, F xHat))) :=
      (hΦ.contDiffOn.continuousOn.continuousAt
        ((isNormalForm_def Φ U lam (N + 100)).mp hΦ |>.1.mem_nhds hxHat_U)).tendsto.comp
        hpair_lim
    have hlhs_lim : Tendsto (fun i ↦ (xBar, Fseq (φ (ψ i)) xBar)) atTop (𝓝 (xBar, F xBar)) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      have hlim0 : Tendsto (fun k ↦ Fseq (φ k) xBar) atTop (𝓝 (F xBar)) := by
        simpa only [iteratedDerivWithin_zero] using
          (hF_lim 0 (Nat.zero_le _)).tendsto_at ⟨hxBar.1, hxBar.2.trans (by linarith)⟩
      exact hlim0.comp hψ.tendsto_atTop
    have hdiff_lim : Tendsto
        (fun i ↦ (xBar, Fseq (φ (ψ i)) xBar) -
          Φ (xHat_seq (ψ i), Fseq (φ (ψ i)) (xHat_seq (ψ i))))
        atTop (𝓝 ((xBar, F xBar) - Φ (xHat, F xHat))) :=
      hlhs_lim.sub hΦ_lim
    have hnorm_zero : ‖(xBar, F xBar) - Φ (xHat, F xHat)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hdiff_lim.norm hρ_tend
        (Eventually.of_forall fun i ↦ hxHat_err (ψ i))
    have heq : (xBar, F xBar) = Φ (xHat, F xHat) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
    exact ⟨xHat, hxHat_mem', hxHat_U, heq⟩
  refine ⟨K, δ, F, hK0, fun m hm1 hmm ↦ hK1 m hm1 (by omega), hδ, hδ_100, hball, hF_cd,
    hF_val, hF_der, hF_inv⟩

/-- **Assertion 8** (Section 2.5, ``): Let `Φ` be a degenerate hyperbolic map of the
form (2) (`IsDegenerateHyperbolic Φ U μ lam`) and let `N ≥ 100`. Then there exist positive
constants `δ_N, C_N` and a function `F_N ∈ C^N([0, δ_N])` (together with a smooth function `q` on
`ℝ` representing the normal-form shear `P(x) = x ^ 3 * q(x)`) such that:
- `|F_N x| ≤ C_N * x ^ 3` for all `x ∈ [0, δ_N]`,
- for every `x̄ ∈ [0, δ_N]`, there exists `x̂ ∈ [0, x̄]` with `(x̂, F_N x̂) ∈ U` and
  `(x̄, F_N x̄) = Φ (x̂, F_N x̂)`,
- moreover, `F̃(x) = F_N(x) + x ^ 3 * q(x)` satisfies `|F̃^{(m)}(x)| ≤ K_m * x ^ (N + 11 - m)` on
  `[0, δ_N]` (`0 ≤ m ≤ N`) for constants `K_m ≥ 1`. -/
theorem assertion8 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {μ lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsDegenerateHyperbolic Φ U μ lam) :
    ∃ (δ_N C_N : ℝ) (F_N F_norm : ℝ → ℝ) (q : ℝ → ℝ),
      0 < δ_N ∧ 0 < C_N ∧ ContDiff ℝ ∞ q ∧
      ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N) ∧
      ContDiffOn ℝ (N : ℕ∞) F_norm (Icc 0 δ_N) ∧
      (∀ x ∈ Icc 0 δ_N, F_N x = F_norm x - x ^ 3 * q x) ∧
      (∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3) ∧
      (∃ K : ℕ → ℝ,
        K 0 = 1 ∧ (∀ m, 1 ≤ m → m ≤ N → 1 ≤ K m) ∧
        (∀ x ∈ Icc 0 δ_N, |F_norm x| ≤ x ^ (N + 11)) ∧
        (∀ m, 1 ≤ m → m ≤ N → ∀ x ∈ Icc 0 δ_N,
          |iteratedDerivWithin m F_norm (Icc 0 δ_N) x| ≤ K m * x ^ (N + 11 - m))) ∧
      (∀ xBar ∈ Icc 0 δ_N, ∃ xHat ∈ Icc 0 xBar,
        (xHat, F_N xHat) ∈ U ∧ (xBar, F_N xBar) = Φ (xHat, F_N xHat)) := by
  let N' : ℕ := N + 11
  have hN' : 100 ≤ N' := by omega
  obtain ⟨q, r, hq_cd, hr_pos, hmaps, hnf⟩ :=
    exists_poly_conjugacy_normalForm hΦ (N' + 100) (by omega)
  obtain ⟨K, δ, F_norm, hK0, hK1, hδ_pos, hδ_100, _, hF_cd, hF_val, hF_der, hF_inv⟩ :=
    assertion7 hN' hnf
  let δ_N : ℝ := min (δ / 2) (r / 2)
  have hδN_pos : 0 < δ_N := lt_min (by positivity) (by positivity)
  have hδN_le_half : δ_N ≤ δ / 2 := min_le_left _ _
  have hδN_le_δ : δ_N ≤ δ := by linarith
  have hsub_δ : Icc 0 δ_N ⊆ Icc 0 δ := Icc_subset_Icc_right hδN_le_δ
  have hq_cont : ContinuousOn (fun x ↦ |q x|) (Icc 0 δ_N) := hq_cd.continuous.continuousOn.abs
  obtain ⟨x_max, _, hq_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hδN_pos.le⟩ hq_cont
  let Mq : ℝ := |q x_max|
  let C_N : ℝ := 1 + Mq
  have hCN_pos : 0 < C_N := by dsimp only [C_N, Mq]; positivity
  let F_N : ℝ → ℝ := fun x ↦ F_norm x - x ^ 3 * q x
  have hN_le : ((N : ℕ∞) : ℕ∞ω) ≤ (((N' - 11 : ℕ) : ℕ∞) : ℕ∞ω) := by
    exact_mod_cast (by omega : N ≤ N' - 11)
  have hF_norm_cd : ContDiffOn ℝ (N : ℕ∞) F_norm (Icc 0 δ_N) :=
    (hF_cd.of_le hN_le).mono hsub_δ
  have hFN_cd : ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N) :=
    hF_norm_cd.sub (((contDiff_id.pow 3).mul hq_cd).contDiffOn.of_le (by simp))
  have hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3 := by
    intro x hx
    have hx_δ : x ∈ Icc 0 δ := hsub_δ hx
    have hx_lt1 : x < 1 := by linarith [hx_δ.2, hδ_100]
    have hFn := hF_val x hx_δ
    have hxN3 : x ^ N' ≤ x ^ 3 := pow_le_pow_of_le_one hx.1 hx_lt1.le (by omega)
    have hqx : |q x| ≤ Mq := hq_max hx
    calc |F_N x| = |F_norm x - x ^ 3 * q x| := rfl
      _ ≤ |F_norm x| + |x ^ 3 * q x| := abs_sub _ _
      _ = |F_norm x| + x ^ 3 * |q x| := by rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 3)]
      _ ≤ x ^ N' + x ^ 3 * Mq := add_le_add hFn (mul_le_mul_of_nonneg_left hqx (pow_nonneg hx.1 3))
      _ ≤ x ^ 3 + Mq * x ^ 3 := by linarith
      _ = C_N * x ^ 3 := by dsimp only [C_N]; ring
  have hF_norm_der' : ∀ m, 1 ≤ m → m ≤ N → ∀ x ∈ Icc 0 δ_N,
      |iteratedDerivWithin m F_norm (Icc 0 δ_N) x| ≤ K m * x ^ (N + 11 - m) := by
    intro m hm1 hmN x hx
    have hx_δ : x ∈ Icc 0 δ := hsub_δ hx
    have heq : iteratedDerivWithin m F_norm (Icc 0 δ_N) x =
        iteratedDerivWithin m F_norm (Icc 0 δ) x := by
      have huniqN := uniqueDiffOn_Icc hδN_pos
      have huniqδ := uniqueDiffOn_Icc hδ_pos
      have hmN_le : ((m : ℕ) : ℕ∞ω) ≤ ((N : ℕ∞) : ℕ∞ω) := by exact_mod_cast hmN
      have h1 : ContinuousOn (iteratedDerivWithin m F_norm (Icc 0 δ_N)) (Icc 0 δ_N) :=
        hF_norm_cd.continuousOn_iteratedDerivWithin hmN_le huniqN
      have h2 : ContinuousOn (iteratedDerivWithin m F_norm (Icc 0 δ)) (Icc 0 δ_N) :=
        ((hF_cd.of_le hN_le).continuousOn_iteratedDerivWithin hmN_le huniqδ).mono hsub_δ
      have hopen : EqOn (iteratedDerivWithin m F_norm (Icc 0 δ_N))
          (iteratedDerivWithin m F_norm (Icc 0 δ)) (Ioo 0 δ_N) := fun t ht ↦ by
        have htδ : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans_le hδN_le_δ⟩
        have ha : iteratedDerivWithin m F_norm (Icc 0 δ_N) t = iteratedDeriv m F_norm t := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
            iteratedFDerivWithin_eq_iteratedFDeriv huniqN
              ((hF_norm_cd.contDiffAt (Icc_mem_nhds ht.1 ht.2)).of_le hmN_le)
              (Ioo_subset_Icc_self ht)]
        have hb : iteratedDerivWithin m F_norm (Icc 0 δ) t = iteratedDeriv m F_norm t := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
            iteratedFDerivWithin_eq_iteratedFDeriv huniqδ
              (((hF_cd.of_le hN_le).contDiffAt (Icc_mem_nhds htδ.1 htδ.2)).of_le hmN_le)
              (Ioo_subset_Icc_self htδ)]
        rw [ha, hb]
      exact hopen.of_subset_closure h1 h2 Ioo_subset_Icc_self
        (by rw [closure_Ioo hδN_pos.ne]) hx
    rw [heq]
    have hmm' : m ≤ N' - 11 := by omega
    simpa [N'] using hF_der m hm1 hmm' x hx_δ
  have hFN_inv : ∀ xBar ∈ Icc 0 δ_N, ∃ xHat ∈ Icc 0 xBar,
      (xHat, F_N xHat) ∈ U ∧ (xBar, F_N xBar) = Φ (xHat, F_N xHat) := by
    intro xBar hxBar
    obtain ⟨xHat, hxHat_in, hxHat_ball, hxBar_eq⟩ :=
      hF_inv xBar ⟨hxBar.1, hxBar.2.trans hδN_le_half⟩
    have hpt_U : (xHat, F_N xHat) ∈ U := by
      have h1 : (xHat, F_N xHat) = polyShearInv (fun t ↦ t ^ 3 * q t) (xHat, F_norm xHat) := by
        simp [F_N, polyShearInv_def]
      rw [h1]
      exact hmaps hxHat_ball
    have hconj : Φ (xHat, F_N xHat) = (xBar, F_N xBar) := by
      have h1 : (xBar, F_N xBar) = polyShearInv (fun t ↦ t ^ 3 * q t) (xBar, F_norm xBar) := by
        simp [F_N, polyShearInv_def]
      have h2 : (xHat, F_N xHat) = polyShearInv (fun t ↦ t ^ 3 * q t) (xHat, F_norm xHat) := by
        simp [F_N, polyShearInv_def]
      rw [h1, hxBar_eq, shearConj_def, ← h2, polyShearInv_polyShear]
    exact ⟨xHat, hxHat_in, hpt_U, hconj.symm⟩
  refine ⟨δ_N, C_N, F_N, F_norm, q, hδN_pos, hCN_pos, hq_cd, hFN_cd, hF_norm_cd,
    fun x _ ↦ rfl, hFN_tang,
    ⟨K, hK0, fun m hm1 hmN ↦ hK1 m hm1 (by omega),
      fun x hx ↦ by simpa [N'] using hF_val x (hsub_δ hx), hF_norm_der'⟩,
    hFN_inv⟩

end Papers.arxiv_2108_04887

end

