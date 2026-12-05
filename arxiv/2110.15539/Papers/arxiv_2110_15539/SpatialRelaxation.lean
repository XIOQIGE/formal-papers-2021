module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.Defs
public import «Papers».arxiv_2110_15539.Distances
public import «Papers».arxiv_2110_15539.SpatialPotential

import Mathlib.Basic.Real.Basic
import «Papers».arxiv_2110_15539.DistanceBounds
import «Papers».arxiv_2110_15539.DistanceLowerBounds
import «Papers».arxiv_2110_15539.EpidemicRelaxation

/-!
# Section 6: Spatial Configuration Relaxation Theorem

Formalizes Theorem 6.1 (`SIR.tex` lines 1195–1252) of Ha, Park, and Yang
(`arXiv:2110.15539v1`): combining the uniform relative-distance lower and upper bounds of
Theorem 5.1, exponential total-infection decay from Theorem 4.1 (Eq. (4.3))
or Corollary 4.1 (Eq. (4.4)), and the perturbed analytic gradient-flow convergence criterion
(`proposition_6_1` / `spatial_relaxation_of_bounds_and_exp_decay_equilibrium`), every global
classical SIR-flock solution converges spatially `x_i(t) → x_i^∞` as `t → +∞` to an equilibrium
configuration of `asympPosDeriv`.

## Main declarations

- `Papers.arxiv_2110_15539.theorem_6_1_relaxed`: spatial relaxation under the relaxed recovery
  threshold Eq. (4.4) (`corollary_4_1`).
- `Papers.arxiv_2110_15539.theorem_6_1`: Theorem 6.1 under Eq. (4.3).
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators

/-- **Theorem 6.1, relaxed Eq. (4.4) version (`SIR.tex` lines 1195–1252)**:
along any global classical solution `(W, x)` of Eq. (1.6) with `0 < P.κ₂` and the relaxed
recovery threshold Eq. (4.4) `∀ i, (P.κ₁ / P.L ^ P.γ) * ∑_{j ≠ i} (W₀ j).S < P.b i`, the
spatial positions converge `x_i(t) → x_i^∞` as `t → +∞` to an equilibrium of `asympPosDeriv`. This
omits the superfluous `(κ₃ M_r / (κ₂ ε_a))^(β - α) < Λ` assumption via
`theorem_5_1_upper_of_kappa2_pos`. -/
theorem theorem_6_1_relaxed {N d : ℕ} {P : FlockInteraction N} (hκ₂ : 0 < P.κ₂)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    (hb : ∀ i : Fin N, (P.κ₁ / P.L ^ P.γ) * (∑ j ∈ Finset.univ.erase i, (W₀ j).S) < P.b i) :
    ∃ x_inf : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ i, Tendsto (fun t ↦ x t i) atTop (𝓝 (x_inf i))) ∧
      (∀ i, asympPosDeriv P x_inf i = 0) := by
  have hx₀ : 0 < minDist x₀ := (minDist_pos_iff P.hN).mpr (by
    rw [← hSol.x_zero]; exact hSol.noncollisional le_rfl)
  obtain ⟨δ₁, hδ₁, hmin⟩ := theorem_5_1_lower hx₀ hSol
  obtain ⟨δ_inf, hδ_inf, hmax⟩ := theorem_5_1_upper_of_kappa2_pos hκ₂ hSol
  let lam' := Finset.univ.inf' P.univ_nonempty
    (fun i ↦ P.b i - (P.κ₁ / P.L ^ P.γ) * ∑ j ∈ Finset.univ.erase i, (W₀ j).S)
  obtain ⟨hlam'_pos, hI_decay⟩ := corollary_4_1 hSol hb
  let C : ℝ := max (∑ i : Fin N, (W₀ i).I) 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hI_bd : ∀ t ≥ 0, (∑ i : Fin N, (W t i).I) ≤ C * Real.exp (-lam' * t) := fun t ht ↦
    (hI_decay t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  obtain ⟨x_inf, hlim, heq, _, _⟩ := spatial_relaxation_of_bounds_and_exp_decay_equilibrium P hSol
    hδ₁ hmin hδ_inf hmax hC_pos hlam'_pos hI_bd
  exact ⟨x_inf, hlim, heq⟩

/-- **Theorem 6.1 (`SIR.tex` lines 1195–1252)**: along any global classical solution
`(W, x)` of Eq. (1.6) satisfying `0 < P.κ₂` and the recovery threshold Eq. (4.3)
(`∀ i, P.κ₁ * (N - 1) / P.L ^ P.γ < P.b i`, used at `SIR.tex` line 1225), there exists an
asymptotic equilibrium configuration `x_inf` such that `x_i(t) → x_i^∞` as `t → +∞` for every `i`
(omitting the superfluous `Λ` lower bound; see `README.md#formalization-notes` for `0 < κ₂` and
Eq. (4.3)). -/
theorem theorem_6_1 {N d : ℕ} {P : FlockInteraction N} (hκ₂ : 0 < P.κ₂)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    (hb : ∀ i : Fin N, P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ < P.b i) :
    ∃ x_inf : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ i, Tendsto (fun t ↦ x t i) atTop (𝓝 (x_inf i))) ∧
      (∀ i, asympPosDeriv P x_inf i = 0) := by
  exact theorem_6_1_relaxed hκ₂ hSol ((remark_4_1 P hSol.init_mem_simplex).2.2 hb).2

end Papers.arxiv_2110_15539
