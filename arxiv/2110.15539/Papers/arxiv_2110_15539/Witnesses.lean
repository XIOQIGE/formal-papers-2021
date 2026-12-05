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

public import «Papers».arxiv_2110_15539.DistanceBounds
public import «Papers».arxiv_2110_15539.HomogeneousReduction
public import «Papers».arxiv_2110_15539.SpatialRelaxation
public import «Papers».arxiv_2110_15539.Swarmalator
public import «Papers».arxiv_2110_15539.TwoParticle
public import «Papers».arxiv_2110_15539.WellPosedness

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Provides explicit, unconditional, non-degenerate witness theorems on concrete multi-particle
planar (`d = 2`) configurations confirming that all standing and theorem-local hypotheses of the
main theorems in `Papers.arxiv_2110_15539` are simultaneously inhabited without vacuity:

- `nonvacuity_sir_flock_relaxation`: `N = 3, d = 2` SIR-flock system with positive coupling
  strengths `κ₁, κ₂, κ₃ > 0`, active initial infections `∑ i, (W₀ i).I = 3 / 4 > 0`, nontrivial
  symptom expression vector `s`, and a global classical solution satisfying `theorem_2_2`,
  `lemma_4_1`, `theorem_4_1`, `corollary_4_1`, `theorem_5_1`, `theorem_6_1`, and
  `eventually_not_isConfirmedPatient`.
- `nonvacuity_two_particle_explicit_decay`: `N = 2, d = 2` non-equilibrium SIR-flock system with
  `(W₀ 0).I + (W₀ 1).I = 1 / 2 > 0`, `R₀ ≡ 0`, and `2 κ₁ / (r_∞ + L)^γ < b`, witnessing
  `theorem_6_1_two_particle`, `theorem_6_2_two_particle_decay`,
  `theorem_6_2_two_particle_decay_explicit_A`, `remark_6_1_case_a`, and
  `remark_6_1_total_infection`.
- `nonvacuity_swarmalator_synchronization`: `N = 2, d = 2` Kuramoto-cosine swarmalator (`J = 1 / 2`)
  with nonzero zero-mean natural velocities `w`, nontrivial initial phases `0 < phaseDiam Θ₀ < π`,
  and both `(ℱ1)` and repaired `(ℱ2)` instances witnessing `proposition_2_2`, `proposition_2_3`,
  and `theorem_2_1`.
- `nonvacuity_homogeneous_reduction`: `N = 2, d = 2` homogeneous-reduction instance (`γ = 0`)
  jointly witnessing `proposition_2_1` and `proposition_3_2_reduction`.
-/

public section

namespace Papers.arxiv_2110_15539

open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

private noncomputable def planePt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma planePt_sub_norm_sq (a₁ b₁ a₂ b₂ : ℝ) :
    ‖planePt a₁ b₁ - planePt a₂ b₂‖ ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [planePt]

private lemma planePt_ne_of_sq_pos {a₁ b₁ a₂ b₂ : ℝ} (h : 0 < (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) :
    planePt a₁ b₁ ≠ planePt a₂ b₂ := by
  intro heq
  have h0 : ‖planePt a₁ b₁ - planePt a₂ b₂‖ ^ 2 = 0 := by
    rw [heq, sub_self, norm_zero, sq, mul_zero]
  rw [planePt_sub_norm_sq] at h0
  linarith

/-- Unconditional non-degenerate joint witness for `theorem_2_2`, `lemma_4_1`, `theorem_4_1`,
`corollary_4_1`, `theorem_5_1`, `theorem_6_1`, and `eventually_not_isConfirmedPatient` on a
3-particle planar (`N = 3, d = 2`) SIR-flock with active infection and nontrivial symptoms. -/
theorem nonvacuity_sir_flock_relaxation :
    ∃ (P : FlockInteraction 3) (W₀ : Fin 3 → SIRCompartment)
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (s : Fin 3 → ℝ) (c : ℝ),
      0 < P.κ₁ ∧ 0 < P.κ₂ ∧ 0 < P.κ₃ ∧ (∀ i, W₀ i ∈ epidemicSimplex) ∧
      0 < ∑ i : Fin 3, (W₀ i).I ∧ 0 < minDist x₀ ∧
      IsSymptomVector s ∧ 0 < c ∧ IsConfirmedPatient s c W₀ 0 ∧ ¬ IsConfirmedPatient s c W₀ 1 ∧
      ∃ W x, IsSIRFlockSolution P W₀ x₀ W x ∧
        (∀ t ≥ 0, ∀ i, W t i ∈ epidemicSimplex) ∧
        (∀ t ≥ 0, ∑ i : Fin 3, x t i = ∑ i : Fin 3, x₀ i) ∧
        (∃ δ₁ > 0, ∃ δ_inf > 0,
          (∀ t ≥ 0, δ₁ ≤ minDist (x t)) ∧ (∀ t ≥ 0, maxDist (x t) ≤ δ_inf)) ∧
        (∃ S_inf R_inf : Fin 3 → ℝ,
          (∀ i, (S_inf i, (0 : ℝ), R_inf i) ∈ epidemicSimplex) ∧
          (∀ i, Tendsto (fun t ↦ W t i) atTop (𝓝 (S_inf i, 0, R_inf i)))) ∧
        (∃ lam > 0, ∀ t ≥ 0, |(1 / (3 : ℝ)) * ∑ i : Fin 3, (W t i).I| ≤ Real.exp (-lam * t)) ∧
        (∃ x_inf : Fin 3 → EuclideanSpace ℝ (Fin 2),
          (∀ i, Tendsto (fun t ↦ x t i) atTop (𝓝 (x_inf i))) ∧
          (∀ i, asympPosDeriv P x_inf i = 0)) ∧
        (∀ i, ∀ᶠ t in atTop, ¬ IsConfirmedPatient s c (W t) i) := by
  let P : FlockInteraction 3 :=
    { hN := by decide, α := 1, β := 2, hα := le_rfl, hαβ := one_lt_two,
      L := 3, hL := by norm_num, γ := 3, hγ := by norm_num,
      ε_a := 1 / 5, hε_a := by norm_num, ε_r := 1 / 5, hε_r := by norm_num,
      κ₁ := 1, hκ₁ := zero_le_one, κ₂ := 1, hκ₂ := zero_le_one, κ₃ := 5, hκ₃ := by norm_num,
      b := fun _ ↦ 1, hb := fun _ ↦ one_pos }
  let W₀ : Fin 3 → SIRCompartment := ![(1 / 2, 1 / 2, 0), (3 / 4, 1 / 4, 0), (1, 0, 0)]
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![planePt 0 0, planePt 1 0, planePt 0 1]
  let s : Fin 3 → ℝ := ![1, 1 / 2, 0]
  let c : ℝ := 1 / 3
  have hW₀ : ∀ i, W₀ i ∈ epidemicSimplex := fun i ↦ by
    fin_cases i <;> rw [mem_epidemicSimplex_iff] <;> norm_num [W₀]
  have hx₀_nc : IsNoncollisional x₀ := isNoncollisional_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (dsimp [x₀]; apply planePt_ne_of_sq_pos; norm_num)
  have hx₀_pos : 0 < minDist x₀ := (minDist_pos_iff P.hN).mpr hx₀_nc
  have hs : IsSymptomVector s := isSymptomVector_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num [s]
  have hconf0 : IsConfirmedPatient s c W₀ 0 := by norm_num [isConfirmedPatient_iff, s, c, W₀]
  have hnconf1 : ¬ IsConfirmedPatient s c W₀ 1 := by norm_num [isConfirmedPatient_iff, s, c, W₀]
  have hI_sum : 0 < ∑ i : Fin 3, (W₀ i).I := by
    simp only [Fin.sum_univ_three, W₀]; norm_num
  have hκ₁ : 0 < P.κ₁ := one_pos
  have hκ₂ : 0 < P.κ₂ := one_pos
  have hκ₃ : 0 < P.κ₃ := by dsimp [P]; norm_num
  have hb_new1 : ∀ i : Fin 3, P.κ₁ * ((3 : ℝ) - 1) / P.L ^ P.γ < P.b i := fun i ↦ by
    fin_cases i <;> norm_num [P]
  obtain ⟨W, x, hSol, _⟩ := theorem_2_2 P hκ₃ hW₀ hx₀_pos
  have hL41 := lemma_4_1 hSol
  have hT41 := theorem_4_1 hSol
  obtain ⟨δ₁, hδ₁, hmin⟩ := (theorem_5_1 hSol).1 hx₀_pos
  obtain ⟨δ_inf, hδ_inf, hmax⟩ := theorem_5_1_upper_of_kappa2_pos hκ₂ hSol
  obtain ⟨hlam_pos, hexp, _⟩ := hT41.2 hb_new1
  obtain ⟨x_inf, hx_lim, hasymp⟩ := theorem_6_1 hκ₂ hSol hb_new1
  obtain ⟨S_inf, R_inf, hSR_mem, hW_lim⟩ := hT41.1.2.2.2
  have hev_nc : ∀ i, ∀ᶠ t in atTop, ¬ IsConfirmedPatient s c (W t) i := fun i ↦
    eventually_not_isConfirmedPatient hs (by norm_num [c])
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (mem_epidemicSimplex_iff.mp (hL41.1 t ht i)).2.2.1⟩)
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (hW_lim i))
  exact ⟨P, W₀, x₀, s, c, hκ₁, hκ₂, hκ₃, hW₀, hI_sum, hx₀_pos, hs, by norm_num [c],
    hconf0, hnconf1, W, x, hSol, hL41.1, hL41.2.2,
    ⟨δ₁, hδ₁, δ_inf, hδ_inf, hmin, hmax⟩, ⟨S_inf, R_inf, hSR_mem, hW_lim⟩,
    ⟨_, hlam_pos, hexp⟩, ⟨x_inf, hx_lim, hasymp⟩, hev_nc⟩

/-- Unconditional non-degenerate joint witness for `theorem_6_1_two_particle`,
`theorem_6_2_two_particle_decay_explicit_A`, `remark_6_1_case_a`, and
`remark_6_1_total_infection` on a non-equilibrium `N = 2, d = 2` SIR-flock with active initial
infection `(W₀ 0).I + (W₀ 1).I = 1 / 2 > 0`. -/
theorem nonvacuity_two_particle_explicit_decay :
    ∃ (P : FlockInteraction 2) (W₀ : Fin 2 → SIRCompartment)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      0 < P.κ₁ ∧ 0 < P.κ₂ ∧ 0 < P.κ₃ ∧ (∀ i, P.b i = b) ∧
      (∀ i, W₀ i ∈ epidemicSimplex) ∧ (∀ i, (W₀ i).R = 0) ∧
      0 < (W₀ 0).I + (W₀ 1).I ∧ 0 < minDist x₀ ∧
      ‖x₀ 0 - x₀ 1‖ ≠ twoParticleEqDist P ∧
      2 * P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ < b ∧
      ∃ W x, IsSIRFlockSolution P W₀ x₀ W x ∧
        Tendsto (fun t ↦ ‖x t 0 - x t 1‖) atTop (𝓝 (twoParticleEqDist P)) ∧
        (∃ ε_star > (0 : ℝ), ∃ t_eps > (0 : ℝ), ∃ t₀ ≥ t_eps,
          let A := Real.exp t_eps * ∫ τ in (0 : ℝ)..t_eps, ((W τ 0).I + (W τ 1).I)
          0 < A ∧ ∀ t > t₀, |(W t 0).I + (W t 1).I| < A * Real.exp (-(b / 2) * t)) ∧
        IntegrableOn (fun τ ↦ (W τ 0).I) (Ioi 0) volume ∧
        IntegrableOn (fun τ ↦ (W τ 1).I) (Ioi 0) volume := by
  let P : FlockInteraction 2 :=
    { hN := le_rfl, α := 1, β := 2, hα := le_rfl, hαβ := one_lt_two,
      L := 3, hL := by norm_num, γ := 3, hγ := by norm_num,
      ε_a := 1 / 5, hε_a := by norm_num, ε_r := 1 / 5, hε_r := by norm_num,
      κ₁ := 1, hκ₁ := zero_le_one, κ₂ := 1, hκ₂ := zero_le_one, κ₃ := 5, hκ₃ := by norm_num,
      b := fun _ ↦ 1, hb := fun _ ↦ one_pos }
  let W₀ : Fin 2 → SIRCompartment := ![(1 / 2, 1 / 2, 0), (1, 0, 0)]
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planePt 0 0, planePt 1 0]
  have hW₀ : ∀ i, W₀ i ∈ epidemicSimplex := fun i ↦ by
    fin_cases i <;> rw [mem_epidemicSimplex_iff] <;> norm_num [W₀]
  have hx₀_nc : IsNoncollisional x₀ := isNoncollisional_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (dsimp [x₀]; apply planePt_ne_of_sq_pos; norm_num)
  have hx₀_pos : 0 < minDist x₀ := (minDist_pos_iff P.hN).mpr hx₀_nc
  have hI_pos : 0 < (W₀ 0).I + (W₀ 1).I := by norm_num [W₀]
  have hκ₁ : 0 < P.κ₁ := one_pos
  have hκ₂ : 0 < P.κ₂ := one_pos
  have hκ₃ : 0 < P.κ₃ := by dsimp [P]; norm_num
  have hr_inf_eq : twoParticleEqDist P = 5 / 6 := by
    rw [twoParticleEqDist_def]
    have h1 : P.κ₃ * P.ε_r / (P.κ₂ * (1 + P.ε_a)) = (5 / 6 : ℝ) := by norm_num [P]
    have h2 : (1 : ℝ) / (P.β - P.α) = 1 := by norm_num [P]
    rw [h1, h2, Real.rpow_one]
  have hdist01 : ‖x₀ 0 - x₀ 1‖ = 1 := by
    have hsq : ‖x₀ 0 - x₀ 1‖ ^ 2 = 1 := by simpa [x₀] using planePt_sub_norm_sq 0 0 1 0
    nlinarith [norm_nonneg (x₀ 0 - x₀ 1)]
  have hneq_eq : ‖x₀ 0 - x₀ 1‖ ≠ twoParticleEqDist P := by rw [hdist01, hr_inf_eq]; norm_num
  have hb_eq : ∀ i : Fin 2, P.b i = 1 := fun _ ↦ rfl
  have hR₀ : ∀ i : Fin 2, (W₀ i).R = 0 := fun i ↦ by fin_cases i <;> rfl
  have hb_thresh : 2 * P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ < 1 := by
    rw [hr_inf_eq]; norm_num [P]
  obtain ⟨W, x, hSol, _⟩ := theorem_2_2 P hκ₃ hW₀ hx₀_pos
  have h2p := theorem_6_1_two_particle hSol hκ₂ hκ₃
  have hdec := theorem_6_2_two_particle_decay_explicit_A hSol hκ₂ hκ₃ hb_eq hb_thresh hI_pos
  have hrem := remark_6_1_total_infection hSol hκ₁ hκ₂ hκ₃ hb_eq hR₀
  exact ⟨P, W₀, x₀, 1, hκ₁, hκ₂, hκ₃, hb_eq, hW₀, hR₀, hI_pos, hx₀_pos, hneq_eq, hb_thresh,
    W, x, hSol, h2p.2.1, hdec, hrem.1, hrem.2.1⟩

/-- Unconditional non-degenerate joint witnesses for `proposition_2_2`, `proposition_2_3`, and
`theorem_2_1` on `N = 2, d = 2` Kuramoto-cosine swarmalators (`J = 1 / 2 ≠ 0`) under both `(ℱ1)`
(`α = 1`) and repaired `(ℱ2)` (`α = 2`). -/
theorem nonvacuity_swarmalator_synchronization :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ν : Fin 2 → ℝ)
      (X₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Θ₀ : Fin 2 → ℝ),
      let S1 := kuramotoSwarmalatorCoupling (le_rfl : 2 ≤ 2) 1 2 1 1 (1 / 2)
        le_rfl one_lt_two (by norm_num) w ν
      let S2 := kuramotoSwarmalatorCoupling (le_rfl : 2 ≤ 2) 2 3 1 1 (1 / 2)
        one_le_two (by norm_num) (by norm_num) w ν
      w 0 ≠ 0 ∧ (∑ i : Fin 2, w i = 0) ∧ 0 < minDist X₀ ∧
      0 < phaseDiam Θ₀ ∧ phaseDiam Θ₀ < Real.pi ∧
      (∃ X Θ, IsSwarmalatorSolution S1 X₀ Θ₀ X Θ ∧
        (∃ δ_inf > 0, ∀ t ≥ 0, maxDist (X t) ≤ δ_inf) ∧
        (∃ X_inf, Tendsto X atTop (𝓝 X_inf))) ∧
      (∃ X Θ, IsSwarmalatorSolution S2 X₀ Θ₀ X Θ ∧
        (∃ δ_inf > 0, ∀ t ≥ 0, maxDist (X t) ≤ δ_inf) ∧
        (∃ X_inf, Tendsto X atTop (𝓝 X_inf))) := by
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planePt (1 / 64) 0, planePt (-1 / 64) 0]
  let ν : Fin 2 → ℝ := fun _ ↦ 0
  let S1 := kuramotoSwarmalatorCoupling (le_rfl : 2 ≤ 2) 1 2 1 1 (1 / 2)
    le_rfl one_lt_two (by norm_num) w ν
  let S2 := kuramotoSwarmalatorCoupling (le_rfl : 2 ≤ 2) 2 3 1 1 (1 / 2)
    one_le_two (by norm_num) (by norm_num) w ν
  let X₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planePt 0 0, planePt 1 0]
  let Θ₀ : Fin 2 → ℝ := ![0, 1]
  have hw0 : w 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [w, planePt] at h0
  have hw_sum : ∑ i : Fin 2, w i = 0 := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_two, w, planePt]; norm_num
  have hX₀_nc : IsNoncollisional X₀ := isNoncollisional_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (dsimp [X₀]; apply planePt_ne_of_sq_pos; norm_num)
  have hX₀_pos : 0 < minDist X₀ := (minDist_pos_iff (le_rfl : 2 ≤ 2)).mpr hX₀_nc
  have hΘ₀_eq : phaseDiam Θ₀ = 1 := by
    refine le_antisymm ?_ ?_
    · have hne : (Finset.univ : Finset (Fin 2 × Fin 2)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
      simp only [phaseDiam_def, hne, ↓reduceDIte, Finset.sup'_le_iff]
      intro ⟨a, b⟩ _; fin_cases a <;> fin_cases b <;> norm_num [Θ₀]
    · simpa [Θ₀] using abs_sub_le_phaseDiam Θ₀ 1 0
  have hΘ₀_pos : 0 < phaseDiam Θ₀ := hΘ₀_eq ▸ one_pos
  have hΘ₀_lt : phaseDiam Θ₀ < Real.pi := hΘ₀_eq ▸ by linarith [Real.two_le_pi]
  have hw_dist : ‖w 0 - w 1‖ = 1 / 32 := by
    have hsq : ‖w 0 - w 1‖ ^ 2 = (1 / 32 : ℝ) ^ 2 := by
      rw [show w 0 - w 1 = planePt (1 / 64) 0 - planePt (-1 / 64) 0 from rfl, planePt_sub_norm_sq]
      norm_num
    nlinarith [norm_nonneg (w 0 - w 1)]
  have hvel1 : S1.velDiam = 1 / 32 := by
    refine le_antisymm ?_ ?_
    · rw [SwarmalatorCoupling.velDiam_def, maxDist_eq_sup' S1.hN, Finset.sup'_le_iff]
      intro ⟨a, b⟩ hab
      have hlt : a < b := mem_upperPairs.mp hab
      fin_cases a <;> fin_cases b <;> dsimp only
      · exact absurd hlt (by decide)
      · dsimp [S1]; rw [kuramotoSwarmalatorCoupling_w, hw_dist]
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
    · dsimp [S1]; rw [SwarmalatorCoupling.velDiam_def, kuramotoSwarmalatorCoupling_w, ← hw_dist]
      exact norm_le_maxDist w 0 1
  have hF1 : S1.α = 1 ∧ S1.velDiam < S1.gamma1 := by
    refine ⟨kuramotoSwarmalatorCoupling_α _ _ _ _ _ _ _ _ _ _ _, ?_⟩
    have hg1 : S1.gamma1 = 1 / 2 := by
      rw [SwarmalatorCoupling.gamma1_def]
      dsimp [S1]; rw [kuramotoSwarmalatorCoupling_ma _ _ _ _ _ _ _ _ _ _ _]; norm_num
    linarith
  have hX₀_max : maxDist X₀ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxDist_eq_sup' (le_rfl : 2 ≤ 2), Finset.sup'_le_iff]
      intro ⟨a, b⟩ hab
      have hlt : a < b := mem_upperPairs.mp hab
      fin_cases a <;> fin_cases b
      · exact absurd hlt (by decide)
      · have hsq : ‖X₀ 0 - X₀ 1‖ ^ 2 = 1 := by
          rw [show X₀ 0 - X₀ 1 = planePt 0 0 - planePt 1 0 from rfl, planePt_sub_norm_sq]
          norm_num
        change ‖X₀ 0 - X₀ 1‖ ≤ 1
        nlinarith [norm_nonneg (X₀ 0 - X₀ 1)]
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
    · have hsq : ‖X₀ 0 - X₀ 1‖ ^ 2 = 1 := by
        rw [show X₀ 0 - X₀ 1 = planePt 0 0 - planePt 1 0 from rfl, planePt_sub_norm_sq]
        norm_num
      have h1 : ‖X₀ 0 - X₀ 1‖ = 1 := by nlinarith [norm_nonneg (X₀ 0 - X₀ 1)]
      exact h1 ▸ norm_le_maxDist X₀ 0 1
  have hvel2 : S2.velDiam = 1 / 32 := by
    refine le_antisymm ?_ ?_
    · rw [SwarmalatorCoupling.velDiam_def, maxDist_eq_sup' S2.hN, Finset.sup'_le_iff]
      intro ⟨a, b⟩ hab
      have hlt : a < b := mem_upperPairs.mp hab
      fin_cases a <;> fin_cases b <;> dsimp only
      · exact absurd hlt (by decide)
      · dsimp [S2]; rw [kuramotoSwarmalatorCoupling_w, hw_dist]
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
    · dsimp [S2]; rw [SwarmalatorCoupling.velDiam_def, kuramotoSwarmalatorCoupling_w, ← hw_dist]
      exact norm_le_maxDist w 0 1
  have hRate2 : S2.diamRate 4 ≤ 0 := by
    rw [SwarmalatorCoupling.diamRate_def S2 4, hvel2]
    have hg1 : S2.gamma1 = 1 / 2 := by
      rw [SwarmalatorCoupling.gamma1_def]
      dsimp [S2]; rw [kuramotoSwarmalatorCoupling_ma _ _ _ _ _ _ _ _ _ _ _]; norm_num
    have hg2 : S2.gamma2 = 1 := by
      rw [SwarmalatorCoupling.gamma2_def]
      dsimp [S2]; rw [kuramotoSwarmalatorCoupling_Mr _ _ _ _ _ _ _ _ _ _ _]; norm_num
    have ha : S2.α = 2 := kuramotoSwarmalatorCoupling_α _ _ _ _ _ _ _ _ _ _ _
    have hb : S2.β = 3 := kuramotoSwarmalatorCoupling_β _ _ _ _ _ _ _ _ _ _ _
    rw [hg1, hg2, ha, hb,
      show (1 - (2 : ℝ)) = -((1 : ℕ) : ℝ) by norm_num,
      show (1 - (3 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hJ_lt : |(1 / 2 : ℝ)| < 1 := by norm_num
  obtain ⟨X1, Θ1, hSol1, _⟩ := proposition_2_2 S1 hX₀_pos Θ₀
  obtain ⟨X2, Θ2, hSol2, _⟩ := proposition_2_2 S2 hX₀_pos Θ₀
  have hF2 : 1 < S2.α ∧ ((2 : ℕ) = 2 ∨
      ∀ t ≥ (0 : ℝ), (S2.Mr / S2.ma) ^ (1 / (S2.β - S2.α)) ≤ minDist (X2 t)) ∧
      ∃ R > 0, maxDist X₀ ≤ R ∧ S2.diamRate R ≤ 0 := by
    rw [kuramotoSwarmalatorCoupling_α]
    exact ⟨one_lt_two, Or.inl rfl, 4, by norm_num, hX₀_max ▸ by norm_num, hRate2⟩
  have hfreq1 : S1.freqDiam = 0 := by
    rw [SwarmalatorCoupling.freqDiam_def, phaseDiam_eq_zero_iff]
    intro i j; dsimp [S1]; rw [kuramotoSwarmalatorCoupling_ν]
  have hfreq2 : S2.freqDiam = 0 := by
    rw [SwarmalatorCoupling.freqDiam_def, phaseDiam_eq_zero_iff]
    intro i j; dsimp [S2]; rw [kuramotoSwarmalatorCoupling_ν]
  have hP23_1 := proposition_2_3 hSol1 (Or.inl hF1)
  have hT21_1 := theorem_2_1 (le_rfl : 2 ≤ 2) 1 2 1 1 (1 / 2) le_rfl one_lt_two hJ_lt
    w ν hw_sum one_pos hSol1 hfreq1 hΘ₀_lt (Or.inl hF1)
  have hP23_2 := proposition_2_3 hSol2 (Or.inr hF2)
  have hT21_2 := theorem_2_1 (le_rfl : 2 ≤ 2) 2 3 1 1 (1 / 2) one_le_two (by norm_num)
    hJ_lt w ν hw_sum one_pos hSol2 hfreq2 hΘ₀_lt (Or.inr hF2)
  exact ⟨w, ν, X₀, Θ₀, hw0, hw_sum, hX₀_pos, hΘ₀_pos, hΘ₀_lt,
    ⟨X1, Θ1, hSol1, hP23_1, hT21_1⟩, ⟨X2, Θ2, hSol2, hP23_2, hT21_2⟩⟩

private noncomputable def sirVec (U : SIRCompartment) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![U.S, U.I, U.R]

private noncomputable def vecSir (v : EuclideanSpace ℝ (Fin 3)) : SIRCompartment :=
  (v.ofLp 0, v.ofLp 1, v.ofLp 2)

private noncomputable def clampUnit (r : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ)

private noncomputable def unitSIRField (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := clampUnit (u.ofLp 0)
  let i := clampUnit (u.ofLp 1)
  WithLp.toLp 2 ![-s * i, s * i - i, i]

private lemma exists_unit_classic_sir :
    ∃ Wsingle : ℝ → SIRCompartment,
      IsClassicSIRSolution 1 1 (1 / 2, 1 / 2, 0) Wsingle := by
  let W₀ : SIRCompartment := (1 / 2, 1 / 2, 0)
  have hW₀ : W₀ ∈ epidemicSimplex := by rw [mem_epidemicSimplex_iff]; norm_num [W₀]
  have hclamp_lip : LipschitzWith 1 clampUnit :=
    LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one
  have hclamp_bnd : ∀ r : ℝ, clampUnit r ∈ Icc (0 : ℝ) 1 :=
    fun r ↦ (Set.projIcc 0 1 zero_le_one r).2
  have hlip : ∀ t ∈ Ici (0 : ℝ), ∀ u v : EuclideanSpace ℝ (Fin 3),
      ‖unitSIRField u - unitSIRField v‖ ≤ 9 * ‖u - v‖ := fun _ _ u v ↦ by
    have hd0 : |clampUnit (u.ofLp 0) - clampUnit (v.ofLp 0)| ≤ ‖u - v‖ := by
      have h1 := hclamp_lip.dist_le_mul (u.ofLp 0) (v.ofLp 0)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
      exact h1.trans (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 0)
    have hd1 : |clampUnit (u.ofLp 1) - clampUnit (v.ofLp 1)| ≤ ‖u - v‖ := by
      have h1 := hclamp_lip.dist_le_mul (u.ofLp 1) (v.ofLp 1)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
      exact h1.trans (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 1)
    have hu0 : |clampUnit (u.ofLp 0)| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hclamp_bnd (u.ofLp 0)).1], (hclamp_bnd (u.ofLp 0)).2⟩
    have hv1 : |clampUnit (v.ofLp 1)| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hclamp_bnd (v.ofLp 1)).1], (hclamp_bnd (v.ofLp 1)).2⟩
    have hprod : |clampUnit (u.ofLp 0) * clampUnit (u.ofLp 1) -
        clampUnit (v.ofLp 0) * clampUnit (v.ofLp 1)| ≤ 2 * ‖u - v‖ := by
      rw [show clampUnit (u.ofLp 0) * clampUnit (u.ofLp 1) -
          clampUnit (v.ofLp 0) * clampUnit (v.ofLp 1) =
          (clampUnit (u.ofLp 0) - clampUnit (v.ofLp 0)) * clampUnit (v.ofLp 1) +
            clampUnit (u.ofLp 0) * (clampUnit (u.ofLp 1) - clampUnit (v.ofLp 1)) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      calc _ ≤ ‖u - v‖ * 1 + 1 * ‖u - v‖ :=
            add_le_add (mul_le_mul hd0 hv1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hu0 hd1 (abs_nonneg _) zero_le_one)
        _ = 2 * ‖u - v‖ := by ring
    let d := unitSIRField u - unitSIRField v
    have hvec : ‖d‖ ≤ ∑ k : Fin 3, ‖d.ofLp k‖ := by
      rw [EuclideanSpace.norm_eq]
      exact (Real.sqrt_le_sqrt
        (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    have hc0 : ‖d.ofLp 0‖ ≤ 3 * ‖u - v‖ := by
      rw [Real.norm_eq_abs]; dsimp [d, unitSIRField]
      rw [show -clampUnit (u.ofLp 0) * clampUnit (u.ofLp 1) -
          -clampUnit (v.ofLp 0) * clampUnit (v.ofLp 1) =
          -(clampUnit (u.ofLp 0) * clampUnit (u.ofLp 1) -
            clampUnit (v.ofLp 0) * clampUnit (v.ofLp 1)) by ring, abs_neg]
      linarith [norm_nonneg (u - v)]
    have hc1 : ‖d.ofLp 1‖ ≤ 3 * ‖u - v‖ := by
      rw [Real.norm_eq_abs]; dsimp [d, unitSIRField]
      rw [show clampUnit (u.ofLp 0) * clampUnit (u.ofLp 1) - clampUnit (u.ofLp 1) -
          (clampUnit (v.ofLp 0) * clampUnit (v.ofLp 1) - clampUnit (v.ofLp 1)) =
          (clampUnit (u.ofLp 0) * clampUnit (u.ofLp 1) -
            clampUnit (v.ofLp 0) * clampUnit (v.ofLp 1)) -
            (clampUnit (u.ofLp 1) - clampUnit (v.ofLp 1)) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hc2 : ‖d.ofLp 2‖ ≤ 3 * ‖u - v‖ := by
      rw [Real.norm_eq_abs]; dsimp [d, unitSIRField]; linarith [norm_nonneg (u - v)]
    refine hvec.trans ?_
    simp only [Fin.sum_univ_three]; linarith
  obtain ⟨V, hV⟩ := ODE.existsUnique_isGlobalODESolutionIci (L := fun _ ↦ 9)
    (f := fun _ ↦ unitSIRField) continuousOn_const (fun _ ↦ continuousOn_const) hlip (sirVec W₀)
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] SIRCompartment :=
    { toFun := vecSir, invFun := sirVec, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun v ↦ by ext k; fin_cases k <;> rfl,
      right_inv := fun ⟨_, _, _⟩ ↦ rfl,
      continuous_toFun :=
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk
          (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).prodMk
            ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _))),
      continuous_invFun :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp <|
          continuous_pi fun k ↦ by
            fin_cases k
            · exact continuous_fst
            · exact continuous_fst.comp continuous_snd
            · exact continuous_snd.comp continuous_snd }
  let w : ℝ → SIRCompartment := fun t ↦ e (V t)
  have hw0 : w 0 = W₀ := by change e (V 0) = W₀; rw [hV.1.apply_zero]; rfl
  have hw_cont : ContinuousOn w (Ici 0) := e.continuous.comp_continuousOn hV.1.continuousOn
  have he_apply : ∀ u : EuclideanSpace ℝ (Fin 3),
      e (unitSIRField u) =
        (-(clampUnit (u.ofLp 0) * clampUnit (u.ofLp 1)),
          clampUnit (u.ofLp 0) * clampUnit (u.ofLp 1) - clampUnit (u.ofLp 1),
          clampUnit (u.ofLp 1)) := fun u ↦ by
    change vecSir (unitSIRField u) = _
    dsimp [vecSir, unitSIRField]
    rw [neg_mul]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w
      (-(clampUnit (w t).S * clampUnit (w t).I),
        clampUnit (w t).S * clampUnit (w t).I - clampUnit (w t).I, clampUnit (w t).I) (Ici 0) t :=
    fun t ht ↦ by
      have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        (hV.1.hasDerivWithinAt ht)
      change HasDerivWithinAt (fun s ↦ e (V s)) (e (unitSIRField (V t))) (Ici 0) t at hd
      rw [he_apply] at hd
      exact hd
  have hsum : ∀ t ≥ (0 : ℝ), (w t).S + (w t).I + (w t).R = 1 := fun t ht ↦ by
    have hd : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ (w u).S + (w u).I + (w u).R) 0 (Ici 0) s := fun s hs ↦ by
      have hds := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
        (hderiv s hs)
      have hdi := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)
      have hdr := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)
      refine ((hds.add hdi).add hdr).congr_deriv ?_
      change -(clampUnit (w s).S * clampUnit (w s).I) +
          (clampUnit (w s).S * clampUnit (w s).I - clampUnit (w s).I) + clampUnit (w s).I = 0
      ring
    have hdiff : DifferentiableOn ℝ (fun u ↦ (w u).S + (w u).I + (w u).R) (Ici 0) :=
      fun s hs ↦ (hd s hs).differentiableWithinAt
    have hfd : ∀ s ∈ Ici (0 : ℝ),
        fderivWithin ℝ (fun u ↦ (w u).S + (w u).I + (w u).R) (Ici 0) s = 0 := fun s hs ↦ by
      rw [ContinuousLinearMap.ext_iff]
      intro v
      rw [(hd s hs).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Ici (0 : ℝ)) s hs),
        ContinuousLinearMap.toSpanSingleton_apply, smul_zero, zero_apply]
    rw [(convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hdiff hfd ht le_rfl, hw0]
    norm_num [W₀]
  have hnn_aux : ∀ (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Ici 0)) (hf0 : 0 ≤ f 0)
      (hf_z : ∀ s > (0 : ℝ), f s < 0 → HasDerivAt f 0 s), ∀ t ≥ (0 : ℝ), 0 ≤ f t := by
    intro f hf_cont hf0 hf_z t ht
    by_contra! hneg
    let A := {s ∈ Icc (0 : ℝ) t | 0 ≤ f s}
    have hAne : A.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hf0⟩
    have hAbdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
    let t_star := sSup A
    have ht_star_mem : t_star ∈ Icc 0 t :=
      ⟨le_csSup hAbdd ⟨⟨le_rfl, ht⟩, hf0⟩, csSup_le hAne fun _ hs ↦ hs.1.2⟩
    have hft_star : 0 ≤ f t_star := by
      by_contra! hlt
      obtain ⟨δ, _, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_cont t_star ht_star_mem.1) (-(f t_star) / 2)
          (by linarith)
      obtain ⟨s, ⟨hs_icc, hfs_nn⟩, hs_gt⟩ :=
        exists_lt_of_lt_csSup hAne (show t_star - δ < t_star by linarith)
      have hdist : dist s t_star < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [le_csSup hAbdd ⟨hs_icc, hfs_nn⟩]⟩
      linarith [abs_lt.mp (Real.dist_eq _ _ ▸ hball hs_icc.1 hdist)]
    have ht_star_lt : t_star < t := lt_of_le_of_ne ht_star_mem.2 fun heq ↦ by
      rw [heq] at hft_star; linarith
    have hneg_on : ∀ s ∈ Ioo t_star t, f s < 0 := fun s hs ↦ by
      by_contra! hnn
      linarith [le_csSup hAbdd ⟨⟨ht_star_mem.1.trans hs.1.le, hs.2.le⟩, hnn⟩, hs.1]
    have hft_star_eq : f t_star = 0 := by
      refine le_antisymm ?_ hft_star
      by_contra! hpos_f
      obtain ⟨δ, _, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_cont t_star ht_star_mem.1) (f t_star / 2)
          (by linarith)
      let s₁ := min (t_star + δ / 2) ((t_star + t) / 2)
      have hs₁_mem : s₁ ∈ Ioo t_star t := ⟨lt_min (by linarith) (by linarith),
        (min_le_right _ _).trans_lt (by linarith)⟩
      have hs₁_dist : dist s₁ t_star < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs₁_mem.1.le)]
        exact (sub_le_sub_right (min_le_left _ _) _).trans_lt (by linarith)
      linarith [abs_lt.mp (Real.dist_eq _ _ ▸ hball (ht_star_mem.1.trans hs₁_mem.1.le) hs₁_dist),
        hneg_on s₁ hs₁_mem]
    have hconst_oo : ∀ x y, x ∈ Ioo t_star t → y ∈ Ioo t_star t → f x = f y := fun x y hx hy ↦ by
      refine (convex_Ioo t_star t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun s hs ↦ (hf_z s (ht_star_mem.1.trans_lt hs.1)
          (hneg_on s hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [ContinuousLinearMap.ext_iff]
          intro v
          rw [(hf_z s (ht_star_mem.1.trans_lt hs.1)
            (hneg_on s hs)).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
            (isOpen_Ioo.uniqueDiffWithinAt hs), ContinuousLinearMap.toSpanSingleton_apply,
            smul_zero, zero_apply]) hx hy
    let c_val : ℝ := f ((t_star + t) / 2)
    have hval_oo : ∀ s ∈ Ioo t_star t, f s = c_val := fun s hs ↦
      hconst_oo s _ hs ⟨by linarith, by linarith⟩
    have hc_eq_tstar : c_val = f t_star := by
      by_contra! hne
      obtain ⟨δ, _, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_cont t_star ht_star_mem.1) (|c_val - f t_star| / 2)
          (half_pos (abs_sub_pos.mpr hne))
      let s₁ := min (t_star + δ / 2) ((t_star + t) / 2)
      have hs₁_mem : s₁ ∈ Ioo t_star t := ⟨lt_min (by linarith) (by linarith),
        (min_le_right _ _).trans_lt (by linarith)⟩
      have hs₁_dist : dist s₁ t_star < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs₁_mem.1.le)]
        exact (sub_le_sub_right (min_le_left _ _) _).trans_lt (by linarith)
      have hclose := hball (ht_star_mem.1.trans hs₁_mem.1.le) hs₁_dist
      rw [Real.dist_eq, hval_oo s₁ hs₁_mem] at hclose
      linarith [abs_lt.mp hclose]
    have hc_eq_t : c_val = f t := by
      by_contra! hne
      obtain ⟨δ, _, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_cont t ht) (|c_val - f t| / 2)
          (half_pos (abs_sub_pos.mpr hne))
      let s₁ := max (t - δ / 2) ((t_star + t) / 2)
      have hs₁_mem : s₁ ∈ Ioo t_star t := ⟨(by linarith : t_star < (t_star + t) / 2).trans_le
        (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
      have hs₁_dist : dist s₁ t < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs₁_mem.2), neg_sub]
        linarith [le_max_left (t - δ / 2) ((t_star + t) / 2)]
      have hclose := hball (ht_star_mem.1.trans hs₁_mem.1.le) hs₁_dist
      rw [Real.dist_eq, hval_oo s₁ hs₁_mem] at hclose
      linarith [abs_lt.mp hclose]
    linarith
  have hS_cont : ContinuousOn (fun s ↦ (w s).S) (Ici 0) := continuous_fst.comp_continuousOn hw_cont
  have hI_cont : ContinuousOn (fun s ↦ (w s).I) (Ici 0) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hw_cont
  have hR_cont : ContinuousOn (fun s ↦ (w s).R) (Ici 0) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hw_cont
  have hS_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (w t).S :=
    hnn_aux _ hS_cont (by rw [hw0]; norm_num [W₀]) fun s hs hsneg ↦ by
      have hc0 : clampUnit (w s).S = 0 := by
        dsimp [clampUnit]; rw [Set.projIcc_of_le_left zero_le_one hsneg.le]
      have hd := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
        ((hderiv s hs.le).hasDerivAt (Ici_mem_nhds hs))
      rwa [hc0, zero_mul, neg_zero] at hd
  have hI_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (w t).I :=
    hnn_aux _ hI_cont (by rw [hw0]; norm_num [W₀]) fun s hs hsneg ↦ by
      have hc0 : clampUnit (w s).I = 0 := by
        dsimp [clampUnit]; rw [Set.projIcc_of_le_left zero_le_one hsneg.le]
      have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
        ((hderiv s hs.le).hasDerivAt (Ici_mem_nhds hs))
      rwa [hc0, mul_zero, sub_zero] at hd
  have hR_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (w t).R := fun t ht ↦ by
    have hmono : MonotoneOn (fun s ↦ (w s).R) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hR_cont
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          have hdR : HasDerivAt (fun u ↦ (w u).R) (clampUnit (w s).I) s :=
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
              ((hderiv s hs.le).hasDerivAt (Ici_mem_nhds hs))
          exact hdR.differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          have hd : HasDerivAt (fun u ↦ (w u).R) (clampUnit (w s).I) s :=
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
              ((hderiv s hs.le).hasDerivAt (Ici_mem_nhds hs))
          rw [hd.deriv]; exact (hclamp_bnd (w s).I).1)
    exact (by rw [hw0] : (0 : ℝ) ≤ (w 0).R).trans (hmono le_rfl ht ht)
  refine ⟨w, isClassicSIRSolution_iff.2 ⟨one_pos, one_pos, hW₀, hw_cont, hw0, fun t ht ↦ ?_⟩⟩
  have hs := hS_nn t ht; have hi := hI_nn t ht; have hr := hR_nn t ht; have hsu := hsum t ht
  have hcs : clampUnit (w t).S = (w t).S := by
    dsimp [clampUnit]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hs, by linarith⟩)
  have hci : clampUnit (w t).I = (w t).I := by
    dsimp [clampUnit]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hi, by linarith⟩)
  have hd := hderiv t ht
  rw [hcs, hci] at hd
  convert hd using 1
  rw [classicSIRDeriv_def]; ring_nf

/-- Unconditional non-degenerate joint witness for `proposition_2_1` and
`proposition_3_2_reduction` on `N = 2, d = 2` with `γ = 0`. -/
theorem nonvacuity_homogeneous_reduction :
    ∃ (P : FlockInteraction 2) (a b : ℝ) (W₀ : SIRCompartment)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 < a ∧ 0 < b ∧ P.γ = 0 ∧ P.κ₁ = a / ((2 : ℕ) - 1 : ℝ) ∧ (∀ i, P.b i = b) ∧
      W₀ ∈ epidemicSimplex ∧ 0 < W₀.I ∧ 0 < minDist x₀ ∧
      ∃ Wsingle W x, IsClassicSIRSolution a b W₀ Wsingle ∧
        IsSIRFlockSolution P (fun _ ↦ W₀) x₀ W x ∧
        (∀ t ≥ 0, Wsingle t ∈ epidemicSimplex) ∧
        Tendsto (fun t ↦ (Wsingle t).I) atTop (𝓝 0) ∧
        (∀ t ≥ 0, ∀ i : Fin 2, W t i = Wsingle t) := by
  let P : FlockInteraction 2 :=
    { hN := le_rfl, α := 1, β := 2, hα := le_rfl, hαβ := one_lt_two, L := 1, hL := one_pos,
      γ := 0, hγ := le_rfl, ε_a := 1 / 5, hε_a := by norm_num,
      ε_r := 1 / 5, hε_r := by norm_num, κ₁ := 1, hκ₁ := zero_le_one,
      κ₂ := 1, hκ₂ := zero_le_one, κ₃ := 5, hκ₃ := by norm_num,
      b := fun _ ↦ 1, hb := fun _ ↦ one_pos }
  let W₀ : SIRCompartment := (1 / 2, 1 / 2, 0)
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planePt 0 0, planePt 1 0]
  have hW₀ : W₀ ∈ epidemicSimplex := by rw [mem_epidemicSimplex_iff]; norm_num [W₀]
  have hx₀_nc : IsNoncollisional x₀ := isNoncollisional_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (dsimp [x₀]; apply planePt_ne_of_sq_pos; norm_num)
  have hx₀_pos : 0 < minDist x₀ := (minDist_pos_iff P.hN).mpr hx₀_nc
  obtain ⟨Wsingle, hWs⟩ := exists_unit_classic_sir
  obtain ⟨W, x, hSol, _⟩ := theorem_2_2 P (by norm_num [P]) (fun _ ↦ hW₀) hx₀_pos
  have hP21 := proposition_2_1 hWs
  have hRed := proposition_3_2_reduction P rfl (by norm_num [P]) (fun _ ↦ rfl) hWs hSol
  exact ⟨P, 1, 1, W₀, x₀, one_pos, one_pos, rfl, by norm_num [P], fun _ ↦ rfl, hW₀,
    by norm_num [W₀], hx₀_pos, Wsingle, W, x, hWs, hSol, hP21.1, hP21.2, hRed⟩

end Papers.arxiv_2110_15539
