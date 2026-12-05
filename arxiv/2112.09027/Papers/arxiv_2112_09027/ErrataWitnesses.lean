module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Youngdae Kim, Michel
   Schanen, François Pacaud, Mihai Anitescu, "A Globally Convergent Distributed Jacobi Scheme
   for Block-Structured Nonconvex Constrained Optimization Problems", arXiv:2112.09027,
   https://arxiv.org/abs/2112.09027. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09027.LocalConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Source Discrepancy Counterexamples and Joint Non-Vacuity Witnesses

Concrete counterexamples to the four minor source discrepancies documented in
`README.md#formalization-notes` and
joint non-vacuity witnesses for all standing and local convergence assumptions `(A1)–(A9)`,
proved under standard Lean axioms:

1. **Off-by-one $\Phi^1 - \Phi^K$ vs. $\Phi^0 - \Phi^K$ at $K = 1$**
   (`exists_counterexample_off_by_one_phi1_at_K_eq_one`): refutes the printed $\Phi^1 - \Phi^K$
   bounds at $K = 1$ in Lemma 4 (`global_convergence.tex:150-156`), Proposition 2
   (`global_convergence.tex:204-210`), and Theorem 1 (`algorithm.tex:75`), where $\Phi^1 - \Phi^1 =
   0$ while $\|\Delta z^1\|^2 > 0$, $\sum_t \|A_t \Delta x_t^1\|^2 > 0$, and $\delta_t^1 > 0$.
2. **Initial energy scaling in Theorem 1's $O(\varepsilon^{-4}) \to O(\varepsilon)$ complexity**
   (`exists_counterexample_complexity_without_energy_bound`): refutes $\varepsilon$-uniform
   $O(\varepsilon)$ stationarity under Algorithm 1 (`algorithm.tex:77-86`) when $(x^0, z^0,
   \lambda^0)$ varies with $\varepsilon$ without an $\varepsilon$-uniform bound on $\Phi^0$.
3. **Sign error in printed $d_t^k$ (Eq. 15b) and Lemma 6**
   (`exists_counterexample_printed_dualPerturbX_sign`): refutes the printed $-\rho A_t^\top
   \Delta z^k$ sign in Equation (15b) (`algorithm.tex:153`) and Lemma 6
   (`local_convergence.tex:51-56`) on a smooth compact instance satisfying `(A1)–(A9)`.
4. **Joint non-vacuity of `(A1)–(A9)` and $\rho$-dependence of $\varepsilon_5$ in Lemma 9**
   (`exists_joint_nonvacuity_and_counterexample_rho_uniform_eps5`): constructively realizes all
   standing and local assumptions `(A1)–(A9)` on coupled unit circles $S^1 \times S^1$ while
   refuting the $\rho$-uniform quantifier order `∃ ρ₃ ε₅ > 0, ∀ ρ > ρ₃` in Lemma 9
   (`local_convergence.tex:163-169`).
-/

public section

namespace Papers.arxiv_2112_09027

open Filter Set Optimization
open scoped Topology BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator Pointwise

noncomputable section

/-! ### 1. Counterexample to Printed $\Phi^1 - \Phi^K$ Bounds at $K = 1$ -/

section OffByOneCounterexample

private lemma frechetNormalCone_eq_singleton_zero_of_mem_nhds {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} {y : V} (hS : S ∈ 𝓝 y) :
    VariationalAnalysis.frechetNormalCone S y = {0} := by
  ext ζ
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hζ ↦ ?_, fun h0 ↦ ?_⟩
  · ext w
    simp only [zero_apply]
    have hle_zero : ∀ v : V, ζ v ≤ 0 := fun v ↦ by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      let ε : ℝ := δ / (‖v‖ + 1)
      have hε : 0 < ε := div_pos hδ (by positivity)
      have hev : ∀ᶠ z in 𝓝 y, ζ (z - y) ≤ ε * ‖z - y‖ := by
        have h1 := hζ.2 ε hε
        rwa [nhdsWithin_eq_nhds.2 hS] at h1
      obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
      let r : ℝ := r₀ / (2 * (‖v‖ + 1))
      have hr : 0 < r := div_pos hr₀ (by positivity)
      have hdist : dist (y + r • v) y < r₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        dsimp [r]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
      have hstep := hball hdist
      rw [add_sub_cancel_left, ζ.map_smul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg hr.le] at hstep
      have hεv : ζ v ≤ ε * ‖v‖ := by
        have hmul : r * ζ v ≤ r * (ε * ‖v‖) := hstep.trans_eq (by ring)
        exact le_of_mul_le_mul_left hmul hr
      have hbound : ε * ‖v‖ ≤ δ := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
      linarith
    linarith [hle_zero w, show -ζ w ≤ 0 by simpa [map_neg] using hle_zero (-w)]
  · rw [h0, VariationalAnalysis.zero_mem_frechetNormalCone_iff]
    exact mem_of_mem_nhds hS

private lemma innerLimitingNormalCone_eq_singleton_zero_of_mem_nhds {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set V} {x : V} (hS : S ∈ 𝓝 x) :
    VariationalAnalysis.innerLimitingNormalCone S x = {0} := by
  ext v
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      VariationalAnalysis.mem_limitingNormalCone_iff] at hv
    obtain ⟨u, η, hmem, hu, hη⟩ := hv
    have hint : ∀ᶠ n in atTop, S ∈ 𝓝 (u n) := by
      filter_upwards [hu.eventually (interior_mem_nhds.2 hS)] with n hn
      exact mem_interior_iff_mem_nhds.1 hn
    have hη0 : ∀ᶠ n in atTop, η n = 0 := by
      filter_upwards [hint] with n hn
      have hm := hmem n
      rwa [frechetNormalCone_eq_singleton_zero_of_mem_nhds hn, Set.mem_singleton_iff] at hm
    have hlim0 : Tendsto η atTop (𝓝 (0 : V →L[ℝ] ℝ)) :=
      tendsto_const_nhds.congr' (hη0.mono fun _ h ↦ h.symm)
    have heq := tendsto_nhds_unique hη hlim0
    exact (innerSL_inj (𝕜 := ℝ)).1 (heq.trans (map_zero (innerSL ℝ)).symm)
  · rw [hv]
    exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone S x
      (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 (mem_of_mem_nhds hS))

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def vec1 (s : ℝ) : E1 := WithLp.toLp 2 (fun _ ↦ s)

private lemma norm_vec1 (s : ℝ) : ‖vec1 s‖ = |s| := by
  have hsq : ‖vec1 s‖ ^ 2 = |s| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [vec1, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg s)).1 hsq

/-- **Counterexample to the printed $\Phi^1 - \Phi^K$ bounds at $K = 1$** (Lemma 4,
`global_convergence.tex:150-156`; Proposition 2, `global_convergence.tex:204-210`; and Theorem 1,
`algorithm.tex:75`): there exist a 2-block problem `P` satisfying all standing assumptions
`(A1)–(A4)`, positive parameters `ρ, θ, τ_x, τ_z > 0` with `etaX > 0` and `etaZ > 0`, and a valid
Algorithm 1 trajectory `seq` such that at `K = 1` every printed $\Phi^1 - \Phi^K$ upper bound
evaluates to `0`, whereas `‖Δz¹‖² + ‖Δz⁰‖² > 0`, `∑_t ‖A_t Δx_t¹‖² > 0`, and `δ_0(x_0¹, λ¹) > 0`. -/
theorem exists_counterexample_off_by_one_phi1_at_K_eq_one :
    ∃ (P : BlockProblem 2 (fun _ ↦ 1) 1) (ρ θ τ_x τ_z : ℝ)
      (seq : ℕ → BlockIterate 2 (fun _ ↦ 1) 1),
      P.HasStandingAssumptions ∧
      0 < ρ ∧ 0 < θ ∧ 0 < τ_x ∧ 0 < τ_z ∧
      0 < etaX 2 ρ τ_x ∧ 0 < etaZ θ ρ τ_z ∧
      P.IsJacobiSeq ρ θ τ_x τ_z seq ∧
      ¬ (∃ j ∈ Finset.Icc 1 1,
          ‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2 ≤
            (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovSeq ρ θ τ_x τ_z seq 1) *
              ((1 : ℝ) * etaZ θ ρ τ_z)⁻¹) ∧
      ¬ (∃ j ∈ Finset.Icc 1 1,
          (∑ t : Fin 2, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) ≤
            (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovSeq ρ θ τ_x τ_z seq 1) *
              ((1 : ℝ) * etaX 2 ρ τ_x)⁻¹) ∧
      ¬ (∃ j ∈ Finset.Icc 1 1, ∀ t : Fin 2,
          P.dualResidual t ((seq j).x t) (seq j).lam ≤
            (ρ + τ_x) * ‖P.A t‖ *
              Real.sqrt ((2 * ((2 : ℝ) + 1) *
                (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovSeq ρ θ τ_x τ_z seq 1)) /
                ((1 : ℝ) * min (etaX 2 ρ τ_x) (etaZ θ ρ τ_z)))) := by
  let A0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let A1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0
  let P : BlockProblem 2 (fun _ ↦ 1) 1 :=
    { X := fun _ ↦ Metric.closedBall 0 2
      f := fun _ _ ↦ 0
      A := fun t ↦ if t = 0 then A0 else A1
      b := 0 }
  have hA0_apply : ∀ v : E1, (P.A 0).toEuclideanLin v = v := fun v ↦ by
    ext i; fin_cases i; simp [P, A0, Matrix.mulVec, dotProduct]
  have hA1_apply : ∀ v : E1, (P.A 1).toEuclideanLin v = 0 := fun v ↦ by
    ext i; fin_cases i; simp [P, A1, Matrix.mulVec, dotProduct]
  have hcoup : ∀ x : BlockVec (fun _ : Fin 2 ↦ 1), P.couplingMap x = x 0 := fun x ↦ by
    rw [BlockProblem.couplingMap_apply, Fin.sum_univ_two, hA0_apply, hA1_apply, add_zero]
  have hStand : P.HasStandingAssumptions := by
    refine ⟨by omega, fun _ ↦ ⟨⟨0, by simp [P]⟩, isCompact_closedBall 0 2⟩,
      fun _ ↦ contDiff_const, ?_, ⟨0, fun _ ↦ by simp [P], by simp [hcoup, P]⟩⟩
    intro y
    refine ⟨WithLp.toLp 2 fun t ↦ if t = 0 then y else 0, ?_⟩
    rw [hcoup]; simp
  let ρ : ℝ := 64
  let θ : ℝ := 1
  let τ_x : ℝ := 256
  let τ_z : ℝ := 2
  have hηx : 0 < etaX 2 ρ τ_x := by rw [etaX_def]; norm_num [ρ, τ_x]
  have hηz : 0 < etaZ θ ρ τ_z := by rw [etaZ_def]; norm_num [θ, ρ, τ_z]
  let x0 : BlockVec (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 fun t ↦ if t = 0 then vec1 1 else 0
  let x1 : BlockVec (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 fun t ↦ if t = 0 then vec1 (4 / 5) else 0
  let z1 : E1 := vec1 (-256 / 335)
  let lam1 : E1 := vec1 (768 / 335)
  let iter0 : BlockIterate 2 (fun _ ↦ 1) 1 := ⟨x0, 0, 0⟩
  let iter1 : BlockIterate 2 (fun _ ↦ 1) 1 := ⟨x1, z1, lam1⟩
  have hx0_mem : ∀ t : Fin 2, x0 t ∈ P.X t := fun t ↦ by
    fin_cases t
    · dsimp only [P]; rw [Metric.mem_closedBall, dist_zero_right]
      change ‖vec1 1‖ ≤ 2; rw [norm_vec1]; norm_num
    · simp [P, x0]
  have hx1_mem : ∀ t : Fin 2, x1 t ∈ P.X t := fun t ↦ by
    fin_cases t
    · dsimp only [P]; rw [Metric.mem_closedBall, dist_zero_right]
      change ‖vec1 (4 / 5)‖ ≤ 2; rw [norm_vec1]; norm_num
    · simp [P, x1]
  have hPb : P.b = 0 := rfl
  have hPf : ∀ (t : Fin 2) (u : E1), P.f t u = 0 := fun _ _ ↦ rfl
  have hstep0 : P.IsJacobiStep ρ θ τ_x τ_z iter0 iter1 := by
    rw [BlockProblem.isJacobiStep_iff]
    refine ⟨hx1_mem, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
    · have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
      rcases ht with rfl | rfl
      · refine IsMinOn.isLocalMinOn fun y _ ↦ ?_
        change _ ≤ _
        have hex0 : P.couplingMapExcept 0 x0 = 0 := by
          rw [P.couplingMapExcept_eq_couplingMap_sub, hcoup, hA0_apply, sub_self]
        dsimp only [BlockProblem.blockAugLag_apply, iter0, iter1]
        simp only [hPf, hPb, hex0, hA0_apply, inner_zero_left, add_zero, sub_zero, zero_add]
        have hx0_0 : x0 0 = vec1 1 := rfl
        have hx1_0 : x1 0 = vec1 (4 / 5) := rfl
        rw [hx0_0, hx1_0]
        have hy_sub : ‖y - vec1 1‖ ^ 2 = (y 0 - 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp [vec1, Real.norm_eq_abs, sq_abs]
        have hy_n : ‖y‖ ^ 2 = (y 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        have hc1 : ‖vec1 (4 / 5)‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
          rw [norm_vec1]; norm_num
        have hc2 : ‖vec1 (4 / 5) - vec1 1‖ ^ 2 = (-1 / 5 : ℝ) ^ 2 := by
          have hsub : vec1 (4 / 5) - vec1 1 = vec1 (-1 / 5) := by
            ext i; simp only [PiLp.sub_apply, vec1, PiLp.toLp_apply]; ring
          rw [hsub, norm_vec1]; norm_num
        rw [hy_sub, hy_n, hc1, hc2]
        dsimp only [ρ, τ_x]
        have hsq_nonneg : 0 ≤ (y 0 - 4 / 5) ^ 2 := sq_nonneg _
        nlinarith
      · refine IsMinOn.isLocalMinOn fun y _ ↦ ?_
        change _ ≤ _
        dsimp only [BlockProblem.blockAugLag_apply, iter0, iter1]
        simp only [hA1_apply]
        exact le_rfl
    · have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
      rcases ht with rfl | rfl
      · have hex0 : P.couplingMapExcept 0 x0 = 0 := by
          rw [P.couplingMapExcept_eq_couplingMap_sub, hcoup, hA0_apply, sub_self]
        dsimp only [BlockProblem.blockAugLag_apply, iter0, iter1]
        simp only [hPf, hPb, hex0, hA0_apply, inner_zero_left, add_zero, sub_zero, zero_add]
        have hx0_0 : x0 0 = vec1 1 := rfl
        have hx1_0 : x1 0 = vec1 (4 / 5) := rfl
        rw [hx0_0, hx1_0]
        have hc1 : ‖vec1 (4 / 5)‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by rw [norm_vec1]; norm_num
        have hc2 : ‖vec1 (4 / 5) - vec1 1‖ ^ 2 = (-1 / 5 : ℝ) ^ 2 := by
          have hsub : vec1 (4 / 5) - vec1 1 = vec1 (-1 / 5) := by
            ext i; simp only [PiLp.sub_apply, vec1, PiLp.toLp_apply]; ring
          rw [hsub, norm_vec1]; norm_num
        have hc3 : ‖vec1 1‖ ^ 2 = 1 := by rw [norm_vec1]; norm_num
        rw [hc1, hc2, hc3]; norm_num [ρ, τ_x]
      · dsimp only [BlockProblem.blockAugLag_apply, iter0, iter1]
        simp only [hA1_apply]
        rw [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    · ext i; fin_cases i
      dsimp only [iter0, iter1, z1, x1, P, ρ, θ, τ_z]
      rw [hcoup]
      change (-256 / 335 : ℝ) = (2 + 64 + 1)⁻¹ * (2 * 0 - 64 * (4 / 5 - 0) - 0)
      norm_num
    · ext i; fin_cases i
      dsimp only [iter0, iter1, lam1, z1, x1, P, ρ]
      rw [hcoup]
      change (768 / 335 : ℝ) = 0 + 64 * (4 / 5 + (-256 / 335) - 0)
      norm_num
  obtain ⟨seq_tail, htail0, htail_seq⟩ :=
    P.exists_isJacobiSeq ρ θ τ_x τ_z (fun t ↦ hStand.2.1 t)
      (fun _ ↦ continuousOn_const) iter1 hx1_mem
  let seq : ℕ → BlockIterate 2 (fun _ ↦ 1) 1
    | 0 => iter0
    | k + 1 => seq_tail k
  have hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq := by
    refine ⟨hx0_mem, fun k ↦ ?_⟩
    rcases k with _ | k
    · dsimp only [seq]; rwa [htail0]
    · exact htail_seq.step k
  have hseq0 : seq 0 = iter0 := rfl
  have hseq1 : seq 1 = iter1 := htail0
  have hdz1_pos : 0 < ‖deltaZ θ τ_z seq 1‖ ^ 2 + ‖deltaZ θ τ_z seq 0‖ ^ 2 := by
    have hdz1 : deltaZ θ τ_z seq 1 = z1 := by simp [deltaZ_succ, hseq0, hseq1, iter0, iter1]
    have hnz : ‖z1‖ = 256 / 335 := by dsimp [z1]; rw [norm_vec1]; norm_num
    rw [hdz1, hnz]
    positivity
  have hdx1_pos : 0 < ∑ t : Fin 2, ‖(P.A t).toEuclideanLin (deltaX seq 1 t)‖ ^ 2 := by
    rw [Fin.sum_univ_two, hA0_apply, hA1_apply]
    have hdx0 : deltaX seq 1 0 = vec1 (-1 / 5) := by
      ext i; fin_cases i
      rw [deltaX_succ, hseq0, hseq1]
      change (4 / 5 : ℝ) - 1 = -1 / 5
      norm_num
    rw [hdx0, norm_vec1]; norm_num
  have hdual_pos : 0 < P.dualResidual 0 ((seq 1).x 0) (seq 1).lam := by
    rw [hseq1, BlockProblem.dualResidual_apply]
    have hgrad0 : gradient (P.f 0) (iter1.x 0) = 0 := by
      change gradient (fun _ : E1 ↦ (0 : ℝ)) (iter1.x 0) = 0
      simp
    have hadj : adjointMulVec (P.A 0) iter1.lam = lam1 := by
      ext i
      have h := inner_adjointMulVec_left (P.A 0) iter1.lam (vec1 1)
      rw [hA0_apply] at h
      fin_cases i
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_one, vec1, one_mul] at h
      exact h
    have hnhds : P.X 0 ∈ 𝓝 (iter1.x 0) := by
      change Metric.closedBall (0 : E1) 2 ∈ 𝓝 (vec1 (4 / 5))
      have hmem_ball : vec1 (4 / 5) ∈ Metric.ball (0 : E1) 2 := by
        rw [Metric.mem_ball, dist_zero_right, norm_vec1]; norm_num
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_ball)
        Metric.ball_subset_closedBall
    have hcone0 : -VariationalAnalysis.innerLimitingNormalCone (P.X 0) (iter1.x 0) = {0} := by
      rw [innerLimitingNormalCone_eq_singleton_zero_of_mem_nhds hnhds, Set.neg_singleton, neg_zero]
    rw [hgrad0, zero_add, hadj, hcone0, Metric.infDist_singleton, dist_zero_right]
    dsimp [lam1]; rw [norm_vec1]; norm_num
  refine ⟨P, ρ, θ, τ_x, τ_z, seq, hStand, by norm_num [ρ], by norm_num [θ],
    by norm_num [τ_x], by norm_num [τ_z], hηx, hηz, hseq, ?_, ?_, ?_⟩
  · rintro ⟨j, hj, hle⟩
    have hj1 : j = 1 := Finset.mem_singleton.1 (by simpa using hj)
    subst hj1; simp only [sub_self, zero_mul] at hle; linarith
  · rintro ⟨j, hj, hle⟩
    have hj1 : j = 1 := Finset.mem_singleton.1 (by simpa using hj)
    subst hj1; simp only [sub_self, zero_mul] at hle; linarith
  · rintro ⟨j, hj, hle⟩
    have hj1 : j = 1 := Finset.mem_singleton.1 (by simpa using hj)
    subst hj1
    have h0 := hle 0
    simp only [sub_self, mul_zero, zero_div, Real.sqrt_zero] at h0
    linarith

end OffByOneCounterexample

/-! ### 2. Counterexample to $\varepsilon$-Uniform Complexity Without Initial Energy Bound -/

section ComplexityCounterexample

/-- **Counterexample to $\varepsilon$-uniform $O(\varepsilon)$ stationarity without an initial
energy bound** (Theorem 1, `algorithm.tex:77-86`): there exists a 2-block problem `P` with
disconnected compact constraint set `X_0 = {0, 1}` satisfying all standing assumptions `(A1)–(A4)`
such that for *every* `ε ∈ (0, 1)` and *every* choice of `ρ, θ, τ_x, τ_z > 0` (including the exact
Theorem 1 schedule), there is a valid Algorithm 1 trajectory `seq` whose primal residual equals `1`
at every iteration `k ≥ 0`. Hence no universal constant `C > 0` and iteration budget `K(ε)` can
bound `min_{j ∈ [K(ε)]} π(x^j) ≤ C ε` without bounding `Φ^0` uniformly in `ε`. -/
theorem exists_counterexample_complexity_without_energy_bound :
    ∃ (P : BlockProblem 2 (fun _ ↦ 1) 1),
      P.HasStandingAssumptions ∧
      (∀ (ε : ℝ), 0 < ε → ε < 1 →
        let θ := 1 / ε ^ 2
        let ρ := 64 / ε ^ 2
        let τ_x := 256 * ((2 : ℝ) - 1) / ε ^ 2
        let τ_z := 2 / ε ^ 2
        ∃ seq : ℕ → BlockIterate 2 (fun _ ↦ 1) 1,
          P.IsJacobiSeq ρ θ τ_x τ_z seq ∧
          ∀ k : ℕ, P.primalResidual (seq k).x = 1) ∧
      ¬ (∃ (C : ℝ) (K : ℝ → ℕ), 0 < C ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
            let θ := 1 / ε ^ 2
            let ρ := 64 / ε ^ 2
            let τ_x := 256 * ((2 : ℝ) - 1) / ε ^ 2
            let τ_z := 2 / ε ^ 2
            ∀ seq : ℕ → BlockIterate 2 (fun _ ↦ 1) 1,
              P.IsJacobiSeq ρ θ τ_x τ_z seq →
              ∃ j ∈ Finset.Icc 1 (K ε), P.primalResidual (seq j).x ≤ C * ε) := by
  let A0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let A1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0
  let P : BlockProblem 2 (fun _ ↦ 1) 1 :=
    { X := fun t ↦ if t = 0 then ({0, vec1 1} : Set E1) else ({0} : Set E1)
      f := fun _ _ ↦ 0
      A := fun t ↦ if t = 0 then A0 else A1
      b := 0 }
  have hA0_apply : ∀ v : E1, (P.A 0).toEuclideanLin v = v := fun v ↦ by
    ext i; fin_cases i; simp [P, A0, Matrix.mulVec, dotProduct]
  have hA1_apply : ∀ v : E1, (P.A 1).toEuclideanLin v = 0 := fun v ↦ by
    ext i; fin_cases i; simp [P, A1, Matrix.mulVec, dotProduct]
  have hcoup : ∀ x : BlockVec (fun _ : Fin 2 ↦ 1), P.couplingMap x = x 0 := fun x ↦ by
    rw [BlockProblem.couplingMap_apply, Fin.sum_univ_two, hA0_apply, hA1_apply, add_zero]
  have hStand : P.HasStandingAssumptions := by
    refine ⟨by omega, fun t ↦ ?_, fun _ ↦ contDiff_const, ?_,
      ⟨0, fun t ↦ by fin_cases t <;> simp [P], by simp [hcoup, P]⟩⟩
    · have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
      rcases ht with rfl | rfl
      · change ({0, vec1 1} : Set E1).Nonempty ∧ IsCompact ({0, vec1 1} : Set E1)
        exact ⟨⟨0, by simp⟩, (Set.finite_singleton (vec1 1) |>.insert 0).isCompact⟩
      · change ({0} : Set E1).Nonempty ∧ IsCompact ({0} : Set E1)
        exact ⟨⟨0, by simp⟩, isCompact_singleton⟩
    · intro y
      refine ⟨WithLp.toLp 2 fun t ↦ if t = 0 then y else 0, ?_⟩
      rw [hcoup]; simp
  have hconst_seq : ∀ (ε : ℝ), 0 < ε → ε < 1 →
      let θ := 1 / ε ^ 2
      let ρ := 64 / ε ^ 2
      let τ_x := 256 * ((2 : ℝ) - 1) / ε ^ 2
      let τ_z := 2 / ε ^ 2
      ∃ seq : ℕ → BlockIterate 2 (fun _ ↦ 1) 1,
        P.IsJacobiSeq ρ θ τ_x τ_z seq ∧
        ∀ k : ℕ, P.primalResidual (seq k).x = 1 := by
    intro ε hε _
    dsimp only
    let θ := 1 / ε ^ 2
    let ρ := 64 / ε ^ 2
    let τ_x := 256 * ((2 : ℝ) - 1) / ε ^ 2
    let τ_z := 2 / ε ^ 2
    have hdenom : τ_z + ρ + θ ≠ 0 := by positivity
    let xBad : BlockVec (fun _ : Fin 2 ↦ 1) :=
      WithLp.toLp 2 fun t ↦ if t = 0 then vec1 1 else 0
    let it : BlockIterate 2 (fun _ ↦ 1) 1 := ⟨xBad, -vec1 1, θ • vec1 1⟩
    have hx_mem : ∀ t : Fin 2, it.x t ∈ P.X t := fun t ↦ by
      fin_cases t <;> simp [P, it, xBad]
    have hstep : P.IsJacobiStep ρ θ τ_x τ_z it it := by
      rw [BlockProblem.isJacobiStep_iff]
      refine ⟨hx_mem, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
      · have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
        rcases ht with rfl | rfl
        · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
          filter_upwards [Metric.ball_mem_nhds (vec1 1) (by norm_num : (0 : ℝ) < 1 / 2)]
            with y hy_ball hy_X
          have hy_eq : y = vec1 1 := by
            rcases hy_X with rfl | rfl
            · exfalso
              rw [Metric.mem_ball, dist_comm, dist_zero_right, norm_vec1] at hy_ball
              norm_num at hy_ball
            · rfl
          change _ ≤ _
          have hx0_eq : it.x 0 = vec1 1 := rfl
          exact le_of_eq (by rw [hy_eq, hx0_eq])
        · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
          refine Eventually.of_forall fun y hy_X ↦ ?_
          have hy0 : y = 0 := Set.mem_singleton_iff.1 hy_X
          have hx1_eq : it.x 1 = 0 := rfl
          change _ ≤ _
          exact le_of_eq (by rw [hy0, hx1_eq])
      · simp only [sub_self, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, le_rfl]
      · dsimp only [it, P]
        rw [hcoup]
        have hx0_eq : xBad 0 = vec1 1 := rfl
        rw [hx0_eq, sub_zero]
        ext i; fin_cases i
        simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul, vec1]
        have hsum_eq : τ_z * -1 - ρ * 1 - θ * 1 = -(τ_z + ρ + θ) := by ring
        rw [hsum_eq, mul_neg, inv_mul_cancel₀ hdenom]
      · dsimp only [it, P]
        rw [hcoup]
        have hx0_eq : xBad 0 = vec1 1 := rfl
        rw [hx0_eq, add_neg_cancel, sub_zero, smul_zero, add_zero]
    refine ⟨fun _ ↦ it, ⟨hx_mem, fun _ ↦ hstep⟩, fun _ ↦ ?_⟩
    rw [BlockProblem.primalResidual_apply, hcoup]
    dsimp [it, xBad, P]
    rw [sub_zero, norm_vec1]; norm_num
  refine ⟨P, hStand, hconst_seq, ?_⟩
  rintro ⟨C, K, hC, hclaim⟩
  let ε₀ : ℝ := min (1 / 2) (1 / (2 * C))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCε₀ : C * ε₀ ≤ 1 / 2 := by
    have hle : ε₀ ≤ 1 / (2 * C) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left hle hC.le
    exact hm.trans_eq (by field_simp [hC.ne'])
  obtain ⟨seq, hseq, hres⟩ := hconst_seq ε₀ hε₀_pos hε₀_lt1
  obtain ⟨j, _, hj_le⟩ := hclaim ε₀ ⟨hε₀_pos, hε₀_lt1⟩ seq hseq
  rw [hres j] at hj_le
  linarith

end ComplexityCounterexample

/-! ### 3. Coupled Unit-Circle Model $S^1 \times S^1$: Joint `(A1)–(A9)` Non-Vacuity,
Printed Eq. (15b) Sign Counterexample, and Lemma 9 $\rho$-Dependence Counterexample -/

section CircleCounterexamples

/-- Printed dual perturbation $d_{t,\mathrm{printed}}^k = \rho A_t^\top A_{\ne t}\Delta x_{\ne t}^k
- \rho A_t^\top \Delta z^k - \tau_x A_t^\top A_t \Delta x_t^k$ from Equation (15b)
(`algorithm.tex:153`), with $-\rho A_t^\top \Delta z^k$ instead of $+\rho A_t^\top \Delta z^k$. -/
@[expose] def BlockProblem.printedDualPerturbX {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (P : BlockProblem T n m) (ρ τ_x : ℝ) (t : Fin T) (dx : BlockVec n) (dz : DualVec m) :
    EuclideanSpace ℝ (Fin (n t)) :=
  ρ • adjointMulVec (P.A t) (P.couplingMapExcept t dx) -
    ρ • adjointMulVec (P.A t) dz -
    τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (dx t))

/-- Joint perturbation parameter $(p^k, d_{\mathrm{printed}}^k)$ assembled using the printed sign in
Equation (15b) (`algorithm.tex:153`). -/
@[expose] def BlockProblem.printedPerturbParam {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ) (seq : ℕ → BlockIterate T n m) (k : ℕ) :
    PerturbParamVec n m :=
  WithLp.toLp 2 (P.primalPerturb (seq k),
    WithLp.toLp 2
      (WithLp.toLp 2 (fun t ↦ P.printedDualPerturbX ρ τ_x t (deltaX seq k) (deltaZ θ τ_z seq k)),
        dualPerturbZ τ_z (deltaZ θ τ_z seq k)))

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev R1 := EuclideanSpace ℝ (Fin 1)

private def e0 : R2 := WithLp.toLp 2 ![1, 0]
private def e1 : R2 := WithLp.toLp 2 ![0, 1]
private def oneR1 : R1 := WithLp.toLp 2 (fun _ ↦ 1)

private lemma norm_sq_r2 (v : R2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_r2 (u v : R2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma norm_e0 : ‖e0‖ = 1 := by
  have h : ‖e0‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_r2]; simp [e0]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

private lemma norm_e1 : ‖e1‖ = 1 := by
  have h : ‖e1‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_r2]; simp [e1]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

private def circleCon (y : R2) : R1 :=
  ((1 / 2 : ℝ) * (‖y‖ ^ 2 - 1)) • oneR1

private lemma circleCon_eq_zero_iff (y : R2) : circleCon y = 0 ↔ ‖y‖ = 1 := by
  constructor
  · intro h
    have h0 : (1 / 2 : ℝ) * (‖y‖ ^ 2 - 1) * 1 = 0 :=
      congr_arg (fun v : R1 ↦ v 0) h
    have hsq : ‖y‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  · intro h
    ext i; simp [circleCon, oneR1, h]

private lemma circleSet_eq_sphere : {y : R2 | circleCon y = 0} = Metric.sphere (0 : R2) 1 := by
  ext y
  simp [circleCon_eq_zero_iff]

private lemma hasFDerivAt_half_norm_sq_sub {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a y : V) :
    HasFDerivAt (fun z : V ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) (innerSL ℝ (y - a)) y := by
  have hbi := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V)).hasFDerivAt (y - a, y - a)
  have hsub : HasFDerivAt (fun z : V ↦ z - a) (ContinuousLinearMap.id ℝ V) y :=
    (ContinuousLinearMap.id ℝ V).hasFDerivAt.sub_const a
  have hpair := hsub.prodMk hsub
  have heq : (fun z : V ↦ ‖z - a‖ ^ 2) =
      ((fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) ∘ fun z : V ↦ (z - a, z - a)) := by
    ext z; exact (real_inner_self_eq_norm_sq (z - a)).symm
  have hsq : HasFDerivAt (fun z : V ↦ ‖z - a‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (y - a))) y := by
    rw [heq]
    refine (HasFDerivAt.comp (f := fun z : V ↦ (z - a, z - a)) y hbi hpair).congr_fderiv ?_
    ext w
    change ⟪y - a, w⟫_ℝ + ⟪w, y - a⟫_ℝ = ⟪(2 : ℝ) • (y - a), w⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm w (y - a)]; ring
  exact (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (by
    ext w
    change (1 / 2 : ℝ) * ⟪(2 : ℝ) • (y - a), w⟫_ℝ = ⟪y - a, w⟫_ℝ
    simp only [inner_smul_left, RCLike.conj_to_real]; ring)

private lemma contDiff_circleCon : ContDiff ℝ 2 circleCon := by
  have hnorm_sq : ContDiff ℝ 2 (fun y : R2 ↦ ‖y‖ ^ 2) := by
    have heq : (fun y : R2 ↦ ‖y‖ ^ 2) =
        ((fun p : R2 × R2 ↦ ⟪p.1, p.2⟫_ℝ) ∘ fun y ↦ (y, y)) := by
      ext y; exact (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := R2)).contDiff).comp
      (contDiff_id.prodMk contDiff_id)
  exact (contDiff_const.mul (hnorm_sq.sub contDiff_const)).smul contDiff_const

private lemma fderiv_circleCon (y : R2) :
    fderiv ℝ circleCon y = (innerSL ℝ y).smulRight oneR1 := by
  have h1 : HasFDerivAt (fun z : R2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ y) y := by
    simpa [sub_zero] using hasFDerivAt_half_norm_sq_sub (0 : R2) y
  have h2 : HasFDerivAt (fun z : R2 ↦ (1 / 2 : ℝ) * (‖z‖ ^ 2 - 1)) (innerSL ℝ y) y := by
    have heq : (fun z : R2 ↦ (1 / 2 : ℝ) * (‖z‖ ^ 2 - 1)) =
        fun z : R2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) := by ext z; ring
    rw [heq]
    exact h1.sub_const (1 / 2 : ℝ)
  exact (h2.smul_const oneR1).fderiv

private lemma cGradMul_circleCon (y : R2) (μ : R1) :
    cGradMul circleCon y μ = (μ 0) • y := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_cGradMul_left, fderiv_circleCon]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
  simp only [PiLp.smul_apply, oneR1, smul_eq_mul, mul_one]
  rw [inner_smul_left, RCLike.conj_to_real]
  ring

private lemma surjective_fderiv_circleCon {y : R2} (hy : ‖y‖ = 1) :
    Function.Surjective (fderiv ℝ circleCon y) := by
  intro u
  refine ⟨(u 0) • y, ?_⟩
  rw [fderiv_circleCon, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, hy, one_pow, mul_one]
  ext i; fin_cases i; simp [oneR1]

/-- On the unit circle $S^1 \subset \mathbb{R}^2$, for any $g \ne 0$ and constant
$C \in \mathbb{R}$, $-\|g\|^{-1} g$ is the *unique* local minimizer (and global minimizer) of
$y \mapsto \langle g, y\rangle + C$. -/
private lemma unique_localMinOn_affine_sphere {g : R2} (hg : g ≠ 0) (C : ℝ) :
    let yMin : R2 := -(‖g‖⁻¹) • g
    ‖yMin‖ = 1 ∧
    IsMinOn (fun y : R2 ↦ ⟪g, y⟫_ℝ + C) (Metric.sphere (0 : R2) 1) yMin ∧
    ∀ y ∈ Metric.sphere (0 : R2) 1,
      IsLocalMinOn (fun z : R2 ↦ ⟪g, z⟫_ℝ + C) (Metric.sphere (0 : R2) 1) y →
      y = yMin := by
  intro yMin
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hyMin_norm : ‖yMin‖ = 1 := by
    dsimp [yMin]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hg_pos),
      inv_mul_cancel₀ hg_pos.ne']
  have hglobal : IsMinOn (fun y : R2 ↦ ⟪g, y⟫_ℝ + C) (Metric.sphere (0 : R2) 1) yMin := by
    intro y hy
    have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
    have hval : ⟪g, yMin⟫_ℝ = -‖g‖ := by
      dsimp [yMin]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    have hcs : -‖g‖ ≤ ⟪g, y⟫_ℝ := by
      have h := real_inner_le_norm (-g) y
      rw [inner_neg_left, norm_neg, hy1, mul_one] at h
      linarith
    change ⟪g, yMin⟫_ℝ + C ≤ ⟪g, y⟫_ℝ + C
    linarith
  refine ⟨hyMin_norm, hglobal, fun y hy_mem hy_loc ↦ ?_⟩
  have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy_mem
  have hy_sq : (y 0) ^ 2 + (y 1) ^ 2 = 1 := by
    have h := norm_sq_r2 y; rw [hy1, one_pow] at h; exact h.symm
  let w : R2 := WithLp.toLp 2 ![-(y 1), y 0]
  have hw0 : w 0 = -(y 1) := rfl
  have hw1 : w 1 = y 0 := rfl
  have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by
    change (-(y 1)) ^ 2 + (y 0) ^ 2 = 1
    linarith
  have hyw : ⟪y, w⟫_ℝ = 0 := by
    rw [inner_r2]
    change y 0 * -(y 1) + y 1 * y 0 = 0
    ring
  let γ : ℝ → R2 := fun s ↦ ((1 - s ^ 2) / (1 + s ^ 2)) • y + (2 * s / (1 + s ^ 2)) • w
  have hγ_mem : ∀ s : ℝ, γ s ∈ Metric.sphere (0 : R2) 1 := fun s ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hsq : ‖γ s‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_r2]
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w]
      have hcoef : ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 + (2 * s / (1 + s ^ 2)) ^ 2 = 1 := by
        field_simp [hpos.ne']; ring
      calc (((1 - s ^ 2) / (1 + s ^ 2)) * y 0 + (2 * s / (1 + s ^ 2)) * -(y 1)) ^ 2 +
            (((1 - s ^ 2) / (1 + s ^ 2)) * y 1 + (2 * s / (1 + s ^ 2)) * y 0) ^ 2
          = (((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 + (2 * s / (1 + s ^ 2)) ^ 2) *
              ((y 0) ^ 2 + (y 1) ^ 2) := by ring
        _ = 1 ^ 2 := by rw [hcoef, hy_sq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hγ_dist : ∀ s : ℝ, dist (γ s) y ≤ 2 * |s| := fun s ↦ by
    rw [dist_eq_norm]
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hsub : γ s - y = (-2 * s ^ 2 / (1 + s ^ 2)) • y + (2 * s / (1 + s ^ 2)) • w := by
      ext i
      simp only [γ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hpos.ne']; ring
    rw [hsub]
    have hsq : ‖(-2 * s ^ 2 / (1 + s ^ 2)) • y + (2 * s / (1 + s ^ 2)) • w‖ ^ 2 ≤
        (2 * |s|) ^ 2 := by
      rw [norm_sq_r2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0, hw1]
      have h1 : ((-2 * s ^ 2 / (1 + s ^ 2)) * y 0 + (2 * s / (1 + s ^ 2)) * -(y 1)) ^ 2 +
          ((-2 * s ^ 2 / (1 + s ^ 2)) * y 1 + (2 * s / (1 + s ^ 2)) * y 0) ^ 2 =
          ((-2 * s ^ 2 / (1 + s ^ 2)) ^ 2 + (2 * s / (1 + s ^ 2)) ^ 2) *
            ((y 0) ^ 2 + (y 1) ^ 2) := by ring
      rw [h1, hy_sq, mul_one, mul_pow, sq_abs]
      have hfrac : (-2 * s ^ 2 / (1 + s ^ 2)) ^ 2 + (2 * s / (1 + s ^ 2)) ^ 2 =
          4 * s ^ 2 / (1 + s ^ 2) := by field_simp [hpos.ne']; ring
      rw [hfrac, div_le_iff₀ hpos]
      nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hy_loc
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hy_loc
  have hineq : ∀ s : ℝ, |s| < r₀ / 4 →
      0 ≤ (2 * s / (1 + s ^ 2)) * (⟪g, w⟫_ℝ - s * ⟪g, y⟫_ℝ) := by
    intro s hs
    have hd : dist (γ s) y < r₀ := lt_of_le_of_lt (hγ_dist s) (by linarith)
    have hle := hball hd (hγ_mem s)
    have hdiff : (⟪g, γ s⟫_ℝ + C) - (⟪g, y⟫_ℝ + C) =
        (2 * s / (1 + s ^ 2)) * (⟪g, w⟫_ℝ - s * ⟪g, y⟫_ℝ) := by
      have hpos : 0 < 1 + s ^ 2 := by positivity
      dsimp only [γ]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      field_simp [hpos.ne']; ring
    linarith
  have hgw0 : ⟪g, w⟫_ℝ = 0 := by
    by_contra hne
    rcases lt_trichotomy ⟪g, w⟫_ℝ 0 with hlt | h0 | hgt
    · let s : ℝ := min (r₀ / 8) (-⟪g, w⟫_ℝ / (2 * (|⟪g, y⟫_ℝ| + 1)))
      have hs_pos : 0 < s := lt_min (by positivity) (div_pos (by linarith) (by positivity))
      have hs_abs : |s| < r₀ / 4 := by
        rw [abs_of_pos hs_pos]; linarith [min_le_left (r₀ / 8)
          (-⟪g, w⟫_ℝ / (2 * (|⟪g, y⟫_ℝ| + 1)))]
      have hs_bound : s * |⟪g, y⟫_ℝ| < -⟪g, w⟫_ℝ := by
        have hle : s ≤ -⟪g, w⟫_ℝ / (2 * (|⟪g, y⟫_ℝ| + 1)) := min_le_right _ _
        have hm := mul_le_mul_of_nonneg_right hle (abs_nonneg ⟪g, y⟫_ℝ)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hm
        nlinarith [abs_nonneg ⟪g, y⟫_ℝ]
      have hs_prod : s * ⟪g, y⟫_ℝ ≤ s * |⟪g, y⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hs_pos.le
      have hneg_fac : ⟪g, w⟫_ℝ - s * ⟪g, y⟫_ℝ < 0 := by
        have hneg_prod : -(s * |⟪g, y⟫_ℝ|) ≤ s * ⟪g, y⟫_ℝ := by
          have h := mul_le_mul_of_nonneg_left (neg_abs_le ⟪g, y⟫_ℝ) hs_pos.le
          rwa [mul_neg] at h
        linarith
      have hpos_fac : 0 < 2 * s / (1 + s ^ 2) := by positivity
      have h := hineq s hs_abs
      nlinarith [mul_neg_of_pos_of_neg hpos_fac hneg_fac]
    · exact hne h0
    · let s₀ : ℝ := min (r₀ / 8) (⟪g, w⟫_ℝ / (2 * (|⟪g, y⟫_ℝ| + 1)))
      have hs₀_pos : 0 < s₀ := lt_min (by positivity) (div_pos hgt (by positivity))
      let s : ℝ := -s₀
      have hs_abs : |s| < r₀ / 4 := by
        dsimp [s]; rw [abs_neg, abs_of_pos hs₀_pos]
        linarith [min_le_left (r₀ / 8) (⟪g, w⟫_ℝ / (2 * (|⟪g, y⟫_ℝ| + 1)))]
      have hs₀_bound : s₀ * |⟪g, y⟫_ℝ| < ⟪g, w⟫_ℝ := by
        have hle : s₀ ≤ ⟪g, w⟫_ℝ / (2 * (|⟪g, y⟫_ℝ| + 1)) := min_le_right _ _
        have hm := mul_le_mul_of_nonneg_right hle (abs_nonneg ⟪g, y⟫_ℝ)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hm
        nlinarith [abs_nonneg ⟪g, y⟫_ℝ]
      have hpos_fac : 0 < ⟪g, w⟫_ℝ - s * ⟪g, y⟫_ℝ := by
        dsimp [s]
        rw [neg_mul, sub_neg_eq_add]
        have hle : -(s₀ * |⟪g, y⟫_ℝ|) ≤ s₀ * ⟪g, y⟫_ℝ := by
          have h := mul_le_mul_of_nonneg_left (neg_abs_le ⟪g, y⟫_ℝ) hs₀_pos.le
          rwa [mul_neg] at h
        linarith
      have hneg_fac : 2 * s / (1 + s ^ 2) < 0 := by
        dsimp [s]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      have h := hineq s hs_abs
      nlinarith [mul_neg_of_neg_of_pos hneg_fac hpos_fac]
  have hgy_le : ⟪g, y⟫_ℝ ≤ 0 := by
    let s : ℝ := r₀ / 8
    have hs_pos : 0 < s := by positivity
    have hs_abs : |s| < r₀ / 4 := by rw [abs_of_pos hs_pos]; dsimp only [s]; linarith
    have h := hineq s hs_abs
    rw [hgw0, zero_sub] at h
    have hfac : 0 < 2 * s ^ 2 / (1 + s ^ 2) := by positivity
    have hrew : (2 * s / (1 + s ^ 2)) * -(s * ⟪g, y⟫_ℝ) =
        -((2 * s ^ 2 / (1 + s ^ 2)) * ⟪g, y⟫_ℝ) := by ring
    rw [hrew] at h
    by_contra! hpos
    have hprod : 0 < (2 * s ^ 2 / (1 + s ^ 2)) * ⟪g, y⟫_ℝ := mul_pos hfac hpos
    linarith
  have hg_decomp : g = ⟪g, y⟫_ℝ • y := by
    ext i
    have h0 := hgw0
    rw [inner_r2, hw0, hw1] at h0
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [PiLp.smul_apply, smul_eq_mul, inner_r2]
      linear_combination -(g 0 * hy_sq) - y 1 * h0
    · simp only [PiLp.smul_apply, smul_eq_mul, inner_r2]
      linear_combination -(g 1 * hy_sq) + y 0 * h0
  have hnorm_g : ‖g‖ = -⟪g, y⟫_ℝ := by
    conv_lhs => rw [hg_decomp]
    rw [norm_smul, hy1, mul_one, Real.norm_eq_abs, abs_of_nonpos hgy_le]
  change y = -(‖g‖⁻¹) • g
  nth_rw 2 [hg_decomp]
  rw [hnorm_g, smul_smul]
  have h1 : -((-⟪g, y⟫_ℝ)⁻¹) * ⟪g, y⟫_ℝ = 1 := by
    have hgy_ne : ⟪g, y⟫_ℝ ≠ 0 := by linarith
    field_simp [hgy_ne]
  rw [h1, one_smul]

private def xStarCircle : BlockVec (fun _ : Fin 2 ↦ 2) :=
  WithLp.toLp 2 fun t ↦ if t = 0 then e0 else e1

private def circleProblem : BlockEqProblem 2 (fun _ ↦ 2) (fun _ ↦ 1) 2 where
  X := fun _ ↦ {y : R2 | circleCon y = 0}
  f := fun t y ↦ (1 / 2 : ℝ) * ‖y - xStarCircle t‖ ^ 2
  A := fun _ ↦ 1
  b := e0 + e1
  c := fun _ ↦ circleCon

private lemma circleProblem_A_apply (t : Fin 2) (v : R2) :
    (circleProblem.A t).toEuclideanLin v = v := by
  ext i; fin_cases i <;> simp [circleProblem]

private lemma circleProblem_adj_apply (t : Fin 2) (v : R2) :
    adjointMulVec (circleProblem.A t) v = v := by
  apply ext_inner_right ℝ; intro w
  rw [inner_adjointMulVec_left, circleProblem_A_apply]

private lemma circleProblem_couplingMap (x : BlockVec (fun _ : Fin 2 ↦ 2)) :
    circleProblem.couplingMap x = x 0 + x 1 := by
  rw [BlockProblem.couplingMap_apply, Fin.sum_univ_two,
    circleProblem_A_apply, circleProblem_A_apply]

private lemma circleProblem_gradient_f (t : Fin 2) (y : R2) :
    gradient (circleProblem.f t) y = y - xStarCircle t := by
  have hfd : HasFDerivAt (circleProblem.f t)
      (InnerProductSpace.toDual ℝ R2 (y - xStarCircle t)) y :=
    (hasFDerivAt_half_norm_sq_sub (xStarCircle t) y).congr_fderiv (by ext v; rfl)
  exact HasGradientAt.gradient hfd

private lemma circleProblem_assumptions :
    circleProblem.HasStandingAssumptions ∧
    circleProblem.HasEqualityConstraints ∧
    (∀ θ > 0, circleProblem.HasPenalizedLICQ θ xStarCircle 0) ∧
    (∀ θ > 0, circleProblem.HasPenalizedSSOSC θ xStarCircle 0 0 0) := by
  have hxStar_mem : ∀ t : Fin 2, xStarCircle t ∈ circleProblem.X t := fun t ↦ by
    fin_cases t
    · simp [circleProblem, xStarCircle, circleCon_eq_zero_iff, norm_e0]
    · simp [circleProblem, xStarCircle, circleCon_eq_zero_iff, norm_e1]
  have hf_cd : ∀ t : Fin 2, ContDiff ℝ 2 (circleProblem.f t) := fun t ↦ by
    have hnorm_sq : ContDiff ℝ 2 (fun y : R2 ↦ ‖y - xStarCircle t‖ ^ 2) := by
      have heq : (fun y : R2 ↦ ‖y - xStarCircle t‖ ^ 2) =
          ((fun p : R2 × R2 ↦ ⟪p.1, p.2⟫_ℝ) ∘ fun y ↦ (y - xStarCircle t, y - xStarCircle t)) := by
        ext y; exact (real_inner_self_eq_norm_sq (y - xStarCircle t)).symm
      rw [heq]
      exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := R2)).contDiff).comp
        ((contDiff_id.sub contDiff_const).prodMk (contDiff_id.sub contDiff_const))
    exact contDiff_const.mul hnorm_sq
  have hStand : circleProblem.HasStandingAssumptions := by
    refine ⟨by omega, fun _ ↦ ?_, hf_cd, ?_,
      ⟨xStarCircle, hxStar_mem, by rw [circleProblem_couplingMap]; rfl⟩⟩
    · change ({y : R2 | circleCon y = 0}).Nonempty ∧ IsCompact {y : R2 | circleCon y = 0}
      rw [circleSet_eq_sphere]
      exact ⟨⟨e0, by simp [norm_e0]⟩, isCompact_sphere 0 1⟩
    · intro y
      refine ⟨WithLp.toLp 2 fun t ↦ if t = 0 then y else 0, ?_⟩
      rw [circleProblem_couplingMap]; simp
  have hEq : circleProblem.HasEqualityConstraints := ⟨fun _ ↦ rfl, fun _ ↦ contDiff_circleCon⟩
  have hLICQ : ∀ θ > 0, circleProblem.HasPenalizedLICQ θ xStarCircle 0 := fun θ hθ ↦ by
    refine ⟨hxStar_mem, by rw [circleProblem_couplingMap, add_zero]; rfl, ?_, ?_⟩
    · refine IsMinOn.isLocalMinOn fun xz _ ↦ ?_
      change (∑ t : Fin 2, circleProblem.f t (xStarCircle t)) + (θ / 2) * ‖(0 : R2)‖ ^ 2 ≤
        (∑ t : Fin 2, circleProblem.f t (xz.fst t)) + (θ / 2) * ‖xz.snd‖ ^ 2
      have h0 :
          (∑ t : Fin 2, circleProblem.f t (xStarCircle t)) + (θ / 2) * ‖(0 : R2)‖ ^ 2 = 0 := by
        simp [circleProblem]
      rw [h0]
      refine add_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (by positivity)
      dsimp [circleProblem]; positivity
    · intro uv
      let u0 : ℝ := uv.fst 0 0
      let u1 : ℝ := uv.fst 1 0
      let v : R2 := uv.snd
      let w0 : R2 := WithLp.toLp 2 ![u0, v 1 - u1]
      let w1 : R2 := WithLp.toLp 2 ![v 0 - u0, u1]
      let w : BlockVec (fun _ : Fin 2 ↦ 2) := WithLp.toLp 2 fun t ↦ if t = 0 then w0 else w1
      refine ⟨w, congr_arg (WithLp.toLp 2) (Prod.ext ?_ ?_)⟩
      · ext t i
        fin_cases t <;> fin_cases i
        · simp [circleProblem, fderiv_circleCon, xStarCircle, w, w0, inner_r2, e0, oneR1, u0]
        · simp [circleProblem, fderiv_circleCon, xStarCircle, w, w1, inner_r2, e1, oneR1, u1]
      · change (circleProblem.constraintJacobian xStarCircle w).snd = uv.snd
        rw [BlockEqProblem.constraintJacobian_snd, circleProblem_couplingMap]
        ext j; fin_cases j <;> simp [w, w0, w1, v]
  have hSSOSC : ∀ θ > 0, circleProblem.HasPenalizedSSOSC θ xStarCircle 0 0 0 := fun θ hθ ↦ by
    refine ⟨fun t ↦ ?_, by simp, fun wx wz _ _ hne ↦ ?_⟩
    · rw [circleProblem_gradient_f, sub_self, zero_add]
      change cGradMul circleCon (xStarCircle t) 0 + adjointMulVec (circleProblem.A t) 0 = 0
      rw [cGradMul_circleCon, circleProblem_adj_apply]
      simp
    · have hL_eq : (fun x : BlockVec (fun _ : Fin 2 ↦ 2) ↦ circleProblem.fullLagrangian x 0 0) =
          fun x ↦ (1 / 2 : ℝ) * ‖x - xStarCircle‖ ^ 2 := by
        ext x
        rw [BlockEqProblem.fullLagrangian_apply, inner_zero_left, add_zero, Fin.sum_univ_two,
          PiLp.norm_sq_eq_of_L2 _ (x - xStarCircle), Fin.sum_univ_two]
        simp only [circleProblem, WithLp.ofLp_zero, Pi.zero_apply, inner_zero_left, add_zero,
          PiLp.sub_apply]
        ring
      rw [hL_eq]
      have hd1 : (fderiv ℝ (fun x : BlockVec (fun _ : Fin 2 ↦ 2) ↦
            (1 / 2 : ℝ) * ‖x - xStarCircle‖ ^ 2)) =
          fun x ↦ (innerSL ℝ (E := BlockVec (fun _ : Fin 2 ↦ 2))) x -
            innerSL ℝ xStarCircle := by
        ext x u
        rw [(hasFDerivAt_half_norm_sq_sub xStarCircle x).fderiv, map_sub]
      rw [hd1]
      have hd2 :=
        (((innerSL ℝ (E := BlockVec (fun _ : Fin 2 ↦ 2))).hasFDerivAt
          (x := xStarCircle)).sub_const (innerSL ℝ xStarCircle)).fderiv
      rw [hd2, innerSL_apply_apply, real_inner_self_eq_norm_sq]
      rcases hne with hwx | hwz
      · have hp : 0 < ‖wx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hwx)
        nlinarith [sq_nonneg ‖wz‖]
      · have hp : 0 < ‖wz‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hwz)
        nlinarith [sq_nonneg ‖wx‖, mul_pos hθ hp]
  exact ⟨hStand, hEq, hLICQ, hSSOSC⟩

/-- Affine tilt vector $g_t(\mathrm{prev})$ governing the $t$-th circle subproblem objective on
$S^1$. -/
private def circleTilt (ρ τ_x : ℝ) (prev : BlockIterate 2 (fun _ ↦ 2) 2) (t : Fin 2) : R2 :=
  -xStarCircle t + prev.lam +
    ρ • (circleProblem.couplingMapExcept t prev.x + prev.z - circleProblem.b) -
    τ_x • prev.x t

private def circleStepIter (ρ θ τ_x τ_z : ℝ)
    (prev : BlockIterate 2 (fun _ ↦ 2) 2) : BlockIterate 2 (fun _ ↦ 2) 2 :=
  let xNext : BlockVec (fun _ : Fin 2 ↦ 2) := WithLp.toLp 2 fun t ↦
    let g := circleTilt ρ τ_x prev t
    @ite _ (g = 0) (Classical.propDecidable _) (prev.x t) (-(‖g‖⁻¹) • g)
  let zNext : R2 :=
    (τ_z + ρ + θ)⁻¹ • (τ_z • prev.z - ρ • (circleProblem.couplingMap xNext - circleProblem.b) -
      prev.lam)
  let lamNext : R2 := prev.lam + ρ • (circleProblem.couplingMap xNext + zNext - circleProblem.b)
  ⟨xNext, zNext, lamNext⟩

private def circleGenSeq (ρ θ τ_x τ_z : ℝ) (init : BlockIterate 2 (fun _ ↦ 2) 2) :
    ℕ → BlockIterate 2 (fun _ ↦ 2) 2
  | 0 => init
  | k + 1 => circleStepIter ρ θ τ_x τ_z (circleGenSeq ρ θ τ_x τ_z init k)

private lemma circleGenSeq_valid (ρ θ τ_x τ_z : ℝ)
    (init : BlockIterate 2 (fun _ ↦ 2) 2) (hinit : ∀ t, init.x t ∈ circleProblem.X t) :
    circleGenSeq ρ θ τ_x τ_z init 0 = init ∧
    circleProblem.IsJacobiSeq ρ θ τ_x τ_z (circleGenSeq ρ θ τ_x τ_z init) ∧
    circleProblem.HasSubproblemLICQ (circleGenSeq ρ θ τ_x τ_z init) ∧
    circleProblem.HasRegularSubproblemSelection ρ τ_x xStarCircle
      (circleGenSeq ρ θ τ_x τ_z init) := by
  classical
  let seq := circleGenSeq ρ θ τ_x τ_z init
  have hsubObj_affine : ∀ (prev : BlockIterate 2 (fun _ ↦ 2) 2) (t : Fin 2),
      ∃ C : ℝ, ∀ y ∈ circleProblem.X t,
        circleProblem.blockAugLag ρ t prev.x prev.z prev.lam y +
          (τ_x / 2) * ‖(circleProblem.A t).toEuclideanLin (y - prev.x t)‖ ^ 2 =
        ⟪circleTilt ρ τ_x prev t, y⟫_ℝ + C := fun prev t ↦ by
    let c := circleProblem.couplingMapExcept t prev.x + prev.z - circleProblem.b
    refine ⟨(1 / 2 : ℝ) * (1 + ‖xStarCircle t‖ ^ 2) +
      (ρ / 2) * (1 + ‖c‖ ^ 2) + (τ_x / 2) * (1 + ‖prev.x t‖ ^ 2), fun y hy ↦ ?_⟩
    have hy1 : ‖y‖ = 1 := (circleCon_eq_zero_iff y).1 hy
    have hy_sq : ‖y‖ ^ 2 = 1 := by rw [hy1, one_pow]
    have hyc : y + circleProblem.couplingMapExcept t prev.x + prev.z - circleProblem.b =
        y + c := by
      dsimp only [c]; abel
    rw [BlockProblem.blockAugLag_apply, circleProblem_A_apply, circleProblem_A_apply, hyc]
    change (1 / 2 : ℝ) * ‖y - xStarCircle t‖ ^ 2 + ⟪prev.lam, y⟫_ℝ +
      (ρ / 2) * ‖y + c‖ ^ 2 + (τ_x / 2) * ‖y - prev.x t‖ ^ 2 = _
    rw [norm_sub_sq_real y (xStarCircle t), norm_add_sq_real y c, norm_sub_sq_real y (prev.x t),
      hy_sq, real_inner_comm (xStarCircle t) y, real_inner_comm c y, real_inner_comm (prev.x t) y]
    dsimp only [circleTilt, c]
    simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_neg_left,
      RCLike.conj_to_real]
    ring
  have hstep_all : ∀ prev : BlockIterate 2 (fun _ ↦ 2) 2,
      (∀ t, prev.x t ∈ circleProblem.X t) →
      circleProblem.IsJacobiStep ρ θ τ_x τ_z prev (circleStepIter ρ θ τ_x τ_z prev) ∧
      ∀ (t : Fin 2) (y : R2), y ∈ circleProblem.X t →
        IsLocalMinOn (fun x_t ↦ circleProblem.blockAugLag ρ t prev.x prev.z prev.lam x_t +
            (τ_x / 2) * ‖(circleProblem.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2)
          (circleProblem.X t) y →
        ‖(circleStepIter ρ θ τ_x τ_z prev).x t - prev.x t‖ ≤ ‖y - prev.x t‖ := by
    intro prev hprev_mem
    obtain ⟨C_fn, hC_eq⟩ := Classical.axiomOfChoice (fun t ↦ hsubObj_affine prev t)
    have hxt_props : ∀ t : Fin 2,
        let xt := (circleStepIter ρ θ τ_x τ_z prev).x t
        xt ∈ circleProblem.X t ∧
        (∀ y ∈ circleProblem.X t,
          circleProblem.blockAugLag ρ t prev.x prev.z prev.lam xt +
            (τ_x / 2) * ‖(circleProblem.A t).toEuclideanLin (xt - prev.x t)‖ ^ 2 ≤
          circleProblem.blockAugLag ρ t prev.x prev.z prev.lam y +
            (τ_x / 2) * ‖(circleProblem.A t).toEuclideanLin (y - prev.x t)‖ ^ 2) ∧
        (∀ y ∈ circleProblem.X t,
          IsLocalMinOn (fun x_t ↦ circleProblem.blockAugLag ρ t prev.x prev.z prev.lam x_t +
              (τ_x / 2) * ‖(circleProblem.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2)
            (circleProblem.X t) y →
          ‖xt - prev.x t‖ ≤ ‖y - prev.x t‖) := fun t ↦ by
      let g := circleTilt ρ τ_x prev t
      have hxt_def : (circleStepIter ρ θ τ_x τ_z prev).x t =
          if g = 0 then prev.x t else -(‖g‖⁻¹) • g := by
        simp [circleStepIter, g]
      by_cases hg0 : g = 0
      · have hxt_eq : (circleStepIter ρ θ τ_x τ_z prev).x t = prev.x t := by
          rw [hxt_def, ite_eq_left hg0]
        refine ⟨hxt_eq ▸ hprev_mem t, fun y hy ↦ ?_, fun y _ _ ↦ ?_⟩
        · rw [hC_eq t _ (hxt_eq ▸ hprev_mem t), hC_eq t y hy]
          simp [g, hg0]
        · rw [hxt_eq, sub_self, norm_zero]
          exact norm_nonneg _
      · have hxt_eq : (circleStepIter ρ θ τ_x τ_z prev).x t = -(‖g‖⁻¹) • g := by
          rw [hxt_def, ite_eq_right hg0]
        obtain ⟨hnorm1, hmin_sph, huniq_sph⟩ := unique_localMinOn_affine_sphere hg0 (C_fn t)
        have hmem_X : -(‖g‖⁻¹) • g ∈ circleProblem.X t :=
          (circleCon_eq_zero_iff _).2 hnorm1
        refine ⟨hxt_eq ▸ hmem_X, fun y hy ↦ ?_, fun y hy hloc ↦ ?_⟩
        · rw [hC_eq t _ (hxt_eq ▸ hmem_X), hC_eq t y hy, hxt_eq]
          have hy_sph : y ∈ Metric.sphere (0 : R2) 1 := by
            rw [← circleSet_eq_sphere]; exact hy
          exact hmin_sph hy_sph
        · have hy_sph : y ∈ Metric.sphere (0 : R2) 1 := by
            rw [← circleSet_eq_sphere]; exact hy
          have hloc_aff : IsLocalMinOn (fun z : R2 ↦ ⟪g, z⟫_ℝ + C_fn t)
              (Metric.sphere (0 : R2) 1) y := by
            rw [← circleSet_eq_sphere]
            rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
            filter_upwards [hloc] with z hz hz_mem
            have h1 : circleProblem.blockAugLag ρ t prev.x prev.z prev.lam y +
                (τ_x / 2) * ‖(circleProblem.A t).toEuclideanLin (y - prev.x t)‖ ^ 2 ≤
              circleProblem.blockAugLag ρ t prev.x prev.z prev.lam z +
                (τ_x / 2) * ‖(circleProblem.A t).toEuclideanLin (z - prev.x t)‖ ^ 2 := hz hz_mem
            rw [hC_eq t y hy, hC_eq t z hz_mem] at h1
            exact h1
          have hy_eq := huniq_sph y hy_sph hloc_aff
          rw [hxt_eq, hy_eq]
    refine ⟨?_, fun t y hy hloc ↦ (hxt_props t).2.2 y hy hloc⟩
    rw [BlockProblem.isJacobiStep_iff]
    refine ⟨fun t ↦ (hxt_props t).1, fun t ↦ ?_, fun t ↦ ?_, rfl, rfl⟩
    · exact IsMinOn.isLocalMinOn fun y hy ↦ (hxt_props t).2.1 y hy
    · have hle := (hxt_props t).2.1 (prev.x t) (hprev_mem t)
      simpa [sub_self] using hle
  have hmem_all : ∀ k : ℕ, ∀ t : Fin 2, (seq k).x t ∈ circleProblem.X t := by
    intro k
    induction k with
    | zero => exact hinit
    | succ k ih => exact (hstep_all (seq k) ih).1.mem_X
  have hinj_A : ∀ t : Fin 2, Function.Injective (circleProblem.A t).toEuclideanLin := fun t ↦ by
    intro u v huv
    rw [circleProblem_A_apply, circleProblem_A_apply] at huv
    exact huv
  refine ⟨rfl, ⟨hinit, fun k ↦ (hstep_all (seq k) (hmem_all k)).1⟩,
    fun k _ t ↦ surjective_fderiv_circleCon ((circleCon_eq_zero_iff _).1 (hmem_all k t)),
    fun j t y hy hloc ↦ ?_⟩
  simp only [hinj_A t, ↓reduceIte]
  exact (hstep_all (seq j) (hmem_all j)).2 t y hy hloc

/-- **Counterexample to the printed $-\rho A_t^\top \Delta z^k$ sign in Equation (15b) and
Lemma 6** (`algorithm.tex:153`, `local_convergence.tex:51-56`): on the coupled unit-circle problem
`circleProblem`, all standing and local assumptions `(A1)–(A7)` hold, `etaX > 0` and `etaZ > 0`
hold at `(θ, ρ, τ_x, τ_z) = (1, 64, 256, 2)`, and for *every* choice of sensitivity radii
`ε₁, ε₂ > 0` and sensitivity maps `(xHat, zHat, muHat, lamHat)` solving the KKT system of $S(p, d)$
on `B_{ε₁}(0)` (as provided by Lemma 5), there exists a valid Algorithm 1 trajectory `seq`
satisfying `(A8)` and `(A9)` such that at `k = 1`, `(p¹, d_printed¹) ∈ B_{ε₁}(0)` and
`(x¹, z¹, μ¹, λ¹)` lies within `ε₂` of `(x*, z*, μ*, λ*)`, yet `(x¹, z¹)` is not a KKT point of
`S(p¹, d_printed¹)` for *any* multiplier `μBar`, and `(xHat, zHat, muHat, lamHat)` evaluated at
`(p¹, d_printed¹)` does *not* equal `(x¹, z¹, μ¹, λ¹)`. -/
theorem exists_counterexample_printed_dualPerturbX_sign :
    ∃ (E : BlockEqProblem 2 (fun _ ↦ 2) (fun _ ↦ 1) 2)
      (xStar : BlockVec (fun _ : Fin 2 ↦ 2)) (zStar : DualVec 2)
      (muStar : BlockEqMult (fun _ : Fin 2 ↦ 1)) (lamStar : DualVec 2)
      (ρ θ τ_x τ_z : ℝ),
      E.HasStandingAssumptions ∧
      E.HasEqualityConstraints ∧
      (∀ θ' > 0, E.HasPenalizedLICQ θ' xStar zStar) ∧
      (∀ θ' > 0, E.HasPenalizedSSOSC θ' xStar zStar muStar lamStar) ∧
      0 < ρ ∧ 0 < θ ∧ 0 < τ_x ∧ 0 < τ_z ∧
      0 < etaX 2 ρ τ_x ∧ 0 < etaZ θ ρ τ_z ∧
      ∀ (ε₁ ε₂ : ℝ), 0 < ε₁ → 0 < ε₂ →
        ∀ (xHat : PerturbParamVec (fun _ : Fin 2 ↦ 2) 2 → BlockVec (fun _ : Fin 2 ↦ 2))
          (zHat : PerturbParamVec (fun _ : Fin 2 ↦ 2) 2 → DualVec 2)
          (muHat : PerturbParamVec (fun _ : Fin 2 ↦ 2) 2 → BlockEqMult (fun _ : Fin 2 ↦ 1))
          (lamHat : PerturbParamVec (fun _ : Fin 2 ↦ 2) 2 → DualVec 2),
          (∀ pd ∈ Metric.ball (0 : PerturbParamVec (fun _ : Fin 2 ↦ 2) 2) ε₁,
            (E.perturbedNLP θ pd.fst pd.snd).IsKKTPoint (WithLp.toLp 2 (xHat pd, zHat pd))
              (packFullMult (muHat pd) (lamHat pd)) isEmptyElim) →
          ∃ (seq : ℕ → BlockIterate 2 (fun _ ↦ 2) 2)
            (μ₁ : BlockEqMult (fun _ : Fin 2 ↦ 1)),
            E.IsJacobiSeq ρ θ τ_x τ_z seq ∧
            E.HasSubproblemLICQ seq ∧
            E.HasRegularSubproblemSelection ρ τ_x xStar seq ∧
            (∀ t, gradient (E.f t) ((seq 1).x t) + cGradMul (E.c t) ((seq 1).x t) (μ₁ t) +
              adjointMulVec (E.A t) (seq 1).lam -
              E.dualPerturbX ρ τ_x t (deltaX seq 1) (deltaZ θ τ_z seq 1) = 0) ∧
            E.printedPerturbParam ρ θ τ_x τ_z seq 1 ∈
              Metric.ball (0 : PerturbParamVec (fun _ : Fin 2 ↦ 2) 2) ε₁ ∧
            ‖(seq 1).x - xStar‖ < ε₂ ∧ ‖(seq 1).z - zStar‖ < ε₂ ∧
            ‖μ₁ - muStar‖ < ε₂ ∧ ‖(seq 1).lam - lamStar‖ < ε₂ ∧
            (∀ μBar : BlockEqMult (fun _ : Fin 2 ↦ 1),
              ¬ (E.perturbedNLP θ
                  (E.printedPerturbParam ρ θ τ_x τ_z seq 1).fst
                  (E.printedPerturbParam ρ θ τ_x τ_z seq 1).snd).IsKKTPoint
                (WithLp.toLp 2 ((seq 1).x, (seq 1).z))
                (packFullMult μBar (seq 1).lam) isEmptyElim) ∧
            let pd_pr := E.printedPerturbParam ρ θ τ_x τ_z seq 1
            ¬ (xHat pd_pr = (seq 1).x ∧ zHat pd_pr = (seq 1).z ∧
                muHat pd_pr = μ₁ ∧ lamHat pd_pr = (seq 1).lam) := by
  obtain ⟨hStand, hEq, hLICQ, hSSOSC⟩ := circleProblem_assumptions
  let ρ : ℝ := 64
  let θ : ℝ := 1
  let τ_x : ℝ := 256
  let τ_z : ℝ := 2
  have hηx : 0 < etaX 2 ρ τ_x := by rw [etaX_def]; norm_num [ρ, τ_x]
  have hηz : 0 < etaZ θ ρ τ_z := by rw [etaZ_def]; norm_num [θ, ρ, τ_z]
  refine ⟨circleProblem, xStarCircle, 0, 0, 0, ρ, θ, τ_x, τ_z, hStand, hEq, hLICQ, hSSOSC,
    by norm_num [ρ], by norm_num [θ], by norm_num [τ_x], by norm_num [τ_z], hηx, hηz, ?_⟩
  intro ε₁ ε₂ hε₁ hε₂ xHat zHat muHat lamHat hkkt_hat
  let δ : ℝ := min 1 (min (ε₁ / 4) (ε₂ / 4))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ_lt_ε₁ : 2 * δ < ε₁ := by
    have h : δ ≤ ε₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_lt_ε₂ : δ < ε₂ := by
    have h : δ ≤ ε₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let init : BlockIterate 2 (fun _ ↦ 2) 2 := ⟨xStarCircle, δ • e0, -(ρ * δ) • e0⟩
  have hinit_mem : ∀ t : Fin 2, init.x t ∈ circleProblem.X t := (hLICQ 1 zero_lt_one).1
  let seq := circleGenSeq ρ θ τ_x τ_z init
  have hvalid := circleGenSeq_valid ρ θ τ_x τ_z init hinit_mem
  have hseq0 : seq 0 = init := rfl
  have hseq : circleProblem.IsJacobiSeq ρ θ τ_x τ_z seq := hvalid.2.1
  have hA8 : circleProblem.HasSubproblemLICQ seq := hvalid.2.2.1
  have hA9 : circleProblem.HasRegularSubproblemSelection ρ τ_x xStarCircle seq := hvalid.2.2.2
  -- Compute exact step `k = 1`: `x¹ = xStarCircle`
  have htilt_neg : ∀ t : Fin 2,
      circleTilt ρ τ_x init t = -((1 + τ_x + ρ : ℝ)) • xStarCircle t := fun t ↦ by
    dsimp only [circleTilt, init]
    have hex : circleProblem.couplingMapExcept t xStarCircle - circleProblem.b =
        -xStarCircle t := by
      rw [circleProblem.couplingMapExcept_eq_couplingMap_sub, circleProblem_couplingMap,
        circleProblem_A_apply]
      dsimp [circleProblem, xStarCircle]
      fin_cases t <;> (ext i; fin_cases i <;> simp [e0, e1])
    have hc_eq : circleProblem.couplingMapExcept t xStarCircle + δ • e0 - circleProblem.b =
        δ • e0 - xStarCircle t := by
      calc circleProblem.couplingMapExcept t xStarCircle + δ • e0 - circleProblem.b
          = δ • e0 + (circleProblem.couplingMapExcept t xStarCircle - circleProblem.b) := by abel
        _ = δ • e0 - xStarCircle t := by rw [hex]; abel
    rw [hc_eq]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hx1_eq : (seq 1).x = xStarCircle := by
    classical
    ext t i
    let g := circleTilt ρ τ_x init t
    have ht_def : (seq 1).x t = if g = 0 then init.x t else -(‖g‖⁻¹) • g := by
      simp [seq, circleGenSeq, circleStepIter, g]
    have hnorm_xt : ‖xStarCircle t‖ = 1 := by
      fin_cases t <;> simp [xStarCircle, norm_e0, norm_e1]
    have hc_pos : (0 : ℝ) < 1 + τ_x + ρ := by norm_num [τ_x, ρ]
    have hg_eq : g = -((1 + τ_x + ρ : ℝ)) • xStarCircle t := htilt_neg t
    have hg_ne : g ≠ 0 := by
      rw [hg_eq]
      intro h0
      have hn := congr_arg norm h0
      rw [norm_smul, hnorm_xt, mul_one, norm_zero, Real.norm_eq_abs, abs_neg,
        abs_of_pos hc_pos] at hn
      linarith
    have h1 : (seq 1).x t = xStarCircle t := by
      rw [ht_def, ite_eq_right hg_ne, hg_eq, norm_smul, hnorm_xt, mul_one, Real.norm_eq_abs,
        abs_neg, abs_of_pos hc_pos, smul_smul]
      have hinv : -((1 + τ_x + ρ)⁻¹) * -(1 + τ_x + ρ) = 1 := by field_simp [hc_pos.ne']
      rw [hinv, one_smul]
    exact congr_arg (fun v : R2 ↦ v i) h1
  have hz1_eq : (seq 1).z = ((66 / 67 : ℝ) * δ) • e0 := by
    have hz_step := (hseq.step 0).z_eq
    rw [hseq0, hx1_eq, circleProblem_couplingMap] at hz_step
    have hcoup0 : xStarCircle 0 + xStarCircle 1 - circleProblem.b = 0 := by
      dsimp [xStarCircle, circleProblem]; abel
    rw [hcoup0, smul_zero, sub_zero] at hz_step
    rw [hz_step]
    ext i; simp only [init, ρ, θ, τ_z, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hdz1_eq : deltaZ θ τ_z seq 1 = (-(1 / 67 : ℝ) * δ) • e0 := by
    rw [deltaZ_succ, hz1_eq, hseq0]
    ext i; simp only [init, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdx1_eq : deltaX seq 1 = 0 := by
    rw [deltaX_succ, hx1_eq, hseq0]; exact sub_self xStarCircle
  have hlam1_eq : (seq 1).lam = (-(64 / 67 : ℝ) * δ) • e0 := by
    have hl_step := (hseq.step 0).lam_eq
    rw [hseq0, hx1_eq, hz1_eq, circleProblem_couplingMap] at hl_step
    have hcoup_z : xStarCircle 0 + xStarCircle 1 + ((66 / 67 : ℝ) * δ) • e0 - circleProblem.b =
        ((66 / 67 : ℝ) * δ) • e0 := by
      dsimp [xStarCircle, circleProblem]; abel
    rw [hcoup_z] at hl_step
    rw [hl_step]
    ext i; simp only [init, ρ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hex_zero : ∀ t : Fin 2, circleProblem.couplingMapExcept t 0 = 0 :=
    circleProblem.couplingMapExcept_zero
  -- Subproblem KKT multiplier at `k = 1` is `μ₁ = 0`
  have hμ1_kkt : ∀ t : Fin 2,
      gradient (circleProblem.f t) ((seq 1).x t) +
        cGradMul (circleProblem.c t) ((seq 1).x t) ((0 : BlockEqMult (fun _ : Fin 2 ↦ 1)) t) +
        adjointMulVec (circleProblem.A t) (seq 1).lam -
        circleProblem.dualPerturbX ρ τ_x t (deltaX seq 1) (deltaZ θ τ_z seq 1) = 0 := fun t ↦ by
    rw [hx1_eq, circleProblem_gradient_f, sub_self, zero_add]
    change cGradMul circleCon (xStarCircle t) 0 + adjointMulVec (circleProblem.A t) (seq 1).lam -
      circleProblem.dualPerturbX ρ τ_x t (deltaX seq 1) (deltaZ θ τ_z seq 1) = 0
    rw [cGradMul_circleCon, WithLp.ofLp_zero, Pi.zero_apply, zero_smul, zero_add,
      circleProblem_adj_apply, BlockProblem.dualPerturbX_apply, hdx1_eq, hex_zero, map_zero,
      smul_zero, zero_add, WithLp.ofLp_zero, Pi.zero_apply, map_zero, map_zero, smul_zero, sub_zero,
      circleProblem_adj_apply, hlam1_eq, hdz1_eq]
    ext i
    simp only [ρ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
    ring
  -- Printed perturbation norm `< ε₁`
  let pd_pr := circleProblem.printedPerturbParam ρ θ τ_x τ_z seq 1
  have hp1_eq : circleProblem.primalPerturb (seq 1) = ((66 / 67 : ℝ) * δ) • e0 := by
    rw [BlockProblem.primalPerturb_apply, hx1_eq, hz1_eq, circleProblem_couplingMap]
    dsimp [xStarCircle, circleProblem]; abel
  have hdpr_t : ∀ t : Fin 2,
      circleProblem.printedDualPerturbX ρ τ_x t (deltaX seq 1) (deltaZ θ τ_z seq 1) =
        ((64 / 67 : ℝ) * δ) • e0 := fun t ↦ by
    rw [BlockProblem.printedDualPerturbX, hdx1_eq, hex_zero, map_zero, smul_zero,
      WithLp.ofLp_zero, Pi.zero_apply, map_zero, map_zero, smul_zero, sub_zero, zero_sub,
      circleProblem_adj_apply, hdz1_eq]
    ext i; simp only [ρ, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdz_p : dualPerturbZ τ_z (deltaZ θ τ_z seq 1) = ((2 / 67 : ℝ) * δ) • e0 := by
    rw [dualPerturbZ_apply, hdz1_eq]
    ext i; simp only [τ_z, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpd_pr_ball : pd_pr ∈ Metric.ball (0 : PerturbParamVec (fun _ : Fin 2 ↦ 2) 2) ε₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖pd_pr‖ ^ 2 < (2 * δ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      dsimp only [pd_pr, BlockProblem.printedPerturbParam]
      have hp_n : ‖circleProblem.primalPerturb (seq 1)‖ = (66 / 67 : ℝ) * δ := by
        rw [hp1_eq, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hd_sq : ‖WithLp.toLp 2
            (WithLp.toLp 2 (fun t ↦ circleProblem.printedDualPerturbX ρ τ_x t
              (deltaX seq 1) (deltaZ θ τ_z seq 1)),
              dualPerturbZ τ_z (deltaZ θ τ_z seq 1))‖ ^ 2 =
          2 * ((64 / 67 : ℝ) * δ) ^ 2 + ((2 / 67 : ℝ) * δ) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change (‖WithLp.toLp 2 (fun t : Fin 2 ↦ circleProblem.printedDualPerturbX ρ τ_x t
              (deltaX seq 1) (deltaZ θ τ_z seq 1))‖ ^ 2) +
            ‖dualPerturbZ τ_z (deltaZ θ τ_z seq 1)‖ ^ 2 = _
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖circleProblem.printedDualPerturbX ρ τ_x 0 (deltaX seq 1)
              (deltaZ θ τ_z seq 1)‖ ^ 2 +
            ‖circleProblem.printedDualPerturbX ρ τ_x 1 (deltaX seq 1)
              (deltaZ θ τ_z seq 1)‖ ^ 2 +
            ‖dualPerturbZ τ_z (deltaZ θ τ_z seq 1)‖ ^ 2 = _
        rw [hdpr_t 0, hdpr_t 1, hdz_p]
        simp only [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, sq_abs]
        ring
      change ‖circleProblem.primalPerturb (seq 1)‖ ^ 2 +
          ‖WithLp.toLp 2
            (WithLp.toLp 2 (fun t ↦ circleProblem.printedDualPerturbX ρ τ_x t
              (deltaX seq 1) (deltaZ θ τ_z seq 1)),
              dualPerturbZ τ_z (deltaZ θ τ_z seq 1))‖ ^ 2 < (2 * δ) ^ 2
      rw [hp_n, hd_sq]
      nlinarith [sq_pos_of_pos hδ_pos]
    have hle : ‖pd_pr‖ ≤ 2 * δ := (abs_le_of_sq_le_sq' hsq.le (by positivity)).2
    linarith
  have hz_ball : ‖(seq 1).z - 0‖ < ε₂ := by
    rw [sub_zero, hz1_eq, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hlam_ball : ‖(seq 1).lam - 0‖ < ε₂ := by
    rw [sub_zero, hlam1_eq, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
      abs_of_neg (by linarith : -(64 / 67 : ℝ) * δ < 0)]
    linarith
  have hnot_kkt : ∀ μBar : BlockEqMult (fun _ : Fin 2 ↦ 1),
      ¬ (circleProblem.perturbedNLP θ pd_pr.fst pd_pr.snd).IsKKTPoint
        (WithLp.toLp 2 ((seq 1).x, (seq 1).z)) (packFullMult μBar (seq 1).lam) isEmptyElim := by
    intro μBar hkkt
    rw [circleProblem.perturbedNLP_isKKTPoint_iff hStand.2.2.1 hEq] at hkkt
    have hstat1 := hkkt.2.2.1 1
    dsimp only [pd_pr, BlockProblem.printedPerturbParam] at hstat1
    change gradient (circleProblem.f 1) ((seq 1).x 1) +
        cGradMul circleCon ((seq 1).x 1) (μBar 1) +
        adjointMulVec (circleProblem.A 1) (seq 1).lam -
        circleProblem.printedDualPerturbX ρ τ_x 1 (deltaX seq 1) (deltaZ θ τ_z seq 1) = 0 at hstat1
    have hxStar1 : xStarCircle 1 = e1 := rfl
    have he1_0 : e1 0 = 0 := rfl
    have he0_0 : e0 0 = 1 := rfl
    rw [hx1_eq, circleProblem_gradient_f, sub_self, zero_add, cGradMul_circleCon,
      circleProblem_adj_apply, hxStar1, hlam1_eq, hdpr_t 1] at hstat1
    have hcoord0 := congr_arg (fun v : R2 ↦ v 0) hstat1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, he1_0, he0_0, mul_zero, zero_add, mul_one] at hcoord0
    linarith
  refine ⟨seq, 0, hseq, hA8, hA9, hμ1_kkt, hpd_pr_ball,
    by rw [hx1_eq, sub_self, norm_zero]; exact hε₂, hz_ball,
    by rw [sub_self, norm_zero]; exact hε₂, hlam_ball, hnot_kkt, ?_⟩
  dsimp only
  rintro ⟨hx_eq, hz_eq, _, hlam_eq⟩
  have hk := hkkt_hat pd_pr hpd_pr_ball
  rw [hx_eq, hz_eq, hlam_eq] at hk
  exact hnot_kkt (muHat pd_pr) hk

/-- **Joint non-vacuity of `(A1)–(A9)` and counterexample to $\rho$-uniform $\varepsilon_5$ in
Lemma 9** (`local_convergence.tex:163-169`): on `circleProblem`, all standing and local assumptions
`(A1)–(A7)` hold for every `θ > 0` and every initial iterate on $S^1 \times S^1$ generates a valid
Algorithm 1 trajectory satisfying `(A8)` and `(A9)`, yet for *any* target radius `ε_out > 0` (such
as `min ε₂ ε₃`), there do *not* exist `ρ₃ > 0` and a $\rho$-independent radius `ε₅ > 0` such that
for all `ρ > ρ₃`, `τ_x > 0`, `τ_z > 0` with `etaX > 0` and `etaZ > 0`, initializing within `ε₅` of
`(D x*, z*, λ*)` with `λ⁰ = -θ z⁰` keeps the unique step-1 multiplier `μ¹` within `ε_out` of `μ*`.
Specifically, as `ρ → ∞` at fixed initial condensed perturbation `δ`,
`‖μ¹ - μ*‖ ≥ (ρ - θ) δ → ∞`. -/
theorem exists_joint_nonvacuity_and_counterexample_rho_uniform_eps5 :
    ∃ (E : BlockEqProblem 2 (fun _ ↦ 2) (fun _ ↦ 1) 2)
      (xStar : BlockVec (fun _ : Fin 2 ↦ 2)) (zStar : DualVec 2)
      (muStar : BlockEqMult (fun _ : Fin 2 ↦ 1)) (lamStar : DualVec 2),
      E.HasStandingAssumptions ∧
      E.HasEqualityConstraints ∧
      (∀ θ > 0, E.HasPenalizedLICQ θ xStar zStar) ∧
      (∀ θ > 0, E.HasPenalizedSSOSC θ xStar zStar muStar lamStar) ∧
      (∀ (ρ θ τ_x τ_z : ℝ) (init : BlockIterate 2 (fun _ ↦ 2) 2),
        (∀ t, init.x t ∈ E.X t) →
        ∃ seq : ℕ → BlockIterate 2 (fun _ ↦ 2) 2,
          seq 0 = init ∧ E.IsJacobiSeq ρ θ τ_x τ_z seq ∧
          E.HasSubproblemLICQ seq ∧ E.HasRegularSubproblemSelection ρ τ_x xStar seq) ∧
      ∀ ε_out > 0,
        ¬ (∃ (ρ₃ ε₅ : ℝ), 0 < ρ₃ ∧ 0 < ε₅ ∧
            ∀ ρ > ρ₃, ∀ τ_x > 0, ∀ τ_z > 0,
              0 < etaX 2 ρ τ_x → 0 < etaZ 1 ρ τ_z →
              ∀ (seq : ℕ → BlockIterate 2 (fun _ ↦ 2) 2)
                (μ₁ : BlockEqMult (fun _ : Fin 2 ↦ 1)),
                E.IsJacobiSeq ρ 1 τ_x τ_z seq →
                E.HasSubproblemLICQ seq →
                E.HasRegularSubproblemSelection ρ τ_x xStar seq →
                (seq 0).lam = -((1 : ℝ) • (seq 0).z) →
                ‖E.condensedState (seq 0).x (seq 0).z (seq 0).lam -
                  E.condensedState xStar zStar lamStar‖ < ε₅ →
                (∀ t, gradient (E.f t) ((seq 1).x t) + cGradMul (E.c t) ((seq 1).x t) (μ₁ t) +
                  adjointMulVec (E.A t) (seq 1).lam -
                  E.dualPerturbX ρ τ_x t (deltaX seq 1) (deltaZ 1 τ_z seq 1) = 0) →
                ‖μ₁ - muStar‖ < ε_out) := by
  obtain ⟨hStand, hEq, hLICQ, hSSOSC⟩ := circleProblem_assumptions
  refine ⟨circleProblem, xStarCircle, 0, 0, 0, hStand, hEq, hLICQ, hSSOSC,
    fun ρ θ τ_x τ_z init hinit ↦ ⟨circleGenSeq ρ θ τ_x τ_z init,
      circleGenSeq_valid ρ θ τ_x τ_z init hinit⟩,
    fun ε_out hε_out ↦ ?_⟩
  rintro ⟨ρ₃, ε₅, hρ₃, hε₅, hclaim⟩
  let δ : ℝ := min (1 / 4) (ε₅ / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε₅ / 4 := min_le_right _ _
  let ρ : ℝ := max (ρ₃ + 1) (max 64 (1 + 2 * ε_out / δ))
  have hρ_gt3 : ρ₃ < ρ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hρ_ge64 : 64 ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hρ_pos : 0 < ρ := by linarith
  have hρ_large : 1 + 2 * ε_out / δ ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  let τ_x : ℝ := 4 * ρ
  let τ_z : ℝ := 2
  have hτx_pos : 0 < τ_x := by positivity
  have hτz_pos : 0 < τ_z := by norm_num [τ_z]
  have hηx : 0 < etaX 2 ρ τ_x := by
    rw [etaX_def]; dsimp [τ_x]; linarith
  have hηz : 0 < etaZ 1 ρ τ_z := by
    rw [etaZ_def]; dsimp [τ_z]
    have hdiv : 2 * (1 + (2 : ℝ)) ^ 2 / ρ ≤ 2 * 9 / 64 := by
      have hnum : (2 : ℝ) * (1 + 2) ^ 2 = 18 := by norm_num
      rw [hnum, div_le_div_iff₀ hρ_pos (by norm_num)]
      linarith
    linarith
  let init : BlockIterate 2 (fun _ ↦ 2) 2 := ⟨xStarCircle, δ • e0, -(δ • e0)⟩
  have hinit_mem : ∀ t : Fin 2, init.x t ∈ circleProblem.X t := (hLICQ 1 zero_lt_one).1
  let seq := circleGenSeq ρ 1 τ_x τ_z init
  have hvalid := circleGenSeq_valid ρ 1 τ_x τ_z init hinit_mem
  have hseq0 : seq 0 = init := rfl
  have hseq : circleProblem.IsJacobiSeq ρ 1 τ_x τ_z seq := hvalid.2.1
  have hA8 : circleProblem.HasSubproblemLICQ seq := hvalid.2.2.1
  have hA9 : circleProblem.HasRegularSubproblemSelection ρ τ_x xStarCircle seq := hvalid.2.2.2
  -- Condensed initial distance is `√2 δ < ε₅` (independent of `ρ`)
  have hcond_lt : ‖circleProblem.condensedState (seq 0).x (seq 0).z (seq 0).lam -
      circleProblem.condensedState xStarCircle 0 0‖ < ε₅ := by
    rw [hseq0]
    have hsub : circleProblem.condensedState init.x init.z init.lam -
        circleProblem.condensedState xStarCircle 0 0 =
        WithLp.toLp 2 (0, WithLp.toLp 2 (δ • e0, -(δ • e0))) := by
      refine congr_arg (WithLp.toLp 2) (Prod.ext ?_ ?_)
      · simp [BlockProblem.condensedState_def, init]
      · refine congr_arg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;>
          simp [BlockProblem.condensedState_def, init]
    rw [hsub]
    have hsq : ‖(WithLp.toLp 2 (0, WithLp.toLp 2 (δ • e0, -(δ • e0))) :
          CondensedVec 2 2)‖ ^ 2 < (2 * δ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : DiagVec 2 2)‖ ^ 2 +
        ‖(WithLp.toLp 2 (δ • e0, -(δ • e0)) : WithLp 2 (R2 × R2))‖ ^ 2 < _
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : DiagVec 2 2)‖ ^ 2 + (‖δ • e0‖ ^ 2 + ‖-(δ • e0)‖ ^ 2) < _
      rw [norm_zero, norm_neg, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_pos_of_pos hδ_pos]
    have hle : ‖(WithLp.toLp 2 (0, WithLp.toLp 2 (δ • e0, -(δ • e0))) :
        CondensedVec 2 2)‖ ≤ 2 * δ := (abs_le_of_sq_le_sq' hsq.le (by positivity)).2
    linarith
  -- Compute `x_0¹ = e0` (`Δx_0¹ = 0`)
  have htilt0 : circleTilt ρ τ_x init 0 = -((1 + τ_x + δ + ρ * (1 - δ))) • e0 := by
    dsimp only [circleTilt, init]
    have hex0 : circleProblem.couplingMapExcept 0 xStarCircle + δ • e0 - circleProblem.b =
        (δ - 1) • e0 := by
      rw [circleProblem.couplingMapExcept_eq_couplingMap_sub, circleProblem_couplingMap,
        circleProblem_A_apply]
      dsimp [xStarCircle, circleProblem]
      ext i; fin_cases i <;> simp [e0, e1]
    rw [hex0, show xStarCircle 0 = e0 from rfl]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hx1_0 : (seq 1).x 0 = e0 := by
    classical
    let g := circleTilt ρ τ_x init 0
    have ht_def : (seq 1).x 0 = if g = 0 then init.x 0 else -(‖g‖⁻¹) • g := by
      simp [seq, circleGenSeq, circleStepIter, g]
    have hc_pos : 0 < 1 + τ_x + δ + ρ * (1 - δ) := by
      have h1d : 0 < 1 - δ := by linarith
      positivity
    have hg_eq : g = -((1 + τ_x + δ + ρ * (1 - δ))) • e0 := htilt0
    have hg_ne : g ≠ 0 := by
      rw [hg_eq]
      intro h0
      have hn := congr_arg norm h0
      rw [norm_smul, norm_e0, mul_one, norm_zero, Real.norm_eq_abs, abs_neg,
        abs_of_pos hc_pos] at hn
      linarith
    rw [ht_def, ite_eq_right hg_ne, hg_eq, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos hc_pos, smul_smul]
    have hinv : -((1 + τ_x + δ + ρ * (1 - δ))⁻¹) * -(1 + τ_x + δ + ρ * (1 - δ)) = 1 := by
      field_simp [hc_pos.ne']
    rw [hinv, one_smul]
  -- Extract unique subproblem multipliers `μ₁` at `k = 1` via `existsUnique_subproblem_mult`
  have hex_μ : ∀ t : Fin 2, ∃ μ_t : R1,
      gradient (circleProblem.f t) ((seq 1).x t) + cGradMul (circleProblem.c t) ((seq 1).x t) μ_t +
        adjointMulVec (circleProblem.A t) (seq 1).lam -
        circleProblem.dualPerturbX ρ τ_x t (deltaX seq 1) (deltaZ 1 τ_z seq 1) = 0 := fun t ↦
    ⟨(circleProblem.existsUnique_subproblem_mult hStand.2.2.1 hEq hseq hA8 le_rfl t).choose,
      (circleProblem.existsUnique_subproblem_mult hStand.2.2.1 hEq hseq hA8 le_rfl
        t).choose_spec.1⟩
  choose μ_fn hμ_fn using hex_μ
  let μ₁ : BlockEqMult (fun _ : Fin 2 ↦ 1) := WithLp.toLp 2 μ_fn
  -- Determine `μ₁ 0 0 = -(ρ - 1) δ` using the pre-substitution KKT identity for block `0`
  have hμ0_val : μ₁ 0 0 = -((ρ - 1) * δ) := by
    have h0 := hμ_fn 0
    have hstep0 := hseq.step 0
    have hlam_sub : (seq 1).lam -
          circleProblem.dualPerturbX ρ τ_x 0 (deltaX seq 1) (deltaZ 1 τ_z seq 1) =
        (seq 0).lam + ρ • ((seq 1).x 0 +
          circleProblem.couplingMapExcept 0 (seq 0).x + (seq 0).z - circleProblem.b) +
        τ_x • ((seq 1).x 0 - (seq 0).x 0) := by
      rw [hstep0.lam_eq, BlockProblem.dualPerturbX_apply, circleProblem_adj_apply,
        circleProblem_adj_apply, circleProblem_adj_apply, circleProblem_A_apply,
        deltaX_succ, deltaZ_succ]
      have hex_sub : circleProblem.couplingMapExcept 0 ((seq 1).x - (seq 0).x) =
          circleProblem.couplingMapExcept 0 (seq 1).x -
            circleProblem.couplingMapExcept 0 (seq 0).x :=
        circleProblem.couplingMapExcept_sub 0 (seq 1).x (seq 0).x
      have hc1 : circleProblem.couplingMap (seq 1).x =
          (seq 1).x 0 + circleProblem.couplingMapExcept 0 (seq 1).x := by
        rw [← circleProblem.add_couplingMapExcept 0 (seq 1).x, circleProblem_A_apply]
      rw [hex_sub, hc1]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have heq0 : gradient (circleProblem.f 0) ((seq 1).x 0) +
          cGradMul circleCon ((seq 1).x 0) (μ₁ 0) +
          ((seq 1).lam - circleProblem.dualPerturbX ρ τ_x 0 (deltaX seq 1) (deltaZ 1 τ_z seq 1)) =
        0 := by
      have h0' := h0
      rw [circleProblem_adj_apply] at h0'
      change gradient (circleProblem.f 0) ((seq 1).x 0) +
          cGradMul circleCon ((seq 1).x 0) (μ₁ 0) + (seq 1).lam -
          circleProblem.dualPerturbX ρ τ_x 0 (deltaX seq 1) (deltaZ 1 τ_z seq 1) = 0 at h0'
      abel_nf at h0' ⊢; exact h0'
    rw [hlam_sub, hseq0, hx1_0] at heq0
    have hx0_init : init.x 0 = e0 := rfl
    have hex_init : e0 + circleProblem.couplingMapExcept 0 init.x + init.z - circleProblem.b =
        δ • e0 := by
      have hc : e0 + circleProblem.couplingMapExcept 0 xStarCircle =
          xStarCircle 0 + xStarCircle 1 := by
        rw [← circleProblem_couplingMap, ← circleProblem.add_couplingMapExcept 0 xStarCircle,
          circleProblem_A_apply]; rfl
      dsimp only [init]
      rw [hc]
      dsimp [xStarCircle, circleProblem]; abel
    rw [hx0_init, sub_self, smul_zero, add_zero, hex_init, circleProblem_gradient_f,
      show xStarCircle 0 = e0 from rfl, sub_self, zero_add, cGradMul_circleCon] at heq0
    have hcoord0 := congr_arg (fun v : R2 ↦ v 0) heq0
    simp only [init, e0, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero, mul_one] at hcoord0
    linarith
  have hlt_out := hclaim ρ hρ_gt3 τ_x hτx_pos τ_z hτz_pos hηx hηz seq μ₁
    hseq hA8 hA9 (by simp [seq, hseq0, init]) hcond_lt (fun t ↦ hμ_fn t)
  have hnorm_ge : 2 * ε_out ≤ ‖μ₁ - 0‖ := by
    rw [sub_zero]
    have h1 : ‖μ₁ 0 0‖ ≤ ‖μ₁ 0‖ := PiLp.norm_apply_le (μ₁ 0) 0
    have h2 : ‖μ₁ 0‖ ≤ ‖μ₁‖ := PiLp.norm_apply_le μ₁ 0
    have h3 : 2 * ε_out ≤ ‖μ₁ 0 0‖ := by
      rw [hμ0_val, Real.norm_eq_abs, abs_neg]
      have hpos_prod : 0 ≤ (ρ - 1) * δ := mul_nonneg (by linarith) hδ_pos.le
      rw [abs_of_nonneg hpos_prod]
      have hdiv_le : 2 * ε_out / δ ≤ ρ - 1 := by linarith
      rwa [div_le_iff₀ hδ_pos] at hdiv_le
    linarith
  linarith

end CircleCounterexamples

end

end Papers.arxiv_2112_09027

end
