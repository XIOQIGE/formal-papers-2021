module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. G. Birgin, J. M. Martínez, "Accelerated
   derivative-free nonlinear least-squares applied to the estimation of Manning coefficients",
   arXiv:2104.02823, https://arxiv.org/abs/2104.02823, DOI:
   https://doi.org/10.1007/s10589-021-00344-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# General Derivative-Free Optimization Framework

Formalization of the general constrained derivative-free optimization framework and global
convergence theory of Section 2 (``) of E. G. Birgin and J. M. Martínez,
*Accelerated derivative-free nonlinear least-squares applied to the estimation of Manning
coefficients* (`arXiv:2104.02823v1`), proved under standard Lean axioms.

Given a closed convex constraint set `Ω ⊆ EuclideanSpace ℝ (Fin n)`, an arbitrary vector-space norm
modeled by a positive-definite real seminorm `p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))`, a target
level `fTarget : ℝ`, a trust-region radius `Δ > 0`, an Armijo parameter `γ ∈ (0, 1)`, and a
positive summable nonmonotone tolerance sequence `η : ℕ → ℝ`, each active iteration chooses a
`p`-unit direction `v^k`, solves the constrained linear subproblem minimizing `⟪v^k, d⟫_ℝ` over
`p d ≤ Δ` and `x^k + d ∈ Ω`, performs dyadic backtracking until the relaxed target-value descent
inequality holds, and updates `x^{k+1} ∈ Ω` with `f(x^{k+1}) ≤ f(x^k + α_k • d^k)`.

## Main declarations

- **Finite-dimensional arbitrary norms and equivalence**:
  - `Papers.arxiv_2104_02823.seminorm_le_sum_mul_norm`,
    `Papers.arxiv_2104_02823.lipschitz_seminorm`,
    `Papers.arxiv_2104_02823.continuous_seminorm`,
    `Papers.arxiv_2104_02823.exists_pos_mul_norm_le_seminorm`,
    `Papers.arxiv_2104_02823.isCompact_seminorm_closedBall`,
    `Papers.arxiv_2104_02823.exists_seminorm_eq_one`.
  - `Papers.arxiv_2104_02823.linfSeminorm`, `Papers.arxiv_2104_02823.linfSeminorm_def`,
    `Papers.arxiv_2104_02823.linfSeminorm_apply`,
    `Papers.arxiv_2104_02823.linfSeminorm_eq_zero_iff`.
- **Linear subproblems, target-value Armijo backtracking, and algorithm trajectories**:
  - `Papers.arxiv_2104_02823.IsSubproblemDirection`,
    `Papers.arxiv_2104_02823.exists_isSubproblemDirection`,
    `Papers.arxiv_2104_02823.subproblemDirection`,
    `Papers.arxiv_2104_02823.isSubproblemDirection_subproblemDirection`.
  - `Papers.arxiv_2104_02823.IsTargetArmijoDescent`,
    `Papers.arxiv_2104_02823.IsBacktrackingStep`,
    `Papers.arxiv_2104_02823.IsBacktrackingStep.unique`,
    `Papers.arxiv_2104_02823.IsBacktrackingStep.not_isTargetArmijoDescent_two_mul`,
    `Papers.arxiv_2104_02823.exists_isBacktrackingStep_of_continuousOn`,
    `Papers.arxiv_2104_02823.exists_isBacktrackingStep`,
    `Papers.arxiv_2104_02823.backtrackingStepsize`,
    `Papers.arxiv_2104_02823.isBacktrackingStep_backtrackingStepsize_of_continuousOn`,
    `Papers.arxiv_2104_02823.isBacktrackingStep_backtrackingStepsize`.
  - `Papers.arxiv_2104_02823.IsAlg21Step`, `Papers.arxiv_2104_02823.IsAlg21Run`,
    `Papers.arxiv_2104_02823.IsAlg21Run.mem_domain`,
    `Papers.arxiv_2104_02823.IsAlg21Run.le_init_add_tsum`.
- **Well-definedness and global convergence**:
  - `Papers.arxiv_2104_02823.alg21_trial_and_next_wellDefined`,
    `Papers.arxiv_2104_02823.alg21_wellDefined`,
    `Papers.arxiv_2104_02823.exists_isAlg21Run_of_direction`,
    `Papers.arxiv_2104_02823.exists_isAlg21Run`.
  - `Papers.arxiv_2104_02823.alg21_summable_stepsize_sq_mul_sub`,
    `Papers.arxiv_2104_02823.alg21_tendsto_stepsize_sq_mul_sub_zero`,
    `Papers.arxiv_2104_02823.alg21_tendsto_stepsize_zero_or_subseq_tendsto`,
    `Papers.arxiv_2104_02823.alg21_stepsize_dichotomy`.
  - `Papers.arxiv_2104_02823.mapClusterPt_atTop_inf_principal_iff_exists_infinite_tendsto`.
  - `Papers.arxiv_2104_02823.alg21_exists_clusterPt_and_inner_gradient_nonneg`.
  - `Papers.arxiv_2104_02823.alg21_inner_gradient_nonneg_of_norm_le`.
  - `Papers.arxiv_2104_02823.alg21_global_convergence`,
    `Papers.arxiv_2104_02823.alg21_global_convergence_of_sublevel_bounded`,
    `Papers.arxiv_2104_02823.alg21_global_convergence_euclidean`.
## Source correspondence

Anchored to `bmsesem.tex` (``, lines 258–583):
- Standing notation and Problem `` (lines 258–270): ambient space
  `EuclideanSpace ℝ (Fin n)` with arbitrary norm `(p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))` and
  `linfSeminorm`.
- Algorithm 2.1 (``, ``, ``, ``,
  lines 278–308): `IsSubproblemDirection`, `subproblemDirection`, `IsTargetArmijoDescent`,
  `IsBacktrackingStep`, `backtrackingStepsize`, `IsAlg21Step`, and `IsAlg21Run`.
- `` (lines 310–320): `alg21_trial_and_next_wellDefined`, `alg21_wellDefined`, and
  `exists_isAlg21Run`.
- ``, ``, ``, `` (lines 322–380):
  `alg21_summable_stepsize_sq_mul_sub`, `alg21_tendsto_stepsize_sq_mul_sub_zero`,
  `alg21_tendsto_stepsize_zero_or_subseq_tendsto`, and `alg21_stepsize_dichotomy`.
- ``, `` (lines 396–456):
  `alg21_exists_clusterPt_and_inner_gradient_nonneg`.
- ``, `` (lines 458–552):
  `alg21_inner_gradient_nonneg_of_norm_le`.
- `` (lines 554–571): `alg21_global_convergence`,
  `alg21_global_convergence_of_sublevel_bounded`, and `alg21_global_convergence_euclidean`.
## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2104_02823

/-! ### Arbitrary norms and finite-dimensional equivalence on `EuclideanSpace ℝ (Fin n)` -/

section SeminormEquivalence

variable {n : ℕ}

private lemma euclideanSpace_eq_sum_single (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma seminorm_finset_sum_le {ι : Type*} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Finset ι) (g : ι → EuclideanSpace ℝ (Fin n)) :
    p (∑ i ∈ s, g i) ≤ ∑ i ∈ s, p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

/-- Every real seminorm on `EuclideanSpace ℝ (Fin n)` is bounded above by a constant multiple of
the Euclidean norm, with constant given by the sum of its values on the coordinate basis. -/
theorem seminorm_le_sum_mul_norm (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    p x ≤ (∑ i : Fin n, p (EuclideanSpace.single i 1)) * ‖x‖ := by
  calc
    p x = p (∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ)) := by
      rw [← euclideanSpace_eq_sum_single x]
    _ ≤ ∑ i : Fin n, p (x i • EuclideanSpace.single i (1 : ℝ)) :=
      seminorm_finset_sum_le p Finset.univ _
    _ = ∑ i : Fin n, ‖x i‖ * p (EuclideanSpace.single i (1 : ℝ)) := by
      simp_rw [map_smul_eq_mul]
    _ ≤ ∑ i : Fin n, p (EuclideanSpace.single i (1 : ℝ)) * ‖x‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (apply_nonneg p _)
    _ = (∑ i : Fin n, p (EuclideanSpace.single i 1)) * ‖x‖ := by rw [← Finset.sum_mul]

/-- Every real seminorm on `EuclideanSpace ℝ (Fin n)` is globally Lipschitz continuous with respect
to the Euclidean metric. -/
theorem lipschitz_seminorm (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    LipschitzWith
      ⟨∑ i : Fin n, p (EuclideanSpace.single i 1),
        Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _⟩ p := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (p.norm_sub_map_le_sub x y).trans (seminorm_le_sum_mul_norm p (x - y))

/-- Every real seminorm on `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem continuous_seminorm (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : Continuous p :=
  (lipschitz_seminorm p).continuous

/-- Every positive-definite real seminorm on `EuclideanSpace ℝ (Fin n)` dominates a positive
multiple of the Euclidean norm. -/
theorem exists_pos_mul_norm_le_seminorm (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (hp : ∀ z, p z = 0 → z = 0) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ≤ p x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [e₀, PiLp.norm_single]
    obtain ⟨u, hu_mem, hu_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn ⟨e₀, he₀⟩
        (continuous_seminorm p).continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa using hu_mem
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    have hpu_pos : 0 < p u :=
      lt_of_le_of_ne (apply_nonneg p u) (fun h ↦ hu_ne (hp u h.symm))
    refine ⟨p u, hpu_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hmin : p u ≤ p (‖x‖⁻¹ • x) := hu_min hy_mem
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hmin
      rw [mul_comm]
      exact (le_inv_mul_iff₀ hx_pos).mp hmin

/-- The closed `p`-ball of any radius `Δ` around the origin in `EuclideanSpace ℝ (Fin n)` is
compact whenever `p` is positive-definite. -/
theorem isCompact_seminorm_closedBall (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (hp : ∀ z, p z = 0 → z = 0) (Δ : ℝ) :
    IsCompact (p.closedBall 0 Δ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_seminorm p hp
  have hclosed : IsClosed (p.closedBall 0 Δ) := by
    have hset : p.closedBall 0 Δ = p ⁻¹' Set.Iic Δ := by ext z; simp
    rw [hset]
    exact isClosed_Iic.preimage (continuous_seminorm p)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Δ / c)).of_isClosed_subset
    hclosed fun z hz ↦ ?_
  rw [Seminorm.mem_closedBall_zero] at hz
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc_pos, mul_comm]
  exact (hc z).trans hz

/-- In positive dimension, every positive-definite real seminorm on `EuclideanSpace ℝ (Fin n)`
admits a unit vector `p v = 1`. -/
theorem exists_seminorm_eq_one (hn : 0 < n)
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (hp : ∀ z, p z = 0 → z = 0) :
    ∃ v : EuclideanSpace ℝ (Fin n), p v = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  have hpe_pos : 0 < p e₀ :=
    lt_of_le_of_ne (apply_nonneg p e₀) (fun h ↦ he₀_ne (hp e₀ h.symm))
  refine ⟨(p e₀)⁻¹ • e₀, ?_⟩
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpe_pos.le),
    inv_mul_cancel₀ hpe_pos.ne']

/-- The `ℓ_∞` box norm on `EuclideanSpace ℝ (Fin n)` bundled as a real `Seminorm`, transferring the
supremum norm on `Fin n → ℝ` across `EuclideanSpace.equiv`. -/
def linfSeminorm (n : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  (normSeminorm ℝ (Fin n → ℝ)).comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

theorem linfSeminorm_def (n : ℕ) :
    linfSeminorm n =
      (normSeminorm ℝ (Fin n → ℝ)).comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap := by
  rw [linfSeminorm]

@[simp, grind =]
theorem linfSeminorm_apply (x : EuclideanSpace ℝ (Fin n)) :
    linfSeminorm n x = ‖(EuclideanSpace.equiv (Fin n) ℝ) x‖ := by
  rw [linfSeminorm]
  rfl

@[grind =]
theorem linfSeminorm_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    linfSeminorm n x = 0 ↔ x = 0 := by
  rw [linfSeminorm_apply, norm_eq_zero,
    map_eq_zero_iff _ (EuclideanSpace.equiv (Fin n) ℝ).injective]

end SeminormEquivalence

/-! ### Constrained linear subproblem and target-value Armijo backtracking -/

section Algorithm21

variable {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {fTarget Δ γ ηk : ℝ} {η : ℕ → ℝ}

/-- Optimality of a search direction `d` for the constrained linear subproblem minimizing
`⟪v, d⟫_ℝ` subject to `p d ≤ Δ` and `x + d ∈ Ω`. -/
def IsSubproblemDirection (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (Δ : ℝ)
    (x v d : EuclideanSpace ℝ (Fin n)) : Prop :=
  p d ≤ Δ ∧ x + d ∈ Ω ∧
    ∀ d' : EuclideanSpace ℝ (Fin n), p d' ≤ Δ → x + d' ∈ Ω → ⟪v, d⟫_ℝ ≤ ⟪v, d'⟫_ℝ

theorem isSubproblemDirection_def (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (Δ : ℝ) (x v d : EuclideanSpace ℝ (Fin n)) :
    IsSubproblemDirection p Ω Δ x v d =
      (p d ≤ Δ ∧ x + d ∈ Ω ∧
        ∀ d' : EuclideanSpace ℝ (Fin n), p d' ≤ Δ → x + d' ∈ Ω → ⟪v, d⟫_ℝ ≤ ⟪v, d'⟫_ℝ) := by
  rw [IsSubproblemDirection]

@[simp, grind =]
theorem isSubproblemDirection_iff {x v d : EuclideanSpace ℝ (Fin n)} :
    IsSubproblemDirection p Ω Δ x v d ↔
      p d ≤ Δ ∧ x + d ∈ Ω ∧
        ∀ d' : EuclideanSpace ℝ (Fin n), p d' ≤ Δ → x + d' ∈ Ω → ⟪v, d⟫_ℝ ≤ ⟪v, d'⟫_ℝ := by
  rw [IsSubproblemDirection]

theorem IsSubproblemDirection.seminorm_le {x v d : EuclideanSpace ℝ (Fin n)}
    (h : IsSubproblemDirection p Ω Δ x v d) : p d ≤ Δ :=
  (isSubproblemDirection_iff.mp h).1

theorem IsSubproblemDirection.add_mem {x v d : EuclideanSpace ℝ (Fin n)}
    (h : IsSubproblemDirection p Ω Δ x v d) : x + d ∈ Ω :=
  (isSubproblemDirection_iff.mp h).2.1

theorem IsSubproblemDirection.inner_le {x v d d' : EuclideanSpace ℝ (Fin n)}
    (h : IsSubproblemDirection p Ω Δ x v d) (hd' : p d' ≤ Δ) (hmem : x + d' ∈ Ω) :
    ⟪v, d⟫_ℝ ≤ ⟪v, d'⟫_ℝ :=
  (isSubproblemDirection_iff.mp h).2.2 d' hd' hmem

/-- Every optimal subproblem direction achieves nonpositive directional pairing `⟪v, d⟫_ℝ ≤ 0`
whenever `0 ≤ Δ` and `x ∈ Ω`, since `d' = 0` is feasible. -/
theorem IsSubproblemDirection.inner_nonpos {x v d : EuclideanSpace ℝ (Fin n)}
    (h : IsSubproblemDirection p Ω Δ x v d) (hΔ : 0 ≤ Δ) (hx : x ∈ Ω) :
    ⟪v, d⟫_ℝ ≤ 0 := by
  have h0 : ⟪v, d⟫_ℝ ≤ ⟪v, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    h.inner_le (by simpa using hΔ) (by simpa using hx)
  simpa using h0

/-- Existence of a minimizer for the constrained linear subproblem whenever `p` is
positive-definite, `Ω` is closed, `0 ≤ Δ`, and `x ∈ Ω`. -/
theorem exists_isSubproblemDirection (hp : ∀ z, p z = 0 → z = 0) (hΩ : IsClosed Ω)
    (hΔ : 0 ≤ Δ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ d : EuclideanSpace ℝ (Fin n), IsSubproblemDirection p Ω Δ x v d := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := p.closedBall 0 Δ ∩ (fun d ↦ x + d) ⁻¹' Ω
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := ⟨by simpa using hΔ, by simpa using hx⟩
  have hcomp : IsCompact S :=
    (isCompact_seminorm_closedBall p hp Δ).inter_right (hΩ.preimage (continuous_const_add x))
  have hcont : ContinuousOn (fun d : EuclideanSpace ℝ (Fin n) ↦ ⟪v, d⟫_ℝ) S :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨d, hd_mem, hd_min⟩ := hcomp.exists_isMinOn ⟨0, h0_mem⟩ hcont
  exact ⟨d, isSubproblemDirection_iff.mpr
    ⟨by simpa using hd_mem.1, hd_mem.2, fun d' hd'_le hd'_mem ↦ hd_min ⟨by simpa using hd'_le,
      hd'_mem⟩⟩⟩

/-- Canonical selector returning an optimal direction for the constrained linear subproblem when
one exists, and `0` otherwise. -/
def subproblemDirection (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (Δ : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃ d, IsSubproblemDirection p Ω Δ x v d then h.choose else 0

theorem subproblemDirection_def (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (Δ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    subproblemDirection p Ω Δ x v =
      have := Classical.propDecidable (∃ d, IsSubproblemDirection p Ω Δ x v d)
      if h : ∃ d, IsSubproblemDirection p Ω Δ x v d then h.choose else 0 := by
  rw [subproblemDirection]

/-- Under `hp`, `IsClosed Ω`, `0 ≤ Δ`, and `x ∈ Ω`, `subproblemDirection` solves the constrained
linear subproblem. -/
theorem isSubproblemDirection_subproblemDirection (hp : ∀ z, p z = 0 → z = 0)
    (hΩ : IsClosed Ω) (hΔ : 0 ≤ Δ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsSubproblemDirection p Ω Δ x v (subproblemDirection p Ω Δ x v) := by
  classical
  have hex : ∃ d, IsSubproblemDirection p Ω Δ x v d :=
    exists_isSubproblemDirection hp hΩ hΔ hx v
  rw [subproblemDirection_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- The nonmonotone target-value sufficient-decrease condition
`f xTrial ≤ f x + ηk - γ * α ^ 2 * (f x - fTarget)`. -/
def IsTargetArmijoDescent (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget γ ηk : ℝ) (x xTrial : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  f xTrial ≤ f x + ηk - γ * α ^ 2 * (f x - fTarget)

theorem isTargetArmijoDescent_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget γ ηk : ℝ) (x xTrial : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    IsTargetArmijoDescent f fTarget γ ηk x xTrial α =
      (f xTrial ≤ f x + ηk - γ * α ^ 2 * (f x - fTarget)) := by
  rw [IsTargetArmijoDescent]

@[simp, grind =]
theorem isTargetArmijoDescent_iff {x xTrial : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    IsTargetArmijoDescent f fTarget γ ηk x xTrial α ↔
      f xTrial ≤ f x + ηk - γ * α ^ 2 * (f x - fTarget) := by
  rw [IsTargetArmijoDescent]

/-- Dyadic backtracking step-size condition: `α = (1 / 2) ^ j` is the first dyadic power satisfying
`IsTargetArmijoDescent` along `x + α • d`. -/
def IsBacktrackingStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget γ ηk : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  ∃ j : ℕ, α = (1 / 2 : ℝ) ^ j ∧
    IsTargetArmijoDescent f fTarget γ ηk x (x + α • d) α ∧
    ∀ i < j, ¬ IsTargetArmijoDescent f fTarget γ ηk x
      (x + ((1 / 2 : ℝ) ^ i) • d) ((1 / 2 : ℝ) ^ i)

theorem isBacktrackingStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget γ ηk : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    IsBacktrackingStep f fTarget γ ηk x d α =
      (∃ j : ℕ, α = (1 / 2 : ℝ) ^ j ∧
        IsTargetArmijoDescent f fTarget γ ηk x (x + α • d) α ∧
        ∀ i < j, ¬ IsTargetArmijoDescent f fTarget γ ηk x
          (x + ((1 / 2 : ℝ) ^ i) • d) ((1 / 2 : ℝ) ^ i)) := by
  rw [IsBacktrackingStep]

@[simp, grind =]
theorem isBacktrackingStep_iff {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    IsBacktrackingStep f fTarget γ ηk x d α ↔
      ∃ j : ℕ, α = (1 / 2 : ℝ) ^ j ∧
        IsTargetArmijoDescent f fTarget γ ηk x (x + α • d) α ∧
        ∀ i < j, ¬ IsTargetArmijoDescent f fTarget γ ηk x
          (x + ((1 / 2 : ℝ) ^ i) • d) ((1 / 2 : ℝ) ^ i) := by
  rw [IsBacktrackingStep]

/-- Every dyadic backtracking step size is strictly positive. -/
theorem IsBacktrackingStep.pos {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (h : IsBacktrackingStep f fTarget γ ηk x d α) : 0 < α := by
  rcases isBacktrackingStep_iff.mp h with ⟨j, rfl, -, -⟩
  positivity

/-- Every dyadic backtracking step size is at most `1`. -/
theorem IsBacktrackingStep.le_one {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (h : IsBacktrackingStep f fTarget γ ηk x d α) : α ≤ 1 := by
  rcases isBacktrackingStep_iff.mp h with ⟨j, rfl, -, -⟩
  exact pow_le_one₀ (by positivity) (by norm_num)

/-- Every dyadic backtracking step size satisfies `IsTargetArmijoDescent` at `x + α • d`. -/
theorem IsBacktrackingStep.isTargetArmijoDescent {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (h : IsBacktrackingStep f fTarget γ ηk x d α) :
    IsTargetArmijoDescent f fTarget γ ηk x (x + α • d) α :=
  let ⟨_, _, hdesc, _⟩ := isBacktrackingStep_iff.mp h
  hdesc

/-- Uniqueness of the first accepted dyadic backtracking step size. -/
theorem IsBacktrackingStep.unique {x d : EuclideanSpace ℝ (Fin n)} {α₁ α₂ : ℝ}
    (h₁ : IsBacktrackingStep f fTarget γ ηk x d α₁)
    (h₂ : IsBacktrackingStep f fTarget γ ηk x d α₂) : α₁ = α₂ := by
  rcases isBacktrackingStep_iff.mp h₁ with ⟨j₁, rfl, hdesc₁, hmin₁⟩
  rcases isBacktrackingStep_iff.mp h₂ with ⟨j₂, rfl, hdesc₂, hmin₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact False.elim (hmin₂ j₁ hlt hdesc₁)
  · rfl
  · exact False.elim (hmin₁ j₂ hgt hdesc₂)

/-- Whenever the accepted dyadic backtracking step size satisfies `α < 1`, the doubled trial step
`2 * α` lies in `(0, 1]` and was rejected by `IsTargetArmijoDescent`. -/
theorem IsBacktrackingStep.not_isTargetArmijoDescent_two_mul
    {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (h : IsBacktrackingStep f fTarget γ ηk x d α) (hα : α < 1) :
    2 * α ≤ 1 ∧ ¬ IsTargetArmijoDescent f fTarget γ ηk x (x + (2 * α) • d) (2 * α) := by
  rcases isBacktrackingStep_iff.mp h with ⟨j, rfl, -, hmin⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · norm_num at hα
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    have htwo : 2 * ((1 / 2 : ℝ) ^ (m + 1)) = (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring
    rw [htwo]
    exact ⟨pow_le_one₀ (by positivity) (by norm_num), hmin m (Nat.lt_succ_self m)⟩

private lemma add_smul_mem_of_convex (hΩ : Convex ℝ Ω) {x d : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hxd : x + d ∈ Ω) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : x + t • d ∈ Ω := by
  have heq : x + t • d = (1 - t) • x + t • (x + d) := by
    rw [smul_add, sub_smul, one_smul]; abel
  rw [heq]
  exact hΩ hx hxd (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)

/-- Termination of dyadic backtracking whenever `f` is continuous on a convex set `Ω` containing
`x` and `x + d`, and `0 < ηk`. -/
theorem exists_isBacktrackingStep_of_continuousOn (hConv : Convex ℝ Ω)
    (hf : ContinuousOn f Ω) (fTarget γ : ℝ) (hηk : 0 < ηk)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hxd : x + d ∈ Ω) :
    ∃ α : ℝ, IsBacktrackingStep f fTarget γ ηk x d α := by
  classical
  have hpow0 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hline : Tendsto (fun j : ℕ ↦ x + ((1 / 2 : ℝ) ^ j) • d) atTop (𝓝[Ω] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using tendsto_const_nhds.add (hpow0.smul_const d)
    · exact Eventually.of_forall fun j ↦
        add_smul_mem_of_convex hConv hx hxd (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num))
  have hflim : Tendsto (fun j : ℕ ↦ f (x + ((1 / 2 : ℝ) ^ j) • d)) atTop (𝓝 (f x)) :=
    (hf x hx).tendsto.comp hline
  have hrhs : Tendsto
      (fun j : ℕ ↦ f x + ηk - γ * ((1 / 2 : ℝ) ^ j) ^ 2 * (f x - fTarget))
      atTop (𝓝 (f x + ηk)) := by
    simpa using tendsto_const_nhds.sub (((hpow0.pow 2).const_mul γ).mul_const (f x - fTarget))
  obtain ⟨J, hJ⟩ :=
    (Tendsto.eventually_lt hflim hrhs (lt_add_of_pos_right (f x) hηk)).exists
  have hex : ∃ j : ℕ, IsTargetArmijoDescent f fTarget γ ηk x
      (x + ((1 / 2 : ℝ) ^ j) • d) ((1 / 2 : ℝ) ^ j) :=
    ⟨J, isTargetArmijoDescent_iff.mpr hJ.le⟩
  exact ⟨(1 / 2 : ℝ) ^ Nat.find hex, isBacktrackingStep_iff.mpr
    ⟨Nat.find hex, rfl, Nat.find_spec hex, fun i hi ↦ Nat.find_min hex hi⟩⟩

/-- Termination of dyadic backtracking whenever `f` is continuous on `EuclideanSpace ℝ (Fin n)` and
`0 < ηk`. -/
theorem exists_isBacktrackingStep (hf : Continuous f) (fTarget γ : ℝ) (hηk : 0 < ηk)
    (x d : EuclideanSpace ℝ (Fin n)) :
    ∃ α : ℝ, IsBacktrackingStep f fTarget γ ηk x d α :=
  exists_isBacktrackingStep_of_continuousOn convex_univ hf.continuousOn fTarget γ hηk
    (mem_univ x) (mem_univ (x + d))

/-- Canonical selector returning the dyadic backtracking step size when one exists, and `1`
otherwise. -/
def backtrackingStepsize (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget γ ηk : ℝ) (x d : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if h : ∃ α, IsBacktrackingStep f fTarget γ ηk x d α then h.choose else 1

theorem backtrackingStepsize_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget γ ηk : ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    backtrackingStepsize f fTarget γ ηk x d =
      have := Classical.propDecidable (∃ α, IsBacktrackingStep f fTarget γ ηk x d α)
      if h : ∃ α, IsBacktrackingStep f fTarget γ ηk x d α then h.choose else 1 := by
  rw [backtrackingStepsize]

/-- Under `ContinuousOn f Ω`, `Convex ℝ Ω`, `x ∈ Ω`, `x + d ∈ Ω`, and `0 < ηk`,
`backtrackingStepsize` satisfies `IsBacktrackingStep`. -/
theorem isBacktrackingStep_backtrackingStepsize_of_continuousOn (hConv : Convex ℝ Ω)
    (hf : ContinuousOn f Ω) (fTarget γ : ℝ) (hηk : 0 < ηk)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hxd : x + d ∈ Ω) :
    IsBacktrackingStep f fTarget γ ηk x d (backtrackingStepsize f fTarget γ ηk x d) := by
  classical
  have hex := exists_isBacktrackingStep_of_continuousOn hConv hf fTarget γ hηk hx hxd
  rw [backtrackingStepsize_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Under `Continuous f` and `0 < ηk`, `backtrackingStepsize` satisfies `IsBacktrackingStep`. -/
theorem isBacktrackingStep_backtrackingStepsize (hf : Continuous f) (fTarget γ : ℝ)
    (hηk : 0 < ηk) (x d : EuclideanSpace ℝ (Fin n)) :
    IsBacktrackingStep f fTarget γ ηk x d (backtrackingStepsize f fTarget γ ηk x d) :=
  isBacktrackingStep_backtrackingStepsize_of_continuousOn convex_univ hf.continuousOn
    fTarget γ hηk (mem_univ x) (mem_univ (x + d))

/-- Uniqueness characterization identifying `backtrackingStepsize` with any step size satisfying
`IsBacktrackingStep`. -/
theorem backtrackingStepsize_eq_of_isBacktrackingStep {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (h : IsBacktrackingStep f fTarget γ ηk x d α) :
    backtrackingStepsize f fTarget γ ηk x d = α := by
  classical
  have hex : ∃ α', IsBacktrackingStep f fTarget γ ηk x d α' := ⟨α, h⟩
  rw [backtrackingStepsize_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.unique h

/-- One active iteration of the general derivative-free optimization framework from `x ∈ Ω` with
`fTarget < f x`, `p`-unit direction `v`, optimal subproblem direction `d`, dyadic backtracking step
size `α`, and next iterate `xNext ∈ Ω` satisfying `f xNext ≤ f (x + α • d)`. -/
def IsAlg21Step (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget Δ γ ηk : ℝ) (x v d : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ Ω ∧ fTarget < f x ∧ p v = 1 ∧ IsSubproblemDirection p Ω Δ x v d ∧
    IsBacktrackingStep f fTarget γ ηk x d α ∧ xNext ∈ Ω ∧ f xNext ≤ f (x + α • d)

theorem isAlg21Step_def (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget Δ γ ηk : ℝ) (x v d : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) :
    IsAlg21Step p Ω f fTarget Δ γ ηk x v d α xNext =
      (x ∈ Ω ∧ fTarget < f x ∧ p v = 1 ∧ IsSubproblemDirection p Ω Δ x v d ∧
        IsBacktrackingStep f fTarget γ ηk x d α ∧ xNext ∈ Ω ∧ f xNext ≤ f (x + α • d)) := by
  rw [IsAlg21Step]

@[simp, grind =]
theorem isAlg21Step_iff {x v d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {xNext : EuclideanSpace ℝ (Fin n)} :
    IsAlg21Step p Ω f fTarget Δ γ ηk x v d α xNext ↔
      x ∈ Ω ∧ fTarget < f x ∧ p v = 1 ∧ IsSubproblemDirection p Ω Δ x v d ∧
        IsBacktrackingStep f fTarget γ ηk x d α ∧ xNext ∈ Ω ∧ f xNext ≤ f (x + α • d) := by
  rw [IsAlg21Step]

/-- Full infinite execution trace `(x, v, d, α)` of the general derivative-free optimization
framework with trust-region radius `Δ > 0`, Armijo parameter `γ ∈ (0, 1)`, positive summable
sequence `η`, initial point `x 0 ∈ Ω`, active steps whenever `fTarget < f (x k)`, and stationary
termination `x (k + 1) = x k` whenever `f (x k) ≤ fTarget`. -/
def IsAlg21Run (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget Δ γ : ℝ) (η : ℕ → ℝ) (x v d : ℕ → EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) : Prop :=
  0 < Δ ∧ γ ∈ Set.Ioo 0 1 ∧ (∀ k, 0 < η k) ∧ Summable η ∧ x 0 ∈ Ω ∧
    ∀ k, (fTarget < f (x k) →
        IsAlg21Step p Ω f fTarget Δ γ (η k) (x k) (v k) (d k) (α k) (x (k + 1))) ∧
      (f (x k) ≤ fTarget → x (k + 1) = x k)

theorem isAlg21Run_def (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fTarget Δ γ : ℝ) (η : ℕ → ℝ) (x v d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) :
    IsAlg21Run p Ω f fTarget Δ γ η x v d α =
      (0 < Δ ∧ γ ∈ Set.Ioo 0 1 ∧ (∀ k, 0 < η k) ∧ Summable η ∧ x 0 ∈ Ω ∧
        ∀ k, (fTarget < f (x k) →
            IsAlg21Step p Ω f fTarget Δ γ (η k) (x k) (v k) (d k) (α k) (x (k + 1))) ∧
          (f (x k) ≤ fTarget → x (k + 1) = x k)) := by
  rw [IsAlg21Run]

@[simp, grind =]
theorem isAlg21Run_iff {x v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} :
    IsAlg21Run p Ω f fTarget Δ γ η x v d α ↔
      0 < Δ ∧ γ ∈ Set.Ioo 0 1 ∧ (∀ k, 0 < η k) ∧ Summable η ∧ x 0 ∈ Ω ∧
        ∀ k, (fTarget < f (x k) →
            IsAlg21Step p Ω f fTarget Δ γ (η k) (x k) (v k) (d k) (α k) (x (k + 1))) ∧
          (f (x k) ≤ fTarget → x (k + 1) = x k) := by
  rw [IsAlg21Run]

/-- Every iterate of a trajectory satisfying `IsAlg21Run` remains in `Ω`. -/
theorem IsAlg21Run.mem_domain {x v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α) (k : ℕ) : x k ∈ Ω := by
  rw [isAlg21Run_iff] at hRun
  induction k with
  | zero => exact hRun.2.2.2.2.1
  | succ k ih =>
    rcases lt_or_ge fTarget (f (x k)) with hlt | hle
    · exact (isAlg21Step_iff.mp ((hRun.2.2.2.2.2 k).1 hlt)).2.2.2.2.2.1
    · rw [(hRun.2.2.2.2.2 k).2 hle]; exact ih

/-- At every step of `IsAlg21Run`, the objective value increases by at most `η k`. -/
theorem IsAlg21Run.step_le_add_eta {x v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) + η k := by
  rw [isAlg21Run_iff] at hRun
  rcases lt_or_ge fTarget (f (x k)) with hlt | hle
  · have hstep := isAlg21Step_iff.mp ((hRun.2.2.2.2.2 k).1 hlt)
    have hdesc := isTargetArmijoDescent_iff.mp hstep.2.2.2.2.1.isTargetArmijoDescent
    have hpen : 0 ≤ γ * (α k) ^ 2 * (f (x k) - fTarget) :=
      mul_nonneg (mul_nonneg hRun.2.1.1.le (sq_nonneg _)) (sub_nonneg.mpr hlt.le)
    linarith [hstep.2.2.2.2.2.2]
  · rw [(hRun.2.2.2.2.2 k).2 hle]; linarith [hRun.2.2.1 k]

private lemma le_init_add_sum_range_of_run {x v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α) (k : ℕ) :
    f (x k) ≤ f (x 0) + ∑ i ∈ Finset.range k, η i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; linarith [hRun.step_le_add_eta k]

/-- Every iterate of `IsAlg21Run` lies in the relaxed initial sublevel set
`f (x k) ≤ f (x 0) + ∑' i, η i`. -/
theorem IsAlg21Run.le_init_add_tsum {x v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α) (k : ℕ) :
    f (x k) ≤ f (x 0) + ∑' i, η i := by
  have hRun' := isAlg21Run_iff.mp hRun
  have hsum : ∑ i ∈ Finset.range k, η i ≤ ∑' i, η i :=
    hRun'.2.2.2.1.sum_le_tsum (Finset.range k) fun i _ ↦ (hRun'.2.2.1 i).le
  linarith [le_init_add_sum_range_of_run hRun k]

/-! ### Well-definedness of steps and runs -/

/-- Given a continuous objective `f`, a convex constraint set `Ω`, a current iterate `x ∈ Ω`, a
feasible step `x + d ∈ Ω`, and `0 < ηk`, dyadic backtracking produces a well-defined step size `α`,
trial point `xTrial = x + α • d ∈ Ω` satisfying target-value sufficient decrease, and next iterate
`xNext ∈ Ω` with `f xNext ≤ f xTrial`. -/
theorem alg21_trial_and_next_wellDefined (hConv : Convex ℝ Ω) (hf : Continuous f)
    (fTarget γ : ℝ) (hηk : 0 < ηk) {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hxd : x + d ∈ Ω) :
    ∃ α : ℝ, ∃ xTrial xNext : EuclideanSpace ℝ (Fin n),
      xTrial = x + α • d ∧
      IsBacktrackingStep f fTarget γ ηk x d α ∧
      IsTargetArmijoDescent f fTarget γ ηk x xTrial α ∧
      xTrial ∈ Ω ∧ xNext ∈ Ω ∧ f xNext ≤ f xTrial := by
  obtain ⟨α, hα⟩ := exists_isBacktrackingStep hf fTarget γ hηk x d
  have hmem : x + α • d ∈ Ω := add_smul_mem_of_convex hConv hx hxd hα.pos.le hα.le_one
  exact ⟨α, x + α • d, x + α • d, rfl, hα, hα.isTargetArmijoDescent, hmem, hmem, le_rfl⟩

/-- Complete single-iteration well-definedness: in positive dimension, for any positive-definite
seminorm `p`, closed convex `Ω`, continuous `f`, `0 < Δ`, `0 < ηk`, and `x ∈ Ω` with
`fTarget < f x`, there exist `v`, `d`, `α`, and `xNext` satisfying `IsAlg21Step`. -/
theorem alg21_wellDefined (hn : 0 < n) (hp : ∀ z, p z = 0 → z = 0)
    (hClosed : IsClosed Ω) (hConv : Convex ℝ Ω) (hf : Continuous f)
    (hΔ : 0 < Δ) (γ : ℝ) (hηk : 0 < ηk) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hgt : fTarget < f x) :
    ∃ v d : EuclideanSpace ℝ (Fin n), ∃ α : ℝ, ∃ xNext : EuclideanSpace ℝ (Fin n),
      IsAlg21Step p Ω f fTarget Δ γ ηk x v d α xNext := by
  obtain ⟨v, hv⟩ := exists_seminorm_eq_one hn p hp
  obtain ⟨d, hd⟩ := exists_isSubproblemDirection hp hClosed hΔ.le hx v
  obtain ⟨α, -, xNext, rfl, hα, -, -, hxNext, hle⟩ :=
    alg21_trial_and_next_wellDefined hConv hf fTarget γ hηk hx hd.add_mem
  exact ⟨v, d, α, xNext, isAlg21Step_iff.mpr ⟨hx, hgt, hv, hd, hα, hxNext, hle⟩⟩

/-- Canonical trajectory construction for any state-dependent unit-direction rule `V` satisfying
`p (V k z) = 1` on active iterates `z ∈ Ω` with `fTarget < f z`, when `f` is continuous on `Ω`. -/
theorem exists_isAlg21Run_of_direction (hp : ∀ z, p z = 0 → z = 0)
    (hClosed : IsClosed Ω) (hConv : Convex ℝ Ω) (hf : ContinuousOn f Ω)
    (hΔ : 0 < Δ) (hγ : γ ∈ Set.Ioo 0 1) (hEtaPos : ∀ k, 0 < η k) (hEtaSum : Summable η)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    (V : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hV : ∀ k z, z ∈ Ω → fTarget < f z → p (V k z) = 1) :
    ∃ x v d : ℕ → EuclideanSpace ℝ (Fin n), ∃ α : ℕ → ℝ,
      x 0 = x₀ ∧ (∀ k, v k = V k (x k)) ∧ IsAlg21Run p Ω f fTarget Δ γ η x v d α := by
  classical
  let stepX : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun k z ↦
    if fTarget < f z then
      let dk := subproblemDirection p Ω Δ z (V k z)
      z + backtrackingStepsize f fTarget γ (η k) z dk • dk
    else z
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Nat.rec x₀ stepX k
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ V k (x k)
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ subproblemDirection p Ω Δ (x k) (v k)
  let α : ℕ → ℝ := fun k ↦ backtrackingStepsize f fTarget γ (η k) (x k) (d k)
  have hx_mem : ∀ k, x k ∈ Ω := by
    intro k; induction k with
    | zero => exact hx₀
    | succ k ih =>
      change stepX k (x k) ∈ Ω; dsimp only [stepX]; split_ifs with hlt
      · have hd := isSubproblemDirection_subproblemDirection hp hClosed hΔ.le ih (v k)
        have hα := isBacktrackingStep_backtrackingStepsize_of_continuousOn hConv hf fTarget γ
          (hEtaPos k) ih hd.add_mem
        exact add_smul_mem_of_convex hConv ih hd.add_mem hα.pos.le hα.le_one
      · exact ih
  refine ⟨x, v, d, α, rfl, fun _ ↦ rfl,
    isAlg21Run_iff.mpr ⟨hΔ, hγ, hEtaPos, hEtaSum, hx₀, fun k ↦ ⟨?_, ?_⟩⟩⟩
  · intro hlt
    have hx_next : x (k + 1) = x k + α k • d k := by
      change stepX k (x k) = x k + α k • d k; simp [stepX, hlt, v, d, α]
    have hd := isSubproblemDirection_subproblemDirection hp hClosed hΔ.le (hx_mem k) (v k)
    have hα := isBacktrackingStep_backtrackingStepsize_of_continuousOn hConv hf fTarget γ
      (hEtaPos k) (hx_mem k) hd.add_mem
    refine isAlg21Step_iff.mpr ⟨hx_mem k, hlt, hV k (x k) (hx_mem k) hlt, hd, hα, hx_mem (k + 1),
      ?_⟩
    rw [hx_next]
  · intro hle; change stepX k (x k) = x k; simp [stepX, not_lt.mpr hle]

/-- Full trajectory existence in positive dimension for any initial point `x₀ ∈ Ω` and continuous
objective `f`. -/
theorem exists_isAlg21Run (hn : 0 < n) (hp : ∀ z, p z = 0 → z = 0)
    (hClosed : IsClosed Ω) (hConv : Convex ℝ Ω) (hf : Continuous f)
    (hΔ : 0 < Δ) (hγ : γ ∈ Set.Ioo 0 1) (hEtaPos : ∀ k, 0 < η k) (hEtaSum : Summable η)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ x v d : ℕ → EuclideanSpace ℝ (Fin n), ∃ α : ℕ → ℝ,
      x 0 = x₀ ∧ IsAlg21Run p Ω f fTarget Δ γ η x v d α := by
  obtain ⟨v₀, hv₀⟩ := exists_seminorm_eq_one hn p hp
  obtain ⟨x, v, d, α, hx0, -, hRun⟩ :=
    exists_isAlg21Run_of_direction hp hClosed hConv hf.continuousOn hΔ hγ hEtaPos hEtaSum hx₀
      (fun _ _ ↦ v₀) (fun _ _ _ _ ↦ hv₀)
  exact ⟨x, v, d, α, hx0, hRun⟩

end Algorithm21

/-! ### Asymptotic step-size dichotomy and first-order stationarity -/

section GlobalConvergence

variable {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  {Ω U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {fTarget Δ γ : ℝ} {η : ℕ → ℝ} {x v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}

/-- Along any infinite active run where `fTarget < f (x k)` for all `k`, the sequence
`(α k) ^ 2 * (f (x k) - fTarget)` is summable. -/
theorem alg21_summable_stepsize_sq_mul_sub
    (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α) (hgt : ∀ k : ℕ, fTarget < f (x k)) :
    Summable (fun k ↦ (α k) ^ 2 * (f (x k) - fTarget)) := by
  have hRun' := isAlg21Run_iff.mp hRun
  have hγ_pos : 0 < γ := hRun'.2.1.1
  have hnonneg : ∀ k, 0 ≤ (α k) ^ 2 * (f (x k) - fTarget) := fun k ↦
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hgt k).le)
  have hstep_bound : ∀ k,
      γ * ((α k) ^ 2 * (f (x k) - fTarget)) ≤ (f (x k) - f (x (k + 1))) + η k := by
    intro k
    have hstep := isAlg21Step_iff.mp ((hRun'.2.2.2.2.2 k).1 (hgt k))
    have hdesc := isTargetArmijoDescent_iff.mp hstep.2.2.2.2.1.isTargetArmijoDescent
    linarith [hstep.2.2.2.2.2.2]
  refine summable_of_sum_range_le hnonneg (c := ((f (x 0) - fTarget) + ∑' i, η i) / γ) fun N ↦ ?_
  rw [le_div_iff₀ hγ_pos, mul_comm, Finset.mul_sum]
  have htele : ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) = f (x 0) - f (x N) := by
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_le :
      ∑ k ∈ Finset.range N, γ * ((α k) ^ 2 * (f (x k) - fTarget)) ≤
        (f (x 0) - f (x N)) + ∑ k ∈ Finset.range N, η k := by
    calc
      ∑ k ∈ Finset.range N, γ * ((α k) ^ 2 * (f (x k) - fTarget)) ≤
          ∑ k ∈ Finset.range N, ((f (x k) - f (x (k + 1))) + η k) :=
        Finset.sum_le_sum fun k _ ↦ hstep_bound k
      _ = ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) + ∑ k ∈ Finset.range N, η k :=
        Finset.sum_add_distrib
      _ = (f (x 0) - f (x N)) + ∑ k ∈ Finset.range N, η k := by rw [htele]
  have hfxN : f (x 0) - f (x N) ≤ f (x 0) - fTarget := sub_le_sub_left (hgt N).le _
  have heta : ∑ k ∈ Finset.range N, η k ≤ ∑' i, η i :=
    hRun'.2.2.2.1.sum_le_tsum (Finset.range N) fun i _ ↦ (hRun'.2.2.1 i).le
  linarith

/-- Along any infinite active run where `fTarget < f (x k)` for all `k`, the product
`(α k) ^ 2 * (f (x k) - fTarget)` converges to `0`. -/
theorem alg21_tendsto_stepsize_sq_mul_sub_zero
    (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α) (hgt : ∀ k : ℕ, fTarget < f (x k)) :
    Tendsto (fun k ↦ (α k) ^ 2 * (f (x k) - fTarget)) atTop (𝓝 0) :=
  (alg21_summable_stepsize_sq_mul_sub hRun hgt).tendsto_atTop_zero

/-- Along any infinite active run where `fTarget < f (x k)` for all `k`, either `α k → 0` or there
exists an infinite index set `K₁ ⊆ ℕ` along which `f (x k) → fTarget`. -/
theorem alg21_tendsto_stepsize_zero_or_subseq_tendsto
    (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α) (hgt : ∀ k : ℕ, fTarget < f (x k)) :
    Tendsto α atTop (𝓝 0) ∨
      ∃ K₁ : Set ℕ, K₁.Infinite ∧ Tendsto (fun k ↦ f (x k)) (atTop ⊓ 𝓟 K₁) (𝓝 fTarget) := by
  by_cases hα0 : Tendsto α atTop (𝓝 0)
  · exact Or.inl hα0
  · refine Or.inr ?_
    have hRun' := isAlg21Run_iff.mp hRun
    have hα_pos : ∀ k, 0 < α k := fun k ↦
      (isAlg21Step_iff.mp ((hRun'.2.2.2.2.2 k).1 (hgt k))).2.2.2.2.1.pos
    rw [Metric.tendsto_atTop] at hα0
    push Not at hα0
    obtain ⟨ε₀, hε₀_pos, hfreq_ex⟩ := hα0
    let K₁ : Set ℕ := {k : ℕ | ε₀ ≤ α k}
    have hK₁_freq : ∃ᶠ k in atTop, k ∈ K₁ := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨k, hkN, hkdist⟩ := hfreq_ex N
      refine ⟨k, hkN, ?_⟩
      rwa [Real.dist_0_eq_abs, abs_of_pos (hα_pos k)] at hkdist
    refine ⟨K₁, Nat.frequently_atTop_iff_infinite.mp hK₁_freq, ?_⟩
    have hprod : Tendsto (fun k ↦ ((α k) ^ 2 * (f (x k) - fTarget)) / ε₀ ^ 2)
        (atTop ⊓ 𝓟 K₁) (𝓝 0) := by
      simpa using
        ((alg21_tendsto_stepsize_sq_mul_sub_zero hRun hgt).mono_left inf_le_left).div_const
          (ε₀ ^ 2)
    have hsub0 : Tendsto (fun k ↦ f (x k) - fTarget) (atTop ⊓ 𝓟 K₁) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
        (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hgt k).le) ?_
      filter_upwards [mem_inf_of_right (mem_principal_self K₁)] with k hk
      have hsq_pos : 0 < ε₀ ^ 2 := sq_pos_of_pos hε₀_pos
      have hsq_le : ε₀ ^ 2 ≤ (α k) ^ 2 := (sq_le_sq₀ hε₀_pos.le (hα_pos k).le).mpr hk
      rw [le_div_iff₀ hsq_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hsq_le (sub_nonneg.mpr (hgt k).le)
    simpa using hsub0.add_const fTarget

/-- Combined asymptotic step-size limit and dichotomy for active runs satisfying
`∀ k, fTarget < f (x k)`. -/
theorem alg21_stepsize_dichotomy
    (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α) (hgt : ∀ k : ℕ, fTarget < f (x k)) :
    Tendsto (fun k ↦ (α k) ^ 2 * (f (x k) - fTarget)) atTop (𝓝 0) ∧
      (Tendsto α atTop (𝓝 0) ∨
        ∃ K₁ : Set ℕ, K₁.Infinite ∧ Tendsto (fun k ↦ f (x k)) (atTop ⊓ 𝓟 K₁) (𝓝 fTarget)) :=
  ⟨alg21_tendsto_stepsize_sq_mul_sub_zero hRun hgt,
    alg21_tendsto_stepsize_zero_or_subseq_tendsto hRun hgt⟩

private lemma neBot_atTop_inf_principal_of_infinite {K : Set ℕ} (hK : K.Infinite) :
    (atTop ⊓ 𝓟 K).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hS
  obtain ⟨k, hkK, hkN⟩ := hK.exists_gt N
  exact ⟨k, hN k hkN.le, hkK⟩

private lemma exists_infinite_subset_tendsto_zero_of_forall {K : Set ℕ} {g : ℕ → ℝ}
    (hg_nonneg : ∀ k, 0 ≤ g k)
    (hstep : ∀ m N : ℕ, ∃ k ≥ N, k ∈ K ∧ g k < 1 / ((m : ℝ) + 1)) :
    ∃ K' ⊆ K, K'.Infinite ∧ Tendsto g (atTop ⊓ 𝓟 K') (𝓝 0) := by
  classical
  let nextIdx : ℕ → ℕ → ℕ := fun m prev ↦ (hstep (m + 1) (prev + 1)).choose
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose nextIdx
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun m ↦ (hstep (m + 1) (φ m + 1)).choose_spec.1
  have hφ_mem : ∀ m, φ m ∈ K := fun m ↦ by
    cases m with
    | zero => exact (hstep 0 0).choose_spec.2.1
    | succ m => exact (hstep (m + 1) (φ m + 1)).choose_spec.2.1
  have hφ_lt : ∀ m, g (φ m) < 1 / ((m : ℝ) + 1) := fun m ↦ by
    cases m with
    | zero => exact (hstep 0 0).choose_spec.2.2
    | succ m => exact (hstep (m + 1) (φ m + 1)).choose_spec.2.2
  refine ⟨Set.range φ, ?_, Set.infinite_range_of_injective hφ_mono.injective, ?_⟩
  · rintro _ ⟨m, rfl⟩; exact hφ_mem m
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.mem_atTop (φ M)] with k hkN hk_mem
    rcases hk_mem with ⟨m, rfl⟩
    have hMm : M ≤ m := hφ_mono.le_iff_le.mp hkN
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hMm 1)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hg_nonneg (φ m))]
    exact (hφ_lt m).trans_le (hdiv.trans hM.le)

/-- Characterization of cluster points along `atTop ⊓ 𝓟 K₁` in `EuclideanSpace ℝ (Fin n)` via
convergent infinite index subsets `K₂ ⊆ K₁`. -/
theorem mapClusterPt_atTop_inf_principal_iff_exists_infinite_tendsto
    {K₁ : Set ℕ} {seq : ℕ → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)} :
    MapClusterPt z (atTop ⊓ 𝓟 K₁) seq ↔
      ∃ K₂ ⊆ K₁, K₂.Infinite ∧ Tendsto seq (atTop ⊓ 𝓟 K₂) (𝓝 z) := by
  constructor
  · intro hcl
    have hstep : ∀ m N : ℕ, ∃ k ≥ N, k ∈ K₁ ∧ dist (seq k) z < 1 / ((m : ℝ) + 1) := by
      intro m N
      have hfreq := (mapClusterPt_iff_frequently.mp hcl) _
        (Metric.ball_mem_nhds z (by positivity : 0 < 1 / ((m : ℝ) + 1)))
      rw [Filter.frequently_inf_principal, Filter.frequently_atTop] at hfreq
      obtain ⟨k, hkN, hkK₁, hball⟩ := hfreq N
      exact ⟨k, hkN, hkK₁, Metric.mem_ball.mp hball⟩
    obtain ⟨K₂, hK₂_sub, hK₂_inf, hdist0⟩ :=
      exists_infinite_subset_tendsto_zero_of_forall (fun _ ↦ dist_nonneg) hstep
    exact ⟨K₂, hK₂_sub, hK₂_inf, tendsto_iff_dist_tendsto_zero.mpr hdist0⟩
  · rintro ⟨K₂, hK₂_sub, hK₂_inf, htend⟩
    have hne : (atTop ⊓ 𝓟 K₂).NeBot := neBot_atTop_inf_principal_of_infinite hK₂_inf
    exact htend.mapClusterPt.mono (inf_le_inf_left _ (principal_mono.mpr hK₂_sub))

private lemma hasDerivAt_line_of_contDiffOn (hU_open : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {x₀ d₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hmem : x₀ + t • d₀ ∈ U) :
    HasDerivAt (fun s : ℝ ↦ f (x₀ + s • d₀)) ⟪∇ f (x₀ + t • d₀), d₀⟫_ℝ t := by
  have hgrad : HasGradientAt f (∇ f (x₀ + t • d₀)) (x₀ + t • d₀) :=
    (hf.differentiableOn (by simp)).hasGradientAt (hU_open.mem_nhds hmem)
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • d₀) d₀ t := by
    simpa using ((hasDerivAt_id t).smul_const d₀).const_add x₀
  have hcomp := hgrad.hasFDerivAt.comp_hasDerivAt t hline
  rwa [InnerProductSpace.toDual_apply_apply] at hcomp

private lemma continuousAt_gradient_of_contDiffOn (hU_open : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    ContinuousAt (∇ f) z := by
  have hcont_within : ContinuousOn (fderivWithin ℝ f U) U :=
    hf.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl
  have heq : EqOn (fderivWithin ℝ f U) (fderiv ℝ f) U :=
    fun y hy ↦ fderivWithin_of_isOpen hU_open hy
  have hcont_fderiv : ContinuousAt (fderiv ℝ f) z :=
    (hcont_within.congr heq.symm).continuousAt (hU_open.mem_nhds hz)
  have hgrad_eq : (∇ f) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ f :=
    funext fun _ ↦ rfl
  rw [hgrad_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
    hcont_fderiv

/-- When `f` is continuously differentiable on an open neighborhood `U` of `Ω` and
`f (x k) - fTarget` is uniformly bounded away from zero, along any infinite subsequence `K₁` with
`x k → xStar`, the direction sequence `d` admits at least one cluster point along `K₁` and every
such cluster point `dBar` satisfies `0 ≤ ⟪∇ f xStar, dBar⟫_ℝ`. -/
theorem alg21_exists_clusterPt_and_inner_gradient_nonneg (hp : ∀ z, p z = 0 → z = 0)
    (hClosed : IsClosed Ω) (hConv : Convex ℝ Ω) (hU_open : IsOpen U) (hΩU : Ω ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α)
    (hAway : ∃ c > 0, ∀ k, c ≤ f (x k) - fTarget)
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : Tendsto x (atTop ⊓ 𝓟 K₁) (𝓝 xStar)) :
    (∃ dBar, MapClusterPt dBar (atTop ⊓ 𝓟 K₁) d) ∧
      ∀ dBar, MapClusterPt dBar (atTop ⊓ 𝓟 K₁) d → 0 ≤ ⟪∇ f xStar, dBar⟫_ℝ := by
  have hRun' := isAlg21Run_iff.mp hRun
  obtain ⟨c, hc_pos, hc⟩ := hAway
  have hgt : ∀ k, fTarget < f (x k) := fun k ↦ by linarith [hc k]
  have hα0 : Tendsto α atTop (𝓝 0) := by
    rcases alg21_tendsto_stepsize_zero_or_subseq_tendsto hRun hgt with h0 | ⟨K', hK'_inf, hlim⟩
    · exact h0
    · exfalso
      have hne : (atTop ⊓ 𝓟 K').NeBot := neBot_atTop_inf_principal_of_infinite hK'_inf
      have hsub0 : Tendsto (fun k ↦ f (x k) - fTarget) (atTop ⊓ 𝓟 K') (𝓝 0) := by
        simpa using hlim.sub_const fTarget
      linarith [ge_of_tendsto' hsub0 hc]
  have hF₁_ne : (atTop ⊓ 𝓟 K₁).NeBot := neBot_atTop_inf_principal_of_infinite hK₁
  have hxStar_U : xStar ∈ U :=
    hΩU (hClosed.mem_of_tendsto hxStar (Eventually.of_forall hRun.mem_domain))
  have hd_mem_ball : ∀ k, d k ∈ p.closedBall 0 Δ := fun k ↦
    (p.mem_closedBall_zero).mpr
      (isAlg21Step_iff.mp ((hRun'.2.2.2.2.2 k).1 (hgt k))).2.2.2.1.seminorm_le
  obtain ⟨dBar₀, -, hdBar₀⟩ :=
    (isCompact_seminorm_closedBall p hp Δ).exists_clusterPt
      (tendsto_principal.mpr (Eventually.of_forall hd_mem_ball) :
        Tendsto d (atTop ⊓ 𝓟 K₁) (𝓟 (p.closedBall 0 Δ)))
  refine ⟨⟨dBar₀, hdBar₀⟩, fun dBar hdBar ↦ ?_⟩
  obtain ⟨K₂, hK₂_sub, hK₂_inf, hd_lim⟩ :=
    mapClusterPt_atTop_inf_principal_iff_exists_infinite_tendsto.mp hdBar
  have hF₂_ne : (atTop ⊓ 𝓟 K₂).NeBot := neBot_atTop_inf_principal_of_infinite hK₂_inf
  have hx_lim₂ : Tendsto x (atTop ⊓ 𝓟 K₂) (𝓝 xStar) :=
    hxStar.mono_left (inf_le_inf_left _ (principal_mono.mpr hK₂_sub))
  have hα_lt_one : ∀ᶠ k in atTop, α k < 1 := hα0.eventually (gt_mem_nhds zero_lt_one)
  have hmvt : ∀ k, α k < 1 →
      ∃ ξ ∈ Set.Icc (0 : ℝ) (2 * α k),
        -γ * (2 * α k) * (f (x k) - fTarget) ≤ ⟪∇ f (x k + ξ • d k), d k⟫_ℝ := by
    intro k hk_lt
    have hstep := isAlg21Step_iff.mp ((hRun'.2.2.2.2.2 k).1 (hgt k))
    obtain ⟨h2le, hnot⟩ := hstep.2.2.2.2.1.not_isTargetArmijoDescent_two_mul hk_lt
    rw [isTargetArmijoDescent_iff, not_le] at hnot
    have h2pos : 0 < 2 * α k := by linarith [hstep.2.2.2.2.1.pos]
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) (2 * α k),
        HasDerivAt (fun t : ℝ ↦ f (x k + t • d k)) ⟪∇ f (x k + s • d k), d k⟫_ℝ s :=
      fun s hs ↦ hasDerivAt_line_of_contDiffOn hU_open hf
        (hΩU (add_smul_mem_of_convex hConv hstep.1 hstep.2.2.2.1.add_mem hs.1 (hs.2.trans h2le)))
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ ↦ f (x k + t • d k)) (fun s ↦ ⟪∇ f (x k + s • d k), d k⟫_ℝ) h2pos
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    refine ⟨ξ, Ioo_subset_Icc_self hξ_mem, ?_⟩
    simp only [zero_smul, add_zero, sub_zero] at hξ_eq
    have hdiv : -γ * (2 * α k) * (f (x k) - fTarget) <
        (f (x k + (2 * α k) • d k) - f (x k)) / (2 * α k) := by
      rw [lt_div_iff₀ h2pos]
      linarith [hRun'.2.2.1 k, show (-γ * (2 * α k) * (f (x k) - fTarget)) * (2 * α k) =
        -(γ * (2 * α k) ^ 2 * (f (x k) - fTarget)) by ring]
    linarith
  classical
  let ξ : ℕ → ℝ := fun k ↦ if hk : α k < 1 then (hmvt k hk).choose else 0
  have hξ_nonneg : ∀ k, 0 ≤ ξ k := fun k ↦ by
    dsimp only [ξ]; split_ifs with hk; exacts [(hmvt k hk).choose_spec.1.1, le_rfl]
  have hξ_le : ∀ᶠ k in atTop, ξ k ≤ 2 * α k := by
    filter_upwards [hα_lt_one] with k hk
    simp only [ξ, hk, ↓reduceDIte]
    exact (hmvt k hk).choose_spec.1.2
  have hξ_lim : Tendsto ξ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hα0.const_mul 2) (Eventually.of_forall hξ_nonneg) hξ_le
  have hpt_lim : Tendsto (fun k ↦ x k + ξ k • d k) (atTop ⊓ 𝓟 K₂) (𝓝 xStar) := by
    simpa using hx_lim₂.add ((hξ_lim.mono_left inf_le_left).smul hd_lim)
  have hinner_lim :
      Tendsto (fun k ↦ ⟪∇ f (x k + ξ k • d k), d k⟫_ℝ) (atTop ⊓ 𝓟 K₂)
        (𝓝 ⟪∇ f xStar, dBar⟫_ℝ) :=
    ((continuousAt_gradient_of_contDiffOn hU_open hf hxStar_U).tendsto.comp hpt_lim).inner hd_lim
  have hlhs_lim :
      Tendsto (fun k ↦ -γ * (2 * α k) * (f (x k) - fTarget)) (atTop ⊓ 𝓟 K₂) (𝓝 0) := by
    have h2α : Tendsto (fun k ↦ -γ * (2 * α k)) (atTop ⊓ 𝓟 K₂) (𝓝 0) := by
      simpa using ((hα0.mono_left inf_le_left).const_mul 2).const_mul (-γ)
    have hfx : Tendsto (fun k ↦ f (x k) - fTarget) (atTop ⊓ 𝓟 K₂) (𝓝 (f xStar - fTarget)) :=
      ((hf.continuousOn.continuousAt (hU_open.mem_nhds hxStar_U)).tendsto.comp hx_lim₂).sub_const _
    simpa using h2α.mul hfx
  have hineq_ev : ∀ᶠ k in atTop ⊓ 𝓟 K₂,
      -γ * (2 * α k) * (f (x k) - fTarget) ≤ ⟪∇ f (x k + ξ k • d k), d k⟫_ℝ := by
    filter_upwards [hα_lt_one.filter_mono inf_le_left] with k hk
    simp only [ξ, hk, ↓reduceDIte]
    exact (hmvt k hk).choose_spec.2
  exact le_of_tendsto_of_tendsto hlhs_lim hinner_lim hineq_ev

/-- When the chosen unit directions `v k` asymptotically align with the `p`-normalized gradients
`(p (∇ f (x k)))⁻¹ • ∇ f (x k)` along an infinite subsequence `K₁` where `x k → xStar` and
`f (x k) - fTarget` is bounded away from zero, every feasible perturbation `d'` with `p d' ≤ Δ` and
`xStar + d' ∈ Ω` satisfies `0 ≤ ⟪∇ f xStar, d'⟫_ℝ`. -/
theorem alg21_inner_gradient_nonneg_of_norm_le (hp : ∀ z, p z = 0 → z = 0)
    (hClosed : IsClosed Ω) (hConv : Convex ℝ Ω) (hU_open : IsOpen U) (hΩU : Ω ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α)
    (hAway : ∃ c > 0, ∀ k, c ≤ f (x k) - fTarget)
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : Tendsto x (atTop ⊓ 𝓟 K₁) (𝓝 xStar))
    (hv : Tendsto (fun k ↦ p (v k - (p (∇ f (x k)))⁻¹ • ∇ f (x k))) (atTop ⊓ 𝓟 K₁) (𝓝 0)) :
    ∀ d' : EuclideanSpace ℝ (Fin n), p d' ≤ Δ → xStar + d' ∈ Ω → 0 ≤ ⟪∇ f xStar, d'⟫_ℝ := by
  intro d' hd'_norm hd'_mem
  by_cases hgrad0 : ∇ f xStar = 0
  · simp [hgrad0]
  · have hRun' := isAlg21Run_iff.mp hRun
    obtain ⟨⟨dBar, hdBar⟩, hnonneg⟩ :=
      alg21_exists_clusterPt_and_inner_gradient_nonneg hp hClosed hConv hU_open hΩU hf
        hRun hAway hK₁ hxStar
    have hdBar_nonneg : 0 ≤ ⟪∇ f xStar, dBar⟫_ℝ := hnonneg dBar hdBar
    obtain ⟨K₂, hK₂_sub, hK₂_inf, hd_lim⟩ :=
      mapClusterPt_atTop_inf_principal_iff_exists_infinite_tendsto.mp hdBar
    have hF₁_ne : (atTop ⊓ 𝓟 K₁).NeBot := neBot_atTop_inf_principal_of_infinite hK₁
    have hF₂_ne : (atTop ⊓ 𝓟 K₂).NeBot := neBot_atTop_inf_principal_of_infinite hK₂_inf
    have hF₂_le_F₁ : atTop ⊓ 𝓟 K₂ ≤ atTop ⊓ 𝓟 K₁ :=
      inf_le_inf_left _ (principal_mono.mpr hK₂_sub)
    have hxStar_mem : xStar ∈ Ω :=
      hClosed.mem_of_tendsto hxStar (Eventually.of_forall hRun.mem_domain)
    have hgrad_lim : Tendsto (fun k ↦ ∇ f (x k)) (atTop ⊓ 𝓟 K₁) (𝓝 (∇ f xStar)) :=
      (continuousAt_gradient_of_contDiffOn hU_open hf (hΩU hxStar_mem)).tendsto.comp hxStar
    have hpgrad_pos : 0 < p (∇ f xStar) :=
      lt_of_le_of_ne (apply_nonneg p _) (fun h ↦ hgrad0 (hp _ h.symm))
    have hpgrad_lim : Tendsto (fun k ↦ p (∇ f (x k))) (atTop ⊓ 𝓟 K₁) (𝓝 (p (∇ f xStar))) :=
      (continuous_seminorm p).continuousAt.tendsto.comp hgrad_lim
    let gStar : EuclideanSpace ℝ (Fin n) := (p (∇ f xStar))⁻¹ • ∇ f xStar
    have hnorm_grad_lim :
        Tendsto (fun k ↦ (p (∇ f (x k)))⁻¹ • ∇ f (x k)) (atTop ⊓ 𝓟 K₁) (𝓝 gStar) :=
      (hpgrad_lim.inv₀ hpgrad_pos.ne').smul hgrad_lim
    obtain ⟨cn, hcn_pos, hcn⟩ := exists_pos_mul_norm_le_seminorm p hp
    have hdiff_norm0 :
        Tendsto (fun k ↦ ‖v k - (p (∇ f (x k)))⁻¹ • ∇ f (x k)‖) (atTop ⊓ 𝓟 K₁) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hv.div_const cn)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun k ↦ (le_div_iff₀ hcn_pos).mpr (by rw [mul_comm]; exact hcn _))
    have hv_lim₂ : Tendsto v (atTop ⊓ 𝓟 K₂) (𝓝 gStar) := by
      have hv_lim : Tendsto v (atTop ⊓ 𝓟 K₁) (𝓝 gStar) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm0).add hnorm_grad_lim
      exact hv_lim.mono_left hF₂_le_F₁
    have hx_lim₂ : Tendsto x (atTop ⊓ 𝓟 K₂) (𝓝 xStar) := hxStar.mono_left hF₂_le_F₁
    have hΔ_pos : 0 < Δ := hRun'.1
    let θ : ℕ → ℝ := fun k ↦ (1 + p (x k - xStar) / Δ)⁻¹
    let dHat : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ θ k • (xStar + d' - x k)
    obtain ⟨c, hc_pos, hc⟩ := hAway
    have hgt : ∀ k, fTarget < f (x k) := fun k ↦ by linarith [hc k]
    have hdHat_ineq : ∀ k, ⟪v k, d k⟫_ℝ ≤ ⟪v k, dHat k⟫_ℝ := by
      intro k
      have hstep := isAlg21Step_iff.mp ((hRun'.2.2.2.2.2 k).1 (hgt k))
      have hdenom_ge : 1 ≤ 1 + p (x k - xStar) / Δ :=
        le_add_of_nonneg_right (div_nonneg (apply_nonneg p _) hΔ_pos.le)
      have hdenom_pos : 0 < 1 + p (x k - xStar) / Δ := zero_lt_one.trans_le hdenom_ge
      have hθ_nonneg : 0 ≤ θ k := inv_nonneg.mpr hdenom_pos.le
      have hθ_le_one : θ k ≤ 1 := inv_le_one_of_one_le₀ hdenom_ge
      have hdHat_norm : p (dHat k) ≤ Δ := by
        have htri : p (xStar + d' - x k) ≤ Δ + p (x k - xStar) := by
          have heq : xStar + d' - x k = d' - (x k - xStar) := by abel
          rw [heq]
          linarith [map_sub_le_add p d' (x k - xStar)]
        rw [map_smul_eq_mul, Real.norm_of_nonneg hθ_nonneg]
        calc
          θ k * p (xStar + d' - x k) ≤ θ k * (Δ + p (x k - xStar)) :=
            mul_le_mul_of_nonneg_left htri hθ_nonneg
          _ = Δ := by dsimp only [θ]; field_simp [hΔ_pos.ne', hdenom_pos.ne']
      have hdHat_mem : x k + dHat k ∈ Ω := by
        have heq : x k + dHat k = (1 - θ k) • x k + θ k • (xStar + d') := by
          dsimp only [dHat]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact hConv hstep.1 hd'_mem (sub_nonneg.mpr hθ_le_one) hθ_nonneg (sub_add_cancel 1 _)
      exact hstep.2.2.2.1.inner_le hdHat_norm hdHat_mem
    have hθ_lim : Tendsto θ (atTop ⊓ 𝓟 K₂) (𝓝 1) := by
      have hx_sub0 : Tendsto (fun k ↦ x k - xStar) (atTop ⊓ 𝓟 K₂) (𝓝 0) := by
        simpa using hx_lim₂.sub_const xStar
      have hp0 : Tendsto (fun k ↦ p (x k - xStar)) (atTop ⊓ 𝓟 K₂) (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using
          (continuous_seminorm p).continuousAt.tendsto.comp hx_sub0
      have hden : Tendsto (fun k ↦ 1 + p (x k - xStar) / Δ) (atTop ⊓ 𝓟 K₂) (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hp0.div_const Δ)
      simpa using hden.inv₀ one_ne_zero
    have hdHat_lim : Tendsto dHat (atTop ⊓ 𝓟 K₂) (𝓝 d') := by
      have htilde : Tendsto (fun k ↦ xStar + d' - x k) (atTop ⊓ 𝓟 K₂) (𝓝 d') := by
        simpa using (tendsto_const_nhds (x := xStar + d')).sub hx_lim₂
      simpa using hθ_lim.smul htilde
    have hg_le : ⟪gStar, dBar⟫_ℝ ≤ ⟪gStar, d'⟫_ℝ :=
      le_of_tendsto_of_tendsto (hv_lim₂.inner hd_lim) (hv_lim₂.inner hdHat_lim)
        (Eventually.of_forall hdHat_ineq)
    have hg_bar_nonneg : 0 ≤ ⟪gStar, dBar⟫_ℝ := by
      rw [real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.mpr hpgrad_pos.le) hdBar_nonneg
    have hg_d'_nonneg : 0 ≤ ⟪gStar, d'⟫_ℝ := hg_bar_nonneg.trans hg_le
    rw [real_inner_smul_left] at hg_d'_nonneg
    have hmul := mul_nonneg hpgrad_pos.le hg_d'_nonneg
    rwa [← mul_assoc, mul_inv_cancel₀ hpgrad_pos.ne', one_mul] at hmul

/-- Global convergence of the general derivative-free optimization framework: if `f` is `C^1` on
an open neighborhood `U` of the closed convex domain `Ω`, the constrained initial relaxed sublevel
set `{z ∈ Ω | f z ≤ f (x 0) + ∑' k, η k}` is bounded, and along an infinite index set `K₁` the unit
directions `v k` asymptotically align with `(p (∇ f (x k)))⁻¹ • ∇ f (x k)`, then for every
tolerance `ε > 0`, either some iterate achieves `f (x k) ≤ fTarget + ε` or `{x k}` admits a
cluster point `xStar ∈ Ω` satisfying the first-order variational inequality
`0 ≤ ⟪∇ f xStar, d'⟫_ℝ` for all `d'` with `xStar + d' ∈ Ω`. -/
theorem alg21_global_convergence (hp : ∀ z, p z = 0 → z = 0)
    (hClosed : IsClosed Ω) (hConv : Convex ℝ Ω) (hU_open : IsOpen U) (hΩU : Ω ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α)
    (hBounded : Bornology.IsBounded {z ∈ Ω | f z ≤ f (x 0) + ∑' k, η k})
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite)
    (hv : Tendsto (fun k ↦ p (v k - (p (∇ f (x k)))⁻¹ • ∇ f (x k))) (atTop ⊓ 𝓟 K₁) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ, f (x k) ≤ fTarget + ε) ∨
      ∃ xStar ∈ Ω, MapClusterPt xStar atTop x ∧
        ∀ d' : EuclideanSpace ℝ (Fin n), xStar + d' ∈ Ω → 0 ≤ ⟪∇ f xStar, d'⟫_ℝ := by
  by_cases hex : ∃ k : ℕ, f (x k) ≤ fTarget + ε
  · exact Or.inl hex
  · refine Or.inr ?_
    push Not at hex
    have hAway : ∃ c > 0, ∀ k, c ≤ f (x k) - fTarget := ⟨ε, hε, fun k ↦ by linarith [hex k]⟩
    let S : Set (EuclideanSpace ℝ (Fin n)) := closure {z ∈ Ω | f z ≤ f (x 0) + ∑' k, η k}
    have hx_in_S : ∀ k, x k ∈ S := fun k ↦
      subset_closure ⟨hRun.mem_domain k, hRun.le_init_add_tsum k⟩
    have hF₁_ne : (atTop ⊓ 𝓟 K₁).NeBot := neBot_atTop_inf_principal_of_infinite hK₁
    obtain ⟨xStar, -, hxStar_cl⟩ :=
      hBounded.isCompact_closure.exists_clusterPt
        (tendsto_principal.mpr (Eventually.of_forall hx_in_S) :
          Tendsto x (atTop ⊓ 𝓟 K₁) (𝓟 S))
    obtain ⟨K₁', hK₁'_sub, hK₁'_inf, hxStar_lim⟩ :=
      mapClusterPt_atTop_inf_principal_iff_exists_infinite_tendsto.mp hxStar_cl
    have hF₁'_ne : (atTop ⊓ 𝓟 K₁').NeBot := neBot_atTop_inf_principal_of_infinite hK₁'_inf
    have hxStar_mem : xStar ∈ Ω :=
      hClosed.mem_of_tendsto hxStar_lim (Eventually.of_forall hRun.mem_domain)
    have hloc :=
      alg21_inner_gradient_nonneg_of_norm_le hp hClosed hConv hU_open hΩU hf
        hRun hAway hK₁'_inf hxStar_lim
        (hv.mono_left (inf_le_inf_left _ (principal_mono.mpr hK₁'_sub)))
    refine ⟨xStar, hxStar_mem, MapClusterPt.mono hxStar_cl inf_le_left, fun d' hd'_mem ↦ ?_⟩
    have hΔ_pos : 0 < Δ := (isAlg21Run_iff.mp hRun).1
    let t : ℝ := (1 + p d' / Δ)⁻¹
    have hden_ge : 1 ≤ 1 + p d' / Δ :=
      le_add_of_nonneg_right (div_nonneg (apply_nonneg p d') hΔ_pos.le)
    have hden_pos : 0 < 1 + p d' / Δ := zero_lt_one.trans_le hden_ge
    have ht_pos : 0 < t := inv_pos.mpr hden_pos
    have ht_le_one : t ≤ 1 := inv_le_one_of_one_le₀ hden_ge
    have htd_norm : p (t • d') ≤ Δ := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le]
      have heq : Δ * (1 + p d' / Δ) = Δ + p d' := by field_simp [hΔ_pos.ne']
      exact (inv_mul_le_iff₀ hden_pos).mpr (by linarith)
    have htd_mem : xStar + t • d' ∈ Ω :=
      add_smul_mem_of_convex hConv hxStar_mem hd'_mem ht_pos.le ht_le_one
    have hscaled : 0 ≤ ⟪∇ f xStar, t • d'⟫_ℝ := hloc (t • d') htd_norm htd_mem
    rw [real_inner_smul_right] at hscaled
    exact nonneg_of_mul_nonneg_right hscaled ht_pos

/-- Global convergence under boundedness of the ambient sublevel set
`{z | f z ≤ f (x 0) + ∑' k, η k}`. -/
theorem alg21_global_convergence_of_sublevel_bounded (hp : ∀ z, p z = 0 → z = 0)
    (hClosed : IsClosed Ω) (hConv : Convex ℝ Ω) (hU_open : IsOpen U) (hΩU : Ω ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hRun : IsAlg21Run p Ω f fTarget Δ γ η x v d α)
    (hBounded : Bornology.IsBounded {z | f z ≤ f (x 0) + ∑' k, η k})
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite)
    (hv : Tendsto (fun k ↦ p (v k - (p (∇ f (x k)))⁻¹ • ∇ f (x k))) (atTop ⊓ 𝓟 K₁) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ, f (x k) ≤ fTarget + ε) ∨
      ∃ xStar ∈ Ω, MapClusterPt xStar atTop x ∧
        ∀ d' : EuclideanSpace ℝ (Fin n), xStar + d' ∈ Ω → 0 ≤ ⟪∇ f xStar, d'⟫_ℝ :=
  alg21_global_convergence hp hClosed hConv hU_open hΩU hf hRun
    (hBounded.subset fun _ hz ↦ hz.2) hK₁ hv hε

/-- Euclidean-norm specialization (`p = normSeminorm ℝ (EuclideanSpace ℝ (Fin n))`) of global
convergence. -/
theorem alg21_global_convergence_euclidean
    (hClosed : IsClosed Ω) (hConv : Convex ℝ Ω) (hU_open : IsOpen U) (hΩU : Ω ⊆ U)
    (hf : ContDiffOn ℝ 1 f U)
    (hRun : IsAlg21Run (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) Ω f fTarget Δ γ η x v d α)
    (hBounded : Bornology.IsBounded {z ∈ Ω | f z ≤ f (x 0) + ∑' k, η k})
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite)
    (hv : Tendsto (fun k ↦ ‖v k - ‖∇ f (x k)‖⁻¹ • ∇ f (x k)‖) (atTop ⊓ 𝓟 K₁) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ, f (x k) ≤ fTarget + ε) ∨
      ∃ xStar ∈ Ω, MapClusterPt xStar atTop x ∧
        ∀ d' : EuclideanSpace ℝ (Fin n), xStar + d' ∈ Ω → 0 ≤ ⟪∇ f xStar, d'⟫_ℝ :=
  alg21_global_convergence (fun _ hz ↦ norm_eq_zero.mp hz) hClosed hConv hU_open hΩU hf
    hRun hBounded hK₁ hv hε

end GlobalConvergence

end Papers.arxiv_2104_02823

end
