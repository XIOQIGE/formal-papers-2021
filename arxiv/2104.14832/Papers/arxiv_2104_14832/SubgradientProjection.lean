module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Touraj Nikazad and Mahdi Mirzapour,
"A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation", arXiv:2104.14832 (v1), https://arxiv.org/abs/2104.14832 (J. Nonlinear Convex
Anal. 22(4), 801-817, 2021). Original paper copyright (c) 2021 Touraj Nikazad and Mahdi
Mirzapour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_14832.StringConvergence
public import Papers.arxiv_2104_14832.SubgradientCore

/-!
# String-Averaging Subgradient Projection Convergence and Quadratic Feasibility

Formalizes Section 4.2 string-averaging convergence for $I^t = (t)$ (cyclic and parallel block
subgradient projections) and Section 5 (``) nonlinear convex quadratic feasibility
(`quadFeasFun`, `quadFeasGrad`, `existsUnique_tendsto_quadFeasFun`) from Touraj Nikazad and
Mahdi Mirzapour, *A string averaging method based on strictly quasi-nonexpansive operators with
generalized relaxation* (`arXiv:2104.14832v1`), together with concrete 2D witnesses for parallel
quadratic feasibility (`existsUnique_tendsto_quadWitness`) and non-cutter ($\mu_t = 3/2$) cyclic
subgradient string averaging (`existsUnique_tendsto_cyclicSubgradWitness`).
-/

@[expose] public section

namespace Papers.arxiv_2104_14832

open Bornology Filter Topology
open MonotoneOperator
open scoped InnerProductSpace Matrix

/-! ### String-Averaging Demiclosedness and Convergence for $I^t = (t)$ -/

section CyclicStringAvg

variable {H τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ ω_str : τ → ℝ} {g : τ → H → ℝ} {ℓ : τ → H → H} {ε : ℝ} {lam : ℕ → ℝ}

private lemma nonempty_iInter_cyclic (hμ : ∀ t, μ t ∈ Set.Ioo 0 2) (hcons : ∃ z : H, ∀ t, g t z ≤ 0)
    (hsub : ∀ t x, ℓ t x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g t w : EReal)) x) :
    (⋂ t, Function.fixedPoints (cyclicSubgradProjOp (μ t) (g t) (ℓ t))).Nonempty := by
  obtain ⟨z, hz⟩ := hcons
  exact ⟨z, Set.mem_iInter.mpr fun t ↦ by
    rw [fixedPoints_cyclicSubgradProjOp (hμ t).1.ne' ⟨z, hz t⟩ (hsub t), Set.mem_ofPred_eq,
      posPartFun_eq_zero_iff]; exact hz t⟩

variable [Fintype τ]

/-- Fixed-point set of `stringAvgOp` for cyclic subgradient projections along $I^t = [t]$. -/
theorem fixedPoints_stringAvgOp_cyclicSubgradProjOp (hμ : ∀ t, μ t ∈ Set.Ioo 0 2)
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1) (hcons : ∃ z : H, ∀ t, g t z ≤ 0)
    (hsub : ∀ t x, ℓ t x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g t w : EReal)) x) :
    Function.fixedPoints
      (stringAvgOp (fun t ↦ cyclicSubgradProjOp (μ t) (g t) (ℓ t)) (fun t ↦ [t]) ω_str) =
      {x : H | ∀ t, g t x ≤ 0} := by
  obtain ⟨z, hz⟩ := hcons
  rw [fixedPoints_stringAvgOp (fun t ↦ ⟨t, List.mem_singleton_self t⟩) hω_pos hω_sum
    (fun t ↦ isStrictlyQuasiNonexpansive_cyclicSubgradProjOp (hμ t) ⟨z, hz t⟩ (hsub t))
    (nonempty_iInter_cyclic hμ ⟨z, hz⟩ hsub)]
  ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact forall_congr' fun t ↦ by
    rw [fixedPoints_cyclicSubgradProjOp (hμ t).1.ne' ⟨z, hz t⟩ (hsub t), Set.mem_ofPred_eq,
      posPartFun_eq_zero_iff]

/-- Both demiclosedness conditions (for $T - \mathrm{Id}$ and every $U_t - \mathrm{Id}$) hold for
cyclic subgradient projections along single-element strings $I^t = [t]$. -/
theorem demiclosed_stringAvgOp_cyclicSubgradProjOp (hμ : ∀ t, μ t ∈ Set.Ioo 0 2)
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1) (hcons : ∃ z : H, ∀ t, g t z ≤ 0)
    (hsub : ∀ t x, ℓ t x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g t w : EReal)) x)
    (hbdd : ∀ t, ∀ S : Set H, Bornology.IsBounded S → Bornology.IsBounded (ℓ t '' S)) :
    IsDemiclosedAtZero (fun x ↦
        stringAvgOp (fun t ↦ cyclicSubgradProjOp (μ t) (g t) (ℓ t)) (fun t ↦ [t]) ω_str x - x) ∧
      ∀ t : τ, IsDemiclosedAtZero (fun x ↦
        stringCompOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) [t] x - x) := by
  obtain ⟨z, hz⟩ := hcons
  have hdemiU := fun t ↦
    isDemiclosedAtZero_cyclicSubgradProjOp_sub_id (hμ t).1.ne' ⟨z, hz t⟩ (hsub t) (hbdd t)
  rw [stringAvgOp_def]
  exact ⟨isDemiclosedAtZero_weightedAvgOp_sub_id_of_isStronglyQuasiNonexpansive hω_pos hω_sum
    (nonempty_iInter_cyclic hμ ⟨z, hz⟩ hsub)
    (fun t ↦ ⟨(2 - μ t) / μ t, div_pos (sub_pos.mpr (hμ t).2) (hμ t).1,
      isStronglyQuasiNonexpansive_cyclicSubgradProjOp (hμ t) ⟨z, hz t⟩ (hsub t)⟩) hdemiU, hdemiU⟩

/-- Unconditional finite-dimensional satisfaction of both demiclosedness conditions for cyclic
subgradient projections along $I^t = [t]$. -/
theorem demiclosed_stringAvgOp_cyclicSubgradProjOp_of_finiteDimensional [FiniteDimensional ℝ H]
    (hμ : ∀ t, μ t ∈ Set.Ioo 0 2) (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1)
    (hg : ∀ t, ConvexOn ℝ Set.univ (g t)) (hcons : ∃ z : H, ∀ t, g t z ≤ 0)
    (hsub : ∀ t x, ℓ t x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g t w : EReal)) x) :
    IsDemiclosedAtZero (fun x ↦
        stringAvgOp (fun t ↦ cyclicSubgradProjOp (μ t) (g t) (ℓ t)) (fun t ↦ [t]) ω_str x - x) ∧
      ∀ t : τ, IsDemiclosedAtZero (fun x ↦
        stringCompOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) [t] x - x) :=
  demiclosed_stringAvgOp_cyclicSubgradProjOp hμ hω_pos hω_sum hcons hsub
    fun t _ hS ↦ isBounded_image_of_mem_subdifferential_innerₗ (hg t) (hsub t) hS

/-- Weak convergence in a Hilbert space of generalized-relaxation string averaging for cyclic
subgradient projections along $I^t = [t]$. -/
theorem existsUnique_tendsto_toWeakSpace_cyclicSubgradProjOp [CompleteSpace H]
    (hμ : ∀ t, μ t ∈ Set.Ioo 0 2) (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1)
    (hcons : ∃ z : H, ∀ t, g t z ≤ 0)
    (hsub : ∀ t x, ℓ t x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g t w : EReal)) x)
    (hbdd : ∀ t, ∀ S : Set H, Bornology.IsBounded S → Bornology.IsBounded (ℓ t '' S))
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) :
    ∃! xStar : H, (∀ t, g t xStar ≤ 0) ∧ Tendsto (fun k ↦ toWeakSpace ℝ H (genRelaxIter
      (maxStepSize ω_str (fun t ↦ stringCompOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) [t]))
      lam (stringAvgOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) (fun t ↦ [t]) ω_str) x₀ k))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z, hz⟩ := hcons
  have hcov : ∀ t : τ, ∃ s : τ, t ∈ ([s] : List τ) := fun t ↦ ⟨t, List.mem_singleton_self t⟩
  have hsqne := fun t ↦ isStrictlyQuasiNonexpansive_cyclicSubgradProjOp (hμ t) ⟨z, hz t⟩ (hsub t)
  have hfix := nonempty_iInter_cyclic hμ ⟨z, hz⟩ hsub
  have hdemi := (demiclosed_stringAvgOp_cyclicSubgradProjOp hμ hω_pos hω_sum ⟨z, hz⟩ hsub hbdd).1
  obtain ⟨xStar, ⟨hmem, _, hlim⟩, huniq⟩ := existsUnique_tendsto_toWeakSpace_stringAvgOp
    hcov hω_pos hω_sum hsqne hfix hε hlam (Or.inl hdemi) x₀
  have hfix_eq := fixedPoints_stringAvgOp_cyclicSubgradProjOp hμ hω_pos hω_sum ⟨z, hz⟩ hsub
  refine ⟨xStar, ⟨by rwa [hfix_eq] at hmem, hlim⟩, fun y ⟨hy_feas, hy_lim⟩ ↦ ?_⟩
  have hy_mem : y ∈ Function.fixedPoints
      (stringAvgOp (fun t ↦ cyclicSubgradProjOp (μ t) (g t) (ℓ t)) (fun t ↦ [t]) ω_str) :=
    hfix_eq.symm ▸ hy_feas
  exact huniq y ⟨hy_mem, fixedPoints_stringAvgOp hcov hω_pos hω_sum hsqne hfix ▸ hy_mem, hy_lim⟩

/-- Unconditional weak and norm convergence on a finite-dimensional real inner product space for
cyclic subgradient projections along $I^t = [t]$. -/
theorem existsUnique_tendsto_cyclicSubgradProjOp_of_finiteDimensional [FiniteDimensional ℝ H]
    (hμ : ∀ t, μ t ∈ Set.Ioo 0 2) (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1)
    (hg : ∀ t, ConvexOn ℝ Set.univ (g t)) (hcons : ∃ z : H, ∀ t, g t z ≤ 0)
    (hsub : ∀ t x, ℓ t x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g t w : EReal)) x)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) :
    ∃! xStar : H, (∀ t, g t xStar ≤ 0) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (genRelaxIter (maxStepSize ω_str
          (fun t ↦ stringCompOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) [t])) lam
        (stringAvgOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) (fun t ↦ [t]) ω_str) x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (genRelaxIter (maxStepSize ω_str
          (fun t ↦ stringCompOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) [t])) lam
        (stringAvgOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) (fun t ↦ [t]) ω_str) x₀)
        atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hfeas, hweak⟩, huniq⟩ := existsUnique_tendsto_toWeakSpace_cyclicSubgradProjOp
    hμ hω_pos hω_sum hcons hsub
    (fun t _ hS ↦ isBounded_image_of_mem_subdifferential_innerₗ (hg t) (hsub t) hS) hε hlam x₀
  exact ⟨xStar, ⟨hfeas, hweak, tendsto_of_tendsto_toWeakSpace_finiteDimensional hweak⟩,
    fun y ⟨hy_feas, hy_weak, _⟩ ↦ huniq y ⟨hy_feas, hy_weak⟩⟩

/-- Existence of a global subgradient selection $\ell_t(x) \in \partial g_t(x)$ together with
unconditional weak and norm convergence for all initial points $x_0 \in H$ on a finite-dimensional
real inner product space for cyclic subgradient projections along $I^t = [t]$. -/
theorem exists_subgradient_selection_and_tendsto_cyclicSubgradProjOp_of_finiteDimensional
    [FiniteDimensional ℝ H] (hμ : ∀ t, μ t ∈ Set.Ioo 0 2) (hω_pos : ∀ t, 0 < ω_str t)
    (hω_sum : ∑ t, ω_str t = 1) (hg : ∀ t, ConvexOn ℝ Set.univ (g t))
    (hcons : ∃ z : H, ∀ t, g t z ≤ 0) (hε : ε ∈ Set.Ioo 0 (1 / 2))
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) :
    ∃ ℓ : τ → H → H,
      (∀ t x, ℓ t x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g t w : EReal)) x) ∧
      ∀ x₀ : H, ∃! xStar : H, (∀ t, g t xStar ≤ 0) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (genRelaxIter (maxStepSize ω_str
            (fun t ↦ stringCompOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) [t])) lam
          (stringAvgOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) (fun t ↦ [t]) ω_str)
          x₀ k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
        Tendsto (genRelaxIter (maxStepSize ω_str
            (fun t ↦ stringCompOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) [t])) lam
          (stringAvgOp (fun s ↦ cyclicSubgradProjOp (μ s) (g s) (ℓ s)) (fun t ↦ [t]) ω_str) x₀)
          atTop (𝓝 xStar) := by
  classical
  choose ℓ hsub using fun t ↦ exists_subgradient_selection_innerₗ (hg t)
  exact ⟨ℓ, hsub, fun x₀ ↦ existsUnique_tendsto_cyclicSubgradProjOp_of_finiteDimensional
    hμ hω_pos hω_sum hg hcons hsub hε hlam x₀⟩

end CyclicStringAvg

section ParallelStringAvg

variable {H J τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : τ → Finset J} {ω_blk : τ → J → ℝ} {ω_str : τ → ℝ} {g : J → H → ℝ} {ℓ : J → H → H}
  {ε : ℝ} {lam : ℕ → ℝ}

private lemma nonempty_iInter_parallel (hω_blk_pos : ∀ t, ∀ i ∈ B t, 0 < ω_blk t i)
    (hω_blk_sum : ∀ t, ∑ i ∈ B t, ω_blk t i = 1) (hcons : ∃ z : H, ∀ i : J, g i z ≤ 0)
    (hsub : ∀ i x, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    (⋂ t, Function.fixedPoints (parallelSubgradProjOp (B t) (ω_blk t) g ℓ)).Nonempty := by
  obtain ⟨z, hz⟩ := hcons
  exact ⟨z, Set.mem_iInter.mpr fun t ↦ by
    rw [fixedPoints_parallelSubgradProjOp (hω_blk_pos t) (hω_blk_sum t) ⟨z, fun i _ ↦ hz i⟩
      (fun i _ ↦ hsub i), Set.mem_ofPred_eq]; exact fun i _ ↦ posPartFun_eq_zero_iff.mpr (hz i)⟩

variable [Fintype τ]

/-- Fixed-point set of `stringAvgOp` for parallel block subgradient projections along $I^t = [t]$
with covering blocks $\bigcup_t B_t = J$. -/
theorem fixedPoints_stringAvgOp_parallelSubgradProjOp (hcover : ∀ i : J, ∃ t : τ, i ∈ B t)
    (hω_blk_pos : ∀ t, ∀ i ∈ B t, 0 < ω_blk t i) (hω_blk_sum : ∀ t, ∑ i ∈ B t, ω_blk t i = 1)
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1) (hcons : ∃ z : H, ∀ i : J, g i z ≤ 0)
    (hsub : ∀ i x, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    Function.fixedPoints
      (stringAvgOp (fun t ↦ parallelSubgradProjOp (B t) (ω_blk t) g ℓ) (fun t ↦ [t]) ω_str) =
      {x : H | ∀ i : J, g i x ≤ 0} := by
  obtain ⟨z, hz⟩ := hcons
  rw [fixedPoints_stringAvgOp (fun t ↦ ⟨t, List.mem_singleton_self t⟩) hω_pos hω_sum
    (fun t ↦ isStrictlyQuasiNonexpansive_parallelSubgradProjOp (hω_blk_pos t) (hω_blk_sum t)
      ⟨z, fun i _ ↦ hz i⟩ (fun i _ ↦ hsub i))
    (nonempty_iInter_parallel hω_blk_pos hω_blk_sum ⟨z, hz⟩ hsub),
    setOf_forall_le_zero_eq_iInter_blocks hcover g]
  exact Set.iInter_congr fun t ↦ fixedPoints_parallelSubgradProjOp (hω_blk_pos t) (hω_blk_sum t)
    ⟨z, fun i _ ↦ hz i⟩ fun i _ ↦ hsub i

/-- Both demiclosedness conditions (for $T - \mathrm{Id}$ and every $U_t - \mathrm{Id}$) hold for
parallel block subgradient projections along single-element strings $I^t = [t]$. -/
theorem demiclosed_stringAvgOp_parallelSubgradProjOp
    (hω_blk_pos : ∀ t, ∀ i ∈ B t, 0 < ω_blk t i) (hω_blk_sum : ∀ t, ∑ i ∈ B t, ω_blk t i = 1)
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1) (hcons : ∃ z : H, ∀ i : J, g i z ≤ 0)
    (hsub : ∀ i x, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x)
    (hbdd : ∀ i, ∀ S : Set H, Bornology.IsBounded S → Bornology.IsBounded (ℓ i '' S)) :
    IsDemiclosedAtZero (fun x ↦
        stringAvgOp (fun t ↦ parallelSubgradProjOp (B t) (ω_blk t) g ℓ) (fun t ↦ [t]) ω_str x -
          x) ∧
      ∀ t : τ, IsDemiclosedAtZero (fun x ↦
        stringCompOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) [t] x - x) := by
  obtain ⟨z, hz⟩ := hcons
  have hdemiU := fun t ↦ isDemiclosedAtZero_parallelSubgradProjOp_sub_id (hω_blk_pos t)
    (hω_blk_sum t) ⟨z, fun i _ ↦ hz i⟩ (fun i _ ↦ hsub i) (fun i _ ↦ hbdd i)
  rw [stringAvgOp_def]
  exact ⟨isDemiclosedAtZero_weightedAvgOp_sub_id_of_isStronglyQuasiNonexpansive hω_pos hω_sum
    (nonempty_iInter_parallel hω_blk_pos hω_blk_sum ⟨z, hz⟩ hsub)
    (fun t ↦ ⟨1, zero_lt_one, isCutter_iff_isStronglyQuasiNonexpansive_one.mp
      (isCutter_parallelSubgradProjOp (hω_blk_pos t) (hω_blk_sum t) ⟨z, fun i _ ↦ hz i⟩
        fun i _ ↦ hsub i)⟩) hdemiU, hdemiU⟩

/-- Unconditional finite-dimensional satisfaction of both demiclosedness conditions for parallel
block subgradient projections along $I^t = [t]$. -/
theorem demiclosed_stringAvgOp_parallelSubgradProjOp_of_finiteDimensional [FiniteDimensional ℝ H]
    (hω_blk_pos : ∀ t, ∀ i ∈ B t, 0 < ω_blk t i) (hω_blk_sum : ∀ t, ∑ i ∈ B t, ω_blk t i = 1)
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hcons : ∃ z : H, ∀ i : J, g i z ≤ 0)
    (hsub : ∀ i x, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    IsDemiclosedAtZero (fun x ↦
        stringAvgOp (fun t ↦ parallelSubgradProjOp (B t) (ω_blk t) g ℓ) (fun t ↦ [t]) ω_str x -
          x) ∧
      ∀ t : τ, IsDemiclosedAtZero (fun x ↦
        stringCompOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) [t] x - x) :=
  demiclosed_stringAvgOp_parallelSubgradProjOp hω_blk_pos hω_blk_sum hω_pos hω_sum hcons hsub
    fun i _ hS ↦ isBounded_image_of_mem_subdifferential_innerₗ (hg i) (hsub i) hS

/-- Weak convergence in a Hilbert space of generalized-relaxation string averaging for parallel
block subgradient projections along $I^t = [t]$. -/
theorem existsUnique_tendsto_toWeakSpace_parallelSubgradProjOp [CompleteSpace H]
    (hcover : ∀ i : J, ∃ t : τ, i ∈ B t)
    (hω_blk_pos : ∀ t, ∀ i ∈ B t, 0 < ω_blk t i) (hω_blk_sum : ∀ t, ∑ i ∈ B t, ω_blk t i = 1)
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1) (hcons : ∃ z : H, ∀ i : J, g i z ≤ 0)
    (hsub : ∀ i x, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x)
    (hbdd : ∀ i, ∀ S : Set H, Bornology.IsBounded S → Bornology.IsBounded (ℓ i '' S))
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) :
    ∃! xStar : H, (∀ i : J, g i xStar ≤ 0) ∧ Tendsto (fun k ↦ toWeakSpace ℝ H (genRelaxIter
      (maxStepSize ω_str
        (fun t ↦ stringCompOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) [t])) lam
      (stringAvgOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) (fun t ↦ [t]) ω_str) x₀ k))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z, hz⟩ := hcons
  have hcov : ∀ t : τ, ∃ s : τ, t ∈ ([s] : List τ) := fun t ↦ ⟨t, List.mem_singleton_self t⟩
  have hsqne := fun t ↦ isStrictlyQuasiNonexpansive_parallelSubgradProjOp (hω_blk_pos t)
    (hω_blk_sum t) ⟨z, fun i _ ↦ hz i⟩ (fun i _ ↦ hsub i)
  have hfix := nonempty_iInter_parallel hω_blk_pos hω_blk_sum ⟨z, hz⟩ hsub
  have hdemi := (demiclosed_stringAvgOp_parallelSubgradProjOp hω_blk_pos hω_blk_sum hω_pos hω_sum
    ⟨z, hz⟩ hsub hbdd).1
  obtain ⟨xStar, ⟨hmem, _, hlim⟩, huniq⟩ := existsUnique_tendsto_toWeakSpace_stringAvgOp
    hcov hω_pos hω_sum hsqne hfix hε hlam (Or.inl hdemi) x₀
  have hfix_eq := fixedPoints_stringAvgOp_parallelSubgradProjOp hcover hω_blk_pos hω_blk_sum
    hω_pos hω_sum ⟨z, hz⟩ hsub
  refine ⟨xStar, ⟨by rwa [hfix_eq] at hmem, hlim⟩, fun y ⟨hy_feas, hy_lim⟩ ↦ ?_⟩
  have hy_mem : y ∈ Function.fixedPoints
      (stringAvgOp (fun t ↦ parallelSubgradProjOp (B t) (ω_blk t) g ℓ) (fun t ↦ [t]) ω_str) :=
    hfix_eq.symm ▸ hy_feas
  exact huniq y ⟨hy_mem, fixedPoints_stringAvgOp hcov hω_pos hω_sum hsqne hfix ▸ hy_mem, hy_lim⟩

/-- Unconditional weak and norm convergence on a finite-dimensional real inner product space for
parallel block subgradient projections along $I^t = [t]$. -/
theorem existsUnique_tendsto_parallelSubgradProjOp_of_finiteDimensional [FiniteDimensional ℝ H]
    (hcover : ∀ i : J, ∃ t : τ, i ∈ B t)
    (hω_blk_pos : ∀ t, ∀ i ∈ B t, 0 < ω_blk t i) (hω_blk_sum : ∀ t, ∑ i ∈ B t, ω_blk t i = 1)
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hcons : ∃ z : H, ∀ i : J, g i z ≤ 0)
    (hsub : ∀ i x, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) :
    ∃! xStar : H, (∀ i : J, g i xStar ≤ 0) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (genRelaxIter (maxStepSize ω_str
          (fun t ↦ stringCompOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) [t])) lam
        (stringAvgOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) (fun t ↦ [t]) ω_str) x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (genRelaxIter (maxStepSize ω_str
          (fun t ↦ stringCompOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) [t])) lam
        (stringAvgOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) (fun t ↦ [t]) ω_str) x₀)
        atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hfeas, hweak⟩, huniq⟩ := existsUnique_tendsto_toWeakSpace_parallelSubgradProjOp
    hcover hω_blk_pos hω_blk_sum hω_pos hω_sum hcons hsub
    (fun i _ hS ↦ isBounded_image_of_mem_subdifferential_innerₗ (hg i) (hsub i) hS) hε hlam x₀
  exact ⟨xStar, ⟨hfeas, hweak, tendsto_of_tendsto_toWeakSpace_finiteDimensional hweak⟩,
    fun y ⟨hy_feas, hy_weak, _⟩ ↦ huniq y ⟨hy_feas, hy_weak⟩⟩

/-- Existence of a global subgradient selection $\ell_i(x) \in \partial g_i(x)$ together with
unconditional weak and norm convergence for all initial points $x_0 \in H$ on a finite-dimensional
real inner product space for parallel block subgradient projections along $I^t = [t]$. -/
theorem exists_subgradient_selection_and_tendsto_parallelSubgradProjOp_of_finiteDimensional
    [FiniteDimensional ℝ H] (hcover : ∀ i : J, ∃ t : τ, i ∈ B t)
    (hω_blk_pos : ∀ t, ∀ i ∈ B t, 0 < ω_blk t i) (hω_blk_sum : ∀ t, ∑ i ∈ B t, ω_blk t i = 1)
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hcons : ∃ z : H, ∀ i : J, g i z ≤ 0) (hε : ε ∈ Set.Ioo 0 (1 / 2))
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) :
    ∃ ℓ : J → H → H,
      (∀ i x, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) ∧
      ∀ x₀ : H, ∃! xStar : H, (∀ i : J, g i xStar ≤ 0) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (genRelaxIter (maxStepSize ω_str
            (fun t ↦ stringCompOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) [t])) lam
          (stringAvgOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) (fun t ↦ [t]) ω_str)
          x₀ k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
        Tendsto (genRelaxIter (maxStepSize ω_str
            (fun t ↦ stringCompOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) [t])) lam
          (stringAvgOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s) g ℓ) (fun t ↦ [t]) ω_str)
          x₀) atTop (𝓝 xStar) := by
  classical
  choose ℓ hsub using fun i ↦ exists_subgradient_selection_innerₗ (hg i)
  exact ⟨ℓ, hsub, fun x₀ ↦ existsUnique_tendsto_parallelSubgradProjOp_of_finiteDimensional
    hcover hω_blk_pos hω_blk_sum hω_pos hω_sum hg hcons hsub hε hlam x₀⟩

end ParallelStringAvg

/-! ### Nonlinear Convex Quadratic Feasibility Family and Concrete Witnesses -/

section QuadraticFeasibility

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Convex quadratic constraint function $f(x) = \|G x\|_2^2 + \langle c, x \rangle + d$. -/
noncomputable def quadFeasFun (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n) (d : ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp 2 (G *ᵥ x.ofLp)‖ ^ 2 + ⟪c, x⟫_ℝ + d

/-- Definitional equality for `quadFeasFun`. -/
theorem quadFeasFun_def (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n) (d : ℝ) :
    quadFeasFun G c d = fun x ↦ ‖WithLp.toLp 2 (G *ᵥ x.ofLp)‖ ^ 2 + ⟪c, x⟫_ℝ + d := rfl

/-- Pointwise evaluation formula for `quadFeasFun`. -/
@[simp, grind =] theorem quadFeasFun_apply (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n) (d : ℝ)
    (x : EuclideanSpace ℝ n) :
    quadFeasFun G c d x = ‖WithLp.toLp 2 (G *ᵥ x.ofLp)‖ ^ 2 + ⟪c, x⟫_ℝ + d := rfl

/-- Exact gradient $2 G^T G x + c$ of `quadFeasFun G c d` at $x$. -/
noncomputable def quadFeasGrad (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 ((2 : ℝ) • (Gᵀ *ᵥ (G *ᵥ x.ofLp))) + c

/-- Definitional equality for `quadFeasGrad`. -/
theorem quadFeasGrad_def (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n) :
    quadFeasGrad G c = fun x ↦ WithLp.toLp 2 ((2 : ℝ) • (Gᵀ *ᵥ (G *ᵥ x.ofLp))) + c := rfl

/-- Pointwise evaluation formula for `quadFeasGrad`. -/
@[simp, grind =] theorem quadFeasGrad_apply (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ n) :
    quadFeasGrad G c x = WithLp.toLp 2 ((2 : ℝ) • (Gᵀ *ᵥ (G *ᵥ x.ofLp))) + c := rfl

private lemma inner_toLp_transpose_mulVec (G : Matrix m n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪WithLp.toLp 2 (Gᵀ *ᵥ (G *ᵥ x.ofLp)), y⟫_ℝ =
      ⟪WithLp.toLp 2 (G *ᵥ x.ofLp), WithLp.toLp 2 (G *ᵥ y.ofLp)⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change y.ofLp ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ x.ofLp)) = (G *ᵥ y.ofLp) ⬝ᵥ (G *ᵥ x.ofLp)
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- Matrix-transpose dot-product representation $f(x) = x^T G^T G x + c^T x + d$. -/
theorem quadFeasFun_eq_dotProduct (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n) (d : ℝ)
    (x : EuclideanSpace ℝ n) :
    quadFeasFun G c d x = x.ofLp ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ x.ofLp)) + c.ofLp ⬝ᵥ x.ofLp + d := by
  rw [quadFeasFun_apply, ← real_inner_self_eq_norm_sq, ← inner_toLp_transpose_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct c x,
    star_trivial, star_trivial, dotProduct_comm c.ofLp x.ofLp]

/-- `quadFeasGrad G c x` belongs to the subdifferential of `quadFeasFun G c d` at every $x$. -/
theorem mem_subdifferential_quadFeasGrad (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n) (d : ℝ)
    (x : EuclideanSpace ℝ n) :
    quadFeasGrad G c x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
      (fun z ↦ (quadFeasFun G c d z : EReal)) x := by
  rw [mem_subdifferential_innerₗ_coe_iff]; intro y
  set u : EuclideanSpace ℝ m := WithLp.toLp 2 (G *ᵥ x.ofLp)
  set v : EuclideanSpace ℝ m := WithLp.toLp 2 (G *ᵥ y.ofLp)
  have hsmul : WithLp.toLp 2 ((2 : ℝ) • (Gᵀ *ᵥ (G *ᵥ x.ofLp))) =
      (2 : ℝ) • WithLp.toLp 2 (Gᵀ *ᵥ (G *ᵥ x.ofLp)) := rfl
  have hinner_g : ⟪quadFeasGrad G c x, y - x⟫_ℝ = 2 * ⟪u, v - u⟫_ℝ + ⟪c, y⟫_ℝ - ⟪c, x⟫_ℝ := by
    rw [quadFeasGrad_apply, hsmul, inner_add_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, inner_toLp_transpose_mulVec, inner_toLp_transpose_mulVec,
      ← inner_sub_right u v u]; ring
  have hnorm_v : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
    have hv_eq : v = u + (v - u) := by abel
    nth_rw 1 [hv_eq]; exact norm_add_sq_real u (v - u)
  rw [quadFeasFun_apply, quadFeasFun_apply, hinner_g]
  change 2 * ⟪u, v - u⟫_ℝ + ⟪c, y⟫_ℝ - ⟪c, x⟫_ℝ ≤
    (‖v‖ ^ 2 + ⟪c, y⟫_ℝ + d) - (‖u‖ ^ 2 + ⟪c, x⟫_ℝ + d)
  linarith [hnorm_v, sq_nonneg ‖v - u‖]

/-- Every quadratic function `quadFeasFun G c d` is convex on `Set.univ`. -/
theorem convexOn_quadFeasFun (G : Matrix m n ℝ) (c : EuclideanSpace ℝ n) (d : ℝ) :
    ConvexOn ℝ Set.univ (quadFeasFun G c d) :=
  convexOn_univ_of_nonempty_subdifferential_innerₗ fun x ↦
    ⟨quadFeasGrad G c x, mem_subdifferential_quadFeasGrad G c d x⟩

/-- All-ones vector $(1, \dots, 1)^T \in \mathbb{R}^n$. -/
noncomputable def onesVec (n : Type*) : EuclideanSpace ℝ n := WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ))

/-- Definitional equality for `onesVec`. -/
theorem onesVec_def (n : Type*) : onesVec n = WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ)) := rfl

/-- Coordinate evaluation of `onesVec n`. -/
@[simp, grind =] theorem onesVec_ofLp (n : Type*) (j : n) : (onesVec n).ofLp j = 1 := rfl

/-- Feasibility of `onesVec n` whenever
$d \le -(\|G \mathbf{1}\|_2^2 + \langle c, \mathbf{1} \rangle)$. -/
theorem quadFeasFun_onesVec_nonpos {G : Matrix m n ℝ} {c : EuclideanSpace ℝ n} {d : ℝ}
    (hd : d ≤ -(‖WithLp.toLp 2 (G *ᵥ (onesVec n).ofLp)‖ ^ 2 + ⟪c, onesVec n⟫_ℝ)) :
    quadFeasFun G c d (onesVec n) ≤ 0 := by
  rw [quadFeasFun_apply]; linarith

/-- Unconditional norm and weak convergence of parallel block subgradient string averaging for any
consistent family of nonlinear quadratic convex inequalities constructed via `onesVec n`. -/
theorem existsUnique_tendsto_quadFeasFun {J τ : Type*} [Fintype τ]
    {B : τ → Finset J} (hcover : ∀ i : J, ∃ t : τ, i ∈ B t)
    {ω_blk : τ → J → ℝ} (hω_blk_pos : ∀ t, ∀ i ∈ B t, 0 < ω_blk t i)
    (hω_blk_sum : ∀ t, ∑ i ∈ B t, ω_blk t i = 1) {ω_str : τ → ℝ}
    (hω_pos : ∀ t, 0 < ω_str t) (hω_sum : ∑ t, ω_str t = 1)
    {G : J → Matrix m n ℝ} {c : J → EuclideanSpace ℝ n} {d : J → ℝ}
    (hd : ∀ i : J, d i ≤ -(‖WithLp.toLp 2 (G i *ᵥ (onesVec n).ofLp)‖ ^ 2 + ⟪c i, onesVec n⟫_ℝ))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε))
    (x₀ : EuclideanSpace ℝ n) :
    ∃! xStar : EuclideanSpace ℝ n, (∀ i : J, quadFeasFun (G i) (c i) (d i) xStar ≤ 0) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n) (genRelaxIter (maxStepSize ω_str
          (fun t ↦ stringCompOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s)
            (fun i ↦ quadFeasFun (G i) (c i) (d i)) (fun i ↦ quadFeasGrad (G i) (c i))) [t])) lam
        (stringAvgOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s)
            (fun i ↦ quadFeasFun (G i) (c i) (d i)) (fun i ↦ quadFeasGrad (G i) (c i)))
          (fun t ↦ [t]) ω_str) x₀ k)) atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) xStar)) ∧
      Tendsto (genRelaxIter (maxStepSize ω_str (fun t ↦ stringCompOp (fun s ↦
          parallelSubgradProjOp (B s) (ω_blk s) (fun i ↦ quadFeasFun (G i) (c i) (d i))
            (fun i ↦ quadFeasGrad (G i) (c i))) [t])) lam
        (stringAvgOp (fun s ↦ parallelSubgradProjOp (B s) (ω_blk s)
            (fun i ↦ quadFeasFun (G i) (c i) (d i)) (fun i ↦ quadFeasGrad (G i) (c i)))
          (fun t ↦ [t]) ω_str) x₀) atTop (𝓝 xStar) :=
  existsUnique_tendsto_parallelSubgradProjOp_of_finiteDimensional hcover hω_blk_pos hω_blk_sum
    hω_pos hω_sum (fun i ↦ convexOn_quadFeasFun (G i) (c i) (d i))
    ⟨onesVec n, fun i ↦ quadFeasFun_onesVec_nonpos (hd i)⟩
    (fun i x ↦ mem_subdifferential_quadFeasGrad (G i) (c i) (d i) x) hε hlam x₀

end QuadraticFeasibility

section ConcreteWitnesses

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

/-- Three nonzero $2 \times 2$ matrices defining a nonlinear quadratic system on $\mathbb{R}^2$. -/
def quadWitnessG : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun r s ↦ if r = 0 ∧ s = 0 then 1 else 0
  | 1 => Matrix.of fun r s ↦ if r = 1 ∧ s = 1 then 1 else 0
  | 2 => Matrix.of fun r s ↦ if r = 0 ∧ s = 0 then 1 else 0

/-- Linear term vectors $c_0 = 0$, $c_1 = 0$, $c_2 = (0, 3)^T$ on $\mathbb{R}^2$. -/
noncomputable def quadWitnessC : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![0, 0] | 2 => WithLp.toLp 2 ![0, 3]

/-- Constant offsets $d_0 = -1$, $d_1 = -1$, $d_2 = -4$ making `onesVec (Fin 2)` feasible. -/
def quadWitnessD : Fin 3 → ℝ | 0 => -1 | 1 => -1 | 2 => -4

/-- Two covering blocks $B_0 = \{0, 1\}$ and $B_1 = \{2\}$ of `Fin 3`. -/
def quadWitnessBlocks : Fin 2 → Finset (Fin 3) | 0 => {0, 1} | 1 => {2}

/-- Uniform intra-block weights $(1/2, 1/2)$ on $B_0$ and $1$ on $B_1$. -/
noncomputable def quadWitnessBlockWeights : Fin 2 → Fin 3 → ℝ
  | 0 => fun _ ↦ 1 / 2 | 1 => fun _ ↦ 1

/-- Uniform string weights $(1/2, 1/2)$ on `Fin 2`. -/
noncomputable def quadWitnessStringWeights : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Initial point $x_0 = (2, 2)^T \in \mathbb{R}^2$. -/
noncomputable def quadWitnessInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]

private lemma quadWitness_cover : ∀ i : Fin 3, ∃ t : Fin 2, i ∈ quadWitnessBlocks t := fun i ↦ by
  fin_cases i
  · exact ⟨0, by simp [quadWitnessBlocks]⟩
  · exact ⟨0, by simp [quadWitnessBlocks]⟩
  · exact ⟨1, by simp [quadWitnessBlocks]⟩

private lemma quadWitness_d_le (i : Fin 3) :
    quadWitnessD i ≤ -(‖WithLp.toLp 2 (quadWitnessG i *ᵥ (onesVec (Fin 2)).ofLp)‖ ^ 2 +
      ⟪quadWitnessC i, onesVec (Fin 2)⟫_ℝ) := by
  rw [norm_sq_fin2, inner_fin2]; fin_cases i <;>
    (simp only [quadWitnessD, quadWitnessG, quadWitnessC, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, Matrix.of_apply, onesVec_ofLp]; norm_num)

/-- At $x_0 = (2, 2)^T$, the two-block quadratic system achieves both strict parallel block
extrapolation $\mu_0(x_0) = 2 > 1$ and strict string-averaging extrapolation
$\sigma_{\max}(x_0) = 114 / 113 > 1$. -/
theorem one_lt_maxStepSize_quadWitness :
    parallelSubgradStep (quadWitnessBlocks 0) (quadWitnessBlockWeights 0)
        (fun i ↦ quadFeasFun (quadWitnessG i) (quadWitnessC i) (quadWitnessD i))
        (fun i ↦ quadFeasGrad (quadWitnessG i) (quadWitnessC i)) quadWitnessInit = 2 ∧
      maxStepSize quadWitnessStringWeights
        (fun t ↦ stringCompOp (fun s ↦ parallelSubgradProjOp (quadWitnessBlocks s)
          (quadWitnessBlockWeights s)
          (fun i ↦ quadFeasFun (quadWitnessG i) (quadWitnessC i) (quadWitnessD i))
          (fun i ↦ quadFeasGrad (quadWitnessG i) (quadWitnessC i))) [t])
        quadWitnessInit = 114 / 113 ∧
      1 < maxStepSize quadWitnessStringWeights
        (fun t ↦ stringCompOp (fun s ↦ parallelSubgradProjOp (quadWitnessBlocks s)
          (quadWitnessBlockWeights s)
          (fun i ↦ quadFeasFun (quadWitnessG i) (quadWitnessC i) (quadWitnessD i))
          (fun i ↦ quadFeasGrad (quadWitnessG i) (quadWitnessC i))) [t]) quadWitnessInit := by
  let g := fun i ↦ quadFeasFun (quadWitnessG i) (quadWitnessC i) (quadWitnessD i)
  let ℓ := fun i ↦ quadFeasGrad (quadWitnessG i) (quadWitnessC i)
  let U := fun t ↦ stringCompOp
    (fun s ↦ parallelSubgradProjOp (quadWitnessBlocks s) (quadWitnessBlockWeights s) g ℓ) [t]
  have hinit0 : quadWitnessInit.ofLp 0 = 2 := rfl
  have hinit1 : quadWitnessInit.ofLp 1 = 2 := rfl
  have hpos_eval : ∀ i : Fin 3, posPartFun (g i) quadWitnessInit = ![3, 3, 6] i := fun i ↦ by
    fin_cases i <;> (simp only [g, posPartFun_apply, quadFeasFun_apply, norm_sq_fin2, inner_fin2,
      quadWitnessG, quadWitnessC, quadWitnessD, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hinit0, hinit1]; norm_num)
  have hg0 := hpos_eval 0; have hg1 := hpos_eval 1; have hg2 := hpos_eval 2
  have hgrad_ofLp : ∀ (i : Fin 3) (j : Fin 2),
      (ℓ i quadWitnessInit).ofLp j = 2 * ∑ s : Fin 2, (quadWitnessG i)ᵀ j s *
        (∑ r : Fin 2, quadWitnessG i s r * quadWitnessInit.ofLp r) + (quadWitnessC i).ofLp j :=
    fun i j ↦ by simp only [ℓ, quadFeasGrad_apply, PiLp.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_apply_eq_sum]
  have hℓ_eval : ∀ i : Fin 3, ℓ i quadWitnessInit =
      ![WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4], WithLp.toLp 2 ![4, 3]] i := fun i ↦ by
    ext j; rw [hgrad_ofLp]
    fin_cases i <;> fin_cases j <;> (simp only [quadWitnessG, quadWitnessC, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply, WithLp.ofLp_toLp, hinit0, hinit1]; norm_num)
  have hℓ0 := hℓ_eval 0; have hℓ1 := hℓ_eval 1; have hℓ2 := hℓ_eval 2
  have hn0 : ‖ℓ 0 quadWitnessInit‖ ^ 2 = 16 := by rw [hℓ0, norm_sq_fin2]; norm_num
  have hn1 : ‖ℓ 1 quadWitnessInit‖ ^ 2 = 16 := by rw [hℓ1, norm_sq_fin2]; norm_num
  have hn2 : ‖ℓ 2 quadWitnessInit‖ ^ 2 = 25 := by rw [hℓ2, norm_sq_fin2]; norm_num
  have hdir0 : parallelSubgradDir (quadWitnessBlocks 0) (quadWitnessBlockWeights 0) g ℓ
      quadWitnessInit = WithLp.toLp 2 ![3 / 8, 3 / 8] := by
    rw [parallelSubgradDir_apply]; change ∑ i ∈ ({0, 1} : Finset (Fin 3)), _ = _
    rw [Finset.sum_pair (by decide), hg0, hg1, hn0, hn1, hℓ0, hℓ1]
    ext j; fin_cases j <;> simp [quadWitnessBlockWeights] <;> norm_num
  have hstep0 : parallelSubgradStep (quadWitnessBlocks 0) (quadWitnessBlockWeights 0) g ℓ
      quadWitnessInit = 2 := by
    rw [parallelSubgradStep_apply, hdir0, norm_sq_fin2]
    change (∑ i ∈ ({0, 1} : Finset (Fin 3)), quadWitnessBlockWeights 0 i *
      posPartFun (g i) quadWitnessInit ^ 2 / ‖ℓ i quadWitnessInit‖ ^ 2) / _ = 2
    rw [Finset.sum_pair (by decide), hg0, hg1, hn0, hn1]; norm_num [quadWitnessBlockWeights]
  have hU0 : U 0 quadWitnessInit = WithLp.toLp 2 ![5 / 4, 5 / 4] := by
    change parallelSubgradProjOp _ _ g ℓ quadWitnessInit = _
    rw [parallelSubgradProjOp_apply, hstep0, hdir0]
    ext j; fin_cases j <;> simp [quadWitnessInit] <;> norm_num
  have hU1 : U 1 quadWitnessInit = WithLp.toLp 2 ![26 / 25, 32 / 25] := by
    change parallelSubgradProjOp ({2} : Finset (Fin 3)) (fun _ ↦ 1) g ℓ quadWitnessInit = _
    rw [parallelSubgradProjOp_singleton, cyclicSubgradProjOp_apply, hg2, hn2, hℓ2]
    ext j; fin_cases j <;> simp [quadWitnessInit] <;> norm_num
  have havg0 : (weightedAvgOp quadWitnessStringWeights U quadWitnessInit).ofLp 0 = 229 / 200 := by
    rw [weightedAvgOp_apply, Fin.sum_univ_two, hU0, hU1]; simp [quadWitnessStringWeights]; norm_num
  have havg1 : (weightedAvgOp quadWitnessStringWeights U quadWitnessInit).ofLp 1 = 253 / 200 := by
    rw [weightedAvgOp_apply, Fin.sum_univ_two, hU0, hU1]; simp [quadWitnessStringWeights]; norm_num
  have hnot_fix :
      quadWitnessInit ∉ Function.fixedPoints (weightedAvgOp quadWitnessStringWeights U) := by
    intro hm; have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
      (Function.mem_fixedPoints_iff.mp hm)
    rw [havg0] at heq; change (229 / 200 : ℝ) = 2 at heq; norm_num at heq
  have hnormU0 : ‖U 0 quadWitnessInit - quadWitnessInit‖ ^ 2 = 9 / 8 := by
    rw [norm_sq_fin2, hU0]; change ((5 / 4 : ℝ) - 2) ^ 2 + ((5 / 4 : ℝ) - 2) ^ 2 = 9 / 8; norm_num
  have hnormU1 : ‖U 1 quadWitnessInit - quadWitnessInit‖ ^ 2 = 36 / 25 := by
    rw [norm_sq_fin2, hU1]; change ((26 / 25 : ℝ) - 2) ^ 2 + ((32 / 25 : ℝ) - 2) ^ 2 = 36 / 25
    norm_num
  have hnorm_avg : ‖weightedAvgOp quadWitnessStringWeights U quadWitnessInit - quadWitnessInit‖ ^ 2
      = 1017 / 800 := by
    rw [norm_sq_fin2]
    change ((weightedAvgOp quadWitnessStringWeights U quadWitnessInit).ofLp 0 - 2) ^ 2 +
      ((weightedAvgOp quadWitnessStringWeights U quadWitnessInit).ofLp 1 - 2) ^ 2 = 1017 / 800
    rw [havg0, havg1]; norm_num
  have hmax : maxStepSize quadWitnessStringWeights U quadWitnessInit = 114 / 113 := by
    rw [maxStepSize_of_notMem_fixedPoints hnot_fix, Fin.sum_univ_two, hnormU0, hnormU1, hnorm_avg]
    norm_num [quadWitnessStringWeights]
  exact ⟨hstep0, hmax, by linarith⟩

/-- Joint non-vacuity check: the concrete two-block three-constraint nonlinear quadratic system on
`EuclideanSpace ℝ (Fin 2)` satisfies every hypothesis of `existsUnique_tendsto_quadFeasFun`. -/
theorem existsUnique_tendsto_quadWitness :
    let g := fun i ↦ quadFeasFun (quadWitnessG i) (quadWitnessC i) (quadWitnessD i)
    let ℓ := fun i ↦ quadFeasGrad (quadWitnessG i) (quadWitnessC i)
    let iter := genRelaxIter (maxStepSize quadWitnessStringWeights (fun t ↦ stringCompOp
        (fun s ↦ parallelSubgradProjOp (quadWitnessBlocks s) (quadWitnessBlockWeights s) g ℓ) [t]))
      (fun _ ↦ (1 / 2 : ℝ)) (stringAvgOp (fun s ↦ parallelSubgradProjOp (quadWitnessBlocks s)
        (quadWitnessBlockWeights s) g ℓ) (fun t ↦ [t]) quadWitnessStringWeights) quadWitnessInit
    ∃! xStar : EuclideanSpace ℝ (Fin 2), (∀ i : Fin 3, g i xStar ≤ 0) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (iter k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) xStar)) ∧
      Tendsto iter atTop (𝓝 xStar) :=
  existsUnique_tendsto_quadFeasFun quadWitness_cover
    (fun t ↦ by fin_cases t <;> intro i _ <;> norm_num [quadWitnessBlockWeights])
    (fun t ↦ by
      fin_cases t
      · change ∑ i ∈ ({0, 1} : Finset (Fin 3)), (1 / 2 : ℝ) = 1
        rw [Finset.sum_pair (by decide)]; norm_num
      · change ∑ i ∈ ({2} : Finset (Fin 3)), (1 : ℝ) = 1; rw [Finset.sum_singleton])
    (fun _ ↦ by norm_num [quadWitnessStringWeights])
    (by rw [Fin.sum_univ_two]; norm_num [quadWitnessStringWeights])
    quadWitness_d_le (ε := 1 / 4) ⟨by norm_num, by norm_num⟩
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) quadWitnessInit

/-- Concrete 2D witness in the non-cutter regime $\mu_t = 3 / 2 \in (1, 2)$: for the affine
feasibility system $x_0 \le 1$, $x_1 \le 1$, $x_0 + x_1 \ge 2$ on `EuclideanSpace ℝ (Fin 2)`
starting at $x_0 = (2, 2)^T$, cyclic step $U_0$ is not a cutter, yet cyclic subgradient string
averaging along $I^t = [t]$ converges both weakly and in norm to $(1, 1)^T$. -/
theorem existsUnique_tendsto_cyclicSubgradWitness :
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
      | 0, x => x.ofLp 0 - 1 | 1, x => x.ofLp 1 - 1 | 2, x => 2 - (x.ofLp 0 + x.ofLp 1)
    let ℓ : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
      | 0, _ => WithLp.toLp 2 ![1, 0]
      | 1, _ => WithLp.toLp 2 ![0, 1]
      | 2, _ => WithLp.toLp 2 ![-1, -1]
    let iter := genRelaxIter (maxStepSize (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
        (fun t ↦ stringCompOp (fun s ↦ cyclicSubgradProjOp (3 / 2) (g s) (ℓ s)) [t]))
      (fun _ ↦ (1 / 2 : ℝ)) (stringAvgOp (fun s ↦ cyclicSubgradProjOp (3 / 2) (g s) (ℓ s))
        (fun t ↦ [t]) (fun _ : Fin 3 ↦ (1 / 3 : ℝ))) quadWitnessInit
    ¬ IsCutter (cyclicSubgradProjOp (3 / 2) (g 0) (ℓ 0)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (iter k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (onesVec (Fin 2)))) ∧
      Tendsto iter atTop (𝓝 (onesVec (Fin 2))) := by
  dsimp only
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
    | 0, x => x.ofLp 0 - 1 | 1, x => x.ofLp 1 - 1 | 2, x => 2 - (x.ofLp 0 + x.ofLp 1)
  let ℓ : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
    | 0, _ => WithLp.toLp 2 ![1, 0]
    | 1, _ => WithLp.toLp 2 ![0, 1]
    | 2, _ => WithLp.toLp 2 ![-1, -1]
  have hfeas_ones : ∀ t : Fin 3, g t (onesVec (Fin 2)) ≤ 0 := fun t ↦ by
    fin_cases t <;> (simp only [g, onesVec_ofLp]; norm_num)
  have huniq_ones : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ t : Fin 3, g t x ≤ 0) →
      x = onesVec (Fin 2) := fun x hx ↦ by
    have h0 := sub_nonpos.mp (hx 0); have h1 := sub_nonpos.mp (hx 1)
    have h2 := sub_nonpos.mp (hx 2)
    ext j; fin_cases j <;> (simp only [onesVec_ofLp, Fin.zero_eta, Fin.mk_one]; linarith)
  have hsub : ∀ (t : Fin 3) (x : EuclideanSpace ℝ (Fin 2)),
      ℓ t x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun w ↦ (g t w : EReal)) x := fun t x ↦ by
    rw [mem_subdifferential_innerₗ_coe_iff]; intro y; rw [inner_fin2]
    fin_cases t <;> (simp only [g, ℓ, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith)
  have hnot_cutter : ¬ IsCutter (cyclicSubgradProjOp (3 / 2) (g 0) (ℓ 0)) := by
    intro hc; rw [isCutter_iff] at hc
    have hz_fix : onesVec (Fin 2) ∈
        Function.fixedPoints (cyclicSubgradProjOp (3 / 2) (g 0) (ℓ 0)) :=
      Function.mem_fixedPoints_iff.mpr (cyclicSubgradProjOp_of_nonpos (ℓ := ℓ 0) (3 / 2)
        (hfeas_ones 0))
    have hg0 : posPartFun (g 0) quadWitnessInit = 1 := by
      simp only [posPartFun_apply, g, quadWitnessInit, Matrix.cons_val_zero]; norm_num
    have hn0 : ‖ℓ 0 quadWitnessInit‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [ℓ]
    have hT0 : cyclicSubgradProjOp (3 / 2) (g 0) (ℓ 0) quadWitnessInit =
        WithLp.toLp 2 ![1 / 2, 2] := by
      rw [cyclicSubgradProjOp_apply, hg0, hn0]
      ext j; fin_cases j <;> simp [ℓ, quadWitnessInit]; norm_num
    have hle := hc quadWitnessInit (onesVec (Fin 2)) hz_fix
    rw [inner_fin2, hT0] at hle
    simp only [PiLp.sub_apply, quadWitnessInit, onesVec_ofLp, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hle
    norm_num at hle
  obtain ⟨xStar, ⟨hxStar_feas, hweak, hnorm⟩, _⟩ :=
    existsUnique_tendsto_cyclicSubgradProjOp_of_finiteDimensional
      (μ := fun _ ↦ 3 / 2) (ω_str := fun _ ↦ 1 / 3) (lam := fun _ ↦ 1 / 2)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ by norm_num) (by simp)
      (fun t ↦ convexOn_univ_of_nonempty_subdifferential_innerₗ fun x ↦ ⟨ℓ t x, hsub t x⟩)
      ⟨onesVec (Fin 2), hfeas_ones⟩ hsub (ε := 1 / 4) ⟨by norm_num, by norm_num⟩
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) quadWitnessInit
  rw [huniq_ones xStar hxStar_feas] at hweak hnorm
  exact ⟨hnot_cutter, hweak, hnorm⟩

end ConcreteWitnesses

end Papers.arxiv_2104_14832
