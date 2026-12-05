module

/- Source paper attribution (adapted work):
   Authors: Mohamed Amouch, Otmane Benchiheb.
   Title: "Codiskcyclic sets of operators on complex topological vector spaces",
   arXiv:2102.12174 (v1), https://arxiv.org/abs/2102.12174.
   Copyright © 2021 Mohamed Amouch, Otmane Benchiheb, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (see Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2102_12174.OperatorTopology
public import Papers.arxiv_2102_12174.Semigroup

/-!
# Metric and Transitivity Characterizations of Codiskcyclic $C_0$-Semigroups

Formalizes the second half of Section 4 (`main.tex`, lines 766–837) of Mohamed Amouch and Otmane
Benchiheb, *Codiskcyclic sets of operators on complex topological vector spaces*
(`arXiv:2102.12174v1`).

## Main declarations
- `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_tfae`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_iff_forall_pos_approx`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_iff_forall_gt_approx`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_stronglyContinuousSemigroup_tfae`: three-way
  metric characterization of codiskcyclic $C_0$-semigroups and `TauCeti` bridges (Theorem 4.4).
- `Papers.«arxiv-2102.12174».C0Semigroup.decayingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.codiskExpandingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.tailCodiskExpandingSet`,
  `Papers.«arxiv-2102.12174».expNegIdSemigroup`,
  `Papers.«arxiv-2102.12174».separableSpace_zeroAtInftyNatComplex`,
  `Papers.«arxiv-2102.12174».not_finiteDimensional_zeroAtInftyNatComplex`,
  `Papers.«arxiv-2102.12174».exists_c0Semigroup_dense_decaying_expanding_not_codiskcyclic`: the
  subsets $X_0$ and $X_\infty$ and the separable infinite-dimensional complex Banach counterexample
  $c_0(\mathbb{N}, \mathbb{C})$ (`ZeroAtInftyContinuousMap ℕ ℂ`) via $T_t x = \exp(-t) x$.
- `Papers.«arxiv-2102.12174».C0Semigroup.scaledDecayingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.scaledExpandingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_of_dense_scaledSets`,
  `Papers.«arxiv-2102.12174».C0Semigroup.bddCodiskExpandingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_of_dense_decaying_bddExpanding`: two
  sharp repaired sufficient conditions for codiskcyclicity (synchronized scalar-time sequences
  and bounded-scalar asymptotic preimages paired with $X_0$).
- `Papers.«arxiv-2102.12174».not_forall_ne_exists_comp_expNegSemigroup`,
  `C0Semigroup.isStrictlyCodiskTransitiveSet_complex_of_isCodiskcyclicSet` (in
  `Papers.«arxiv-2102.12174»`),
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskTransitiveSet_of_isCodiskcyclicSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_iff_isCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.separableSpace_of_isSupercyclicSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.separableSpace_of_isCodiskcyclicSet`: unconditional forward
  transitivity on Hausdorff complex topological vector spaces, equivalence with codisk transitivity
  on second-countable Baire spaces (Theorem 4.6), and automatic separability of spaces supporting
  a supercyclic or codiskcyclic $C_0$-semigroup.

## Source correspondence
- Theorem 4.4 (`main.tex`, lines 766–804):
  `Papers.«arxiv-2102.12174».C0Semigroup.exists_gt_approx_of_isCodiskcyclicSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.exists_pos_approx_of_exists_gt_approx`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskTransitiveSet_of_forall_pos_approx`,
  `Papers.«arxiv-2102.12174».C0Semigroup.dense_codiskcyclicVectors_of_forall_pos_approx`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_of_forall_pos_approx`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_tfae`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_iff_forall_pos_approx`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_iff_forall_gt_approx`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_stronglyContinuousSemigroup_tfae`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_stronglyContinuousSemigroup_iff_forall_pos_approx`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_stronglyContinuousSemigroup_iff_forall_gt_approx`.
- Theorem 4.5 (`main.tex`, lines 807–821):
  `Papers.«arxiv-2102.12174».C0Semigroup.decayingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.codiskExpandingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.tailCodiskExpandingSet`,
  `Papers.«arxiv-2102.12174».expNegIdSemigroup`,
  `Papers.«arxiv-2102.12174».separableSpace_zeroAtInftyNatComplex`,
  `Papers.«arxiv-2102.12174».not_finiteDimensional_zeroAtInftyNatComplex`,
  `Papers.«arxiv-2102.12174».exists_c0Semigroup_dense_decaying_expanding_not_codiskcyclic`,
  `Papers.«arxiv-2102.12174».C0Semigroup.scaledDecayingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.scaledExpandingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_of_dense_scaledSets`,
  `Papers.«arxiv-2102.12174».C0Semigroup.bddCodiskExpandingSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_of_dense_decaying_bddExpanding`.
- Theorem 4.6 (`main.tex`, lines 827–836):
  `Papers.«arxiv-2102.12174».not_forall_ne_exists_comp_expNegSemigroup`,
  `C0Semigroup.isStrictlyCodiskTransitiveSet_complex_of_isCodiskcyclicSet` (in
  `Papers.«arxiv-2102.12174»`),
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskTransitiveSet_of_isCodiskcyclicSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_iff_isCodiskTransitiveSet`,
  `C0Semigroup.isCodiskcyclicSet_iff_isCodiskTransitiveSet_of_separable_banach` (in
  `Papers.«arxiv-2102.12174»`),
  `isCodiskcyclicSet_iff_isCodiskTransitiveSet_stronglyContinuousSemigroup` (in
  `Papers.«arxiv-2102.12174»`),
  `Papers.«arxiv-2102.12174».C0Semigroup.separableSpace_of_isSupercyclicSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.separableSpace_of_isCodiskcyclicSet`.

## Formalization notes
- **Theorem 4.5 (`arXiv:2102.12174v1`, lines 807–821) — statement discrepancy in uncalibrated
  codisk scalars**: Line 816 of the proof requires $\|\alpha T_t y\| < \varepsilon / 2$ for
  $y \in X_0$ simultaneously with $\|\alpha T_t w - z\| < \varepsilon / 2$ at arbitrarily large
  $t > 0$. However, when $\alpha \in \mathbb{U}$ is chosen freely inside $X_\infty$, $|\alpha|$ can
  grow at least as fast as $1 / \|T_t y\|$ (compare Matsui, Yamada, and Takeo `[MT]` for the
  analogous phenomenon in supercyclic semigroups). On the separable infinite-dimensional complex
  Banach space $c_0(\mathbb{N}, \mathbb{C})$ (`ZeroAtInftyContinuousMap ℕ ℂ`), the $C_0$-semigroup
  $T_t x = \exp(-t) x$ (`Papers.«arxiv-2102.12174».expNegIdSemigroup`) satisfies
  $X_0 = X_\infty = X$ (even in the asymptotic-time sense of line 814), yet every supercyclic or
  codisk orbit is confined to a one-dimensional subspace
  (`Papers.«arxiv-2102.12174».exists_c0Semigroup_dense_decaying_expanding_not_codiskcyclic`).
  Synchronizing $(\alpha_k, t_k)$ across both dense subsets
  (`Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_of_dense_scaledSets`) or bounding
  $|\alpha| \le M$ per target vector
  (`Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_of_dense_decaying_bddExpanding`)
  restores the $v = y + w$ argument of lines 816–820.
- **Theorem 4.6 (`arXiv:2102.12174v1`, lines 827–836) — formalization note and
  statement discrepancy in omitted Baire and second-countability hypotheses**: Line 835 invokes
  Theorem 3.7 via $T_{t_1} = T_{t_1 - t_2} T_{t_2}$ for $t_1 > t_2 \ge 0$, whereas
  Theorem 3.7 assumes asymmetric factorization for *all* ordered pairs $T \ne S$ (which fails for
  $T_0$ and $T_1$ in `Papers.«arxiv-2102.12174».expNegSemigroup`, see
  `Papers.«arxiv-2102.12174».not_forall_ne_exists_comp_expNegSemigroup`). Nevertheless, the forward
  implication $(i) \Rightarrow (ii)$ holds unconditionally on every Hausdorff complex topological
  vector space (`Papers.«arxiv-2102.12174».C0Semigroup.isCodiskTransitiveSet_of_isCodiskcyclicSet`)
  by combining tail codisk-orbit density in infinite dimension (Lemma 4.3), Wengenroth's
  finite-dimensional obstruction for $\dim_{\mathbb{C}} X \ge 2$, and strict codisk transitivity on
  $\mathbb{C}$. For $(ii) \Rightarrow (i)$, adding second-countability and Baire regularity
  (automatic on separable Banach spaces) yields the full equivalence
  (`Papers.«arxiv-2102.12174».C0Semigroup.isCodiskcyclicSet_iff_isCodiskTransitiveSet`).
-/

@[expose] public section

namespace Papers.arxiv_2102_12174

open scoped NNReal Topology Pointwise ZeroAtInfty

noncomputable section

/-! ### Three-Way Metric Characterization of Codiskcyclic $C_0$-Semigroups -/

namespace C0Semigroup

section MetricCharacterizationSeminormed
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]

/-- Specializing $l = 0$ converts the arbitrarily-large-time simultaneous approximation condition
for a $C_0$-semigroup into the positive-time simultaneous approximation condition. -/
theorem exists_pos_approx_of_exists_gt_approx {T : C0Semigroup ℂ X}
    (h : ∀ (y z : X) (ε : ℝ), 0 < ε → ∀ l : ℝ≥0,
      ∃ v : X, ∃ t : ℝ≥0, l < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε)
    (y z : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : X, ∃ t : ℝ≥0, 0 < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε :=
  h y z ε hε 0

/-- On any complex seminormed space $X$, if for all $y, z \in X$ and $\varepsilon > 0$ there exist
$v \in X$, $t > 0$, and $\alpha \in \mathbb{U}$ with $\|y - v\| < \varepsilon$ and
$\|z - \alpha \cdot T_t v\| < \varepsilon$, then `T.operatorSet` is codisk transitive. -/
theorem isCodiskTransitiveSet_of_forall_pos_approx {T : C0Semigroup ℂ X}
    (h : ∀ (y z : X) (ε : ℝ), 0 < ε →
      ∃ v : X, ∃ t : ℝ≥0, 0 < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε) :
    IsCodiskTransitiveSet T.operatorSet := by
  rw [isCodiskTransitiveSet_iff_forall_nhds_zero]
  intro y z W hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨v, t, -, α, hα, hyv, hztv⟩ := h y z ε hε
  refine ⟨v, α, hα, T t, T.apply_mem_operatorSet t, hball ?_, hball ?_⟩
  · simpa [Metric.mem_ball, dist_zero_right] using hyv
  · simpa [Metric.mem_ball, dist_zero_right, norm_sub_rev] using hztv
end MetricCharacterizationSeminormed

section MetricCharacterizationNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- On an infinite-dimensional complex normed space $X$, if a $C_0$-semigroup $T$ is codiskcyclic,
then for all $y, z \in X$, $\varepsilon > 0$, and $l \ge 0$, there exist $v \in X$, $t > l$, and
$\alpha \in \mathbb{U}$ such that $\|y - v\| < \varepsilon$ and
$\|z - \alpha \cdot T_t v\| < \varepsilon$. -/
theorem exists_gt_approx_of_isCodiskcyclicSet {T : C0Semigroup ℂ X}
    (hinf : ¬ FiniteDimensional ℂ X) (hT : IsCodiskcyclicSet T.operatorSet)
    (y z : X) {ε : ℝ} (hε : 0 < ε) (l : ℝ≥0) :
    ∃ v : X, ∃ t : ℝ≥0, l < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε := by
  obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hT
  obtain ⟨_, hy_ball, s₁, -, α₁, hα₁, rfl⟩ :=
    Metric.dense_iff.mp (T.dense_strictTailCodiskOrbit_of_isCodiskcyclicVector hinf hx 0) y ε hε
  have hα₁_ne : α₁ ≠ 0 := ne_zero_of_mem_codisk hα₁
  have hα₁_pos : 0 < ‖α₁‖ := norm_pos_iff.mpr hα₁_ne
  obtain ⟨_, hz_ball, s₂, hs₂, α₂, hα₂, rfl⟩ :=
    Metric.dense_iff.mp (T.dense_strictTailCodiskOrbit_of_isCodiskcyclicVector hinf hx (s₁ + l))
      (α₁⁻¹ • z) (ε / ‖α₁‖) (div_pos hε hα₁_pos)
  have hs₁₂ : s₁ ≤ s₂ := le_self_add.trans hs₂.le
  refine ⟨α₁ • T s₁ x, s₂ - s₁, ?_, α₂, hα₂, ?_, ?_⟩
  · exact add_lt_add_iff_left s₁ |>.mp (hs₂.trans_eq (add_tsub_cancel_of_le hs₁₂).symm)
  · rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hy_ball
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz_ball
    have htv : α₂ • T (s₂ - s₁) (α₁ • T s₁ x) = α₁ • (α₂ • T s₂ x) := by
      rw [map_smul, smul_comm, T.apply_sub_apply_of_le hs₁₂]
    have hz_eq : z - α₁ • (α₂ • T s₂ x) = α₁ • (α₁⁻¹ • z - α₂ • T s₂ x) := by
      rw [smul_sub, smul_inv_smul₀ hα₁_ne]
    rw [htv, hz_eq, norm_smul]; exact (lt_div_iff₀' hα₁_pos).mp hz_ball
end MetricCharacterizationNormed

section MetricCharacterizationBanach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- On a separable complex Banach space $X$, the positive-time simultaneous approximation condition
for a $C_0$-semigroup $T$ implies that the set of codiskcyclic vectors of $T$ is dense in $X$. -/
theorem dense_codiskcyclicVectors_of_forall_pos_approx {T : C0Semigroup ℂ X}
    (h : ∀ (y z : X) (ε : ℝ), 0 < ε →
      ∃ v : X, ∃ t : ℝ≥0, 0 < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε) :
    Dense (codiskcyclicVectors T.operatorSet) :=
  (T.isCodiskTransitiveSet_of_forall_pos_approx h).dense_codiskcyclicVectors

/-- On a separable complex Banach space $X$, the positive-time simultaneous approximation condition
implies that a $C_0$-semigroup $T$ is codiskcyclic. -/
theorem isCodiskcyclicSet_of_forall_pos_approx {T : C0Semigroup ℂ X}
    (h : ∀ (y z : X) (ε : ℝ), 0 < ε →
      ∃ v : X, ∃ t : ℝ≥0, 0 < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε) :
    IsCodiskcyclicSet T.operatorSet :=
  (T.isCodiskTransitiveSet_of_forall_pos_approx h).isCodiskcyclicSet

/-- On a separable infinite-dimensional complex Banach space $X$, a $C_0$-semigroup $T$ is
codiskcyclic if and only if it satisfies positive-time or arbitrarily-large-time simultaneous
codisk approximation of pairs $(y, z) \in X \times X$. -/
theorem isCodiskcyclicSet_tfae (hinf : ¬ FiniteDimensional ℂ X) (T : C0Semigroup ℂ X) :
    List.TFAE
      [IsCodiskcyclicSet T.operatorSet,
       ∀ (y z : X) (ε : ℝ), 0 < ε →
         ∃ v : X, ∃ t : ℝ≥0, 0 < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε,
       ∀ (y z : X) (ε : ℝ), 0 < ε → ∀ l : ℝ≥0,
         ∃ v : X, ∃ t : ℝ≥0, l < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε] := by
  tfae_have 1 → 3 := fun hT y z _ hε l ↦ T.exists_gt_approx_of_isCodiskcyclicSet hinf hT y z hε l
  tfae_have 3 → 2 := fun h y z _ hε ↦ T.exists_pos_approx_of_exists_gt_approx h y z hε
  tfae_have 2 → 1 := T.isCodiskcyclicSet_of_forall_pos_approx
  tfae_finish

/-- Equivalence between codiskcyclicity and positive-time simultaneous codisk approximation on a
separable infinite-dimensional complex Banach space. -/
theorem isCodiskcyclicSet_iff_forall_pos_approx (hinf : ¬ FiniteDimensional ℂ X)
    (T : C0Semigroup ℂ X) :
    IsCodiskcyclicSet T.operatorSet ↔
      ∀ (y z : X) (ε : ℝ), 0 < ε →
        ∃ v : X, ∃ t : ℝ≥0, 0 < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε :=
  (T.isCodiskcyclicSet_tfae hinf).out 1 2

/-- Equivalence between codiskcyclicity and arbitrarily-large-time simultaneous codisk
approximation on a separable infinite-dimensional complex Banach space. -/
theorem isCodiskcyclicSet_iff_forall_gt_approx (hinf : ¬ FiniteDimensional ℂ X)
    (T : C0Semigroup ℂ X) :
    IsCodiskcyclicSet T.operatorSet ↔
      ∀ (y z : X) (ε : ℝ), 0 < ε → ∀ l : ℝ≥0,
        ∃ v : X, ∃ t : ℝ≥0, l < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • T t v‖ < ε :=
  (T.isCodiskcyclicSet_tfae hinf).out 1 3
end MetricCharacterizationBanach
end C0Semigroup

section MetricCharacterizationTauCeti
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- Three-way metric characterization of codiskcyclicity for a complex-linear
`TauCeti.Semigroups.StronglyContinuousSemigroup` on a separable infinite-dimensional complex Banach
space. -/
theorem isCodiskcyclicSet_stronglyContinuousSemigroup_tfae (hinf : ¬ FiniteDimensional ℂ X)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    List.TFAE
      [IsCodiskcyclicSet (Set.range (S.complexLinearOperator hS)),
       ∀ (y z : X) (ε : ℝ), 0 < ε →
         ∃ v : X, ∃ t : ℝ≥0, 0 < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • S t v‖ < ε,
       ∀ (y z : X) (ε : ℝ), 0 < ε → ∀ l : ℝ≥0,
         ∃ v : X, ∃ t : ℝ≥0, l < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • S t v‖ < ε] := by
  simpa only [← C0Semigroup.operatorSet_ofStronglyContinuousSemigroup S hS,
    C0Semigroup.ofStronglyContinuousSemigroup_apply, S.complexLinearOperator_apply] using
    (C0Semigroup.ofStronglyContinuousSemigroup S hS).isCodiskcyclicSet_tfae hinf

/-- Equivalence between codiskcyclicity and positive-time simultaneous codisk approximation for a
complex-linear `TauCeti.Semigroups.StronglyContinuousSemigroup` on a separable infinite-dimensional
complex Banach space. -/
theorem isCodiskcyclicSet_stronglyContinuousSemigroup_iff_forall_pos_approx
    (hinf : ¬ FiniteDimensional ℂ X) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    IsCodiskcyclicSet (Set.range (S.complexLinearOperator hS)) ↔
      ∀ (y z : X) (ε : ℝ), 0 < ε →
        ∃ v : X, ∃ t : ℝ≥0, 0 < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • S t v‖ < ε :=
  (isCodiskcyclicSet_stronglyContinuousSemigroup_tfae hinf S hS).out 1 2

/-- Equivalence between codiskcyclicity and arbitrarily-large-time simultaneous codisk
approximation for a complex-linear `TauCeti.Semigroups.StronglyContinuousSemigroup` on a separable
infinite-dimensional complex Banach space. -/
theorem isCodiskcyclicSet_stronglyContinuousSemigroup_iff_forall_gt_approx
    (hinf : ¬ FiniteDimensional ℂ X) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    IsCodiskcyclicSet (Set.range (S.complexLinearOperator hS)) ↔
      ∀ (y z : X) (ε : ℝ), 0 < ε → ∀ l : ℝ≥0,
        ∃ v : X, ∃ t : ℝ≥0, l < t ∧ ∃ α ∈ codisk, ‖y - v‖ < ε ∧ ‖z - α • S t v‖ < ε :=
  (isCodiskcyclicSet_stronglyContinuousSemigroup_tfae hinf S hS).out 1 3
end MetricCharacterizationTauCeti

/-! ### Subsets $X_0, X_\infty$, Counterexample on $c_0(\mathbb{N}, \mathbb{C})$, and Repairs -/

namespace C0Semigroup

section SourceSubsetsTVS
variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- The decaying subset $X_0 = \{x \in X \mid \lim_{t \to \infty} T_t x = 0\}$ of a complex
$C_0$-semigroup $T$. -/
def decayingSet (T : C0Semigroup ℂ X) : Set X :=
  {x : X | Filter.Tendsto (fun t : ℝ≥0 ↦ T t x) Filter.atTop (𝓝 0)}
lemma decayingSet_def (T : C0Semigroup ℂ X) :
    T.decayingSet = {x : X | Filter.Tendsto (fun t : ℝ≥0 ↦ T t x) Filter.atTop (𝓝 0)} := rfl
@[simp, grind =] lemma mem_decayingSet_iff {T : C0Semigroup ℂ X} {x : X} :
    x ∈ T.decayingSet ↔ Filter.Tendsto (fun t : ℝ≥0 ↦ T t x) Filter.atTop (𝓝 0) := Iff.rfl

/-- The synchronized decaying subset $\{y \in X \mid \lim_{k \to \infty} \alpha_k \cdot T_{t_k} y
= 0\}$ along sequences $(\alpha_k)_{k \in \mathbb{N}}$ and $(t_k)_{k \in \mathbb{N}}$. -/
def scaledDecayingSet (T : C0Semigroup ℂ X) (α : ℕ → ℂ) (t : ℕ → ℝ≥0) : Set X :=
  {y : X | Filter.Tendsto (fun k : ℕ ↦ α k • T (t k) y) Filter.atTop (𝓝 0)}
lemma scaledDecayingSet_def (T : C0Semigroup ℂ X) (α : ℕ → ℂ) (t : ℕ → ℝ≥0) :
    T.scaledDecayingSet α t =
      {y : X | Filter.Tendsto (fun k : ℕ ↦ α k • T (t k) y) Filter.atTop (𝓝 0)} := rfl
@[simp, grind =] lemma mem_scaledDecayingSet_iff {T : C0Semigroup ℂ X} {α : ℕ → ℂ} {t : ℕ → ℝ≥0}
    {y : X} : y ∈ T.scaledDecayingSet α t ↔
      Filter.Tendsto (fun k : ℕ ↦ α k • T (t k) y) Filter.atTop (𝓝 0) := Iff.rfl
end SourceSubsetsTVS

section SourceSubsetsSeminormed
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]

/-- The codisk-expanding subset $X_\infty$ consisting of vectors $x \in X$ such that for every
$\varepsilon > 0$ there exist $w \in X$, $\alpha \in \mathbb{U}$, and $t > 0$ satisfying
$\|w\| < \varepsilon$ and $\|\alpha \cdot T_t w - x\| < \varepsilon$. -/
def codiskExpandingSet (T : C0Semigroup ℂ X) : Set X :=
  {x : X | ∀ ε : ℝ, 0 < ε →
    ∃ w : X, ∃ α ∈ codisk, ∃ t : ℝ≥0, 0 < t ∧ ‖w‖ < ε ∧ ‖α • T t w - x‖ < ε}
lemma codiskExpandingSet_def (T : C0Semigroup ℂ X) :
    T.codiskExpandingSet = {x : X | ∀ ε : ℝ, 0 < ε →
      ∃ w : X, ∃ α ∈ codisk, ∃ t : ℝ≥0, 0 < t ∧ ‖w‖ < ε ∧ ‖α • T t w - x‖ < ε} := rfl
@[simp, grind =] lemma mem_codiskExpandingSet_iff {T : C0Semigroup ℂ X} {x : X} :
    x ∈ T.codiskExpandingSet ↔ ∀ ε : ℝ, 0 < ε →
      ∃ w : X, ∃ α ∈ codisk, ∃ t : ℝ≥0, 0 < t ∧ ‖w‖ < ε ∧ ‖α • T t w - x‖ < ε := Iff.rfl

/-- The asymptotic-time codisk-expanding subset consisting of vectors $x \in X$ approximable by
$\alpha \cdot T_t w$ with $\|w\| < \varepsilon$, $\alpha \in \mathbb{U}$, and arbitrarily large
times $t > l$. -/
def tailCodiskExpandingSet (T : C0Semigroup ℂ X) : Set X :=
  {x : X | ∀ ε : ℝ, 0 < ε → ∀ l : ℝ≥0,
    ∃ w : X, ∃ α ∈ codisk, ∃ t : ℝ≥0, l < t ∧ ‖w‖ < ε ∧ ‖α • T t w - x‖ < ε}
lemma tailCodiskExpandingSet_def (T : C0Semigroup ℂ X) :
    T.tailCodiskExpandingSet = {x : X | ∀ ε : ℝ, 0 < ε → ∀ l : ℝ≥0,
      ∃ w : X, ∃ α ∈ codisk, ∃ t : ℝ≥0, l < t ∧ ‖w‖ < ε ∧ ‖α • T t w - x‖ < ε} := rfl
@[simp, grind =] lemma mem_tailCodiskExpandingSet_iff {T : C0Semigroup ℂ X} {x : X} :
    x ∈ T.tailCodiskExpandingSet ↔ ∀ ε : ℝ, 0 < ε → ∀ l : ℝ≥0,
      ∃ w : X, ∃ α ∈ codisk, ∃ t : ℝ≥0, l < t ∧ ‖w‖ < ε ∧ ‖α • T t w - x‖ < ε := Iff.rfl

/-- Every element of `T.tailCodiskExpandingSet` belongs to `T.codiskExpandingSet`. -/
theorem tailCodiskExpandingSet_subset_codiskExpandingSet (T : C0Semigroup ℂ X) :
    T.tailCodiskExpandingSet ⊆ T.codiskExpandingSet := fun _ hx ε hε ↦ hx ε hε 0

/-- The synchronized expanding subset along sequences $(\alpha_k)_{k \in \mathbb{N}}$ and
$(t_k)_{k \in \mathbb{N}}$, requiring arbitrarily large indices $k \ge N$ and small preimages
$\|w\| < \varepsilon$ with $\|\alpha_k \cdot T_{t_k} w - z\| < \varepsilon$. -/
def scaledExpandingSet (T : C0Semigroup ℂ X) (α : ℕ → ℂ) (t : ℕ → ℝ≥0) : Set X :=
  {z : X | ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ∃ w : X, ‖w‖ < ε ∧ ‖α k • T (t k) w - z‖ < ε}
lemma scaledExpandingSet_def (T : C0Semigroup ℂ X) (α : ℕ → ℂ) (t : ℕ → ℝ≥0) :
    T.scaledExpandingSet α t = {z : X | ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ k ≥ N, ∃ w : X, ‖w‖ < ε ∧ ‖α k • T (t k) w - z‖ < ε} := rfl
@[simp, grind =] lemma mem_scaledExpandingSet_iff {T : C0Semigroup ℂ X} {α : ℕ → ℂ} {t : ℕ → ℝ≥0}
    {z : X} : z ∈ T.scaledExpandingSet α t ↔ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ k ≥ N, ∃ w : X, ‖w‖ < ε ∧ ‖α k • T (t k) w - z‖ < ε := Iff.rfl

/-- The bounded-scalar asymptotic codisk-expanding subset consisting of vectors $z \in X$ admitting
a scalar bound $M$ such that for all $\varepsilon > 0$ and $l \ge 0$, there exist $w \in X$,
$\alpha \in \mathbb{U}$ with $\|\alpha\| \le M$, and $t > l$ satisfying $\|w\| < \varepsilon$ and
$\|\alpha \cdot T_t w - z\| < \varepsilon$. -/
def bddCodiskExpandingSet (T : C0Semigroup ℂ X) : Set X :=
  {z : X | ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ∀ l : ℝ≥0,
    ∃ w : X, ∃ α ∈ codisk, ‖α‖ ≤ M ∧ ∃ t : ℝ≥0, l < t ∧ ‖w‖ < ε ∧ ‖α • T t w - z‖ < ε}
lemma bddCodiskExpandingSet_def (T : C0Semigroup ℂ X) :
    T.bddCodiskExpandingSet = {z : X | ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ∀ l : ℝ≥0,
      ∃ w : X, ∃ α ∈ codisk, ‖α‖ ≤ M ∧
        ∃ t : ℝ≥0, l < t ∧ ‖w‖ < ε ∧ ‖α • T t w - z‖ < ε} := rfl
@[simp, grind =] lemma mem_bddCodiskExpandingSet_iff {T : C0Semigroup ℂ X} {z : X} :
    z ∈ T.bddCodiskExpandingSet ↔ ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ∀ l : ℝ≥0,
      ∃ w : X, ∃ α ∈ codisk, ‖α‖ ≤ M ∧
        ∃ t : ℝ≥0, l < t ∧ ‖w‖ < ε ∧ ‖α • T t w - z‖ < ε := Iff.rfl

/-- Every element of `T.bddCodiskExpandingSet` belongs to `T.tailCodiskExpandingSet`. -/
theorem bddCodiskExpandingSet_subset_tailCodiskExpandingSet (T : C0Semigroup ℂ X) :
    T.bddCodiskExpandingSet ⊆ T.tailCodiskExpandingSet := by
  rintro z ⟨M, hM⟩ ε hε l; obtain ⟨w, α, hα, -, t, ht, hw, htw⟩ := hM ε hε l
  exact ⟨w, α, hα, t, ht, hw, htw⟩

/-- Every element of `T.bddCodiskExpandingSet` belongs to `T.codiskExpandingSet`. -/
theorem bddCodiskExpandingSet_subset_codiskExpandingSet (T : C0Semigroup ℂ X) :
    T.bddCodiskExpandingSet ⊆ T.codiskExpandingSet :=
  T.bddCodiskExpandingSet_subset_tailCodiskExpandingSet.trans
    T.tailCodiskExpandingSet_subset_codiskExpandingSet
end SourceSubsetsSeminormed
end C0Semigroup

section ExpNegIdCounterexample

/-- The contractive negative-exponential identity $C_0$-semigroup $T_t x = \exp(-t) \cdot x$ on any
complex topological module $X$ with continuous scalar multiplication. -/
def expNegIdSemigroup (X : Type*) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [ContinuousSMul ℂ X] : C0Semigroup ℂ X where
  toFun t := (Real.exp (-(t : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ X
  map_zero' := ContinuousLinearMap.ext fun x ↦ by simp
  map_add' t s := ContinuousLinearMap.ext fun x ↦ by
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      NNReal.coe_add, neg_add, Real.exp_add, Complex.ofReal_mul, mul_smul]
  continuous_orbit' x :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)).smul
      continuous_const
lemma expNegIdSemigroup_def (X : Type*) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [ContinuousSMul ℂ X] (t : ℝ≥0) :
    expNegIdSemigroup X t = (Real.exp (-(t : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ X := rfl
@[simp, grind =] lemma expNegIdSemigroup_apply {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] (t : ℝ≥0) (x : X) :
    expNegIdSemigroup X t x = (Real.exp (-(t : ℝ)) : ℂ) • x := rfl

/-- Under `Papers.«arxiv-2102.12174».expNegIdSemigroup`, every vector in $X$ decays to $0$ as
$t \to \infty$. -/
theorem decayingSet_expNegIdSemigroup (X : Type*) [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] :
    (expNegIdSemigroup X).decayingSet = Set.univ := by
  ext x
  simp only [C0Semigroup.mem_decayingSet_iff, expNegIdSemigroup_apply, Set.mem_univ, iff_true]
  have hexp : Filter.Tendsto (fun t : ℝ≥0 ↦ (Real.exp (-(t : ℝ)) : ℂ)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id)))
  simpa only [zero_smul] using hexp.smul (tendsto_const_nhds (x := x))

/-- On any complex seminormed space $X$, `tailCodiskExpandingSet` of `expNegIdSemigroup X` is all
of $X$. -/
theorem tailCodiskExpandingSet_expNegIdSemigroup (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] : (expNegIdSemigroup X).tailCodiskExpandingSet = Set.univ := by
  ext x; simp only [C0Semigroup.mem_tailCodiskExpandingSet_iff, Set.mem_univ, iff_true]
  intro ε hε l
  let δ : ℝ := min 1 (ε / (2 * (‖x‖ + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  let t : ℝ≥0 := l + 1
  let α : ℂ := ((Real.exp (t : ℝ) / δ : ℝ) : ℂ)
  have hα : α ∈ codisk := by
    rw [mem_codisk_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (one_le_div hδ_pos).mpr ((min_le_left _ _).trans (Real.one_le_exp t.coe_nonneg))
  refine ⟨(δ : ℂ) • x, α, hα, t, lt_add_one l, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    have hle : δ * ‖x‖ ≤ ε / (2 * (‖x‖ + 1)) * (‖x‖ + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg x) (by positivity)
    have hsimp : ε / (2 * (‖x‖ + 1)) * (‖x‖ + 1) = ε / 2 := by
      have hne : ‖x‖ + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  · have hcancel : α * (Real.exp (-(t : ℝ)) : ℂ) * (δ : ℂ) = 1 := by
      dsimp [α]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        div_mul_cancel₀ 1 hδ_pos.ne']
    rw [expNegIdSemigroup_apply, smul_smul, smul_smul, hcancel, one_smul, sub_self, norm_zero]
    exact hε

/-- On any complex seminormed space $X$, `codiskExpandingSet` of `expNegIdSemigroup X` is all of
$X$. -/
theorem codiskExpandingSet_expNegIdSemigroup (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] : (expNegIdSemigroup X).codiskExpandingSet = Set.univ :=
  Set.eq_univ_of_univ_subset <| (tailCodiskExpandingSet_expNegIdSemigroup X).symm ▸
    (expNegIdSemigroup X).tailCodiskExpandingSet_subset_codiskExpandingSet

private lemma exists_linearIndependent_pair_of_not_finiteDimensional {X : Type*} [AddCommGroup X]
    [Module ℂ X] (hinf : ¬ FiniteDimensional ℂ X) : ∃ u v : X, LinearIndependent ℂ ![u, v] := by
  have : Nontrivial X := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hinf inferInstance
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  have hnot_top : Submodule.span ℂ ({u} : Set X) ≠ ⊤ := fun htop ↦
    hinf (Module.Finite.of_fg_top (htop ▸ Submodule.fg_span_singleton u))
  obtain ⟨v, hv⟩ : ∃ v : X, v ∉ Submodule.span ℂ ({u} : Set X) := by
    by_contra! hall; exact hnot_top (eq_top_iff.mpr fun z _ ↦ hall z)
  refine ⟨u, v, Fintype.linearIndependent_iff.mpr fun f hf i ↦ ?_⟩
  rw [Fin.sum_univ_two] at hf; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
  have hf1 : f 1 = 0 := by
    by_contra h1
    refine hv (Submodule.mem_span_singleton.mpr ⟨-((f 1)⁻¹ * f 0), ?_⟩)
    have h1v : f 1 • v = -(f 0 • u) := eq_neg_of_add_eq_zero_right hf
    calc
      (-((f 1)⁻¹ * f 0)) • u = -((f 1)⁻¹ • f 0 • u) := by rw [neg_smul, mul_smul]
      _ = (f 1)⁻¹ • (f 1 • v) := by rw [← smul_neg, h1v]
      _ = v := inv_smul_smul₀ h1 v
  have hf0 : f 0 = 0 := (smul_eq_zero.mp (by simpa [hf1] using hf)).resolve_right hu
  fin_cases i <;> assumption

/-- On any Hausdorff complex topological vector space $X$ admitting two $\mathbb{C}$-linearly
independent vectors, `expNegIdSemigroup X` is not supercyclic because every supercyclic orbit lies
in a closed one-dimensional subspace. -/
theorem not_isSupercyclicSet_expNegIdSemigroup_of_linearIndependent {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    (hli : ∃ u v : X, LinearIndependent ℂ ![u, v]) :
    ¬ IsSupercyclicSet (expNegIdSemigroup X).operatorSet := by
  rw [isSupercyclicSet_iff]; rintro ⟨x, hx⟩
  obtain ⟨u, v, huv⟩ := hli
  let L : Submodule ℂ X := Submodule.span ℂ {x}
  have : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
  have hsub : supercyclicOrbit (expNegIdSemigroup X).operatorSet x ⊆ (L : Set X) := fun y hy ↦ by
    obtain ⟨α, S, hS, rfl⟩ := mem_supercyclicOrbit_iff.mp hy
    obtain ⟨t, rfl⟩ := C0Semigroup.mem_operatorSet_iff.mp hS
    rw [expNegIdSemigroup_apply, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨α * (Real.exp (-(t : ℝ)) : ℂ), rfl⟩
  have huniv : ∀ z : X, z ∈ L := fun z ↦
    closure_minimal hsub L.isClosed_of_finiteDimensional ((isSupercyclicVector_iff.mp hx) z)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (huniv u)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (huniv v)
  have ha_ne : a ≠ 0 := fun h0 ↦ huv.ne_zero 0 (by simpa [h0] using ha.symm)
  have hrel : ∑ i : Fin 2, ![b, -a] i • ![u, v] i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← ha, ← hb, ← mul_smul]
    rw [← add_smul, show b * a + -a * b = 0 by ring, zero_smul]
  exact ha_ne (neg_eq_zero.mp (Fintype.linearIndependent_iff.mp huv ![b, -a] hrel 1))

/-- On any Hausdorff complex topological vector space $X$ admitting two $\mathbb{C}$-linearly
independent vectors, `expNegIdSemigroup X` is not codiskcyclic. -/
theorem not_isCodiskcyclicSet_expNegIdSemigroup_of_linearIndependent {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    (hli : ∃ u v : X, LinearIndependent ℂ ![u, v]) :
    ¬ IsCodiskcyclicSet (expNegIdSemigroup X).operatorSet :=
  fun h ↦ not_isSupercyclicSet_expNegIdSemigroup_of_linearIndependent hli h.isSupercyclicSet

/-- On any infinite-dimensional Hausdorff complex topological vector space $X$,
`expNegIdSemigroup X` is not supercyclic. -/
theorem not_isSupercyclicSet_expNegIdSemigroup_of_not_finiteDimensional {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    (hinf : ¬ FiniteDimensional ℂ X) : ¬ IsSupercyclicSet (expNegIdSemigroup X).operatorSet :=
  not_isSupercyclicSet_expNegIdSemigroup_of_linearIndependent
    (exists_linearIndependent_pair_of_not_finiteDimensional hinf)

/-- On any infinite-dimensional Hausdorff complex topological vector space $X$,
`expNegIdSemigroup X` is not codiskcyclic. -/
theorem not_isCodiskcyclicSet_expNegIdSemigroup_of_not_finiteDimensional {X : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℂ X] [T2Space X] (hinf : ¬ FiniteDimensional ℂ X) :
    ¬ IsCodiskcyclicSet (expNegIdSemigroup X).operatorSet :=
  fun h ↦ not_isSupercyclicSet_expNegIdSemigroup_of_not_finiteDimensional hinf h.isSupercyclicSet

private def truncZeroAtInfty (n : ℕ) (g : Fin n → ℂ) : C₀(ℕ, ℂ) where
  toFun k := if hk : k < n then g ⟨k, hk⟩ else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n] with k hk; simp [not_lt.mpr hk]

private lemma continuous_truncZeroAtInfty (n : ℕ) : Continuous (truncZeroAtInfty n) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, dist_eq_norm,
    BoundedContinuousFunction.norm_le dist_nonneg]; intro k
  change ‖(if hk : k < n then g₁ ⟨k, hk⟩ else 0) - (if hk : k < n then g₂ ⟨k, hk⟩ else 0)‖ ≤
    dist g₁ g₂
  split_ifs with hk
  · rw [dist_eq_norm]; exact norm_le_pi_norm (g₁ - g₂) ⟨k, hk⟩
  · simp [dist_nonneg]

/-- The Banach space $c_0(\mathbb{N}, \mathbb{C})$ (`ZeroAtInftyContinuousMap ℕ ℂ`) of complex
sequences vanishing at infinity is separable. -/
theorem separableSpace_zeroAtInftyNatComplex : TopologicalSpace.SeparableSpace C₀(ℕ, ℂ) := by
  let S : Set C₀(ℕ, ℂ) := ⋃ n : ℕ, Set.range (truncZeroAtInfty n)
  have hS_sep : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.IsSeparable.iUnion fun n ↦
      TopologicalSpace.isSeparable_range (continuous_truncZeroAtInfty n)
  have hS_dense : Dense S := Metric.dense_iff.mpr fun f ε hε ↦ by
    have hlim : Filter.Tendsto f Filter.atTop (𝓝 (0 : ℂ)) := by
      simpa only [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty f
    have hev : ∀ᶠ k : ℕ in Filter.atTop, ‖f k‖ ≤ ε / 2 := by
      filter_upwards [hlim (Metric.closedBall_mem_nhds 0 (half_pos hε))] with k hk
      simpa [Metric.mem_closedBall, dist_zero_right] using hk
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hev
    let g : Fin n → ℂ := fun i ↦ f i
    refine ⟨truncZeroAtInfty n g, ?_, Set.mem_iUnion.mpr ⟨n, g, rfl⟩⟩
    rw [Metric.mem_ball, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun k ↦ ?_)
      (half_lt_self hε)
    change ‖(if hk : k < n then f k else 0) - f k‖ ≤ ε / 2
    split_ifs with hk
    · simp [(half_pos hε).le]
    · simpa using hn k (not_lt.mp hk)
  exact hS_dense.isSeparable_iff.mp hS_sep

private def singleZeroAtInfty (n : ℕ) : C₀(ℕ, ℂ) where
  toFun k := if k = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
    have hne : k ≠ n := by omega
    simp [hne]

/-- The Banach space $c_0(\mathbb{N}, \mathbb{C})$ (`ZeroAtInftyContinuousMap ℕ ℂ`) is
infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_zeroAtInftyNatComplex : ¬ FiniteDimensional ℂ C₀(ℕ, ℂ) := by
  intro hfin
  have hli : LinearIndependent ℂ singleZeroAtInfty := by
    rw [linearIndependent_iff']; intro s g hsum i hi
    let ev : C₀(ℕ, ℂ) →+ ℂ := { toFun := fun f ↦ f i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have happ : ev (∑ j ∈ s, g j • singleZeroAtInfty j) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at happ
    have hterm (j : ℕ) : ev (g j • singleZeroAtInfty j) = if i = j then g j else 0 := by
      change g j * (if i = j then 1 else 0) = if i = j then g j else 0; split_ifs <;> simp
    simpa only [hterm, Finset.sum_ite_eq, hi, ↓reduceIte] using happ
  let m : ℕ := Module.finrank ℂ C₀(ℕ, ℂ) + 1
  have hle := (hli.comp (Fin.val : Fin m → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- Concrete counterexample on the separable infinite-dimensional complex Banach space
$c_0(\mathbb{N}, \mathbb{C})$ (`ZeroAtInftyContinuousMap ℕ ℂ`): there exists a $C_0$-semigroup $T$
whose subsets `decayingSet`, `tailCodiskExpandingSet`, and `codiskExpandingSet` are all dense in
$c_0(\mathbb{N}, \mathbb{C})$, yet $T$ is not codiskcyclic. -/
theorem exists_c0Semigroup_dense_decaying_expanding_not_codiskcyclic :
    TopologicalSpace.SeparableSpace C₀(ℕ, ℂ) ∧ ¬ FiniteDimensional ℂ C₀(ℕ, ℂ) ∧
    ∃ T : C0Semigroup ℂ C₀(ℕ, ℂ),
      Dense T.decayingSet ∧ Dense T.tailCodiskExpandingSet ∧
      Dense T.codiskExpandingSet ∧ ¬ IsCodiskcyclicSet T.operatorSet := by
  refine ⟨separableSpace_zeroAtInftyNatComplex, not_finiteDimensional_zeroAtInftyNatComplex,
    expNegIdSemigroup C₀(ℕ, ℂ), ?_, ?_, ?_,
    not_isCodiskcyclicSet_expNegIdSemigroup_of_not_finiteDimensional
      not_finiteDimensional_zeroAtInftyNatComplex⟩
  · rw [decayingSet_expNegIdSemigroup]; exact dense_univ
  · rw [tailCodiskExpandingSet_expNegIdSemigroup]; exact dense_univ
  · rw [codiskExpandingSet_expNegIdSemigroup]; exact dense_univ
end ExpNegIdCounterexample

/-! ### Two Sharp Repaired Sufficient Conditions for Codiskcyclicity -/

namespace C0Semigroup

section RepairedSufficientSeminormed
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]

/-- First repaired sufficient condition (synchronized scalar-time sequence): on any complex
seminormed space $X$, if $\alpha_k \in \mathbb{U}$ for all $k \in \mathbb{N}$ and both
`T.scaledDecayingSet α t` and `T.scaledExpandingSet α t` are dense in $X$, then `T.operatorSet` is
codisk transitive. -/
theorem isCodiskTransitiveSet_of_dense_scaledSets {T : C0Semigroup ℂ X} {α : ℕ → ℂ}
    {t : ℕ → ℝ≥0} (hα : ∀ k : ℕ, α k ∈ codisk)
    (hd₀ : Dense (T.scaledDecayingSet α t)) (hd_inf : Dense (T.scaledExpandingSet α t)) :
    IsCodiskTransitiveSet T.operatorSet := by
  rw [isCodiskTransitiveSet_iff_forall_nhds_zero]; intro x₀ y₀ W hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨y, hy_ball, hy₀⟩ := Metric.dense_iff.mp hd₀ x₀ (ε / 2) (half_pos hε)
  obtain ⟨z, hz_ball, hz_inf⟩ := Metric.dense_iff.mp hd_inf y₀ (ε / 3) (by positivity)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ‖α k • T (t k) y‖ < ε / 3 := by
    filter_upwards [(mem_scaledDecayingSet_iff.mp hy₀)
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))] with k hk
    simpa [Metric.mem_ball, dist_zero_right] using hk
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨k, hkN, w, hw, htw⟩ := mem_scaledExpandingSet_iff.mp hz_inf
    (min (ε / 2) (ε / 3)) (lt_min (half_pos hε) (by positivity)) N
  refine ⟨y + w, α k, hα k, T (t k), T.apply_mem_operatorSet (t k), hball ?_, hball ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy_ball
    calc
      ‖x₀ - (y + w)‖ = ‖(x₀ - y) - w‖ := by rw [sub_add_eq_sub_sub]
      _ ≤ ‖x₀ - y‖ + ‖w‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hy_ball (hw.trans_le (min_le_left _ _))
      _ = ε := add_halves ε
  · rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have hsplit : α k • T (t k) (y + w) - y₀ =
        α k • T (t k) y + (α k • T (t k) w - z) + (z - y₀) := by
      rw [(T (t k)).map_add, smul_add]; abel
    calc
      ‖α k • T (t k) (y + w) - y₀‖
        ≤ ‖α k • T (t k) y + (α k • T (t k) w - z)‖ + ‖z - y₀‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖α k • T (t k) y‖ + ‖α k • T (t k) w - z‖ + ‖z - y₀‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add (add_lt_add (hN k hkN) (htw.trans_le (min_le_right _ _))) hz_ball
      _ = ε := by ring

/-- Second repaired sufficient condition (bounded-scalar asymptotic preimages paired with $X_0$): on
any complex seminormed space $X$, if both `T.decayingSet` and `T.bddCodiskExpandingSet` are dense in
$X$, then for all $x_0, y_0 \in X$, $\varepsilon > 0$, and $l \ge 0$ there exist $v \in X$,
$t > l$, and $\alpha \in \mathbb{U}$ with $\|x_0 - v\| < \varepsilon$ and
$\|y_0 - \alpha \cdot T_t v\| < \varepsilon$. -/
theorem exists_gt_approx_of_dense_decaying_bddExpanding {T : C0Semigroup ℂ X}
    (hd₀ : Dense T.decayingSet) (hd_inf : Dense T.bddCodiskExpandingSet)
    (x₀ y₀ : X) {ε : ℝ} (hε : 0 < ε) (l : ℝ≥0) :
    ∃ v : X, ∃ t : ℝ≥0, l < t ∧ ∃ α ∈ codisk, ‖x₀ - v‖ < ε ∧ ‖y₀ - α • T t v‖ < ε := by
  obtain ⟨y, hy_ball, hy₀⟩ := Metric.dense_iff.mp hd₀ x₀ (ε / 2) (half_pos hε)
  obtain ⟨z, hz_ball, hz_inf⟩ := Metric.dense_iff.mp hd_inf y₀ (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := mem_bddCodiskExpandingSet_iff.mp hz_inf
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hev : ∀ᶠ t : ℝ≥0 in Filter.atTop, ‖T t y‖ < (ε / 3) / M' := by
    filter_upwards [(mem_decayingSet_iff.mp hy₀)
      (Metric.ball_mem_nhds 0 (div_pos (by positivity : 0 < ε / 3) hM'_pos))] with t ht
    simpa [Metric.mem_ball, dist_zero_right] using ht
  obtain ⟨l₁, hl₁⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨w, α, hα, hαM, t, ht_max, hw, htw⟩ :=
    hM (min (ε / 2) (ε / 3)) (lt_min (half_pos hε) (by positivity)) (max l l₁)
  have hlt : l < t := (le_max_left l l₁).trans_lt ht_max
  have hl₁t : l₁ ≤ t := ((le_max_right l l₁).trans_lt ht_max).le
  refine ⟨y + w, t, hlt, α, hα, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy_ball
    calc
      ‖x₀ - (y + w)‖ = ‖(x₀ - y) - w‖ := by rw [sub_add_eq_sub_sub]
      _ ≤ ‖x₀ - y‖ + ‖w‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hy_ball (hw.trans_le (min_le_left _ _))
      _ = ε := add_halves ε
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz_ball
    have hty : ‖α • T t y‖ < ε / 3 := by
      rw [norm_smul]
      calc
        ‖α‖ * ‖T t y‖ ≤ M' * ‖T t y‖ :=
          mul_le_mul_of_nonneg_right (hαM.trans (le_max_left M 1)) (norm_nonneg _)
        _ < M' * ((ε / 3) / M') := mul_lt_mul_of_pos_left (hl₁ t hl₁t) hM'_pos
        _ = ε / 3 := mul_div_cancel₀ _ hM'_pos.ne'
    have htw' : ‖z - α • T t w‖ < ε / 3 := by
      rw [norm_sub_rev]; exact htw.trans_le (min_le_right _ _)
    have hsplit : y₀ - α • T t (y + w) = (y₀ - z) + (z - α • T t w) - α • T t y := by
      rw [(T t).map_add, smul_add]; abel
    calc
      ‖y₀ - α • T t (y + w)‖
        ≤ ‖(y₀ - z) + (z - α • T t w)‖ + ‖α • T t y‖ := by rw [hsplit]; exact norm_sub_le _ _
      _ ≤ ‖y₀ - z‖ + ‖z - α • T t w‖ + ‖α • T t y‖ := add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hz_ball htw') hty
      _ = ε := by ring

/-- On any complex seminormed space $X$, if both `T.decayingSet` and `T.bddCodiskExpandingSet` are
dense in $X$, then `T.operatorSet` is codisk transitive. -/
theorem isCodiskTransitiveSet_of_dense_decaying_bddExpanding {T : C0Semigroup ℂ X}
    (hd₀ : Dense T.decayingSet) (hd_inf : Dense T.bddCodiskExpandingSet) :
    IsCodiskTransitiveSet T.operatorSet :=
  T.isCodiskTransitiveSet_of_forall_pos_approx fun x₀ y₀ _ hε ↦
    T.exists_gt_approx_of_dense_decaying_bddExpanding hd₀ hd_inf x₀ y₀ hε 0
end RepairedSufficientSeminormed

section RepairedSufficientBanach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- On a separable complex Banach space $X$, if $\alpha_k \in \mathbb{U}$ for all $k$ and both
`T.scaledDecayingSet α t` and `T.scaledExpandingSet α t` are dense, then the codiskcyclic vectors
of $T$ are dense in $X$. -/
theorem dense_codiskcyclicVectors_of_dense_scaledSets {T : C0Semigroup ℂ X} {α : ℕ → ℂ}
    {t : ℕ → ℝ≥0} (hα : ∀ k : ℕ, α k ∈ codisk)
    (hd₀ : Dense (T.scaledDecayingSet α t)) (hd_inf : Dense (T.scaledExpandingSet α t)) :
    Dense (codiskcyclicVectors T.operatorSet) :=
  (T.isCodiskTransitiveSet_of_dense_scaledSets hα hd₀ hd_inf).dense_codiskcyclicVectors

/-- On a separable complex Banach space $X$, if $\alpha_k \in \mathbb{U}$ for all $k$ and both
`T.scaledDecayingSet α t` and `T.scaledExpandingSet α t` are dense, then $T$ is codiskcyclic. -/
theorem isCodiskcyclicSet_of_dense_scaledSets {T : C0Semigroup ℂ X} {α : ℕ → ℂ} {t : ℕ → ℝ≥0}
    (hα : ∀ k : ℕ, α k ∈ codisk) (hd₀ : Dense (T.scaledDecayingSet α t))
    (hd_inf : Dense (T.scaledExpandingSet α t)) : IsCodiskcyclicSet T.operatorSet :=
  (T.isCodiskTransitiveSet_of_dense_scaledSets hα hd₀ hd_inf).isCodiskcyclicSet

/-- On a separable complex Banach space $X$, if both `T.decayingSet` and `T.bddCodiskExpandingSet`
are dense, then the codiskcyclic vectors of $T$ are dense in $X$. -/
theorem dense_codiskcyclicVectors_of_dense_decaying_bddExpanding {T : C0Semigroup ℂ X}
    (hd₀ : Dense T.decayingSet) (hd_inf : Dense T.bddCodiskExpandingSet) :
    Dense (codiskcyclicVectors T.operatorSet) :=
  (T.isCodiskTransitiveSet_of_dense_decaying_bddExpanding hd₀ hd_inf).dense_codiskcyclicVectors

/-- On a separable complex Banach space $X$, if both `T.decayingSet` and `T.bddCodiskExpandingSet`
are dense, then $T$ is codiskcyclic. -/
theorem isCodiskcyclicSet_of_dense_decaying_bddExpanding {T : C0Semigroup ℂ X}
    (hd₀ : Dense T.decayingSet) (hd_inf : Dense T.bddCodiskExpandingSet) :
    IsCodiskcyclicSet T.operatorSet :=
  (T.isCodiskTransitiveSet_of_dense_decaying_bddExpanding hd₀ hd_inf).isCodiskcyclicSet
end RepairedSufficientBanach
end C0Semigroup

section RepairedSufficientTauCeti
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- Synchronized scalar-time sufficient condition for codiskcyclicity of a complex-linear
`TauCeti.Semigroups.StronglyContinuousSemigroup` on a separable complex Banach space. -/
theorem isCodiskcyclicSet_stronglyContinuousSemigroup_of_dense_scaledSets
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {α : ℕ → ℂ} {t : ℕ → ℝ≥0} (hα : ∀ k : ℕ, α k ∈ codisk)
    (hd₀ : Dense {y : X | Filter.Tendsto (fun k : ℕ ↦ α k • S (t k) y) Filter.atTop (𝓝 0)})
    (hd_inf : Dense {z : X | ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ k ≥ N, ∃ w : X, ‖w‖ < ε ∧ ‖α k • S (t k) w - z‖ < ε}) :
    IsCodiskcyclicSet (Set.range (S.complexLinearOperator hS)) := by
  let T₀ := C0Semigroup.ofStronglyContinuousSemigroup S hS
  rw [← C0Semigroup.operatorSet_ofStronglyContinuousSemigroup S hS]
  refine T₀.isCodiskcyclicSet_of_dense_scaledSets (t := t) hα ?_ ?_
  · simpa only [T₀, C0Semigroup.scaledDecayingSet_def,
      C0Semigroup.ofStronglyContinuousSemigroup_apply, S.complexLinearOperator_apply] using hd₀
  · simpa only [T₀, C0Semigroup.scaledExpandingSet_def,
      C0Semigroup.ofStronglyContinuousSemigroup_apply, S.complexLinearOperator_apply] using hd_inf

/-- Bounded-scalar asymptotic preimage sufficient condition for codiskcyclicity of a complex-linear
`TauCeti.Semigroups.StronglyContinuousSemigroup` on a separable complex Banach space. -/
theorem isCodiskcyclicSet_stronglyContinuousSemigroup_of_bddExpanding
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hd₀ : Dense {y : X | Filter.Tendsto (fun t : ℝ≥0 ↦ S t y) Filter.atTop (𝓝 0)})
    (hd_inf : Dense {z : X | ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ∀ l : ℝ≥0,
      ∃ w : X, ∃ α ∈ codisk, ‖α‖ ≤ M ∧
        ∃ t : ℝ≥0, l < t ∧ ‖w‖ < ε ∧ ‖α • S t w - z‖ < ε}) :
    IsCodiskcyclicSet (Set.range (S.complexLinearOperator hS)) := by
  let T₀ := C0Semigroup.ofStronglyContinuousSemigroup S hS
  rw [← C0Semigroup.operatorSet_ofStronglyContinuousSemigroup S hS]
  refine T₀.isCodiskcyclicSet_of_dense_decaying_bddExpanding ?_ ?_
  · simpa only [T₀, C0Semigroup.decayingSet_def, C0Semigroup.ofStronglyContinuousSemigroup_apply,
      S.complexLinearOperator_apply] using hd₀
  · simpa only [T₀, C0Semigroup.bddCodiskExpandingSet_def,
      C0Semigroup.ofStronglyContinuousSemigroup_apply, S.complexLinearOperator_apply] using hd_inf
end RepairedSufficientTauCeti

/-! ### Equivalence of Codiskcyclicity and Codisk Transitivity for $C_0$-Semigroups -/

section TransitivityEquivalence

/-- The codiskcyclic $C_0$-semigroup `Papers.«arxiv-2102.12174».expNegSemigroup` on $\mathbb{C}$
does not satisfy the all-distinct-pairs factorization property ($\forall T, S \in \Gamma,\, T \ne S
\implies \exists A \in \Gamma,\, T = A \circ S$): at $T = T_0$ and $S = T_1$, no $t \ge 0$ satisfies
$\exp(0) = \exp(-(t + 1))$. -/
theorem not_forall_ne_exists_comp_expNegSemigroup :
    ¬ ∀ T ∈ expNegSemigroup.operatorSet, ∀ S ∈ expNegSemigroup.operatorSet, T ≠ S →
      ∃ A ∈ expNegSemigroup.operatorSet, T = A.comp S := by
  intro hfac
  have hne : expNegSemigroup 0 ≠ expNegSemigroup 1 := fun heq ↦ by
    have h1 := congrArg norm (DFunLike.congr_fun heq 1)
    simp only [expNegSemigroup_apply, mul_one, NNReal.coe_zero, neg_zero, Real.exp_zero,
      Complex.ofReal_one, norm_one, NNReal.coe_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  obtain ⟨A, hA, hcomp⟩ := hfac (expNegSemigroup 0) (expNegSemigroup.apply_mem_operatorSet 0)
    (expNegSemigroup 1) (expNegSemigroup.apply_mem_operatorSet 1) hne
  obtain ⟨t, rfl⟩ := expNegSemigroup.mem_operatorSet_iff.mp hA
  rw [← expNegSemigroup.map_add] at hcomp
  have hval := congrArg norm (DFunLike.congr_fun hcomp 1)
  simp only [expNegSemigroup_apply, mul_one, NNReal.coe_zero, neg_zero, Real.exp_zero,
    Complex.ofReal_one, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    at hval
  have hneg : -((t + 1 : ℝ≥0) : ℝ) < 0 := by
    have hpos : (0 : ℝ) < ((t + 1 : ℝ≥0) : ℝ) := by positivity
    linarith
  linarith [Real.exp_lt_one_iff.mpr hneg]

/-- Every codiskcyclic $C_0$-semigroup on $\mathbb{C}$ is strictly codisk transitive. -/
theorem C0Semigroup.isStrictlyCodiskTransitiveSet_complex_of_isCodiskcyclicSet
    {T : C0Semigroup ℂ ℂ} (hT : IsCodiskcyclicSet T.operatorSet) :
    IsStrictlyCodiskTransitiveSet T.operatorSet := by
  let c : ℝ≥0 → ℂ := fun t ↦ T t 1
  have hT_mul (t : ℝ≥0) (z : ℂ) : T t z = c t * z := by
    have hz : z = z • (1 : ℂ) := (mul_one z).symm
    calc
      T t z = T t (z • 1) := congrArg (T t) hz
      _ = z * c t := by rw [map_smul, smul_eq_mul]
      _ = c t * z := mul_comm z (c t)
  have hc0 : c 0 = 1 := T.map_zero_apply 1
  have hc_add (t s : ℝ≥0) : c (t + s) = c t * c s := by
    change T (t + s) 1 = c t * c s; rw [T.map_add_apply, hT_mul]
  have hc_dyadic (t : ℝ≥0) (n : ℕ) : (c (t / (2 ^ n : ℝ≥0))) ^ (2 ^ n) = c t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hdiv : t / (2 ^ (n + 1) : ℝ≥0) + t / (2 ^ (n + 1) : ℝ≥0) = t / (2 ^ n : ℝ≥0) := by
        ext; push_cast; field_simp; ring
      rw [pow_succ' (2 : ℕ) n, pow_mul, sq, ← hc_add, hdiv, ih]
  have hc_ne (t : ℝ≥0) : c t ≠ 0 := fun ht0 ↦ by
    have hseq0 (n : ℕ) : c (t / (2 ^ n : ℝ≥0)) = 0 :=
      eq_zero_of_pow_eq_zero (by rw [hc_dyadic, ht0])
    have ht_lim : Filter.Tendsto (fun n : ℕ ↦ t / (2 ^ n : ℝ≥0)) Filter.atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      have heq : (fun n : ℕ ↦ ((t / (2 ^ n : ℝ≥0) : ℝ≥0) : ℝ)) =
          fun n : ℕ ↦ (t : ℝ) * (2⁻¹ : ℝ) ^ n := by
        ext n; simp [div_eq_mul_inv, inv_pow]
      rw [heq, NNReal.coe_zero]
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2⁻¹ : ℝ) < 1))
    have hc_lim : Filter.Tendsto (fun n : ℕ ↦ c (t / (2 ^ n : ℝ≥0))) Filter.atTop (𝓝 1) :=
      hc0 ▸ (T.continuousAt_orbit 1 0).tendsto.comp ht_lim
    have hc_lim0 : Filter.Tendsto (fun n : ℕ ↦ c (t / (2 ^ n : ℝ≥0))) Filter.atTop (𝓝 0) := by
      simpa only [hseq0] using (tendsto_const_nhds (x := (0 : ℂ)))
    exact one_ne_zero (tendsto_nhds_unique hc_lim hc_lim0)
  obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hT
  have hx_ne : x ≠ 0 := fun hx0 ↦
    zero_notMem_codiskcyclicVectors T.operatorSet (hx0 ▸ mem_codiskcyclicVectors_iff.mpr hx)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hc_small {δ : ℝ} (hδ : 0 < δ) : ∃ t : ℝ≥0, ‖c t‖ < δ := by
    obtain ⟨y, hy_ball, hyO⟩ :=
      Metric.dense_iff.mp (isCodiskcyclicVector_iff.mp hx) 0 (δ * ‖x‖) (mul_pos hδ hx_pos)
    obtain ⟨α, hα, t, rfl⟩ := T.mem_codiskOrbit_operatorSet_iff.mp hyO
    rw [Metric.mem_ball, dist_zero_right, hT_mul, smul_eq_mul, norm_mul, norm_mul] at hy_ball
    have hle : ‖c t‖ * ‖x‖ ≤ ‖α‖ * (‖c t‖ * ‖x‖) := le_mul_of_one_le_left (by positivity) hα
    exact ⟨t, lt_of_mul_lt_mul_right (hle.trans_lt hy_ball) hx_pos.le⟩
  rw [isStrictlyCodiskTransitiveSet_iff]; intro u v hu hv
  obtain ⟨t, ht⟩ := hc_small (div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu))
  have hTtu_ne : T t u ≠ 0 := by rw [hT_mul]; exact mul_ne_zero (hc_ne t) hu
  have hTtu_lt : ‖T t u‖ < ‖v‖ := by
    rw [hT_mul, norm_mul]; exact (lt_div_iff₀ (norm_pos_iff.mpr hu)).mp ht
  refine ⟨v / T t u, ?_, T t, T.apply_mem_operatorSet t, ?_⟩
  · rw [mem_codisk_iff, norm_div]
    exact (one_le_div (norm_pos_iff.mpr hTtu_ne)).mpr hTtu_lt.le
  · rw [smul_eq_mul, div_mul_cancel₀ v hTtu_ne]

/-- On every Hausdorff complex topological vector space $X$, every codiskcyclic $C_0$-semigroup is
codisk transitive (without Baire or second-countability assumptions). -/
theorem C0Semigroup.isCodiskTransitiveSet_of_isCodiskcyclicSet {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    {T : C0Semigroup ℂ X} (hT : IsCodiskcyclicSet T.operatorSet) :
    IsCodiskTransitiveSet T.operatorSet := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · rw [isCodiskTransitiveSet_iff]; intro U V _ ⟨u, huU⟩ _ ⟨v, hvV⟩
    exact ⟨1, one_mem_codisk, T 0, T.apply_mem_operatorSet 0, v,
      ⟨(1 : ℂ) • u, Set.smul_mem_smul_set huU, Subsingleton.elim _ _⟩, hvV⟩
  · by_cases hfin : FiniteDimensional ℂ X
    · have hpos : 0 < Module.finrank ℂ X := Module.finrank_pos
      have hdim1 : Module.finrank ℂ X = 1 := by
        by_contra hne; exact not_isCodiskcyclicSet_c0Semigroup_of_two_le_finrank (by omega) T hT
      let φ : X ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by rw [hdim1, Module.finrank_self])
      have hsim : AreSimilar T.operatorSet (T.congrEquiv φ).operatorSet :=
        T.areSimilar_operatorSet_congrEquiv φ
      exact hsim.isCodiskTransitiveSet_iff.mpr
        ((T.congrEquiv φ).isStrictlyCodiskTransitiveSet_complex_of_isCodiskcyclicSet
          (hsim.isCodiskcyclicSet_iff.mp hT)).isCodiskTransitiveSet
    · obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hT
      rw [isCodiskTransitiveSet_iff]; intro U V hU hUne hV hVne
      obtain ⟨_, huU, huO⟩ := (isCodiskcyclicVector_iff.mp hx).inter_open_nonempty U hU hUne
      obtain ⟨α₁, hα₁, s₁, rfl⟩ := T.mem_codiskOrbit_operatorSet_iff.mp huO
      have hα₁_ne : α₁ ≠ 0 := ne_zero_of_mem_codisk hα₁
      obtain ⟨_, hwV, s₂, hs₁₂, α₂, hα₂, rfl⟩ :=
        (T.dense_tailCodiskOrbit_of_isCodiskcyclicVector hfin hx s₁).inter_open_nonempty
          (α₁⁻¹ • V) (hV.smul₀ (inv_ne_zero hα₁_ne)) hVne.smul_set
      obtain ⟨v, hvV, hv_eq⟩ := Set.mem_smul_set.mp hwV
      refine ⟨α₂, hα₂, T (s₂ - s₁), T.apply_mem_operatorSet (s₂ - s₁), v,
        ⟨α₂ • (α₁ • T s₁ x), Set.smul_mem_smul_set huU, ?_⟩, hvV⟩
      calc
        T (s₂ - s₁) (α₂ • (α₁ • T s₁ x))
          = α₁ • (α₂ • T (s₂ - s₁) (T s₁ x)) := by rw [map_smul, map_smul, smul_comm]
        _ = α₁ • (α₂ • T s₂ x) := by rw [T.apply_sub_apply_of_le hs₁₂]
        _ = v := by rw [← hv_eq, smul_inv_smul₀ hα₁_ne]

/-- On any second-countable Baire Hausdorff complex topological vector space $X$, a $C_0$-semigroup
$T$ is codiskcyclic if and only if $T$ is codisk transitive. -/
theorem C0Semigroup.isCodiskcyclicSet_iff_isCodiskTransitiveSet {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    [SecondCountableTopology X] [BaireSpace X] (T : C0Semigroup ℂ X) :
    IsCodiskcyclicSet T.operatorSet ↔ IsCodiskTransitiveSet T.operatorSet :=
  ⟨T.isCodiskTransitiveSet_of_isCodiskcyclicSet, IsCodiskTransitiveSet.isCodiskcyclicSet⟩

/-- On any separable complex Banach space $X$, a $C_0$-semigroup $T$ is codiskcyclic if and only if
$T$ is codisk transitive. -/
theorem C0Semigroup.isCodiskcyclicSet_iff_isCodiskTransitiveSet_of_separable_banach {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (T : C0Semigroup ℂ X) :
    IsCodiskcyclicSet T.operatorSet ↔ IsCodiskTransitiveSet T.operatorSet :=
  T.isCodiskcyclicSet_iff_isCodiskTransitiveSet

/-- On any separable complex Banach space $X$, a complex-linear
`TauCeti.Semigroups.StronglyContinuousSemigroup` $S$ is codiskcyclic if and only if it is codisk
transitive. -/
theorem isCodiskcyclicSet_iff_isCodiskTransitiveSet_stronglyContinuousSemigroup {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    IsCodiskcyclicSet (Set.range (S.complexLinearOperator hS)) ↔
      IsCodiskTransitiveSet (Set.range (S.complexLinearOperator hS)) := by
  rw [← C0Semigroup.operatorSet_ofStronglyContinuousSemigroup S hS]
  exact (C0Semigroup.ofStronglyContinuousSemigroup S hS).isCodiskcyclicSet_iff_isCodiskTransitiveSet

/-- Any complex topological module $X$ with continuous scalar multiplication supporting a
supercyclic $C_0$-semigroup is separable. -/
theorem C0Semigroup.separableSpace_of_isSupercyclicSet {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] {T : C0Semigroup ℂ X}
    (hT : IsSupercyclicSet T.operatorSet) : TopologicalSpace.SeparableSpace X := by
  obtain ⟨x, hx⟩ := isSupercyclicSet_iff.mp hT
  let Φ : ℂ × ℝ≥0 → X := fun p ↦ p.1 • T p.2 x
  have hΦ_cont : Continuous Φ := continuous_fst.smul ((T.continuous_orbit x).comp continuous_snd)
  have hrange : Set.range Φ = supercyclicOrbit T.operatorSet x := by
    ext y; rw [Set.mem_range, mem_supercyclicOrbit_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨α, t⟩, rfl⟩; exact ⟨α, T t, T.apply_mem_operatorSet t, rfl⟩
    · rintro ⟨α, S, hS, rfl⟩; obtain ⟨t, rfl⟩ := T.mem_operatorSet_iff.mp hS; exact ⟨(α, t), rfl⟩
  have hd : Dense (Set.range Φ) := hrange ▸ isSupercyclicVector_iff.mp hx
  exact hd.isSeparable_iff.mp (TopologicalSpace.isSeparable_range hΦ_cont)

/-- Any complex topological module $X$ with continuous scalar multiplication supporting a
codiskcyclic $C_0$-semigroup is separable. -/
theorem C0Semigroup.separableSpace_of_isCodiskcyclicSet {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] {T : C0Semigroup ℂ X}
    (hT : IsCodiskcyclicSet T.operatorSet) : TopologicalSpace.SeparableSpace X :=
  T.separableSpace_of_isSupercyclicSet hT.isSupercyclicSet

end TransitivityEquivalence

end

end Papers.arxiv_2102_12174
