module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamshad Husain, Uqba Rafat, "Inertial
   Modified S-Iteration Process for Split Monotone Inclusion and Fixed Point Problem In Real
   Hilbert Space", arXiv:2110.03910v1, https://arxiv.org/abs/2110.03910v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.NormedSpace.Opial
public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Opial
public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Preliminaries for Split Monotone Inclusion and Inertial Modified S-Iteration

Section 1 and Section 2 definitions, split monotone inclusion solution set $\Omega$ and operator
$\mathfrak{J}'$, and preliminary convergence lemmas for `arXiv:2110.03910v1` (Husain and Rafat,
2021).

## Main declarations

- `Papers.arxiv_2110_03910.resolvent_properties`: single-valuedness, nonexpansiveness, and
  $1$-cocoercivity of maximal monotone resolvents.
- `Papers.arxiv_2110_03910.smipSolSet`, `Papers.arxiv_2110_03910.splitResolventOp`:
  solution set $\Omega$ of the split monotone inclusion problem (SMIP) and the Byrne–Moudafi
  splitting operator
  $\mathfrak{J}' = \mathcal{U}(I + \gamma \mathcal{A}^*(\mathcal{V} - I)\mathcal{A})$.
- `Papers.arxiv_2110_03910.smipSolSet_subset_fixedPoints_splitResolventOp`,
  `Papers.arxiv_2110_03910.lipschitzWith_one_splitResolventOp`,
  `Papers.arxiv_2110_03910.splitResolventOp_zero_zero`,
  `Papers.arxiv_2110_03910.lipschitzWith_one_splitResolventOp_zero`: fixed-point inclusion
  $\Omega \subseteq \mathrm{Fix}(\mathfrak{J}')$ and nonexpansiveness of $\mathfrak{J}'$ under
  cocoercivity step-size bounds and in the pure-resolvent case $g_1 = g_2 = 0$.
- `Papers.arxiv_2110_03910.identity_2_1`, `Papers.arxiv_2110_03910.hilbert_opial_le`,
  `Papers.arxiv_2110_03910.IsSemicompactOn`, `Papers.arxiv_2110_03910.ConvergesFasterThan`,
  `Papers.arxiv_2110_03910.HasSameConvergenceRate`,
  `Papers.arxiv_2110_03910.SatisfiesConditionB`: Section 2 definitions and identity (2.1).
- `Papers.arxiv_2110_03910.lemma_2_1_counterexample`,
  `Papers.arxiv_2110_03910.lemma_2_1_repaired`: counterexample to the literal `liminf`
  statement of Lemma 2.1 and its repaired `limsup` formulation.
- `Papers.arxiv_2110_03910.lemma_2_2`, `Papers.arxiv_2110_03910.lemma_2_3`,
  `Papers.arxiv_2110_03910.lemma_2_4`, `Papers.arxiv_2110_03910.lemma_2_5`:
  Opial uniqueness, Alvarez–Attouch inertial convergence, Opial weak convergence, and Browder
  demiclosedness.

## Source correspondence

- `ASVAO-Template.tex` (`arXiv:2110.03910v1`):
  - Section 1 (lines 75–132): `resolvent_properties`, `smipSolSet`, `splitResolventOp`.
  - Section 2 (lines 153–227): `identity_2_1` (Eq. (2.1)), Definitions (lines 160–182),
    `lemma_2_1_counterexample` / `lemma_2_1_repaired` (Lemma 2.1), `lemma_2_2` (Lemma 2.2),
    `lemma_2_3` (Lemma 2.3), `lemma_2_4` (Lemma 2.4, lines 212–222), `lemma_2_5` (Lemma 2.5).

## Formalization notes

- Lemma 2.1 (`ASVAO-Template.tex:183–191`) uses `\liminf` in hypotheses (1)–(2),
  making the literal claim false (`lemma_2_1_counterexample`); replacing those hypotheses by
  `\limsup` yields the sharp repaired lemma (`lemma_2_1_repaired`) actually used in Theorem 3.1.
- Line 108 writes $g_1, g_2 : \mathcal{H}_1 \to \mathcal{H}_2$ as a domain typo for
  $g_1 : \mathcal{H}_1 \to \mathcal{H}_1$ and $g_2 : \mathcal{H}_2 \to \mathcal{H}_2$.
- Lemma 2.4 (`ASVAO-Template.tex:212–222`) omits the final conclusion sentence (weak convergence
  to a point in $C$).
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2110_03910

/-! ### Section 1: Resolvents and Split Monotone Inclusion Problem -/

section ResolventAndSMIP

/-- Known properties (i)–(iii) of the resolvent $J_\lambda^M = (I + \lambda M)^{-1}$ of a
maximally monotone operator $M$ for $\lambda > 0$: unique solvability (single-valuedness),
nonexpansiveness (`LipschitzWith 1`), and $1$-inverse strong monotonicity (`IsCocoercive 1`). -/
theorem resolvent_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : H → Set H} (hM : MonotoneOperator.IsMaximalMonotone M)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ y : H, ∃! x : H, ∃ u ∈ M x, x + lam • u = y) ∧
      LipschitzWith 1 (MonotoneOperator.resolvent M lam) ∧
      IsCocoercive 1 (MonotoneOperator.resolvent M lam) :=
  ⟨fun y ↦ hM.existsUnique_resolvent_eq hlam y,
    (hM.isFirmlyNonexpansive_resolvent hlam).lipschitzWith_one,
    isFirmlyNonexpansive_iff_isCocoercive_one.mp (hM.isFirmlyNonexpansive_resolvent hlam)⟩

/-- The solution set $\Omega$ of the Split Monotone Inclusion Problem (SMIP):
$\{x^* \in H_1 : 0 \in g_1(x^*) + B_1(x^*) \text{ and } 0 \in g_2(A x^*) + B_2(A x^*)\}$. -/
@[expose] def smipSolSet {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (g₁ : H₁ → H₁) (B₁ : H₁ → Set H₁) (g₂ : H₂ → H₂) (B₂ : H₂ → Set H₂)
    (A : H₁ →L[ℝ] H₂) : Set H₁ :=
  {x | x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun g₁) B₁) ∧
    A x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun g₂) B₂)}

/-- Definitional equality for `smipSolSet`. -/
theorem smipSolSet_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (g₁ : H₁ → H₁) (B₁ : H₁ → Set H₁) (g₂ : H₂ → H₂) (B₂ : H₂ → Set H₂)
    (A : H₁ →L[ℝ] H₂) :
    smipSolSet g₁ B₁ g₂ B₂ A =
      {x | x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun g₁) B₁) ∧
        A x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun g₂) B₂)} :=
  rfl

/-- Membership characterization for `smipSolSet`. -/
@[simp, grind =]
theorem mem_smipSolSet_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    {A : H₁ →L[ℝ] H₂} {x : H₁} :
    x ∈ smipSolSet g₁ B₁ g₂ B₂ A ↔
      (∃ u₁ ∈ B₁ x, g₁ x + u₁ = 0) ∧ (∃ u₂ ∈ B₂ (A x), g₂ (A x) + u₂ = 0) := by
  simp only [smipSolSet, Set.mem_ofPred_eq, MonotoneOperator.mem_zeroSet_iff,
    MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨⟨_, rfl, u₁, hu₁, h1⟩, ⟨_, rfl, u₂, hu₂, h2⟩⟩
    exact ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
  · rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
    exact ⟨⟨g₁ x, rfl, u₁, hu₁, h1⟩, ⟨g₂ (A x), rfl, u₂, hu₂, h2⟩⟩

/-- The Byrne–Moudafi split-inclusion operator
$\mathfrak{J}'(x) = \mathcal{U}(x + \gamma \mathcal{A}^*(\mathcal{V}(\mathcal{A}x) -
\mathcal{A}x))$, where $\mathcal{U} = J_\lambda^{B_1}(I - \lambda g_1)$ and
$\mathcal{V} = J_\lambda^{B_2}(I - \lambda g_2)$. -/
@[expose] noncomputable def splitResolventOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g₁ : H₁ → H₁) (B₁ : H₁ → Set H₁) (g₂ : H₂ → H₂) (B₂ : H₂ → Set H₂)
    (A : H₁ →L[ℝ] H₂) (lam γ : ℝ) (x : H₁) : H₁ :=
  MonotoneOperator.forwardBackwardOp B₁ g₁ lam
    (x + γ • (ContinuousLinearMap.adjoint A)
      (MonotoneOperator.forwardBackwardOp B₂ g₂ lam (A x) - A x))

/-- Definitional equality for `splitResolventOp`. -/
theorem splitResolventOp_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g₁ : H₁ → H₁) (B₁ : H₁ → Set H₁) (g₂ : H₂ → H₂) (B₂ : H₂ → Set H₂)
    (A : H₁ →L[ℝ] H₂) (lam γ : ℝ) :
    splitResolventOp g₁ B₁ g₂ B₂ A lam γ = fun x ↦
      MonotoneOperator.forwardBackwardOp B₁ g₁ lam
        (x + γ • (ContinuousLinearMap.adjoint A)
          (MonotoneOperator.forwardBackwardOp B₂ g₂ lam (A x) - A x)) :=
  rfl

/-- Pointwise evaluation formula for `splitResolventOp`. -/
@[simp, grind =]
theorem splitResolventOp_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g₁ : H₁ → H₁) (B₁ : H₁ → Set H₁) (g₂ : H₂ → H₂) (B₂ : H₂ → Set H₂)
    (A : H₁ →L[ℝ] H₂) (lam γ : ℝ) (x : H₁) :
    splitResolventOp g₁ B₁ g₂ B₂ A lam γ x =
      MonotoneOperator.forwardBackwardOp B₁ g₁ lam
        (x + γ • (ContinuousLinearMap.adjoint A)
          (MonotoneOperator.forwardBackwardOp B₂ g₂ lam (A x) - A x)) :=
  rfl

/-- Every SMIP solution $x^* \in \Omega$ is a fixed point of `splitResolventOp` when $B_1, B_2$
are maximally monotone and $\lambda > 0$. -/
theorem smipSolSet_subset_fixedPoints_splitResolventOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) :
    smipSolSet g₁ B₁ g₂ B₂ A ⊆ Function.fixedPoints (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) := by
  intro x hx
  have hx1 :
      x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd B₁ (MonotoneOperator.ofFun g₁)) := by
    rw [MonotoneOperator.opAdd_comm]
    exact hx.1
  have hx2 : A x ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd B₂ (MonotoneOperator.ofFun g₂)) := by
    rw [MonotoneOperator.opAdd_comm]
    exact hx.2
  have hfix1 : MonotoneOperator.forwardBackwardOp B₁ g₁ lam x = x :=
    (MonotoneOperator.isFixedPt_forwardBackwardOp_iff hB₁ g₁ hlam).mpr hx1
  have hfix2 : MonotoneOperator.forwardBackwardOp B₂ g₂ lam (A x) = A x :=
    (MonotoneOperator.isFixedPt_forwardBackwardOp_iff hB₂ g₂ hlam).mpr hx2
  rw [Function.mem_fixedPoints_iff, splitResolventOp_apply, hfix2, sub_self, map_zero,
    smul_zero, add_zero, hfix1]

/-- Nonexpansiveness of `splitResolventOp` when $g_1$ is $\mu$-cocoercive, $g_2$ is
$\nu$-cocoercive, $0 < \lambda \le 2\min(\mu, \nu)$, and
$0 \le \gamma \|A\|^2 \le 2 - \lambda / (2\nu)$. -/
theorem lipschitzWith_one_splitResolventOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    {μ ν lam γ : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hg₁ : IsCocoercive μ g₁) (hg₂ : IsCocoercive ν g₂)
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) (hlam0 : 0 < lam) (hlam1 : lam ≤ 2 * μ) (hlam2 : lam ≤ 2 * ν)
    (hγ0 : 0 ≤ γ) (hγ_le : γ * ‖A‖ ^ 2 ≤ 2 - lam / (2 * ν)) :
    LipschitzWith 1 (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) := by
  have hU_avg := MonotoneOperator.isAveragedIoc_forwardBackwardOp hB₁ hg₁ hμ hlam0 hlam1
  have hU : LipschitzWith 1 (MonotoneOperator.forwardBackwardOp B₁ g₁ lam) :=
    hU_avg.lipschitzWith_one
  have hV_avg := MonotoneOperator.isAveragedIoc_forwardBackwardOp hB₂ hg₂ hν hlam0 hlam2
  set θ : ℝ := 2 * ν / (4 * ν - lam)
  have hcoc := hV_avg.isCocoercive_id_sub
  have hcoc_val : 1 / (2 * θ) = 1 - lam / (4 * ν) := by
    have hden : 4 * ν - lam ≠ 0 := by linarith
    dsimp only [θ]
    field_simp [hν.ne', hden]
    ring
  rw [hcoc_val] at hcoc
  set V := MonotoneOperator.forwardBackwardOp B₂ g₂ lam
  set T : H₁ → H₁ := fun x ↦ x + γ • (ContinuousLinearMap.adjoint A) (V (A x) - A x)
  have hT : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    set d : H₂ := (A x - V (A x)) - (A y - V (A y))
    have hsub : T x - T y = (x - y) - γ • (ContinuousLinearMap.adjoint A) d := by
      have hd : (V (A x) - A x) - (V (A y) - A y) = -d := by dsimp only [d]; abel
      calc T x - T y
          = (x - y) + γ • (ContinuousLinearMap.adjoint A (V (A x) - A x) -
              ContinuousLinearMap.adjoint A (V (A y) - A y)) := by
            dsimp only [T]
            rw [smul_sub]
            abel
        _ = (x - y) + γ • ContinuousLinearMap.adjoint A ((V (A x) - A x) - (V (A y) - A y)) := by
            rw [← map_sub]
        _ = (x - y) - γ • (ContinuousLinearMap.adjoint A) d := by
            rw [hd, map_neg, smul_neg]
            abel
    have hcoc_xy : (1 - lam / (4 * ν)) * ‖d‖ ^ 2 ≤ ⟪d, A x - A y⟫_ℝ := hcoc (A x) (A y)
    have hadj_inner : ⟪x - y, (ContinuousLinearMap.adjoint A) d⟫_ℝ = ⟪A x - A y, d⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, map_sub]
    have hadj_norm : ‖(ContinuousLinearMap.adjoint A) d‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖d‖ ^ 2 := by
      have h1 : ‖(ContinuousLinearMap.adjoint A) d‖ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖d‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [ContinuousLinearMap.adjoint.norm_map] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow] at h2
    have hsq : ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, real_inner_smul_right, hadj_inner, norm_smul,
        Real.norm_of_nonneg hγ0, mul_pow]
      have hinner_comm : ⟪A x - A y, d⟫_ℝ = ⟪d, A x - A y⟫_ℝ := real_inner_comm _ _
      have hm : 2 * γ * ((1 - lam / (4 * ν)) * ‖d‖ ^ 2) ≤ 2 * γ * ⟪d, A x - A y⟫_ℝ :=
        mul_le_mul_of_nonneg_left hcoc_xy (by linarith)
      have hid : 2 * γ * (1 - lam / (4 * ν)) = γ * (2 - lam / (2 * ν)) := by
        field_simp [hν.ne']
        ring
      have hmain : γ * (2 - lam / (2 * ν)) * ‖d‖ ^ 2 ≤ 2 * (γ * ⟪d, A x - A y⟫_ℝ) := by
        calc γ * (2 - lam / (2 * ν)) * ‖d‖ ^ 2
            = 2 * γ * ((1 - lam / (4 * ν)) * ‖d‖ ^ 2) := by rw [← hid]; ring
          _ ≤ 2 * γ * ⟪d, A x - A y⟫_ℝ := hm
          _ = 2 * (γ * ⟪d, A x - A y⟫_ℝ) := by ring
      have hnorm_bnd : γ ^ 2 * ‖(ContinuousLinearMap.adjoint A) d‖ ^ 2 ≤
          γ * (γ * ‖A‖ ^ 2) * ‖d‖ ^ 2 := by
        have hm2 := mul_le_mul_of_nonneg_left hadj_norm (sq_nonneg γ)
        linarith
      have hγ_bnd : γ * (γ * ‖A‖ ^ 2) * ‖d‖ ^ 2 ≤ γ * (2 - lam / (2 * ν)) * ‖d‖ ^ 2 := by
        gcongr
      rw [hinner_comm]
      linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  have heq : splitResolventOp g₁ B₁ g₂ B₂ A lam γ =
      MonotoneOperator.forwardBackwardOp B₁ g₁ lam ∘ T := by
    funext x
    rw [splitResolventOp_apply]
    rfl
  rw [heq]
  simpa only [one_mul] using hU.comp hT

/-- In the zero-drift case $g_1 = 0, g_2 = 0$, `splitResolventOp` reduces to the Byrne–Censor–
Gibali–Reich resolvent splitting operator
$\mathfrak{J}'(x) = J_\lambda^{B_1}(x + \gamma A^*(J_\lambda^{B_2}(A x) - A x))$. -/
theorem splitResolventOp_zero_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (B₁ : H₁ → Set H₁) (B₂ : H₂ → Set H₂) (A : H₁ →L[ℝ] H₂) (lam γ : ℝ) (x : H₁) :
    splitResolventOp (0 : H₁ → H₁) B₁ (0 : H₂ → H₂) B₂ A lam γ x =
      MonotoneOperator.resolvent B₁ lam
        (x + γ • (ContinuousLinearMap.adjoint A)
          (MonotoneOperator.resolvent B₂ lam (A x) - A x)) := by
  simp only [splitResolventOp_apply, MonotoneOperator.forwardBackwardOp_zero_right]

/-- Nonexpansiveness of the pure-resolvent Byrne–Moudafi operator ($g_1 = 0, g_2 = 0$) for any
$\lambda > 0$ and $0 \le \gamma$ with $\gamma \|A^* A\| < 2$. -/
theorem lipschitzWith_one_splitResolventOp_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {B₁ : H₁ → Set H₁} {B₂ : H₂ → Set H₂}
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) {lam γ : ℝ} (hlam : 0 < lam)
    (hγ0 : 0 ≤ γ) (hγ_lt : γ * ‖(ContinuousLinearMap.adjoint A) ∘L A‖ < 2) :
    LipschitzWith 1 (splitResolventOp (0 : H₁ → H₁) B₁ (0 : H₂ → H₂) B₂ A lam γ) := by
  have hadj : ‖(ContinuousLinearMap.adjoint A) ∘L A‖ = ‖A‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  rw [hadj] at hγ_lt
  set c : ℝ := min 1 (2 - γ * ‖A‖ ^ 2)
  have hc_pos : 0 < c := lt_min zero_lt_one (sub_pos.mpr hγ_lt)
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_le_rem : c ≤ 2 - γ * ‖A‖ ^ 2 := min_le_right _ _
  set ν : ℝ := lam / (2 * c)
  have hν_pos : 0 < ν := div_pos hlam (mul_pos zero_lt_two hc_pos)
  have hlam1 : lam ≤ 2 * (lam / 2) := by linarith
  have hlam2 : lam ≤ 2 * ν := by
    rw [show 2 * ν = lam / c by dsimp only [ν]; field_simp [hc_pos.ne']]
    exact (le_div_iff₀ hc_pos).mpr (by nlinarith)
  have hγ_le : γ * ‖A‖ ^ 2 ≤ 2 - lam / (2 * ν) := by
    have hdiv : lam / (2 * ν) = c := by
      dsimp only [ν]
      field_simp [hc_pos.ne', hlam.ne']
    linarith
  exact lipschitzWith_one_splitResolventOp (half_pos hlam) hν_pos
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hB₁ hB₂ A hlam hlam1 hlam2 hγ0 hγ_le

end ResolventAndSMIP

/-! ### Section 2: Definitions, Identity (2.1), and Preliminary Lemmas -/

section SectionTwo

/-- Hilbert-space affine combination identity:
$\|\alpha x + (1 - \alpha) y\|^2 = \alpha \|x\|^2 + (1 - \alpha) \|y\|^2 -
\alpha (1 - \alpha) \|x - y\|^2$ for all $\alpha \in \mathbb{R}$ and $x, y \in \mathcal{H}$. -/
theorem identity_2_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (α : ℝ) (x y : H) :
    ‖α • x + (1 - α) • y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  have h := norm_combo_sq (1 - α) x y
  rw [show 1 - (1 - α) = α by ring] at h
  rw [h]
  ring

/-- Every real inner product space (in particular, every real Hilbert space) satisfies Opial's
property (both in the canonical strict form `NormedSpace.HasOpialShifted ℝ H` and the
non-strict $\le$ form). -/
theorem hilbert_opial_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {x₀ y : H}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)))
    (hy : y ≠ x₀) :
    liminf (fun n ↦ ‖x n - x₀‖) atTop ≤ liminf (fun n ↦ ‖x n - y‖) atTop :=
  (NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hx hy).le

/-- Semicompact mapping (standard bounded-sequence formulation):
a map $T : C \to C$ on a subset $C$ of a metric space $X$ is *semicompact on $C$* if every
bounded sequence $(x_n)$ in $C$ satisfying $\mathrm{dist}(x_n, T(x_n)) \to 0$ admits a
subsequence converging in $C$. -/
@[expose] def IsSemicompactOn {X : Type*} [PseudoMetricSpace X] (C : Set X) (T : X → X) : Prop :=
  ∀ x : ℕ → X, (∀ n, x n ∈ C) → Bornology.IsBounded (Set.range x) →
    Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) →
    ∃ p ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 p)

/-- Definitional equality for `IsSemicompactOn`. -/
theorem isSemicompactOn_def {X : Type*} [PseudoMetricSpace X] (C : Set X) (T : X → X) :
    IsSemicompactOn C T =
      (∀ x : ℕ → X, (∀ n, x n ∈ C) → Bornology.IsBounded (Set.range x) →
        Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) →
        ∃ p ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 p)) :=
  rfl

/-- Characterization of `IsSemicompactOn`. -/
@[simp, grind =]
theorem isSemicompactOn_iff {X : Type*} [PseudoMetricSpace X] {C : Set X} {T : X → X} :
    IsSemicompactOn C T ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ C) → Bornology.IsBounded (Set.range x) →
        Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) →
        ∃ p ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 p) :=
  Iff.rfl

/-- The literal unbounded-sequence semicompactness condition implies `IsSemicompactOn`. -/
theorem isSemicompactOn_of_unbounded {X : Type*} [PseudoMetricSpace X] {C : Set X} {T : X → X}
    (h : ∀ x : ℕ → X, (∀ n, x n ∈ C) →
      Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) →
      ∃ p ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 p)) :
    IsSemicompactOn C T :=
  fun x hx _ hres ↦ h x hx hres

/-- Faster convergence rate: positive sequences $(u_n) \to u^*$ and $(v_n) \to v^*$ (with
$v_n \ne v^*$ eventually) such that $|u_n - u^*| / |v_n - v^*| \to 0$. -/
@[expose] def ConvergesFasterThan (u v : ℕ → ℝ) (uLim vLim : ℝ) : Prop :=
  (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
    Tendsto u atTop (𝓝 uLim) ∧ Tendsto v atTop (𝓝 vLim) ∧
    (∀ᶠ n in atTop, v n ≠ vLim) ∧
    Tendsto (fun n ↦ |u n - uLim| / |v n - vLim|) atTop (𝓝 0)

/-- Definitional equality for `ConvergesFasterThan`. -/
theorem convergesFasterThan_def (u v : ℕ → ℝ) (uLim vLim : ℝ) :
    ConvergesFasterThan u v uLim vLim =
      ((∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
        Tendsto u atTop (𝓝 uLim) ∧ Tendsto v atTop (𝓝 vLim) ∧
        (∀ᶠ n in atTop, v n ≠ vLim) ∧
        Tendsto (fun n ↦ |u n - uLim| / |v n - vLim|) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `ConvergesFasterThan`. -/
@[simp, grind =]
theorem convergesFasterThan_iff {u v : ℕ → ℝ} {uLim vLim : ℝ} :
    ConvergesFasterThan u v uLim vLim ↔
      (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
        Tendsto u atTop (𝓝 uLim) ∧ Tendsto v atTop (𝓝 vLim) ∧
        (∀ᶠ n in atTop, v n ≠ vLim) ∧
        Tendsto (fun n ↦ |u n - uLim| / |v n - vLim|) atTop (𝓝 0) :=
  Iff.rfl

/-- Same rate of convergence: positive sequences $(u_n) \to u^*$ and $(v_n) \to v^*$ (with
$v_n \ne v^*$ eventually) such that $|u_n - u^*| / |v_n - v^*| \to l$ for some $0 < l$. -/
@[expose] def HasSameConvergenceRate (u v : ℕ → ℝ) (uLim vLim : ℝ) : Prop :=
  (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
    Tendsto u atTop (𝓝 uLim) ∧ Tendsto v atTop (𝓝 vLim) ∧
    (∀ᶠ n in atTop, v n ≠ vLim) ∧
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun n ↦ |u n - uLim| / |v n - vLim|) atTop (𝓝 l)

/-- Definitional equality for `HasSameConvergenceRate`. -/
theorem hasSameConvergenceRate_def (u v : ℕ → ℝ) (uLim vLim : ℝ) :
    HasSameConvergenceRate u v uLim vLim =
      ((∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
        Tendsto u atTop (𝓝 uLim) ∧ Tendsto v atTop (𝓝 vLim) ∧
        (∀ᶠ n in atTop, v n ≠ vLim) ∧
        ∃ l : ℝ, 0 < l ∧ Tendsto (fun n ↦ |u n - uLim| / |v n - vLim|) atTop (𝓝 l)) :=
  rfl

/-- Characterization of `HasSameConvergenceRate`. -/
@[simp, grind =]
theorem hasSameConvergenceRate_iff {u v : ℕ → ℝ} {uLim vLim : ℝ} :
    HasSameConvergenceRate u v uLim vLim ↔
      (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
        Tendsto u atTop (𝓝 uLim) ∧ Tendsto v atTop (𝓝 vLim) ∧
        (∀ᶠ n in atTop, v n ≠ vLim) ∧
        ∃ l : ℝ, 0 < l ∧ Tendsto (fun n ↦ |u n - uLim| / |v n - vLim|) atTop (𝓝 l) :=
  Iff.rfl

/-- Condition (B) for two mappings $S, J'$ on $C$ relative to $\Sigma$: there exists a
nondecreasing function $f : [0, \infty) \to [0, \infty)$ with $f(0) = 0$ and $f(r) > 0$ for
$r > 0$ such that $\max\{\|x - S(x)\|, \|x - J'(x)\|\} \ge f(d(x, \Sigma))$ for all
$x \in C$. -/
@[expose] def SatisfiesConditionB {H : Type*} [NormedAddCommGroup H]
    (C Sigma : Set H) (S J' : H → H) : Prop :=
  ∃ f : ℝ → ℝ,
    (∀ r, 0 ≤ r → 0 ≤ f r) ∧
    MonotoneOn f (Set.Ici 0) ∧
    f 0 = 0 ∧
    (∀ r, 0 < r → 0 < f r) ∧
    ∀ x ∈ C, f (Metric.infDist x Sigma) ≤ max ‖x - S x‖ ‖x - J' x‖

/-- Definitional equality for `SatisfiesConditionB`. -/
theorem satisfiesConditionB_def {H : Type*} [NormedAddCommGroup H]
    (C Sigma : Set H) (S J' : H → H) :
    SatisfiesConditionB C Sigma S J' =
      (∃ f : ℝ → ℝ,
        (∀ r, 0 ≤ r → 0 ≤ f r) ∧
        MonotoneOn f (Set.Ici 0) ∧
        f 0 = 0 ∧
        (∀ r, 0 < r → 0 < f r) ∧
        ∀ x ∈ C, f (Metric.infDist x Sigma) ≤ max ‖x - S x‖ ‖x - J' x‖) :=
  rfl

/-- Characterization of `SatisfiesConditionB`. -/
@[simp, grind =]
theorem satisfiesConditionB_iff {H : Type*} [NormedAddCommGroup H]
    {C Sigma : Set H} {S J' : H → H} :
    SatisfiesConditionB C Sigma S J' ↔
      ∃ f : ℝ → ℝ,
        (∀ r, 0 ≤ r → 0 ≤ f r) ∧
        MonotoneOn f (Set.Ici 0) ∧
        f 0 = 0 ∧
        (∀ r, 0 < r → 0 < f r) ∧
        ∀ x ∈ C, f (Metric.infDist x Sigma) ≤ max ‖x - S x‖ ‖x - J' x‖ :=
  Iff.rfl

/-- Counterexample to the literal $\liminf$ norm-limit statement: on $\mathcal{H} = \mathbb{R}$
with $\delta = 1/2$, $\alpha_n = 1/2$, $c = 1$, $x_{2k} = 0, x_{2k+1} = 2$, and
$y_{2k} = 2, y_{2k+1} = 0$, the bounded $\liminf$ hypotheses hold yet
$\liminf_{n\to\infty} \|x_n - y_n\| = 2 \ne 0$. -/
theorem lemma_2_1_counterexample :
    ∃ (δ c : ℝ) (α x y : ℕ → ℝ),
      δ ∈ Set.Ioo 0 1 ∧
      (∀ n, α n ∈ Set.Icc δ (1 - δ)) ∧
      0 ≤ c ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖y n‖) ∧
      liminf (fun n ↦ ‖x n‖) atTop ≤ c ∧
      liminf (fun n ↦ ‖y n‖) atTop ≤ c ∧
      liminf (fun n ↦ ‖α n • x n + (1 - α n) • y n‖) atTop = c ∧
      liminf (fun n ↦ ‖x n - y n‖) atTop ≠ 0 := by
  let x : ℕ → ℝ := fun n ↦ if n % 2 = 0 then 0 else 2
  let y : ℕ → ℝ := fun n ↦ if n % 2 = 0 then 2 else 0
  refine ⟨1 / 2, 1, fun _ ↦ 1 / 2, x, y, ⟨by norm_num, by norm_num⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isBoundedUnder_of ⟨2, fun n ↦ ?_⟩
    dsimp only [x]; split_ifs <;> norm_num
  · refine isBoundedUnder_of ⟨2, fun n ↦ ?_⟩
    dsimp only [y]; split_ifs <;> norm_num
  · have hle : liminf (fun n ↦ ‖x n‖) atTop ≤ 0 := by
      refine liminf_le_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_)
        (isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg _⟩)
      refine ⟨2 * N, by omega, ?_⟩
      simp [x]
    linarith
  · have hle : liminf (fun n ↦ ‖y n‖) atTop ≤ 0 := by
      refine liminf_le_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_)
        (isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg _⟩)
      refine ⟨2 * N + 1, by omega, ?_⟩
      simp [y, Nat.add_mod]
    linarith
  · have hconst : (fun n : ℕ ↦ ‖(1 / 2 : ℝ) • x n + (1 - 1 / 2 : ℝ) • y n‖) = fun _ ↦ 1 := by
      ext n
      dsimp only [x, y]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [h]; norm_num
      · simp [h]
    rw [hconst, liminf_const]
  · have hconst : (fun n : ℕ ↦ ‖x n - y n‖) = fun _ ↦ 2 := by
      ext n
      dsimp only [x, y]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [h]
      · simp [h]
    rw [hconst, liminf_const]
    norm_num

/-- Repaired two-sequence norm-limit lemma in a real inner product space: assuming upper-boundedness
and $\limsup_{n\to\infty}\|x_n\| \le c$, $\limsup_{n\to\infty}\|y_n\| \le c$, together with
$\liminf_{n\to\infty}\|\alpha_n x_n + (1 - \alpha_n) y_n\| = c$ for $\alpha_n \in [\delta, 1 -
\delta]$, yields $\lim_{n\to\infty} \|x_n - y_n\| = 0$. -/
theorem lemma_2_1_repaired {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {δ c : ℝ} {α : ℕ → ℝ} {x y : ℕ → H}
    (hδ : δ ∈ Set.Ioo 0 1) (hα : ∀ n, α n ∈ Set.Icc δ (1 - δ)) (hc : 0 ≤ c)
    (hx_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖))
    (hy_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖y n‖))
    (hx_sup : limsup (fun n ↦ ‖x n‖) atTop ≤ c)
    (hy_sup : limsup (fun n ↦ ‖y n‖) atTop ≤ c)
    (hcomb_inf : liminf (fun n ↦ ‖α n • x n + (1 - α n) • y n‖) atTop = c) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  have hδ_le : δ ≤ 1 - δ := (hα 0).1.trans (hα 0).2
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ.1
  have hα_prod : ∀ n, δ ^ 2 ≤ α n * (1 - α n) := fun n ↦ by
    have h1 : 0 ≤ (α n - δ) * (1 - δ - α n) :=
      mul_nonneg (sub_nonneg.mpr (hα n).1) (sub_nonneg.mpr (hα n).2)
    have h2 : δ ^ 2 ≤ δ * (1 - δ) := by nlinarith [hδ.1]
    nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := δ ^ 2 * ε ^ 2
  have hη : 0 < η := mul_pos hδ2_pos (sq_pos_of_pos hε)
  let r₁ : ℝ := Real.sqrt (c ^ 2 + η / 3)
  have hc_lt_r1 : c < r₁ := by
    have hsq : c ^ 2 < c ^ 2 + η / 3 := by linarith
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc).symm
      _ < Real.sqrt (c ^ 2 + η / 3) := Real.sqrt_lt_sqrt (sq_nonneg c) hsq
  have hx_ev : ∀ᶠ n in atTop, ‖x n‖ < r₁ :=
    eventually_lt_of_limsup_lt (hx_sup.trans_lt hc_lt_r1) hx_bdd
  have hy_ev : ∀ᶠ n in atTop, ‖y n‖ < r₁ :=
    eventually_lt_of_limsup_lt (hy_sup.trans_lt hc_lt_r1) hy_bdd
  have hcomb_ev : ∀ᶠ n in atTop, c ^ 2 - η / 3 < ‖α n • x n + (1 - α n) • y n‖ ^ 2 := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · refine Eventually.of_forall fun n ↦ ?_
      have hnn : 0 ≤ ‖α n • x n + (1 - α n) • y n‖ ^ 2 := sq_nonneg _
      linarith
    · let s₂ : ℝ := max 0 (c ^ 2 - η / 3)
      let r₂ : ℝ := Real.sqrt s₂
      have hs₂_lt : s₂ < c ^ 2 := max_lt (sq_pos_of_pos hc_pos) (by linarith)
      have hr₂_lt : r₂ < c := by
        calc r₂ = Real.sqrt s₂ := rfl
          _ < Real.sqrt (c ^ 2) := Real.sqrt_lt_sqrt (le_max_left 0 _) hs₂_lt
          _ = c := Real.sqrt_sq hc_pos.le
      have hbdd_comb : IsBoundedUnder (· ≥ ·) atTop
          (fun n ↦ ‖α n • x n + (1 - α n) • y n‖) :=
        isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
      have hev := eventually_lt_of_lt_liminf (hcomb_inf.symm ▸ hr₂_lt) hbdd_comb
      filter_upwards [hev] with n hn
      have hsq : r₂ ^ 2 < ‖α n • x n + (1 - α n) • y n‖ ^ 2 := by
        nlinarith [Real.sqrt_nonneg s₂]
      rw [Real.sq_sqrt (le_max_left 0 _)] at hsq
      exact lt_of_le_of_lt (le_max_right 0 _) hsq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_ev.and (hy_ev.and hcomb_ev))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hx_n, hy_n, hc_n⟩ := hN n hn
  have hα0 : 0 ≤ α n := hδ.1.le.trans (hα n).1
  have h1α0 : 0 ≤ 1 - α n := by linarith [hδ.1, (hα n).2]
  have hid := identity_2_1 (α n) (x n) (y n)
  have hx_sq : ‖x n‖ ^ 2 < c ^ 2 + η / 3 := by
    have h := pow_lt_pow_left₀ hx_n (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h
  have hy_sq : ‖y n‖ ^ 2 < c ^ 2 + η / 3 := by
    have h := pow_lt_pow_left₀ hy_n (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h
  have hweighted : α n * ‖x n‖ ^ 2 + (1 - α n) * ‖y n‖ ^ 2 ≤ c ^ 2 + η / 3 := by
    have h1 : α n * ‖x n‖ ^ 2 ≤ α n * (c ^ 2 + η / 3) := mul_le_mul_of_nonneg_left hx_sq.le hα0
    have h2 : (1 - α n) * ‖y n‖ ^ 2 ≤ (1 - α n) * (c ^ 2 + η / 3) :=
      mul_le_mul_of_nonneg_left hy_sq.le h1α0
    linarith
  have hdiff_sq : α n * (1 - α n) * ‖x n - y n‖ ^ 2 < η := by linarith
  have hprod_sq : δ ^ 2 * ‖x n - y n‖ ^ 2 < δ ^ 2 * ε ^ 2 := by
    have hle : δ ^ 2 * ‖x n - y n‖ ^ 2 ≤ α n * (1 - α n) * ‖x n - y n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hα_prod n) (sq_nonneg _)
    exact hle.trans_lt hdiff_sq
  have hnorm_sq : ‖x n - y n‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hprod_sq hδ2_pos.le
  have hnorm_lt : ‖x n - y n‖ < ε := by
    by_contra! hge
    have : ε ^ 2 ≤ ‖x n - y n‖ ^ 2 := pow_le_pow_left₀ hε.le hge 2
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hnorm_lt

/-- Uniqueness of weak subsequence limits in a real inner product space: if $\lim \|x_n - p\|$
and $\lim \|x_n - q\|$ exist and two subsequences of $(x_n)$ converge weakly to $p$ and $q$
respectively, then $p = q$. -/
theorem lemma_2_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {p q : H}
    (hp_lim : ∃ l₁ : ℝ, Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 l₁))
    (hq_lim : ∃ l₂ : ℝ, Tendsto (fun n ↦ ‖x n - q‖) atTop (𝓝 l₂))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hp_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H p)))
    (hq_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H q))) :
    p = q := by
  refine Optimization.eq_of_mem_weakSeqClusterSet_of_forall_tendsto_norm_sub
    (C := ({p, q} : Set H)) (x := x) ?_ (Set.mem_insert p {q})
    (Set.mem_insert_of_mem p rfl) ⟨φ, hφ, hp_weak⟩ ⟨ψ, hψ, hq_weak⟩
  rintro z (rfl | rfl)
  · exact hp_lim
  · exact hq_lim

/-- Uniqueness of strong subsequence limits in a real inner product space when
$\lim \|x_n - p\|$ and $\lim \|x_n - q\|$ exist. -/
theorem lemma_2_2_strong {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {p q : H}
    (hp_lim : ∃ l₁ : ℝ, Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 l₁))
    (hq_lim : ∃ l₂ : ℝ, Tendsto (fun n ↦ ‖x n - q‖) atTop (𝓝 l₂))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hp_str : Tendsto (x ∘ φ) atTop (𝓝 p)) (hq_str : Tendsto (x ∘ ψ) atTop (𝓝 q)) :
    p = q :=
  lemma_2_2 hp_lim hq_lim hφ hψ
    ((toWeakSpaceCLM ℝ H).continuous.tendsto p |>.comp hp_str)
    ((toWeakSpaceCLM ℝ H).continuous.tendsto q |>.comp hq_str)

/-- Alvarez–Attouch inertial convergence lemma: for sequences $\psi_n, \delta_n, \alpha_n \ge 0$
with $\psi_{n+1} \le \psi_n + \alpha_n (\psi_n - \psi_{n-1}) + \delta_n$ ($n \ge 1$),
$\sum_{n=1}^\infty \delta_n < \infty$, and $0 \le \alpha_n \le a < 1$, one has
$\sum_{n \ge 1} [\psi_n - \psi_{n-1}]_+ < \infty$ and $\lim_{n\to\infty} \psi_n = \psi^*$
for some $\psi^* \ge 0$. -/
theorem lemma_2_3 {ψ δ α : ℕ → ℝ}
    (hψ : ∀ n, 0 ≤ ψ n) (hδ : ∀ n, 0 ≤ δ n) (hδ_sum : Summable δ)
    {a : ℝ} (ha_lt : a < 1) (hα : ∀ n ≥ 1, 0 ≤ α n ∧ α n ≤ a)
    (hrec : ∀ n ≥ 1, ψ (n + 1) ≤ ψ n + α n * (ψ n - ψ (n - 1)) + δ n) :
    Summable (fun n ↦ max (ψ (n + 1) - ψ n) 0) ∧
      ∃ l ≥ 0, Tendsto ψ atTop (𝓝 l) := by
  have ha0 : 0 ≤ a := (hα 1 le_rfl).1.trans (hα 1 le_rfl).2
  let p : ℕ → ℝ := fun n ↦ max (ψ (n + 1) - ψ n) 0
  have hp_nn : ∀ n, 0 ≤ p n := fun n ↦ le_max_right _ _
  have hp_step : ∀ n ≥ 1, p n ≤ a * p (n - 1) + δ n := fun n hn ↦ by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, p]
      refine max_le ?_ (add_nonneg (mul_nonneg ha0 (le_max_right _ _)) (hδ (m + 1)))
      have hrec_n := hrec (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrec_n
      have h1 : ψ (m + 1) - ψ m ≤ max (ψ (m + 1) - ψ m) 0 := le_max_left _ _
      have h2 : α (m + 1) * (ψ (m + 1) - ψ m) ≤ α (m + 1) * max (ψ (m + 1) - ψ m) 0 :=
        mul_le_mul_of_nonneg_left h1 (hα (m + 1) (by omega)).1
      have h3 : α (m + 1) * max (ψ (m + 1) - ψ m) 0 ≤ a * max (ψ (m + 1) - ψ m) 0 :=
        mul_le_mul_of_nonneg_right (hα (m + 1) (by omega)).2 (le_max_right _ _)
      linarith
  have hp_sum_bound : ∀ N : ℕ, ∑ k ∈ Finset.range N, p (k + 1) ≤
      (a * p 0 + ∑' k, δ k) / (1 - a) := fun N ↦ by
    have hsum_le : ∑ k ∈ Finset.range N, p (k + 1) ≤
        a * ∑ k ∈ Finset.range N, p k + ∑ k ∈ Finset.range N, δ (k + 1) := by
      calc ∑ k ∈ Finset.range N, p (k + 1)
          ≤ ∑ k ∈ Finset.range N, (a * p k + δ (k + 1)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            simpa only [Nat.add_sub_cancel] using hp_step (k + 1) (by omega)
        _ = a * ∑ k ∈ Finset.range N, p k + ∑ k ∈ Finset.range N, δ (k + 1) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range N, p k ≤ p 0 + ∑ k ∈ Finset.range N, p (k + 1) := by
      cases N with
      | zero => simp [hp_nn 0]
      | succ M =>
        rw [Finset.sum_range_succ' p M, Finset.sum_range_succ (fun k ↦ p (k + 1)) M]
        linarith [hp_nn (M + 1)]
    have hδ_le : ∑ k ∈ Finset.range N, δ (k + 1) ≤ ∑' k, δ k := by
      have h1 : ∑ k ∈ Finset.range N, δ (k + 1) ≤ ∑ k ∈ Finset.range (N + 1), δ k := by
        rw [Finset.sum_range_succ' δ N]
        linarith [hδ 0]
      exact h1.trans (hδ_sum.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ hδ k)
    have hmul : (1 - a) * ∑ k ∈ Finset.range N, p (k + 1) ≤ a * p 0 + ∑' k, δ k := by
      nlinarith
    exact (le_div_iff₀ (sub_pos.mpr ha_lt)).mpr (by linarith)
  have hp_shift_sum : Summable (fun k ↦ p (k + 1)) :=
    summable_of_sum_range_le (fun k ↦ hp_nn (k + 1)) hp_sum_bound
  have hp_sum : Summable p := (summable_nat_add_iff 1).mp hp_shift_sum
  refine ⟨hp_sum, ?_⟩
  let t : ℕ → ℝ := fun n ↦ ψ n - ∑ k ∈ Finset.range n, p k
  have ht_anti : Antitone t := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [t]
    rw [Finset.sum_range_succ]
    have hp_ge : ψ (n + 1) - ψ n ≤ p n := le_max_left _ _
    linarith
  have ht_bdd : BddBelow (Set.range t) := by
    refine ⟨-(∑' k, p k), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [t]
    linarith [hψ n, hp_sum.sum_le_tsum (Finset.range n) fun k _ ↦ hp_nn k]
  have ht_lim : Tendsto t atTop (𝓝 (⨅ n, t n)) := tendsto_atTop_ciInf ht_anti ht_bdd
  have hsum_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, p k) atTop (𝓝 (∑' k, p k)) :=
    hp_sum.hasSum.tendsto_sum_nat
  have hψ_lim : Tendsto ψ atTop (𝓝 ((⨅ n, t n) + ∑' k, p k)) := by
    have heq : ψ = fun n ↦ t n + ∑ k ∈ Finset.range n, p k := by
      ext n; dsimp only [t]; ring
    rw [heq]
    exact ht_lim.add hsum_lim
  exact ⟨(⨅ n, t n) + ∑' k, p k, ge_of_tendsto' hψ_lim hψ, hψ_lim⟩

/-- Opial's weak convergence lemma: if $C \subseteq \mathcal{H}$ is nonempty,
$\lim_{n\to\infty} \|x_n - z\|$ exists for every $z \in C$, and every weak sequential cluster
point of $(x_n)$ belongs to $C$, then $(x_n)$ converges weakly to a unique point in $C$. -/
theorem lemma_2_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hC : C.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hsub : Optimization.weakSeqClusterSet x ⊆ C) :
    ∃! xStar : H, xStar ∈ C ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hC hlim hsub

/-- Browder's demiclosedness principle on a closed convex subset: if $C \subseteq \mathcal{H}$
is nonempty closed convex, $S : C \to \mathcal{H}$ is nonexpansive, $(x_n)$ in $C$ converges
weakly to $x \in \mathcal{H}$, and $S(x_n) - x_n \to 0$ strongly, then $x \in C$ and
$S(x) = x$. -/
theorem lemma_2_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {S : ↥C → H} (hS : LipschitzWith 1 S)
    {x : ℕ → ↥C} {p : H}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n : H)) atTop (𝓝 (toWeakSpace ℝ H p)))
    (hres : Tendsto (fun n ↦ S (x n) - (x n : H)) atTop (𝓝 0)) :
    ∃ hp : p ∈ C, S ⟨p, hp⟩ = p :=
  PaperLib.StronglyNonexpansive.lipschitzWith_one_isWeaklyRegularOn hne hcl hconv hS x p hx hres

end SectionTwo

end Papers.arxiv_2110_03910
