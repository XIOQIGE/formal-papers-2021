module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.Defs
public import Mathlib.Analysis.Convex.Function

/-!
# Infinite-Dimensional Positivity Optimization and Truncated Minimizers

Analysis of the infinite-dimensional regularized impulse response identification problem and its
finite-horizon constraint relaxations on the augmented reproducing kernel Hilbert space
$\mathcal{V}_{\mathbb{k}} = \mathbb{R} \times H$ for M. Khosravi and R. S. Smith,
*Regularized Identification with Internal Positivity Side-Information*, `arXiv:2111.00407v1`,
proved under standard Lean axioms.

## Main declarations

- **Baseline feasibility, nonnegativity, and monotonicity**: `zero_mem_finiteRankSubspaceSet`,
  `augPair_zero_mem_allPositivitySet`, `J_F_augPair_zero`, `J_inf_augPair_zero`,
  `J_trunc_augPair_zero`, `zero_le_J_trunc`, `zero_le_J_inf`, `zero_le_J_F`,
  `J_trunc_mono_horizon`, `J_trunc_le_J_inf`, `J_inf_le_J_F`, `isMinOn_J_F_of_isMinOn_J_inf`.
- **Half-space reproducing identity and closed convex geometry**: `halfSpace_eval_eq_inner`,
  `isClosed_halfSpacePositivitySet`, `convex_halfSpacePositivitySet`,
  `isClosed_stepPositivitySet`, `convex_stepPositivitySet`, `isClosed_allPositivitySet`,
  `convex_allPositivitySet`, `isClosed_truncPositivitySet`, `convex_truncPositivitySet`.
- **Quadratic-linear inner-product structure and coercivity**: `inner_representerPsi`,
  `quadFormQ`, `linFormL`, `exists_coercive_quadFormQ`,
  `regObjective_eq_quadFormQ_sub_two_linFormL`, `regObjective_midpoint_quadFormQ`,
  `strictConvexOn_regObjective`, `existsUnique_minimizer_on_closed_convex`.
- **Infinite and truncated optimizer existence and uniqueness**: `thm_J_sol`, `optSolInf`,
  `thm_Jm_sol`, `optSolTrunc`, `isMinOn_J_trunc_univ_iff`.

## Source correspondence

Anchored to `sec_005_TowardsFiniteDim.tex` (`arXiv:2111.00407v1`,
lines 1--264):
- Zero-residual and monotonicity properties (`sec_005_TowardsFiniteDim.tex`, lines 42, 69, 164,
  280, 351): `J_F_augPair_zero`, `J_inf_augPair_zero`, `J_trunc_augPair_zero`,
  `J_trunc_mono_horizon`, `J_trunc_le_J_inf`, `J_inf_le_J_F`.
- Theorem `\label{thm:J_sol}` and proof (`\label{eqn:J_P}`, `\label{eqn:phi_i}`,
  `\label{eqn:Lu_ti_inner_phi_i}`): `halfSpace_eval_eq_inner`, `inner_representerPsi`,
  `quadFormQ`, `linFormL`, `existsUnique_minimizer_on_closed_convex`, `thm_J_sol`, `optSolInf`.
- Theorem `\label{thm:Jm_sol}` (`\label{eqn:Jm}`, `\label{eqn:min_Jm_h}`,
  `\label{eqn:min_Jm_constraint}`): `isMinOn_J_trunc_univ_iff`, `thm_Jm_sol`, `optSolTrunc`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators InnerProductSpace

/-! ### 1. Baseline Feasibility, Nonnegativity, and Horizon Monotonicity -/

/-- The zero RKHS element has finite Hankel rank. -/
theorem zero_mem_finiteRankSubspaceSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] : (0 : H) ∈ finiteRankSubspaceSet H := by
  rw [mem_finiteRankSubspaceSet_iff, RKHS.coe_zero, PositiveSystem.hasFiniteHankelRank_iff_bddAbove]
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨p, q⟩, rfl⟩
  change (PositiveSystem.truncHankelMatrix (0 : ℕ → ℝ) (p + 1) (q + 1)).rank ≤ 0
  have hzero : PositiveSystem.truncHankelMatrix (0 : ℕ → ℝ) (p + 1) (q + 1) = 0 := by
    ext i j; simp [PositiveSystem.truncHankelMatrix_apply]
  rw [hzero, Matrix.rank_zero]

/-- Any zero-residual pair $(a, 0)$ with $\rho \ge 0$ and $a \ge 0$ lies in the step-$s$ half-space
positivity set. -/
theorem augPair_zero_mem_halfSpacePositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (s : ℕ) :
    augPair (H := H) a 0 ∈ halfSpacePositivitySet ρ s := by
  rw [mem_halfSpacePositivitySet_iff, augSnd_augPair, augFst_augPair, RKHS.coe_zero,
    Pi.zero_apply, zero_add]
  exact mul_nonneg ha (pow_nonneg hρ s)

/-- Any zero-residual pair $(a, 0)$ with $\rho \ge 0$, $a \ge 0$, and $a \ge a_{\min}$ satisfies the
step-$s$ positivity and lower-bound constraint. -/
theorem augPair_zero_mem_stepPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] {ρ a_min a : ℝ} (hρ : 0 ≤ ρ) (ha0 : 0 ≤ a)
    (ha : a_min ≤ a) (s : ℕ) : augPair (H := H) a 0 ∈ stepPositivitySet ρ a_min s := by
  rw [mem_stepPositivitySet_iff]
  refine ⟨mem_halfSpacePositivitySet_iff.mp
    (augPair_zero_mem_halfSpacePositivitySet (H := H) hρ ha0 s), ?_⟩
  rwa [augFst_augPair]

/-- Any zero-residual pair $(a, 0)$ with $\rho \ge 0$ and $0 \le a_{\min} \le a$ belongs to the
infinite-horizon positivity set. -/
theorem augPair_zero_mem_allPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] {ρ a_min a : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (ha : a_min ≤ a) : augPair (H := H) a 0 ∈ allPositivitySet ρ a_min := by
  rw [mem_allPositivitySet_iff]
  refine ⟨fun s ↦ mem_halfSpacePositivitySet_iff.mp
    (augPair_zero_mem_halfSpacePositivitySet (H := H) hρ (le_trans ha_min ha) s), ?_⟩
  rwa [augFst_augPair]

/-- Any zero-residual pair $(a, 0)$ with $\rho \ge 0$ and $0 \le a_{\min} \le a$ belongs to the
horizon-$m$ truncated positivity set. -/
theorem augPair_zero_mem_truncPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] {ρ a_min a : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (ha : a_min ≤ a) (m : ℕ) : augPair (H := H) a 0 ∈ truncPositivitySet ρ a_min m := by
  rw [mem_truncPositivitySet_iff]
  refine ⟨fun s _ ↦ mem_halfSpacePositivitySet_iff.mp
    (augPair_zero_mem_halfSpacePositivitySet (H := H) hρ (le_trans ha_min ha) s), ?_⟩
  rwa [augFst_augPair]

/-- At zero residual $h = 0$, the empirical loss reduces to the dominant-mode least-squares
error. -/
theorem empiricalLoss_zero_eq {n_D : ℕ} (D : IdentificationData n_D) (ρ a : ℝ) :
    empiricalLoss D ρ a 0 =
      ∑ i : Fin n_D,
        (D.y i - a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ)) ^ 2 := by
  rw [empiricalLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : PositiveSystem.causalReadoutSeq D.u (D.t i) 0 = 0 := by
    simp [PositiveSystem.causalReadoutSeq_def]
  rw [hzero, sub_zero]

/-- At zero residual $h = 0 \in H$, the regularized objective equals `empiricalLoss D ρ a 0`. -/
theorem regObjective_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam a : ℝ) :
    regObjective D ρ lam a (0 : H) = empiricalLoss D ρ a 0 := by
  rw [regObjective_apply, RKHS.coe_zero, norm_zero]; ring

/-- Exact finite-Hankel-rank objective value at $(a, 0)$ for $a \ge a_{\min} \ge 0$ and
$\rho \ge 0$. -/
theorem J_F_augPair_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min : ℝ} (lam : ℝ) {a : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (ha : a_min ≤ a) :
    J_F D ρ a_min lam (augPair (H := H) a 0) = (empiricalLoss D ρ a 0 : WithTop ℝ) := by
  have hpos := augPair_zero_mem_allPositivitySet (H := H) hρ ha_min ha
  have hfhr : augSnd (augPair (H := H) a 0) ∈ finiteRankSubspaceSet H := by
    rw [augSnd_augPair]; exact zero_mem_finiteRankSubspaceSet
  rw [J_F_def, indicatorWithTop_of_mem hpos, indicatorWithTop_of_mem hfhr, augFst_augPair,
    augSnd_augPair, regObjective_zero, add_zero, add_zero]

/-- Finiteness of `J_F` at $(a, 0)$ for $a \ge a_{\min} \ge 0$ and $\rho \ge 0$. -/
theorem J_F_augPair_zero_lt_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min : ℝ} (lam : ℝ) {a : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (ha : a_min ≤ a) :
    J_F D ρ a_min lam (augPair (H := H) a 0) < ⊤ := by
  rw [J_F_augPair_zero D lam hρ ha_min ha]; exact WithTop.coe_lt_top _

/-- Relaxed infinite-horizon objective value at $(a, 0)$ for $a \ge a_{\min} \ge 0$ and
$\rho \ge 0$. -/
theorem J_inf_augPair_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min : ℝ} (lam : ℝ) {a : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (ha : a_min ≤ a) :
    J_inf D ρ a_min lam (augPair (H := H) a 0) = (empiricalLoss D ρ a 0 : WithTop ℝ) := by
  have hpos := augPair_zero_mem_allPositivitySet (H := H) hρ ha_min ha
  rw [J_inf_def, indicatorWithTop_of_mem hpos, augFst_augPair, augSnd_augPair, regObjective_zero,
    add_zero]

/-- Finiteness of `J_inf` at $(a, 0)$ for $a \ge a_{\min} \ge 0$ and $\rho \ge 0$. -/
theorem J_inf_augPair_zero_lt_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min : ℝ} (lam : ℝ) {a : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (ha : a_min ≤ a) :
    J_inf D ρ a_min lam (augPair (H := H) a 0) < ⊤ := by
  rw [J_inf_augPair_zero D lam hρ ha_min ha]; exact WithTop.coe_lt_top _

/-- Truncated finite-horizon objective value at $(a, 0)$ for $a \ge a_{\min} \ge 0$ and
$\rho \ge 0$. -/
theorem J_trunc_augPair_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min : ℝ} (lam : ℝ) (m : ℕ) {a : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (ha : a_min ≤ a) :
    J_trunc D ρ a_min lam m (augPair (H := H) a 0) = (empiricalLoss D ρ a 0 : WithTop ℝ) := by
  have hpos := augPair_zero_mem_truncPositivitySet (H := H) hρ ha_min ha m
  rw [J_trunc_def, indicatorWithTop_of_mem hpos, augFst_augPair, augSnd_augPair, regObjective_zero,
    add_zero]

/-- Finiteness of `J_trunc` at $(a, 0)$ for $a \ge a_{\min} \ge 0$ and $\rho \ge 0$. -/
theorem J_trunc_augPair_zero_lt_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min : ℝ} (lam : ℝ) (m : ℕ) {a : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (ha : a_min ≤ a) :
    J_trunc D ρ a_min lam m (augPair (H := H) a 0) < ⊤ := by
  rw [J_trunc_augPair_zero D lam m hρ ha_min ha]; exact WithTop.coe_lt_top _

/-- Nonnegativity of `regObjective` for nonnegative regularization weight $\lambda \ge 0$. -/
theorem regObjective_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (a : ℝ) (h : H) : 0 ≤ regObjective D ρ lam a h := by
  rw [regObjective_apply]
  exact add_nonneg (empiricalLoss_nonneg D ρ a h) (mul_nonneg hlam (sq_nonneg ‖h‖))

/-- Nonnegativity of the truncated objective `J_trunc` for $\lambda \ge 0$. -/
theorem zero_le_J_trunc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (m : ℕ) (v : AugmentedRKHS H) : (0 : WithTop ℝ) ≤ J_trunc D ρ a_min lam m v := by
  rw [J_trunc_def]
  exact add_nonneg
    (WithTop.coe_le_coe.mpr (regObjective_nonneg D ρ hlam (augFst v) (augSnd v)))
    (indicatorWithTop_nonneg _ _)

/-- Nonnegativity of the infinite-horizon objective `J_inf` for $\lambda \ge 0$. -/
theorem zero_le_J_inf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : AugmentedRKHS H) : (0 : WithTop ℝ) ≤ J_inf D ρ a_min lam v := by
  rw [J_inf_def]
  exact add_nonneg
    (WithTop.coe_le_coe.mpr (regObjective_nonneg D ρ hlam (augFst v) (augSnd v)))
    (indicatorWithTop_nonneg _ _)

/-- Nonnegativity of the finite-Hankel-rank objective `J_F` for $\lambda \ge 0$. -/
theorem zero_le_J_F {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : AugmentedRKHS H) : (0 : WithTop ℝ) ≤ J_F D ρ a_min lam v := by
  rw [J_F_eq_J_inf_add_indicator]
  exact add_nonneg (zero_le_J_inf D ρ a_min hlam v) (indicatorWithTop_nonneg _ _)

/-- Inclusion of the full infinite-horizon positivity set in every finite-horizon positivity set. -/
theorem allPositivitySet_subset_truncPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (m : ℕ) :
    allPositivitySet (H := H) ρ a_min ⊆ truncPositivitySet ρ a_min m := by
  intro v hv
  rw [mem_allPositivitySet_iff] at hv
  rw [mem_truncPositivitySet_iff]
  exact ⟨fun s _ ↦ hv.1 s, hv.2⟩

/-- Antitonicity of `truncPositivitySet` with respect to the constraint horizon $m$. -/
theorem truncPositivitySet_anti {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) {m m_bar : ℕ} (hmm : m ≤ m_bar) :
    truncPositivitySet (H := H) ρ a_min m_bar ⊆ truncPositivitySet ρ a_min m := by
  intro v hv
  rw [mem_truncPositivitySet_iff] at hv ⊢
  exact ⟨fun s hs ↦ hv.1 s (le_trans hs hmm), hv.2⟩

private lemma indicatorWithTop_anti {X : Type*} {C₁ C₂ : Set X} (hsub : C₁ ⊆ C₂) (x : X) :
    indicatorWithTop C₂ x ≤ indicatorWithTop C₁ x := by
  by_cases hx₁ : x ∈ C₁ <;> simp [hx₁, show x ∈ C₁ → x ∈ C₂ from @hsub x]

/-- Pointwise monotonicity $\mathcal{J}_m(v) \le \mathcal{J}_{\bar{m}}(v)$ for $m \le \bar{m}$. -/
theorem J_trunc_mono_horizon {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) {m m_bar : ℕ}
    (hmm : m ≤ m_bar) (v : AugmentedRKHS H) :
    J_trunc D ρ a_min lam m v ≤ J_trunc D ρ a_min lam m_bar v := by
  rw [J_trunc_def, J_trunc_def]
  exact add_le_add_right (indicatorWithTop_anti (truncPositivitySet_anti ρ a_min hmm) v) _

/-- Pointwise bound $\mathcal{J}_m(v) \le \mathcal{J}(v)$ between truncated and infinite-horizon
objectives. -/
theorem J_trunc_le_J_inf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) (m : ℕ)
    (v : AugmentedRKHS H) : J_trunc D ρ a_min lam m v ≤ J_inf D ρ a_min lam v := by
  rw [J_trunc_def, J_inf_def]
  exact add_le_add_right
    (indicatorWithTop_anti (allPositivitySet_subset_truncPositivitySet ρ a_min m) v) _

/-- Pointwise bound $\mathcal{J}(v) \le \mathcal{J}_{\mathscr{F}}(v)$ between the relaxed and
finite-Hankel-rank objectives. -/
theorem J_inf_le_J_F {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ)
    (v : AugmentedRKHS H) : J_inf D ρ a_min lam v ≤ J_F D ρ a_min lam v := by
  rw [J_F_eq_J_inf_add_indicator]
  exact le_add_of_nonneg_right (indicatorWithTop_nonneg _ _)

/-- Any global minimizer of `J_inf` whose RKHS residual component has finite Hankel rank is also a
global minimizer of `J_F`. -/
theorem isMinOn_J_F_of_isMinOn_J_inf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) {v : AugmentedRKHS H}
    (hmin : IsMinOn (J_inf D ρ a_min lam) Set.univ v)
    (hfhr : augSnd v ∈ finiteRankSubspaceSet H) :
    IsMinOn (J_F D ρ a_min lam) Set.univ v := by
  rw [isMinOn_iff] at hmin ⊢
  intro w hw
  rw [J_F_eq_J_inf_add_indicator, indicatorWithTop_of_mem hfhr, add_zero]
  exact le_trans (hmin w hw) (J_inf_le_J_F D ρ a_min lam w)

/-! ### 2. Half-Space Reproducing Identity and Closed Convex Geometry -/

/-- Reproducing inner-product identity $h_s + a \rho^s = \langle (a, h), (\rho^s, \mathbb{k}_s)
\rangle_{\mathcal{V}_{\mathbb{k}}}$ on the augmented Hilbert space. -/
theorem halfSpace_eval_eq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (s : ℕ) (v : AugmentedRKHS H) :
    augSnd v s + augFst v * ρ ^ s = ⟪v, augPair (ρ ^ s) (RKHS.seqKerFun H s)⟫_ℝ := by
  rw [inner_augmentedRKHS, augFst_augPair, augSnd_augPair, RKHS.inner_seqKerFun, add_comm]

/-- Decomposition $\mathscr{R} = \bigl(\bigcap_{s=0}^\infty \mathcal{Q}_s\bigr) \cap
([a_{\min}, \infty) \times H)$. -/
theorem allPositivitySet_eq_iInter_halfSpace_inter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) :
    allPositivitySet (H := H) ρ a_min =
      (⋂ s : ℕ, halfSpacePositivitySet ρ s) ∩ {v : AugmentedRKHS H | a_min ≤ augFst v} := by
  ext v; simp [mem_allPositivitySet_iff, mem_halfSpacePositivitySet_iff]

private lemma continuous_augFst {H : Type*} [SeminormedAddCommGroup H] :
    Continuous (augFst (H := H)) := by
  rw [show (augFst (H := H)) = fun v : AugmentedRKHS H ↦ (WithLp.ofLp v).1 from funext augFst_def]
  exact continuous_fst.comp (WithLp.prod_continuous_ofLp (p := 2) (α := ℝ) (β := H))

private lemma continuous_augSnd {H : Type*} [SeminormedAddCommGroup H] :
    Continuous (augSnd (H := H)) := by
  rw [show (augSnd (H := H)) = fun v : AugmentedRKHS H ↦ (WithLp.ofLp v).2 from funext augSnd_def]
  exact continuous_snd.comp (WithLp.prod_continuous_ofLp (p := 2) (α := ℝ) (β := H))

private lemma continuous_halfSpaceEval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (s : ℕ) :
    Continuous (fun v : AugmentedRKHS H ↦ augSnd v s + augFst v * ρ ^ s) := by
  have heq : (fun v : AugmentedRKHS H ↦ augSnd v s + augFst v * ρ ^ s) =
      fun v : AugmentedRKHS H ↦ RKHS.eval H s (augSnd v) + augFst v * ρ ^ s := by
    ext v; rw [RKHS.eval_apply]
  rw [heq]
  exact ((RKHS.eval H s).continuous.comp continuous_augSnd).add
    (continuous_augFst.mul continuous_const)

/-- Closedness of the half-space positivity constraint set $\mathcal{Q}_s$. -/
theorem isClosed_halfSpacePositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (s : ℕ) :
    IsClosed (halfSpacePositivitySet (H := H) ρ s) := by
  rw [halfSpacePositivitySet_def]
  exact isClosed_le continuous_const (continuous_halfSpaceEval ρ s)

/-- Convexity of the half-space positivity constraint set $\mathcal{Q}_s$. -/
theorem convex_halfSpacePositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (s : ℕ) :
    Convex ℝ (halfSpacePositivitySet (H := H) ρ s) := by
  intro u hu w hw a b ha hb _
  rw [mem_halfSpacePositivitySet_iff] at hu hw ⊢
  rw [augSnd_add, augSnd_smul, augSnd_smul, RKHS.coe_add, RKHS.coe_smul, RKHS.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, augFst_add,
    augFst_smul, augFst_smul]
  have hlin : (a * augSnd u s + b * augSnd w s) + (a * augFst u + b * augFst w) * ρ ^ s =
      a * (augSnd u s + augFst u * ρ ^ s) + b * (augSnd w s + augFst w * ρ ^ s) := by ring
  rw [hlin]
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hw)

private lemma stepPositivitySet_eq_inter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (s : ℕ) :
    stepPositivitySet (H := H) ρ a_min s =
      halfSpacePositivitySet ρ s ∩ {v : AugmentedRKHS H | a_min ≤ augFst v} := by
  ext v; simp [mem_stepPositivitySet_iff, mem_halfSpacePositivitySet_iff]

/-- Closedness of the single-step positivity constraint set $\mathscr{R}_s$. -/
theorem isClosed_stepPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (s : ℕ) :
    IsClosed (stepPositivitySet (H := H) ρ a_min s) := by
  rw [stepPositivitySet_eq_inter]
  exact (isClosed_halfSpacePositivitySet ρ s).inter (isClosed_le continuous_const continuous_augFst)

/-- Convexity of the single-step positivity constraint set $\mathscr{R}_s$. -/
theorem convex_stepPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (s : ℕ) :
    Convex ℝ (stepPositivitySet (H := H) ρ a_min s) := by
  rw [stepPositivitySet_eq_inter]
  refine (convex_halfSpacePositivitySet ρ s).inter ?_
  intro u hu w hw a b ha hb hab
  change a_min ≤ augFst u at hu
  change a_min ≤ augFst w at hw
  change a_min ≤ augFst (a • u + b • w)
  rw [augFst_add, augFst_smul, augFst_smul]
  calc
    a_min = a * a_min + b * a_min := by rw [← add_mul, hab, one_mul]
    _ ≤ a * augFst u + b * augFst w :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hw hb)

/-- Closedness of the full infinite-horizon positivity constraint set $\mathscr{R}$. -/
theorem isClosed_allPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) :
    IsClosed (allPositivitySet (H := H) ρ a_min) := by
  rw [allPositivitySet_def]; exact isClosed_iInter fun s ↦ isClosed_stepPositivitySet ρ a_min s

/-- Convexity of the full infinite-horizon positivity constraint set $\mathscr{R}$. -/
theorem convex_allPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) :
    Convex ℝ (allPositivitySet (H := H) ρ a_min) := by
  rw [allPositivitySet_def]; exact convex_iInter fun s ↦ convex_stepPositivitySet ρ a_min s

/-- Closedness of the horizon-$m$ truncated positivity constraint set $\mathscr{P}^{(m)}$. -/
theorem isClosed_truncPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (m : ℕ) :
    IsClosed (truncPositivitySet (H := H) ρ a_min m) := by
  rw [truncPositivitySet_def]
  exact isClosed_biInter fun s _ ↦ isClosed_stepPositivitySet ρ a_min s

/-- Convexity of the horizon-$m$ truncated positivity constraint set $\mathscr{P}^{(m)}$. -/
theorem convex_truncPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (m : ℕ) :
    Convex ℝ (truncPositivitySet (H := H) ρ a_min m) := by
  rw [truncPositivitySet_def]
  exact convex_iInter fun s ↦ convex_iInter fun _ ↦ convex_stepPositivitySet ρ a_min s

/-! ### 3. Inner-Product Reformulation, Coercivity, and Closed-Convex Minimizers -/

/-- Under `VanishesBefore D.u t_min`, the augmented inner product with `representerPsi` reproduces
the total predicted output $a L_{t_i}^u(f_\rho) + L_{t_i}^u(h)$. -/
theorem inner_representerPsi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) (v : AugmentedRKHS H) (i : Fin n_D) :
    ⟪v, representerPsi H D ρ t_min i⟫_ℝ =
      augFst v * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) +
        PositiveSystem.causalReadoutSeq D.u (D.t i) ⇑(augSnd v) := by
  rw [representerPsi_def, inner_augmentedRKHS, augFst_augPair, augSnd_augPair,
    inner_representerPhi D hu]

/-- Inner-product representation of `empiricalLoss` under `VanishesBefore D.u t_min`. -/
theorem empiricalLoss_eq_sum_inner_representerPsi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (ρ : ℝ) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (v : AugmentedRKHS H) :
    empiricalLoss D ρ (augFst v) ⇑(augSnd v) =
      ∑ i : Fin n_D, (D.y i - ⟪v, representerPsi H D ρ t_min i⟫_ℝ) ^ 2 := by
  rw [empiricalLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_representerPsi D ρ hu v i]; ring

/-- Symmetric bilinear operator $Q(v_1, v_2) = \sum_{i=0}^{n_{\mathscr{D}} - 1}
\langle v_1, \psi_i \rangle \langle \psi_i, v_2 \rangle + \lambda \langle h_1, h_2 \rangle_H$
governing the quadratic part of `regObjective`. -/
noncomputable def quadFormQ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam : ℝ)
    (t_min : ℤ) (v₁ v₂ : AugmentedRKHS H) : ℝ :=
  (∑ i : Fin n_D,
      ⟪v₁, representerPsi H D ρ t_min i⟫_ℝ * ⟪representerPsi H D ρ t_min i, v₂⟫_ℝ) +
    lam * ⟪augSnd v₁, augSnd v₂⟫_ℝ

theorem quadFormQ_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam : ℝ)
    (t_min : ℤ) (v₁ v₂ : AugmentedRKHS H) :
    quadFormQ D ρ lam t_min v₁ v₂ =
      (∑ i : Fin n_D,
          ⟪v₁, representerPsi H D ρ t_min i⟫_ℝ * ⟪representerPsi H D ρ t_min i, v₂⟫_ℝ) +
        lam * ⟪augSnd v₁, augSnd v₂⟫_ℝ := by rfl

@[simp]
lemma quadFormQ_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam : ℝ)
    (t_min : ℤ) (v₁ v₂ : AugmentedRKHS H) :
    quadFormQ D ρ lam t_min v₁ v₂ =
      (∑ i : Fin n_D,
          ⟪v₁, representerPsi H D ρ t_min i⟫_ℝ * ⟪representerPsi H D ρ t_min i, v₂⟫_ℝ) +
        lam * ⟪augSnd v₁, augSnd v₂⟫_ℝ := by rfl

/-- Diagonal evaluation $Q(v, v) = \sum_{i=0}^{n_{\mathscr{D}} - 1} \langle v, \psi_i \rangle^2 +
\lambda \|h\|_H^2$. -/
theorem quadFormQ_diag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam : ℝ)
    (t_min : ℤ) (v : AugmentedRKHS H) :
    quadFormQ D ρ lam t_min v v =
      (∑ i : Fin n_D, ⟪v, representerPsi H D ρ t_min i⟫_ℝ ^ 2) + lam * ‖augSnd v‖ ^ 2 := by
  rw [quadFormQ_apply, real_inner_self_eq_norm_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (representerPsi H D ρ t_min i) v, sq]

/-- Nonnegativity of $Q(v, v)$ for $\lambda \ge 0$. -/
theorem quadFormQ_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (t_min : ℤ) (v : AugmentedRKHS H) : 0 ≤ quadFormQ D ρ lam t_min v v := by
  rw [quadFormQ_diag]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- Uniform Hilbert-space coercivity of `quadFormQ` under dominant-pole excitation and
$\lambda > 0$: there exists $c_Q > 0$ such that $c_Q \|v\|^2 \le Q(v, v)$ for all
$v \in \mathcal{V}_{\mathbb{k}}$. -/
theorem exists_coercive_quadFormQ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ lam : ℝ}
    (hDom : DomPoleExciting D ρ) (hlam : 0 < lam) (t_min : ℤ) :
    ∃ c_Q : ℝ, 0 < c_Q ∧ ∀ v : AugmentedRKHS H, c_Q * ‖v‖ ^ 2 ≤ quadFormQ D ρ lam t_min v v := by
  rcases domPoleExciting_iff.mp hDom with ⟨i₀, hi₀⟩
  set b₀ : ℝ := PositiveSystem.causalReadoutSeq D.u (D.t i₀) (geomMode ρ)
  set φ₀ : H := representerPhi H D t_min i₀
  set P : ℝ := 2 * (‖φ₀‖ ^ 2 + 1)
  set D₀ : ℝ := lam + P
  have hP_pos : 0 < P := by positivity
  have hD₀_pos : 0 < D₀ := by positivity
  refine ⟨min (lam * b₀ ^ 2 / D₀) (lam / 2),
    lt_min (div_pos (mul_pos hlam (sq_pos_of_ne_zero hi₀)) hD₀_pos) (half_pos hlam), fun v ↦ ?_⟩
  have hv_norm : ‖v‖ ^ 2 = augFst v ^ 2 + ‖augSnd v‖ ^ 2 := by
    conv_lhs => rw [← augPair_eta v]
    rw [norm_sq_augPair]
  set x : ℝ := augFst v * b₀
  set y : ℝ := ⟪augSnd v, φ₀⟫_ℝ
  have hsingle : (x + y) ^ 2 ≤ ∑ i : Fin n_D, ⟪v, representerPsi H D ρ t_min i⟫_ℝ ^ 2 := by
    have hpsi : ⟪v, representerPsi H D ρ t_min i₀⟫_ℝ = x + y := by
      rw [representerPsi_def, inner_augmentedRKHS, augFst_augPair, augSnd_augPair]
    rw [← hpsi]
    exact Finset.single_le_sum (f := fun i : Fin n_D ↦ ⟪v, representerPsi H D ρ t_min i⟫_ℝ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have hy2 : 2 * y ^ 2 ≤ P * ‖augSnd v‖ ^ 2 := by
    have habs : |y| ≤ ‖augSnd v‖ * ‖φ₀‖ := abs_real_inner_le_norm (augSnd v) φ₀
    have hsq : y ^ 2 ≤ (‖augSnd v‖ * ‖φ₀‖) ^ 2 := by
      rw [← sq_abs y]; exact sq_le_sq' (by linarith [abs_nonneg y]) habs
    dsimp [P]; nlinarith [sq_nonneg ‖augSnd v‖]
  have hid : P * D₀ * (x + y) ^ 2 =
      (P * x + D₀ * y) ^ 2 + lam * P * x ^ 2 - lam * D₀ * y ^ 2 := by dsimp [D₀]; ring
  have hmul : 2 * lam * P * x ^ 2 + P * D₀ * lam * ‖augSnd v‖ ^ 2 ≤
      ((x + y) ^ 2 + lam * ‖augSnd v‖ ^ 2) * (2 * P * D₀) := by
    have hy_mul : lam * D₀ * (2 * y ^ 2) ≤ lam * D₀ * (P * ‖augSnd v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hy2 (mul_nonneg hlam.le hD₀_pos.le)
    nlinarith [sq_nonneg (P * x + D₀ * y)]
  have h2PD₀ : 0 < 2 * P * D₀ := by positivity
  have hdiv_le : (2 * lam * P * x ^ 2 + P * D₀ * lam * ‖augSnd v‖ ^ 2) / (2 * P * D₀) ≤
      (x + y) ^ 2 + lam * ‖augSnd v‖ ^ 2 := (div_le_iff₀ h2PD₀).mpr hmul
  have hdiv_eq : (2 * lam * P * x ^ 2 + P * D₀ * lam * ‖augSnd v‖ ^ 2) / (2 * P * D₀) =
      (lam * b₀ ^ 2 / D₀) * augFst v ^ 2 + (lam / 2) * ‖augSnd v‖ ^ 2 := by
    dsimp [x]; field_simp [hP_pos.ne', hD₀_pos.ne']
  set c_Q : ℝ := min (lam * b₀ ^ 2 / D₀) (lam / 2)
  have hc₁ : c_Q * augFst v ^ 2 ≤ (lam * b₀ ^ 2 / D₀) * augFst v ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hc₂ : c_Q * ‖augSnd v‖ ^ 2 ≤ (lam / 2) * ‖augSnd v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [quadFormQ_diag, hv_norm]; linarith

/-- Positive definiteness of `quadFormQ` under `DomPoleExciting D ρ` and $\lambda > 0$. -/
theorem quadFormQ_eq_zero_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ lam : ℝ}
    (hDom : DomPoleExciting D ρ) (hlam : 0 < lam) (t_min : ℤ) (v : AugmentedRKHS H) :
    quadFormQ D ρ lam t_min v v = 0 ↔ v = 0 := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · rcases exists_coercive_quadFormQ (H := H) D hDom hlam t_min with ⟨c_Q, hc_pos, hcoerc⟩
    have hle : c_Q * ‖v‖ ^ 2 ≤ 0 := by linarith [hcoerc v]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg ‖v‖)))
  · rintro rfl; rw [quadFormQ_diag, augSnd_zero, norm_zero]; simp

/-- Continuous linear functional $L(v) = \sum_{i=0}^{n_{\mathscr{D}} - 1} y_{t_i}
\langle v, \psi_i \rangle_{\mathcal{V}_{\mathbb{k}}}$ in the quadratic decomposition of
`regObjective`. -/
noncomputable def linFormL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ)
    (t_min : ℤ) (v : AugmentedRKHS H) : ℝ :=
  ∑ i : Fin n_D, D.y i * ⟪v, representerPsi H D ρ t_min i⟫_ℝ

theorem linFormL_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ)
    (t_min : ℤ) (v : AugmentedRKHS H) :
    linFormL D ρ t_min v = ∑ i : Fin n_D, D.y i * ⟪v, representerPsi H D ρ t_min i⟫_ℝ := by rfl

@[simp]
lemma linFormL_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ)
    (t_min : ℤ) (v : AugmentedRKHS H) :
    linFormL D ρ t_min v = ∑ i : Fin n_D, D.y i * ⟪v, representerPsi H D ρ t_min i⟫_ℝ := by rfl

/-- Quadratic-linear decomposition $\mathcal{E}_\rho(a, h) + \lambda \|h\|_H^2 =
Q(v, v) - 2 L(v) + \sum_i y_{t_i}^2$ under `VanishesBefore D.u t_min`. -/
theorem regObjective_eq_quadFormQ_sub_two_linFormL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (ρ lam : ℝ) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (v : AugmentedRKHS H) :
    regObjective D ρ lam (augFst v) (augSnd v) =
      quadFormQ D ρ lam t_min v v - 2 * linFormL D ρ t_min v + ∑ i : Fin n_D, (D.y i) ^ 2 := by
  rw [regObjective_apply, empiricalLoss_eq_sum_inner_representerPsi D ρ hu v, quadFormQ_diag,
    linFormL_apply, Finset.mul_sum]
  have hsum : (∑ i : Fin n_D, (D.y i - ⟪v, representerPsi H D ρ t_min i⟫_ℝ) ^ 2) =
      (∑ i : Fin n_D, ⟪v, representerPsi H D ρ t_min i⟫_ℝ ^ 2) -
        (∑ i : Fin n_D, 2 * (D.y i * ⟪v, representerPsi H D ρ t_min i⟫_ℝ)) +
        ∑ i : Fin n_D, (D.y i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma regObjective_combo_quadFormQ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (ρ lam : ℝ) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    {a b : ℝ} (hab : a + b = 1) (u w : AugmentedRKHS H) :
    regObjective D ρ lam (augFst (a • u + b • w)) (augSnd (a • u + b • w)) +
        a * b * quadFormQ D ρ lam t_min (u - w) (u - w) =
      a * regObjective D ρ lam (augFst u) (augSnd u) +
        b * regObjective D ρ lam (augFst w) (augSnd w) := by
  rw [regObjective_eq_quadFormQ_sub_two_linFormL D ρ lam hu (a • u + b • w),
    regObjective_eq_quadFormQ_sub_two_linFormL D ρ lam hu u,
    regObjective_eq_quadFormQ_sub_two_linFormL D ρ lam hu w,
    quadFormQ_diag, quadFormQ_diag, quadFormQ_diag, quadFormQ_diag]
  have hlin : linFormL D ρ t_min (a • u + b • w) =
      a * linFormL D ρ t_min u + b * linFormL D ρ t_min w := by
    simp only [linFormL_apply, inner_add_left, inner_smul_left, conj_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_q : (∑ i : Fin n_D, ⟪a • u + b • w, representerPsi H D ρ t_min i⟫_ℝ ^ 2) +
        a * b * (∑ i : Fin n_D, ⟪u - w, representerPsi H D ρ t_min i⟫_ℝ ^ 2) =
      a * (∑ i : Fin n_D, ⟪u, representerPsi H D ρ t_min i⟫_ℝ ^ 2) +
        b * (∑ i : Fin n_D, ⟪w, representerPsi H D ρ t_min i⟫_ℝ ^ 2) := by
    simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (a * ⟪u, representerPsi H D ρ t_min i⟫_ℝ ^ 2 +
      b * ⟪w, representerPsi H D ρ t_min i⟫_ℝ ^ 2) * hab
  have hnorm_q : ‖augSnd (a • u + b • w)‖ ^ 2 + a * b * ‖augSnd (u - w)‖ ^ 2 =
      a * ‖augSnd u‖ ^ 2 + b * ‖augSnd w‖ ^ 2 := by
    simp only [augSnd_add, augSnd_sub, augSnd_smul, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_comm (augSnd w) (augSnd u)]
    linear_combination (a * ⟪augSnd u, augSnd u⟫_ℝ + b * ⟪augSnd w, augSnd w⟫_ℝ) * hab
  rw [hlin]
  linear_combination hsum_q + lam * hnorm_q - (∑ i : Fin n_D, (D.y i) ^ 2) * hab

/-- Exact midpoint parallelogram identity for `regObjective` with remainder
$\frac{1}{4} Q(u - w, u - w)$. -/
theorem regObjective_midpoint_quadFormQ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (ρ lam : ℝ) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (u w : AugmentedRKHS H) :
    regObjective D ρ lam (augFst ((1 / 2 : ℝ) • (u + w))) (augSnd ((1 / 2 : ℝ) • (u + w))) +
        (1 / 4 : ℝ) * quadFormQ D ρ lam t_min (u - w) (u - w) =
      (1 / 2 : ℝ) * regObjective D ρ lam (augFst u) (augSnd u) +
        (1 / 2 : ℝ) * regObjective D ρ lam (augFst w) (augSnd w) := by
  have h := regObjective_combo_quadFormQ D ρ lam hu (a := 1 / 2) (b := 1 / 2) (by norm_num) u w
  rw [smul_add]; linarith

/-- Strict convexity of $v \mapsto \mathcal{E}_\rho(a, h) + \lambda \|h\|_H^2$ on
$\mathcal{V}_{\mathbb{k}}$ under `DomPoleExciting D ρ`, `VanishesBefore D.u t_min`, and
$\lambda > 0$. -/
theorem strictConvexOn_regObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ lam : ℝ}
    {t_min : ℤ} (hDom : DomPoleExciting D ρ) (hu : VanishesBefore D.u t_min) (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ
      (fun v : AugmentedRKHS H ↦ regObjective D ρ lam (augFst v) (augSnd v)) := by
  refine ⟨convex_univ, fun u _ w _ huw a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcombo := regObjective_combo_quadFormQ D ρ lam hu hab u w
  have hq_ne : quadFormQ D ρ lam t_min (u - w) (u - w) ≠ 0 :=
    (quadFormQ_eq_zero_iff D hDom hlam t_min (u - w)).not.mpr (sub_ne_zero.mpr huw)
  have hq_pos : 0 < quadFormQ D ρ lam t_min (u - w) (u - w) :=
    lt_of_le_of_ne (quadFormQ_nonneg D ρ hlam.le t_min (u - w)) (Ne.symm hq_ne)
  linarith [mul_pos (mul_pos ha hb) hq_pos]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x : X ↦ ∑ i ∈ (∅ : Finset ι), f i x) = fun _ : X ↦ (0 : ℝ) by ext; simp]
    exact continuous_const
  | insert a s ha ih =>
    rw [show (fun x : X ↦ ∑ i ∈ insert a s, f i x) = fun x : X ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_regObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam : ℝ)
    {t_min : ℤ} (hu : VanishesBefore D.u t_min) :
    Continuous (fun v : AugmentedRKHS H ↦ regObjective D ρ lam (augFst v) (augSnd v)) := by
  have heq : (fun v : AugmentedRKHS H ↦ regObjective D ρ lam (augFst v) (augSnd v)) =
      fun v : AugmentedRKHS H ↦
        ((∑ i : Fin n_D, ⟪v, representerPsi H D ρ t_min i⟫_ℝ ^ 2) + lam * ‖augSnd v‖ ^ 2) -
          2 * (∑ i : Fin n_D, D.y i * ⟪v, representerPsi H D ρ t_min i⟫_ℝ) +
          ∑ i : Fin n_D, (D.y i) ^ 2 := by
    ext v
    rw [regObjective_eq_quadFormQ_sub_two_linFormL D ρ lam hu v, quadFormQ_diag, linFormL_apply]
  rw [heq]
  have hsum1 := continuous_sum_finset Finset.univ
    (fun (i : Fin n_D) (v : AugmentedRKHS H) ↦ ⟪v, representerPsi H D ρ t_min i⟫_ℝ ^ 2)
    fun _ _ ↦ (continuous_id.inner continuous_const).pow 2
  have hnorm : Continuous (fun v : AugmentedRKHS H ↦ lam * ‖augSnd v‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_augSnd).pow 2)
  have hsum2 := continuous_sum_finset Finset.univ
    (fun (i : Fin n_D) (v : AugmentedRKHS H) ↦ D.y i * ⟪v, representerPsi H D ρ t_min i⟫_ℝ)
    fun _ _ ↦ continuous_const.mul (continuous_id.inner continuous_const)
  exact ((hsum1.add hnorm).sub (continuous_const.mul hsum2)).add continuous_const

/-- Existence and uniqueness of a strict minimizer of `regObjective` on any nonempty closed convex
subset $C \subseteq \mathcal{V}_{\mathbb{k}}$ under `DomPoleExciting D ρ`,
`VanishesBefore D.u t_min`, and $\lambda > 0$. -/
theorem existsUnique_minimizer_on_closed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {ρ lam : ℝ} {t_min : ℤ} (hDom : DomPoleExciting D ρ)
    (hu : VanishesBefore D.u t_min) (hlam : 0 < lam) {C : Set (AugmentedRKHS H)}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    ∃! v_star : AugmentedRKHS H,
      v_star ∈ C ∧ ∀ v ∈ C, v ≠ v_star →
        regObjective D ρ lam (augFst v_star) (augSnd v_star) <
          regObjective D ρ lam (augFst v) (augSnd v) := by
  set F : AugmentedRKHS H → ℝ := fun v ↦ regObjective D ρ lam (augFst v) (augSnd v)
  have hF_bdd : BddBelow (F '' C) := ⟨0, by
    rintro _ ⟨v, _, rfl⟩; exact regObjective_nonneg D ρ hlam.le (augFst v) (augSnd v)⟩
  set μ : ℝ := sInf (F '' C)
  have hex_seq : ∀ n : ℕ, ∃ v ∈ C, F v < μ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : μ < μ + 1 / ((n : ℝ) + 1) := by linarith
    rcases exists_lt_of_csInf_lt (hC_ne.image F) hlt with ⟨_, ⟨v, hvC, rfl⟩, hv_lt⟩
    exact ⟨v, hvC, hv_lt⟩
  choose seq hseq_mem hseq_lt using hex_seq
  rcases exists_coercive_quadFormQ (H := H) D hDom hlam t_min with ⟨c_Q, hc_pos, hcoerc⟩
  have hdiff_bound : ∀ j k : ℕ,
      c_Q * ‖seq j - seq k‖ ^ 2 ≤ 2 * (F (seq j) - μ) + 2 * (F (seq k) - μ) := fun j k ↦ by
    have hmid_mem : (1 / 2 : ℝ) • (seq j + seq k) ∈ C := by
      rw [smul_add]
      exact hC_conv (hseq_mem j) (hseq_mem k) (by norm_num) (by norm_num) (by norm_num)
    have hmid_ge : μ ≤ F ((1 / 2 : ℝ) • (seq j + seq k)) := csInf_le hF_bdd ⟨_, hmid_mem, rfl⟩
    linarith [regObjective_midpoint_quadFormQ D ρ lam hu (seq j) (seq k), hcoerc (seq j - seq k)]
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases exists_nat_gt (4 / (c_Q * ε ^ 2)) with ⟨N, hN⟩
    have hinv : ∀ m : ℕ, N ≤ m → 1 / ((m : ℝ) + 1) < c_Q * ε ^ 2 / 4 := fun m hm ↦ by
      have hmN : 4 / (c_Q * ε ^ 2) < (m : ℝ) + 1 := by
        linarith [show (N : ℝ) ≤ m from Nat.cast_le.mpr hm]
      have hcε : 0 < c_Q * ε ^ 2 := by positivity
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hcε] at hmN
      rw [div_lt_div_iff₀ hmpos (by norm_num : (0 : ℝ) < 4)]; linarith
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hsq_lt : c_Q * ‖seq j - seq k‖ ^ 2 < c_Q * ε ^ 2 := by
      linarith [hdiff_bound j k, hseq_lt j, hseq_lt k, hinv j hj, hinv k hk]
    have hnorm_sq_lt : ‖seq j - seq k‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hsq_lt hc_pos.le
    rw [dist_eq_norm]
    by_contra hge; push Not at hge
    linarith [sq_le_sq' (by linarith) hge]
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨v_star, hv_lim⟩
  have hv_mem : v_star ∈ C :=
    hC_closed.mem_of_tendsto hv_lim (Filter.Eventually.of_forall hseq_mem)
  have hv_eq_μ : F v_star = μ := by
    refine le_antisymm ?_ (csInf_le hF_bdd ⟨v_star, hv_mem, rfl⟩)
    by_contra hgt; push Not at hgt
    set δ : ℝ := (F v_star - μ) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hcont := Metric.tendsto_atTop.mp
      (((continuous_regObjective D ρ lam hu).tendsto v_star).comp hv_lim)
    rcases hcont δ hδ with ⟨N₁, hN₁⟩
    rcases exists_nat_gt (1 / δ) with ⟨N₂, hN₂⟩
    set n : ℕ := max N₁ N₂
    have hn₁ : dist (F (seq n)) (F v_star) < δ := hN₁ n (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hn₁
    have hn₂ : 1 / ((n : ℝ) + 1) < δ := by
      have hlt : 1 / δ < (n : ℝ) + 1 := by
        linarith [show (N₂ : ℝ) ≤ n from Nat.cast_le.mpr (le_max_right _ _)]
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hδ] at hlt
      rw [div_lt_iff₀ hnpos]; linarith
    have hsn := hseq_lt n
    dsimp [δ] at hn₁ hn₂; linarith
  have hv_strict : ∀ v ∈ C, v ≠ v_star → F v_star < F v := fun v hv hne ↦ by
    have hmid_mem : (1 / 2 : ℝ) • (v_star + v) ∈ C := by
      rw [smul_add]; exact hC_conv hv_mem hv (by norm_num) (by norm_num) (by norm_num)
    have hmid_ge : μ ≤ F ((1 / 2 : ℝ) • (v_star + v)) := csInf_le hF_bdd ⟨_, hmid_mem, rfl⟩
    have hq_ne : quadFormQ D ρ lam t_min (v_star - v) (v_star - v) ≠ 0 :=
      (quadFormQ_eq_zero_iff D hDom hlam t_min (v_star - v)).not.mpr
        (sub_ne_zero.mpr (Ne.symm hne))
    have hq_pos : 0 < quadFormQ D ρ lam t_min (v_star - v) (v_star - v) :=
      lt_of_le_of_ne (quadFormQ_nonneg D ρ hlam.le t_min (v_star - v)) (Ne.symm hq_ne)
    linarith [regObjective_midpoint_quadFormQ D ρ lam hu v_star v]
  refine ⟨v_star, ⟨hv_mem, hv_strict⟩, ?_⟩
  rintro w ⟨hw_mem, hw_strict⟩
  by_contra hne
  exact lt_asymm (hw_strict v_star hv_mem (Ne.symm hne)) (hv_strict w hw_mem hne)

/-! ### 4. Infinite and Truncated Optimization Solutions -/

private lemma existsUnique_strictMin_withTop_indicator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {ρ lam : ℝ} (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) {C : Set (AugmentedRKHS H)} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    ∃! v_star : AugmentedRKHS H, ∀ v : AugmentedRKHS H, v ≠ v_star →
      (regObjective D ρ lam (augFst v_star) (augSnd v_star) : WithTop ℝ) +
          indicatorWithTop C v_star <
        (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) + indicatorWithTop C v := by
  rcases (finiteInputPast_def D.u).mp hFin with ⟨t_min, hu⟩
  rcases existsUnique_minimizer_on_closed_convex D hDom hu hlam hC_ne hC_closed hC_conv with
    ⟨v_star, ⟨hv_mem, hv_strict⟩, _⟩
  have hv_lt : ∀ v : AugmentedRKHS H, v ≠ v_star →
      (regObjective D ρ lam (augFst v_star) (augSnd v_star) : WithTop ℝ) +
          indicatorWithTop C v_star <
        (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) + indicatorWithTop C v := by
    intro v hne
    rw [indicatorWithTop_of_mem hv_mem, add_zero]
    by_cases hv : v ∈ C
    · rw [indicatorWithTop_of_mem hv, add_zero, WithTop.coe_lt_coe]; exact hv_strict v hv hne
    · rw [indicatorWithTop_of_notMem hv, WithTop.add_top]; exact WithTop.coe_lt_top _
  refine ⟨v_star, hv_lt, fun w hw_lt ↦ ?_⟩
  by_contra hne
  exact lt_asymm (hw_lt v_star (Ne.symm hne)) (hv_lt w hne)

/-- Existence and uniqueness of the strict global minimizer $(a^*, h^*)$ of the infinite-horizon
objective `J_inf` under dominant-pole excitation and finite input past. -/
theorem thm_J_sol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) :
    ∃! v_star : AugmentedRKHS H,
      ∀ v : AugmentedRKHS H, v ≠ v_star → J_inf D ρ a_min lam v_star < J_inf D ρ a_min lam v := by
  have hne : (allPositivitySet (H := H) ρ a_min).Nonempty :=
    ⟨augPair a_min 0, augPair_zero_mem_allPositivitySet hρ ha_min le_rfl⟩
  simpa only [← J_inf_def] using existsUnique_strictMin_withTop_indicator D hlam hDom hFin hne
    (isClosed_allPositivitySet ρ a_min) (convex_allPositivitySet ρ a_min)

/-- Unique infinite-horizon optimizer $v^* = (a^*, h^*) \in \mathcal{V}_{\mathbb{k}}$ of `J_inf`. -/
noncomputable def optSolInf (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D)
    (ρ a_min lam : ℝ) : AugmentedRKHS H :=
  @Classical.epsilon (AugmentedRKHS H) ⟨0⟩ fun v_star ↦
    ∀ v : AugmentedRKHS H, v ≠ v_star → J_inf D ρ a_min lam v_star < J_inf D ρ a_min lam v

theorem optSolInf_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) :
    optSolInf H D ρ a_min lam =
      @Classical.epsilon (AugmentedRKHS H) ⟨0⟩ fun v_star ↦
        ∀ v : AugmentedRKHS H, v ≠ v_star →
          J_inf D ρ a_min lam v_star < J_inf D ρ a_min lam v := by rfl

/-- Strict global optimality of `optSolInf` for `J_inf`. -/
theorem J_inf_optSolInf_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) {v : AugmentedRKHS H} (hv : v ≠ optSolInf H D ρ a_min lam) :
    J_inf D ρ a_min lam (optSolInf H D ρ a_min lam) < J_inf D ρ a_min lam v :=
  Classical.epsilon_spec (thm_J_sol (H := H) D hρ ha_min hlam hDom hFin).exists v hv

/-- Global minimization of `J_inf` on `Set.univ` by `optSolInf`. -/
theorem isMinOn_J_inf_optSolInf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) :
    IsMinOn (J_inf D ρ a_min lam) Set.univ (optSolInf H D ρ a_min lam) := by
  rw [isMinOn_iff]
  intro v _
  by_cases hv : v = optSolInf H D ρ a_min lam
  · rw [hv]
  · exact (J_inf_optSolInf_lt D hρ ha_min hlam hDom hFin hv).le

/-- Finiteness of `J_inf` at `optSolInf`. -/
theorem J_inf_optSolInf_lt_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) :
    J_inf D ρ a_min lam (optSolInf H D ρ a_min lam) < ⊤ :=
  lt_of_le_of_lt
    (isMinOn_iff.mp (isMinOn_J_inf_optSolInf D hρ ha_min hlam hDom hFin)
      (augPair (H := H) a_min 0) (Set.mem_univ _))
    (J_inf_augPair_zero_lt_top D lam hρ ha_min le_rfl)

/-- Membership of `optSolInf` in the full infinite-horizon positivity set $\mathscr{R}$. -/
theorem optSolInf_mem_allPositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) : optSolInf H D ρ a_min lam ∈ allPositivitySet ρ a_min := by
  by_contra hnot
  have hlt := J_inf_optSolInf_lt_top (H := H) D hρ ha_min hlam hDom hFin
  rw [J_inf_def, indicatorWithTop_of_notMem hnot, WithTop.add_top] at hlt
  exact lt_irrefl ⊤ hlt

/-- Value of `J_inf` at `optSolInf` as the coerced real objective `regObjective`. -/
theorem J_inf_optSolInf_eq_regObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) :
    J_inf D ρ a_min lam (optSolInf H D ρ a_min lam) =
      (regObjective D ρ lam (augFst (optSolInf H D ρ a_min lam))
        (augSnd (optSolInf H D ρ a_min lam)) : WithTop ℝ) := by
  rw [J_inf_def,
    indicatorWithTop_of_mem (optSolInf_mem_allPositivitySet D hρ ha_min hlam hDom hFin), add_zero]

/-- Uniqueness characterization of `optSolInf` as the unique global minimizer of `J_inf`. -/
theorem eq_optSolInf_iff_isMinOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (v : AugmentedRKHS H) :
    v = optSolInf H D ρ a_min lam ↔ IsMinOn (J_inf D ρ a_min lam) Set.univ v := by
  constructor
  · rintro rfl; exact isMinOn_J_inf_optSolInf D hρ ha_min hlam hDom hFin
  · intro hmin
    by_contra hne
    exact not_lt_of_ge (isMinOn_iff.mp hmin _ (Set.mem_univ _))
      (J_inf_optSolInf_lt D hρ ha_min hlam hDom hFin hne)

/-- Equivalence between unconstrained minimization of `J_trunc` and constrained minimization of
`regObjective` over `truncPositivitySet ρ a_min m`. -/
theorem isMinOn_J_trunc_univ_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min : ℝ} (lam : ℝ) (m : ℕ)
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (v : AugmentedRKHS H) :
    IsMinOn (J_trunc D ρ a_min lam m) Set.univ v ↔
      v ∈ truncPositivitySet ρ a_min m ∧
        IsMinOn (fun w : AugmentedRKHS H ↦ regObjective D ρ lam (augFst w) (augSnd w))
          (truncPositivitySet ρ a_min m) v := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin
    have hv_mem : v ∈ truncPositivitySet ρ a_min m := by
      by_contra hnot
      have hle := hmin (augPair (H := H) a_min 0) (Set.mem_univ _)
      have hlt := J_trunc_augPair_zero_lt_top (H := H) D lam m hρ ha_min le_rfl
      rw [J_trunc_def, indicatorWithTop_of_notMem hnot, WithTop.add_top] at hle
      exact not_lt_of_ge hle hlt
    refine ⟨hv_mem, fun w hw ↦ ?_⟩
    have hle := hmin w (Set.mem_univ w)
    rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_mem hv_mem, indicatorWithTop_of_mem hw,
      add_zero, add_zero, WithTop.coe_le_coe] at hle
    exact hle
  · rintro ⟨hv_mem, hmin⟩ w _
    by_cases hw : w ∈ truncPositivitySet ρ a_min m
    · rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_mem hv_mem, indicatorWithTop_of_mem hw,
        add_zero, add_zero, WithTop.coe_le_coe]
      exact hmin w hw
    · rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_notMem hw, WithTop.add_top]
      exact le_top

/-- Existence and uniqueness of the strict global minimizer $(a^{(m)}, h^{(m)})$ of the horizon-$m$
truncated objective `J_trunc` for every $m \in \mathbb{N}$. -/
theorem thm_Jm_sol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (m : ℕ) :
    ∃! v_m : AugmentedRKHS H,
      ∀ v : AugmentedRKHS H, v ≠ v_m → J_trunc D ρ a_min lam m v_m < J_trunc D ρ a_min lam m v := by
  have hne : (truncPositivitySet (H := H) ρ a_min m).Nonempty :=
    ⟨augPair a_min 0, augPair_zero_mem_truncPositivitySet hρ ha_min le_rfl m⟩
  simpa only [← J_trunc_def] using existsUnique_strictMin_withTop_indicator D hlam hDom hFin hne
    (isClosed_truncPositivitySet ρ a_min m) (convex_truncPositivitySet ρ a_min m)

/-- Unique horizon-$m$ truncated optimizer $v^{(m)} = (a^{(m)}, h^{(m)}) \in
\mathcal{V}_{\mathbb{k}}$ of `J_trunc`. -/
noncomputable def optSolTrunc (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D)
    (ρ a_min lam : ℝ) (m : ℕ) : AugmentedRKHS H :=
  @Classical.epsilon (AugmentedRKHS H) ⟨0⟩ fun v_m ↦
    ∀ v : AugmentedRKHS H, v ≠ v_m → J_trunc D ρ a_min lam m v_m < J_trunc D ρ a_min lam m v

theorem optSolTrunc_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D)
    (ρ a_min lam : ℝ) (m : ℕ) :
    optSolTrunc H D ρ a_min lam m =
      @Classical.epsilon (AugmentedRKHS H) ⟨0⟩ fun v_m ↦
        ∀ v : AugmentedRKHS H, v ≠ v_m →
          J_trunc D ρ a_min lam m v_m < J_trunc D ρ a_min lam m v := by rfl

/-- Strict global optimality of `optSolTrunc` for `J_trunc`. -/
theorem J_trunc_optSolTrunc_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (m : ℕ) {v : AugmentedRKHS H}
    (hv : v ≠ optSolTrunc H D ρ a_min lam m) :
    J_trunc D ρ a_min lam m (optSolTrunc H D ρ a_min lam m) < J_trunc D ρ a_min lam m v :=
  Classical.epsilon_spec (thm_Jm_sol (H := H) D hρ ha_min hlam hDom hFin m).exists v hv

/-- Global minimization of `J_trunc` on `Set.univ` by `optSolTrunc`. -/
theorem isMinOn_J_trunc_optSolTrunc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (m : ℕ) :
    IsMinOn (J_trunc D ρ a_min lam m) Set.univ (optSolTrunc H D ρ a_min lam m) := by
  rw [isMinOn_iff]
  intro v _
  by_cases hv : v = optSolTrunc H D ρ a_min lam m
  · rw [hv]
  · exact (J_trunc_optSolTrunc_lt D hρ ha_min hlam hDom hFin m hv).le

/-- Finiteness of `J_trunc` at `optSolTrunc`. -/
theorem J_trunc_optSolTrunc_lt_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (m : ℕ) :
    J_trunc D ρ a_min lam m (optSolTrunc H D ρ a_min lam m) < ⊤ :=
  lt_of_le_of_lt
    (isMinOn_iff.mp (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin m)
      (augPair (H := H) a_min 0) (Set.mem_univ _))
    (J_trunc_augPair_zero_lt_top D lam m hρ ha_min le_rfl)

/-- Membership of `optSolTrunc` in the horizon-$m$ positivity set $\mathscr{P}^{(m)}$. -/
theorem optSolTrunc_mem_truncPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (m : ℕ) :
    optSolTrunc H D ρ a_min lam m ∈ truncPositivitySet ρ a_min m :=
  ((isMinOn_J_trunc_univ_iff D lam m hρ ha_min _).mp
    (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin m)).1

/-- Value of `J_trunc` at `optSolTrunc` as the coerced real objective `regObjective`. -/
theorem J_trunc_optSolTrunc_eq_regObjective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (m : ℕ) :
    J_trunc D ρ a_min lam m (optSolTrunc H D ρ a_min lam m) =
      (regObjective D ρ lam (augFst (optSolTrunc H D ρ a_min lam m))
        (augSnd (optSolTrunc H D ρ a_min lam m)) : WithTop ℝ) := by
  rw [J_trunc_def,
    indicatorWithTop_of_mem (optSolTrunc_mem_truncPositivitySet D hρ ha_min hlam hDom hFin m),
    add_zero]

/-- Uniqueness characterization of `optSolTrunc` as the unique global minimizer of `J_trunc`. -/
theorem eq_optSolTrunc_iff_isMinOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (m : ℕ) (v : AugmentedRKHS H) :
    v = optSolTrunc H D ρ a_min lam m ↔ IsMinOn (J_trunc D ρ a_min lam m) Set.univ v := by
  constructor
  · rintro rfl; exact isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin m
  · intro hmin
    by_contra hne
    have hlt := J_trunc_optSolTrunc_lt D hρ ha_min hlam hDom hFin m hne
    have hle :
        J_trunc D ρ a_min lam m v ≤ J_trunc D ρ a_min lam m (optSolTrunc H D ρ a_min lam m) :=
      isMinOn_iff.mp hmin _ (Set.mem_univ _)
    exact not_lt_of_ge hle hlt

/-- Characterization of `optSolTrunc` via the constrained program over `truncPositivitySet`. -/
theorem eq_optSolTrunc_iff_isMinOn_constrained {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (m : ℕ)
    (v : AugmentedRKHS H) :
    v = optSolTrunc H D ρ a_min lam m ↔
      v ∈ truncPositivitySet ρ a_min m ∧
        IsMinOn (fun w : AugmentedRKHS H ↦ regObjective D ρ lam (augFst w) (augSnd w))
          (truncPositivitySet ρ a_min m) v := by
  rw [eq_optSolTrunc_iff_isMinOn D hρ ha_min hlam hDom hFin m v,
    isMinOn_J_trunc_univ_iff D lam m hρ ha_min v]

end Papers.arxiv_2111_00407
