module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Mou Sun, and Wotao Yin,
   "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs",
   arXiv:2102.11980 (2021-02-23), https://arxiv.org/abs/2102.11980. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2102_11980.Defs
public import Papers.arxiv_2102_11980.ExactPenalization
public import Papers.arxiv_2102_11980.ReverseNormCuts
public import Papers.arxiv_2102_11980.AUSAL
public import Papers.arxiv_2102_11980.ALMSubgradient
public import Papers.arxiv_2102_11980.ADMM
import Mathlib.Analysis.PSeries

/-!
# Errata Counterexamples and Non-Vacuity Witnesses for Two-Block MILPs

Concrete counterexamples to the over-claimed converses and stopping criteria in
Kaizhao Sun, Mou Sun, and Wotao Yin, "Decomposition Methods for Global Solutions of
Mixed-Integer Linear Programs" (`arXiv:2102.11980`, 2021-02-23), together with non-degenerate
mixed-integer non-vacuity witnesses for AUSAL, ALM subgradient variants, and ADMM, verified
under standard Lean axioms.

## Main declarations

- **Boundary counterexample MILP (`S2_Literature.tex`, `S3_ALM.tex`)**:
  `boundaryExMILP`, `boundaryExMILP_isAssumption21`, `boundaryExMILP_couplingFeasible`,
  `boundaryExMILP_optVal`, `thmExact_boundary_dualOpt_not_exact`,
  `thmExact_localPerturb_not_dualOpt`, `cor310_boundary_not_exact`.
- **Reverse norm cut stopping-criterion counterexample (`S2_Literature.tex`)**:
  `lipExZ`, `lipExF`, `lipExQ`, `lipExZSeq`, `lipExTSeq`, `lipExUbSeq`, `lipExZBestSeq`,
  `alg21_ubGap_iterate_not_epsOpt`.
- **Non-degenerate mixed-integer non-vacuity witnesses (`S3_ALM.tex`, `S4_ADMM.tex`)**:
  `nontrivialMILP`, `nxA`, `nxB`, `nzA`, `nzB`, `nzC`, `nontrivialMILP_isAssumption21`,
  `nontrivialMILP_mixedInt_witness`, `nontrivialMILP_ausal_nonvacuous`,
  `nontrivialMILP_almSubgrad_nonvacuous`, `nontrivialMILP_admm_nonvacuous`.

## Source correspondence

- `S2_Literature.tex`, `\label{thm: exact}`: `thmExact_boundary_dualOpt_not_exact` (`(ii) ⇏ (i)`
  at the boundary penalty `rho`), `thmExact_localPerturb_not_dualOpt` (`local (iii) ⇏ (ii)`).
- `S3_ALM.tex`, Corollary 3.10 (`S3_ALM.tex:211-223`): `cor310_boundary_not_exact` (failure of
  exact penalization at the boundary `(lamK, rhoK + 2 * l)`).
- `S2_Literature.tex`, `\label{alg: lip minimization}` (`S2_Literature.tex:54-68, 83-85`):
  `alg21_ubGap_iterate_not_epsOpt` (failure of `ε`-optimality of `z^k` under
  `UB - f(z^k) - t^k ≤ ε` while incumbent `zBest^k` is optimal).
- `S3_ALM.tex` & `S4_ADMM.tex`: `nontrivialMILP_ausal_nonvacuous`,
  `nontrivialMILP_almSubgrad_nonvacuous`, `nontrivialMILP_admm_nonvacuous`.
-/

public section

namespace Papers.arxiv_2102_11980

open Optimization
open scoped Matrix

/-! ### 1. Counterexamples for Exact Penalization and Dual Post-Processing -/

section ExactPenalizationCounterexamples

private noncomputable def bx0 : Fin 2 → ℝ := fun | 0 => 1 | 1 => 0
private noncomputable def bx1 : Fin 2 → ℝ := fun | 0 => 0 | 1 => 1

private def bxE : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
private def bxf : Fin 1 → ℚ := fun _ ↦ 1
private def bzG : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ ↦ 1
private def bzh : Fin 1 → ℚ := fun _ ↦ 0

/-- Concrete two-block MILP in `TwoBlockMILP 1 2 1` with `X = {(x₀, x₁) ∈ ℝ₊ × ℤ₊ | x₀ + x₁ = 1}`,
`Z = {z₀ ∈ ℤ₊ | z₀ = 0}`, `c = (0, -1)`, `g = (0)`, `A = [0, 1]`, and `B = [0]`, serving as a
boundary counterexample for exact-penalization equivalences and dual post-processing. -/
def boundaryExMILP : TwoBlockMILP 1 2 1 where
  c := fun | 0 => 0 | 1 => -1
  g := fun _ ↦ 0
  A := Matrix.of fun _ j ↦ match j with | 0 => 0 | 1 => 1
  B := Matrix.of fun _ _ ↦ 0
  X := milConstraintSet bxE bxf (trailingCoords 2 1)
  Z := milConstraintSet bzG bzh (trailingCoords 1 0)

private lemma mem_boundaryExMILP_X_iff {x : Fin 2 → ℝ} :
    x ∈ boundaryExMILP.X ↔ x = bx0 ∨ x = bx1 := by
  change x ∈ milConstraintSet bxE bxf (trailingCoords 2 1) ↔ x = bx0 ∨ x = bx1
  rw [mem_milConstraintSet_iff, mem_mixedIntPoints_iff]
  constructor
  · rintro ⟨hnn, hint, heq⟩
    obtain ⟨k, hk⟩ := hint 1 (by rw [mem_trailingCoords_iff]; decide)
    have hsum : x 0 + x 1 = 1 := by
      have h0 := congrFun heq 0
      simpa [bxE, bxf, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hk0 : 0 ≤ k := by
      have h1 : (0 : ℝ) ≤ (k : ℝ) := hk.symm ▸ hnn 1
      exact_mod_cast h1
    have hk1 : k ≤ 1 := by
      have h1 : (k : ℝ) ≤ 1 := by linarith [hnn 0]
      exact_mod_cast h1
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · left
      have hx1 : x 1 = 0 := by simpa using hk.symm
      have hx0 : x 0 = 1 := by linarith
      ext j; fin_cases j
      · exact hx0
      · exact hx1
    · right
      have hx1 : x 1 = 1 := by simpa using hk.symm
      have hx0 : x 0 = 0 := by linarith
      ext j; fin_cases j
      · exact hx0
      · exact hx1
  · rintro (rfl | rfl)
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [bx0], fun j hj ↦ ?_, ?_⟩
      · rw [mem_trailingCoords_iff] at hj
        fin_cases j
        · exact absurd hj (by decide)
        · exact ⟨0, by simp [bx0]⟩
      · ext i; fin_cases i
        simp [bxE, bxf, bx0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [bx1], fun j hj ↦ ?_, ?_⟩
      · rw [mem_trailingCoords_iff] at hj
        fin_cases j
        · exact absurd hj (by decide)
        · exact ⟨1, by simp [bx1]⟩
      · ext i; fin_cases i
        simp [bxE, bxf, bx1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_boundaryExMILP_Z_iff {z : Fin 1 → ℝ} :
    z ∈ boundaryExMILP.Z ↔ z = 0 := by
  change z ∈ milConstraintSet bzG bzh (trailingCoords 1 0) ↔ z = 0
  rw [mem_milConstraintSet_iff, mem_mixedIntPoints_iff]
  constructor
  · rintro ⟨_, _, heq⟩
    ext i; fin_cases i
    have h0 := congrFun heq 0
    simpa [bzG, bzh, Matrix.mulVec, dotProduct] using h0
  · rintro rfl
    refine ⟨fun _ ↦ le_rfl, fun j _ ↦ ⟨0, by simp⟩, ?_⟩
    ext i; fin_cases i
    simp [bzG, bzh, Matrix.mulVec, dotProduct]

private lemma boundaryExMILP_residual_bx0 (z : Fin 1 → ℝ) :
    boundaryExMILP.residual bx0 z = 0 := by
  rw [TwoBlockMILP.residual_def]
  ext i; fin_cases i
  simp [boundaryExMILP, TwoBlockMILP.aReal_apply, TwoBlockMILP.bReal_apply, bx0,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma boundaryExMILP_residual_bx1 (z : Fin 1 → ℝ) :
    boundaryExMILP.residual bx1 z = fun _ ↦ 1 := by
  rw [TwoBlockMILP.residual_def]
  ext i; fin_cases i
  simp [boundaryExMILP, TwoBlockMILP.aReal_apply, TwoBlockMILP.bReal_apply, bx1,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma boundaryExMILP_obj_bx0 (z : Fin 1 → ℝ) :
    boundaryExMILP.obj bx0 z = 0 := by
  rw [TwoBlockMILP.obj_def]
  simp [boundaryExMILP, TwoBlockMILP.cReal_apply, TwoBlockMILP.gReal_apply, bx0,
    dotProduct, Fin.sum_univ_two]

private lemma boundaryExMILP_obj_bx1 (z : Fin 1 → ℝ) :
    boundaryExMILP.obj bx1 z = -1 := by
  rw [TwoBlockMILP.obj_def]
  simp [boundaryExMILP, TwoBlockMILP.cReal_apply, TwoBlockMILP.gReal_apply, bx1,
    dotProduct, Fin.sum_univ_two]

/-- The coupling-feasible set of `boundaryExMILP` consists solely of `((1, 0), 0)`. -/
theorem boundaryExMILP_couplingFeasible :
    boundaryExMILP.CouplingFeasible = {((fun | 0 => (1 : ℝ) | 1 => 0), 0)} := by
  ext ⟨x, z⟩
  rw [TwoBlockMILP.mem_couplingFeasible_iff, mem_boundaryExMILP_X_iff, mem_boundaryExMILP_Z_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  change (x = bx0 ∨ x = bx1) ∧ z = 0 ∧ boundaryExMILP.residual x z = 0 ↔ x = bx0 ∧ z = 0
  constructor
  · rintro ⟨rfl | rfl, rfl, hres⟩
    · exact ⟨rfl, rfl⟩
    · rw [boundaryExMILP_residual_bx1] at hres
      have h1 := congrFun hres 0
      norm_num at h1
  · rintro ⟨rfl, rfl⟩
    exact ⟨Or.inl rfl, rfl, boundaryExMILP_residual_bx0 0⟩

/-- `boundaryExMILP` satisfies the standing feasibility, compactness, and MIL-representability
assumptions. -/
theorem boundaryExMILP_isAssumption21 : boundaryExMILP.IsAssumption21 := by
  rw [TwoBlockMILP.isAssumption21_iff]
  refine ⟨⟨(bx0, 0), ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [boundaryExMILP_couplingFeasible]
    rfl
  · rw [show boundaryExMILP.X = {bx0, bx1} from Set.ext fun _ ↦ mem_boundaryExMILP_X_iff]
    exact (Set.finite_singleton bx1 |>.insert bx0).isCompact
  · rw [show boundaryExMILP.Z = {0} from Set.ext fun _ ↦ mem_boundaryExMILP_Z_iff]
    exact isCompact_singleton
  · rw [isMILRepresentable_iff]
    exact ⟨1, 1, bxE, bxf, by omega, rfl⟩
  · rw [isMILRepresentable_iff]
    exact ⟨0, 1, bzG, bzh, by omega, rfl⟩

/-- The primal optimal value of `boundaryExMILP` is `0`. -/
theorem boundaryExMILP_optVal : boundaryExMILP.optVal = 0 := by
  rw [TwoBlockMILP.optVal_def, boundaryExMILP_couplingFeasible, Set.image_singleton]
  change sInf {boundaryExMILP.obj bx0 0} = 0
  rw [boundaryExMILP_obj_bx0, csInf_singleton]

private lemma boundaryExMILP_alFun_bx0 (lam : Fin 1 → ℝ) (rho : ℝ) :
    boundaryExMILP.alFun bx0 0 lam rho = 0 := by
  rw [TwoBlockMILP.alFun_def, boundaryExMILP_obj_bx0, boundaryExMILP_residual_bx0,
    dotProduct_zero, l1Norm_zero, mul_zero, add_zero, add_zero]

private lemma boundaryExMILP_alFun_bx1 (lam : Fin 1 → ℝ) (rho : ℝ) :
    boundaryExMILP.alFun bx1 0 lam rho = -1 + lam 0 + rho := by
  rw [TwoBlockMILP.alFun_def, boundaryExMILP_obj_bx1, boundaryExMILP_residual_bx1, l1Norm_def]
  simp [dotProduct]

private lemma boundaryExMILP_alDualFun_eq (lam : Fin 1 → ℝ) (rho : ℝ) :
    boundaryExMILP.alDualFun lam rho = min 0 (-1 + lam 0 + rho) := by
  have hA := boundaryExMILP_isAssumption21
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · rw [← boundaryExMILP_alFun_bx0 lam rho]
      exact boundaryExMILP.alDualFun_le_alFun hA.compact_X hA.compact_Z
        (mem_boundaryExMILP_X_iff.mpr (Or.inl rfl)) (mem_boundaryExMILP_Z_iff.mpr rfl) lam rho
    · rw [← boundaryExMILP_alFun_bx1 lam rho]
      exact boundaryExMILP.alDualFun_le_alFun hA.compact_X hA.compact_Z
        (mem_boundaryExMILP_X_iff.mpr (Or.inr rfl)) (mem_boundaryExMILP_Z_iff.mpr rfl) lam rho
  · refine boundaryExMILP.le_alDualFun_of_forall (boundaryExMILP.nonempty_X hA)
      (boundaryExMILP.nonempty_Z hA) fun x hx z hz ↦ ?_
    rw [mem_boundaryExMILP_X_iff] at hx
    rw [mem_boundaryExMILP_Z_iff] at hz
    subst hz
    rcases hx with rfl | rfl
    · rw [boundaryExMILP_alFun_bx0]
      exact min_le_left _ _
    · rw [boundaryExMILP_alFun_bx1]
      exact min_le_right _ _

private lemma bx1_not_primalArgmin : (bx1, (0 : Fin 1 → ℝ)) ∉ boundaryExMILP.primalArgmin := by
  rw [TwoBlockMILP.mem_primalArgmin_iff, TwoBlockMILP.isPrimalOptimal_iff,
    boundaryExMILP_couplingFeasible, Set.mem_singleton_iff, Prod.mk.injEq]
  rintro ⟨⟨heq, _⟩, _⟩
  have h0 := congrFun heq 0
  norm_num [bx0, bx1] at h0

/-- Counterexample showing that dual optimality at the boundary penalty does not imply exact
penalization under the standing assumption: `(0, 1) ∈ boundaryExMILP.dualOptSet`, yet
`(0, 1)` fails exact penalization because the infeasible point `((0, 1), 0)` minimizes the
augmented Lagrangian. -/
theorem thmExact_boundary_dualOpt_not_exact :
    boundaryExMILP.IsAssumption21 ∧
    ((0 : Fin 1 → ℝ), (1 : ℝ)) ∈ boundaryExMILP.dualOptSet ∧
    ((fun | 0 => (0 : ℝ) | 1 => 1), (0 : Fin 1 → ℝ)) ∈ boundaryExMILP.alArgmin 0 1 ∧
    ((fun | 0 => (0 : ℝ) | 1 => 1), (0 : Fin 1 → ℝ)) ∉ boundaryExMILP.primalArgmin ∧
    ¬ boundaryExMILP.PairSupportsExactPenalization 0 1 := by
  have hA := boundaryExMILP_isAssumption21
  have hdual : ((0 : Fin 1 → ℝ), (1 : ℝ)) ∈ boundaryExMILP.dualOptSet := by
    rw [boundaryExMILP.mem_dualOptSet_iff_eq_optVal hA, boundaryExMILP_alDualFun_eq,
      boundaryExMILP_optVal]
    norm_num
  have halArgmin : (bx1, (0 : Fin 1 → ℝ)) ∈ boundaryExMILP.alArgmin 0 1 := by
    rw [TwoBlockMILP.mem_alArgmin_iff]
    refine ⟨mem_boundaryExMILP_X_iff.mpr (Or.inr rfl), mem_boundaryExMILP_Z_iff.mpr rfl,
      fun x' hx' z' hz' ↦ ?_⟩
    rw [mem_boundaryExMILP_X_iff] at hx'
    rw [mem_boundaryExMILP_Z_iff] at hz'
    subst hz'
    rw [boundaryExMILP_alFun_bx1]
    rcases hx' with rfl | rfl
    · rw [boundaryExMILP_alFun_bx0]; norm_num
    · rw [boundaryExMILP_alFun_bx1]
  have hnot : ¬ boundaryExMILP.PairSupportsExactPenalization 0 1 := by
    rw [TwoBlockMILP.pairSupportsExactPenalization_iff]
    intro heq
    exact bx1_not_primalArgmin (heq ▸ halArgmin)
  exact ⟨hA, hdual, halArgmin, bx1_not_primalArgmin, hnot⟩

/-- Counterexample showing that the local perturbation inequality on a neighborhood of `0` does
not imply dual optimality (nor exact penalization) under the standing assumption: `(0, 0)`
satisfies the local perturbation inequality on `closedL1Ball 0 (1 / 2)` because every nonzero `u`
in the ball is perturbation-infeasible, yet `(0, 0) ∉ boundaryExMILP.dualOptSet` and `(0, 0)`
fails exact penalization. -/
theorem thmExact_localPerturb_not_dualOpt :
    boundaryExMILP.IsAssumption21 ∧
    (∃ r > 0, ∀ u ∈ closedL1Ball (0 : Fin 1 → ℝ) r,
      ((boundaryExMILP.optVal + (0 : Fin 1 → ℝ) ⬝ᵥ u - (0 : ℝ) * l1Norm u : ℝ) : EReal) ≤
        boundaryExMILP.pPerturbEReal u) ∧
    ((0 : Fin 1 → ℝ), (0 : ℝ)) ∉ boundaryExMILP.dualOptSet ∧
    ¬ boundaryExMILP.PairSupportsExactPenalization 0 0 := by
  have hA := boundaryExMILP_isAssumption21
  have hloc : ∃ r > 0, ∀ u ∈ closedL1Ball (0 : Fin 1 → ℝ) r,
      ((boundaryExMILP.optVal + (0 : Fin 1 → ℝ) ⬝ᵥ u - (0 : ℝ) * l1Norm u : ℝ) : EReal) ≤
        boundaryExMILP.pPerturbEReal u := by
    refine ⟨1 / 2, by norm_num, fun u hu ↦ ?_⟩
    rw [mem_closedL1Ball_iff, sub_zero, l1Norm_def, Fin.sum_univ_one] at hu
    rw [boundaryExMILP.le_pPerturbEReal_iff]
    intro x hx z hz hres
    rw [mem_boundaryExMILP_X_iff] at hx
    rw [mem_boundaryExMILP_Z_iff] at hz
    subst hz
    rcases hx with rfl | rfl
    · rw [boundaryExMILP_obj_bx0, boundaryExMILP_optVal]
      simp
    · rw [boundaryExMILP_residual_bx1] at hres
      have h0 := congrFun hres 0
      simp only [Pi.add_apply, Pi.zero_apply] at h0
      have hu0 : |u 0| = 1 := by rw [show u 0 = -1 by linarith]; norm_num
      linarith
  have hnotDual : ((0 : Fin 1 → ℝ), (0 : ℝ)) ∉ boundaryExMILP.dualOptSet := by
    rw [boundaryExMILP.mem_dualOptSet_iff_eq_optVal hA, boundaryExMILP_alDualFun_eq,
      boundaryExMILP_optVal]
    norm_num
  have hnotExact : ¬ boundaryExMILP.PairSupportsExactPenalization 0 0 := by
    intro h
    exact hnotDual (boundaryExMILP.pairSupportsExactPenalization_imp_dualOpt hA le_rfl h)
  exact ⟨hA, hloc, hnotDual, hnotExact⟩

/-- Counterexample showing that dual post-processing `rhoK + 2 * l` yields dual optimality in
`dualOptSet`, while exact penalization can still fail at the boundary penalty `rhoK + 2 * l`. -/
theorem cor310_boundary_not_exact :
    let lamStar : Fin 1 → ℝ := 0
    let rhoStar : ℝ := 1
    let l : ℝ := 1 / 2
    let lamK : Fin 1 → ℝ := fun _ ↦ -1 / 2
    let rhoK : ℝ := 1 / 2
    boundaryExMILP.IsAssumption21 ∧
    (lamStar, rhoStar) ∈ boundaryExMILP.dualOptSet ∧
    0 < l ∧
    ‖lamK - lamStar‖ ≤ l ∧
    |rhoK - rhoStar| ≤ l ∧
    (lamK, rhoK + 2 * l) ∈ boundaryExMILP.dualOptSet ∧
    ¬ boundaryExMILP.PairSupportsExactPenalization lamK (rhoK + 2 * l) := by
  intro lamStar rhoStar l lamK rhoK
  have hA := boundaryExMILP_isAssumption21
  have hwStar : (lamStar, rhoStar) ∈ boundaryExMILP.dualOptSet :=
    thmExact_boundary_dualOpt_not_exact.2.1
  have hlam : ‖lamK - lamStar‖ ≤ l := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num [l])).mpr fun i ↦ ?_
    fin_cases i
    norm_num [lamK, lamStar, l]
  have hrho : |rhoK - rhoStar| ≤ l := by norm_num [rhoK, rhoStar, l]
  have hdmem : (lamK, rhoK + 2 * l) ∈ boundaryExMILP.dualOptSet := by
    rw [boundaryExMILP.mem_dualOptSet_iff_eq_optVal hA, boundaryExMILP_alDualFun_eq,
      boundaryExMILP_optVal]
    norm_num [lamK, rhoK, l]
  have halArgmin : (bx1, (0 : Fin 1 → ℝ)) ∈ boundaryExMILP.alArgmin lamK (rhoK + 2 * l) := by
    rw [TwoBlockMILP.mem_alArgmin_iff]
    refine ⟨mem_boundaryExMILP_X_iff.mpr (Or.inr rfl), mem_boundaryExMILP_Z_iff.mpr rfl,
      fun x' hx' z' hz' ↦ ?_⟩
    rw [mem_boundaryExMILP_X_iff] at hx'
    rw [mem_boundaryExMILP_Z_iff] at hz'
    subst hz'
    rw [boundaryExMILP_alFun_bx1]
    rcases hx' with rfl | rfl
    · rw [boundaryExMILP_alFun_bx0]; norm_num [lamK, rhoK, l]
    · rw [boundaryExMILP_alFun_bx1]
  have hnotExact : ¬ boundaryExMILP.PairSupportsExactPenalization lamK (rhoK + 2 * l) := by
    rw [TwoBlockMILP.pairSupportsExactPenalization_iff]
    intro heq
    exact bx1_not_primalArgmin (heq ▸ halArgmin)
  exact ⟨hA, hwStar, by norm_num [l], hlam, hrho, hdmem, hnotExact⟩

end ExactPenalizationCounterexamples

/-! ### 2. Counterexample for Reverse Norm Cut Upper-Lower Gap Stopping Criterion -/

section ReverseNormCutCounterexample

/-- Compact unit interval `Z = [0, 1] ⊆ ℝ¹` for the reverse norm cut counterexample. -/
def lipExZ : Set (Fin 1 → ℝ) := Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1)

/-- Linear first-stage objective `f(z) = 2 z₀`. -/
def lipExF (z : Fin 1 → ℝ) : ℝ := 2 * z 0

/-- Piecewise-linear `5`-Lipschitz second-stage objective
`Q(z) = min (2 + 5 z₀) (16 / 5 + z₀)`. -/
noncomputable def lipExQ (z : Fin 1 → ℝ) : ℝ := min (2 + 5 * z 0) ((16 / 5 : ℝ) + z 0)

/-- Explicit reverse norm cut iterate sequence starting at `z 0 = 1`, `z 1 = 0`, `z 2 = 7 / 25`,
and stabilizing at `z k = 0` for `k ≥ 3`. -/
noncomputable def lipExZSeq : ℕ → Fin 1 → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 0
  | 2 => fun _ ↦ 7 / 25
  | _ + 3 => fun _ ↦ 0

/-- Cutting-plane lower approximation values `t k` along `lipExZSeq`. -/
noncomputable def lipExTSeq (k : ℕ) : ℝ :=
  lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range k)) (lipExZSeq k)

/-- Upper bound sequence `ub k` along `lipExZSeq`. -/
noncomputable def lipExUbSeq : ℕ → ℝ
  | 0 => 0
  | 1 => lipExF (lipExZSeq 1) + lipExQ (lipExZSeq 1)
  | k + 2 => min (lipExUbSeq (k + 1)) (lipExF (lipExZSeq (k + 2)) + lipExQ (lipExZSeq (k + 2)))

/-- Tracked incumbent sequence `zBest k` along `lipExZSeq`. -/
noncomputable def lipExZBestSeq : ℕ → Fin 1 → ℝ
  | 0 => lipExZSeq 0
  | 1 => lipExZSeq 1
  | k + 2 =>
    if lipExF (lipExZSeq (k + 2)) + lipExQ (lipExZSeq (k + 2)) ≤ lipExUbSeq (k + 1) then
      lipExZSeq (k + 2)
    else lipExZBestSeq (k + 1)

private lemma mem_lipExZ_iff {z : Fin 1 → ℝ} : z ∈ lipExZ ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 := by
  change z ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1) ↔ 0 ≤ z 0 ∧ z 0 ≤ 1
  simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_one]

private lemma abs_min_sub_min_le_max (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha := abs_sub_le_iff.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
  have hb := abs_sub_le_iff.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
  rw [abs_le]
  rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2]
  · exact ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  · exact ⟨by linarith [hb.1, hb.2, h1, h2], by linarith [ha.1, ha.2, h1, h2]⟩
  · exact ⟨by linarith [ha.1, ha.2, h1, h2], by linarith [hb.1, hb.2, h1, h2]⟩
  · exact ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩

/-- `lipExQ` is globally `5`-Lipschitz with respect to `l1Norm` on `Fin 1 → ℝ`. -/
theorem lipExQ_lipschitz (u v : Fin 1 → ℝ) :
    |lipExQ u - lipExQ v| ≤ 5 * l1Norm (u - v) := by
  have h1 : |(2 + 5 * u 0) - (2 + 5 * v 0)| ≤ 5 * l1Norm (u - v) := by
    rw [l1Norm_def, Fin.sum_univ_one]
    have heq : (2 + 5 * u 0) - (2 + 5 * v 0) = 5 * (u 0 - v 0) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    rfl
  have h2 : |((16 / 5 : ℝ) + u 0) - ((16 / 5 : ℝ) + v 0)| ≤ 5 * l1Norm (u - v) := by
    rw [l1Norm_def, Fin.sum_univ_one]
    have heq : ((16 / 5 : ℝ) + u 0) - ((16 / 5 : ℝ) + v 0) = u 0 - v 0 := by ring
    rw [heq]
    simp only [Pi.sub_apply]
    linarith [abs_nonneg (u 0 - v 0)]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)

private lemma lipEx_cut0 (y : Fin 1 → ℝ) :
    reverseNormCut lipExQ 5 (lipExZSeq 0) y = 21 / 5 - 5 * |y 0 - 1| := by
  rw [reverseNormCut_def, l1Norm_def, Fin.sum_univ_one]
  norm_num [lipExQ, lipExZSeq]

private lemma lipEx_cut1 (y : Fin 1 → ℝ) :
    reverseNormCut lipExQ 5 (lipExZSeq 1) y = 2 - 5 * |y 0| := by
  rw [reverseNormCut_def, l1Norm_def, Fin.sum_univ_one]
  norm_num [lipExQ, lipExZSeq]

private lemma lipEx_cut2 (y : Fin 1 → ℝ) :
    reverseNormCut lipExQ 5 (lipExZSeq 2) y = 17 / 5 - 5 * |y 0 - 7 / 25| := by
  rw [reverseNormCut_def, l1Norm_def, Fin.sum_univ_one]
  norm_num [lipExQ, lipExZSeq]

/-- The explicit sequences `(lipExZSeq, lipExTSeq, lipExUbSeq, lipExZBestSeq)` form a valid
`IsReverseNormCutSeq` trajectory for `(lipExZ, lipExF, lipExQ, 5)`. -/
theorem lipEx_isReverseNormCutSeq :
    IsReverseNormCutSeq lipExZ lipExF lipExQ 5
      lipExZSeq lipExTSeq lipExUbSeq lipExZBestSeq := by
  refine ⟨mem_lipExZ_iff.mpr (by norm_num [lipExZSeq]), fun k hk ↦ ?_,
    fun _ _ ↦ rfl, rfl, ?_, rfl, ?_⟩
  · have hmem : lipExZSeq k ∈ lipExZ := by
      rw [mem_lipExZ_iff]
      rcases k with _ | _ | _ | k <;> norm_num [lipExZSeq]
    refine ⟨hmem, fun y hy ↦ ?_⟩
    rw [mem_lipExZ_iff] at hy
    have hne : (Finset.image lipExZSeq (Finset.range k)).Nonempty :=
      ⟨lipExZSeq 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)⟩
    rcases k with _ | _ | _ | k
    · omega
    · have hlhs : lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range 1))
          (lipExZSeq 1) ≤ -4 / 5 := by
        rw [lowerApprox_le_iff _ _ hne]
        intro w hw
        simp only [Finset.mem_image, Finset.mem_range] at hw
        rcases hw with ⟨i, hi, rfl⟩
        interval_cases i
        rw [lipEx_cut0]
        norm_num [lipExZSeq]
      have hcut : 21 / 5 - 5 * |y 0 - 1| ≤
          lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range 1)) y := by
        rw [← lipEx_cut0]
        exact reverseNormCut_le_lowerApprox lipExQ 5
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) y
      rw [abs_of_nonpos (by linarith [hy.2])] at hcut
      have hf1 : lipExF (lipExZSeq 1) = 0 := by norm_num [lipExF, lipExZSeq]
      have hfy : lipExF y = 2 * y 0 := rfl
      linarith [hy.1]
    · have hlhs : lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range 2))
          (lipExZSeq 2) ≤ 3 / 5 := by
        rw [lowerApprox_le_iff _ _ hne]
        intro w hw
        simp only [Finset.mem_image, Finset.mem_range] at hw
        rcases hw with ⟨i, hi, rfl⟩
        interval_cases i
        · rw [lipEx_cut0]; norm_num [lipExZSeq]
        · rw [lipEx_cut1]; norm_num [lipExZSeq]
      have hf2 : lipExF (lipExZSeq 2) = 14 / 25 := by norm_num [lipExF, lipExZSeq]
      have hfy : lipExF y = 2 * y 0 := rfl
      rcases le_total (y 0) (7 / 25) with hle | hge
      · have hcut : 2 - 5 * |y 0| ≤
            lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range 2)) y := by
          rw [← lipEx_cut1]
          exact reverseNormCut_le_lowerApprox lipExQ 5
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) y
        rw [abs_of_nonneg hy.1] at hcut
        linarith
      · have hcut : 21 / 5 - 5 * |y 0 - 1| ≤
            lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range 2)) y := by
          rw [← lipEx_cut0]
          exact reverseNormCut_le_lowerApprox lipExQ 5
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) y
        rw [abs_of_nonpos (by linarith [hy.2])] at hcut
        linarith
    · have hlhs : lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range (k + 3)))
          (lipExZSeq (k + 3)) ≤ 2 := by
        rw [lowerApprox_le_iff _ _ hne]
        intro w hw
        simp only [Finset.mem_image, Finset.mem_range] at hw
        rcases hw with ⟨i, _, rfl⟩
        rcases i with _ | _ | _ | i
        · rw [lipEx_cut0]; norm_num [lipExZSeq]
        · rw [lipEx_cut1]; norm_num [lipExZSeq]
        · rw [lipEx_cut2]; norm_num [lipExZSeq]
        · change reverseNormCut lipExQ 5 (lipExZSeq 1) (lipExZSeq (k + 3)) ≤ 2
          rw [lipEx_cut1]; norm_num [lipExZSeq]
      have hf3 : lipExF (lipExZSeq (k + 3)) = 0 := by norm_num [lipExF, lipExZSeq]
      have hfy : lipExF y = 2 * y 0 := rfl
      rcases le_total (y 0) (7 / 25) with hle1 | hge1
      · have hcut : 17 / 5 - 5 * |y 0 - 7 / 25| ≤
            lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range (k + 3))) y := by
          rw [← lipEx_cut2]
          exact reverseNormCut_le_lowerApprox lipExQ 5
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) y
        rw [abs_of_nonpos (by linarith)] at hcut
        linarith [hy.1]
      · rcases le_total (y 0) (14 / 25) with hle2 | hge2
        · have hcut : 17 / 5 - 5 * |y 0 - 7 / 25| ≤
              lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range (k + 3))) y := by
            rw [← lipEx_cut2]
            exact reverseNormCut_le_lowerApprox lipExQ 5
              (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) y
          rw [abs_of_nonneg (by linarith)] at hcut
          linarith
        · have hcut : 21 / 5 - 5 * |y 0 - 1| ≤
              lowerApprox lipExQ 5 (Finset.image lipExZSeq (Finset.range (k + 3))) y := by
            rw [← lipEx_cut0]
            exact reverseNormCut_le_lowerApprox lipExQ 5
              (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) y
          rw [abs_of_nonpos (by linarith [hy.2])] at hcut
          linarith
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl

/-- The global minimum value of `lipExF + lipExQ` on `lipExZ` is `2`. -/
theorem lipEx_sInf_eq : sInf ((fun w ↦ lipExF w + lipExQ w) '' lipExZ) = 2 := by
  have hmem1 : lipExZSeq 1 ∈ lipExZ := mem_lipExZ_iff.mpr (by norm_num [lipExZSeq])
  have hval1 : lipExF (lipExZSeq 1) + lipExQ (lipExZSeq 1) = 2 := by
    norm_num [lipExF, lipExQ, lipExZSeq]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨2, fun _ ⟨w, hw, hweq⟩ ↦ ?_⟩ ⟨lipExZSeq 1, hmem1, hval1⟩
    rw [← hweq]
    rw [mem_lipExZ_iff] at hw
    simp only [lipExF, lipExQ]
    rcases le_total (2 + 5 * w 0) ((16 / 5 : ℝ) + w 0) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · refine le_csInf ⟨2, ⟨lipExZSeq 1, hmem1, hval1⟩⟩ fun _ ⟨w, hw, hweq⟩ ↦ ?_
    rw [← hweq]
    rw [mem_lipExZ_iff] at hw
    simp only [lipExF, lipExQ]
    rcases le_total (2 + 5 * w 0) ((16 / 5 : ℝ) + w 0) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

/-- Counterexample showing that at tolerance `eps = 1`, the reverse norm cut procedure reaches
`ub 2 - (f (z 2) + t 2) ≤ eps` at iteration `k = 2` (and did not at `k = 1`), yet the current
iterate `z 2` fails `eps`-optimality (`3.96 > 2 + 1`), whereas the tracked incumbent `zBest 2` is
globally optimal. -/
theorem alg21_ubGap_iterate_not_epsOpt :
    IsCompact lipExZ ∧
    Continuous lipExF ∧
    (0 : ℝ) < 5 ∧
    (0 : ℝ) < 1 ∧
    (∀ u ∈ lipExZ, ∀ v ∈ lipExZ, |lipExQ u - lipExQ v| ≤ (5 : ℝ) * l1Norm (u - v)) ∧
    IsReverseNormCutSeq lipExZ lipExF lipExQ 5
      lipExZSeq lipExTSeq lipExUbSeq lipExZBestSeq ∧
    (1 : ℝ) < lipExUbSeq 1 - (lipExF (lipExZSeq 1) + lipExTSeq 1) ∧
    lipExUbSeq 2 - (lipExF (lipExZSeq 2) + lipExTSeq 2) ≤ 1 ∧
    sInf ((fun w ↦ lipExF w + lipExQ w) '' lipExZ) + 1 <
      lipExF (lipExZSeq 2) + lipExQ (lipExZSeq 2) ∧
    lipExZBestSeq 2 ∈ lipExZ ∧
    lipExF (lipExZBestSeq 2) + lipExQ (lipExZBestSeq 2) ≤
      sInf ((fun w ↦ lipExF w + lipExQ w) '' lipExZ) + 1 := by
  have hcont : Continuous lipExF := by
    rw [show lipExF = fun z : Fin 1 → ℝ ↦ 2 * z 0 from rfl]
    exact continuous_const.mul (continuous_apply 0)
  have ht1 : lipExTSeq 1 = -4 / 5 := by
    rw [lipExTSeq]
    have hne : (Finset.image lipExZSeq (Finset.range 1)).Nonempty :=
      ⟨lipExZSeq 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
    refine le_antisymm ?_ ?_
    · rw [lowerApprox_le_iff _ _ hne]
      intro w hw
      simp only [Finset.mem_image, Finset.mem_range] at hw
      rcases hw with ⟨i, hi, rfl⟩
      interval_cases i
      rw [lipEx_cut0]; norm_num [lipExZSeq]
    · rw [← show reverseNormCut lipExQ 5 (lipExZSeq 0) (lipExZSeq 1) = -4 / 5 by
        rw [lipEx_cut0]; norm_num [lipExZSeq]]
      exact reverseNormCut_le_lowerApprox lipExQ 5
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) _
  have ht2 : lipExTSeq 2 = 3 / 5 := by
    rw [lipExTSeq]
    have hne : (Finset.image lipExZSeq (Finset.range 2)).Nonempty :=
      ⟨lipExZSeq 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
    refine le_antisymm ?_ ?_
    · rw [lowerApprox_le_iff _ _ hne]
      intro w hw
      simp only [Finset.mem_image, Finset.mem_range] at hw
      rcases hw with ⟨i, hi, rfl⟩
      interval_cases i
      · rw [lipEx_cut0]; norm_num [lipExZSeq]
      · rw [lipEx_cut1]; norm_num [lipExZSeq]
    · rw [← show reverseNormCut lipExQ 5 (lipExZSeq 0) (lipExZSeq 2) = 3 / 5 by
        rw [lipEx_cut0]; norm_num [lipExZSeq]]
      exact reverseNormCut_le_lowerApprox lipExQ 5
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) _
  have hub1 : lipExUbSeq 1 = 2 := by
    simp only [lipExUbSeq, lipExF, lipExQ, lipExZSeq]
    norm_num
  have hobj2 : lipExF (lipExZSeq 2) + lipExQ (lipExZSeq 2) = 99 / 25 := by
    simp only [lipExF, lipExQ, lipExZSeq]
    norm_num
  have hub2 : lipExUbSeq 2 = 2 := by
    change min (lipExUbSeq 1) (lipExF (lipExZSeq 2) + lipExQ (lipExZSeq 2)) = 2
    rw [hub1, hobj2]
    norm_num
  have hzbest2 : lipExZBestSeq 2 = lipExZSeq 1 := by
    change (if lipExF (lipExZSeq 2) + lipExQ (lipExZSeq 2) ≤ lipExUbSeq 1 then
      lipExZSeq 2 else lipExZBestSeq 1) = lipExZSeq 1
    rw [hobj2, hub1]
    split_ifs with hle
    · linarith
    · rfl
  refine ⟨isCompact_Icc, hcont, by norm_num, by norm_num, fun u _ v _ ↦ lipExQ_lipschitz u v,
    lipEx_isReverseNormCutSeq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hub1, ht1]; norm_num [lipExF, lipExZSeq]
  · rw [hub2, ht2]; norm_num [lipExF, lipExZSeq]
  · rw [lipEx_sInf_eq, hobj2]; norm_num
  · rw [hzbest2]; exact mem_lipExZ_iff.mpr (by norm_num [lipExZSeq])
  · rw [hzbest2, lipEx_sInf_eq]; norm_num [lipExF, lipExQ, lipExZSeq]

end ReverseNormCutCounterexample

/-! ### 3. Nontrivial Mixed-Integer Non-Vacuity Witnesses -/

section NontrivialNonVacuity

/-- First `x`-block vertex `(3/2, 0)` of `nontrivialMILP` (non-integer continuous coordinate). -/
noncomputable def nxA : Fin 2 → ℝ := fun | 0 => 3 / 2 | 1 => 0

/-- Second `x`-block vertex `(1/2, 1)` of `nontrivialMILP` (primal-optimal `x` coordinate). -/
noncomputable def nxB : Fin 2 → ℝ := fun | 0 => 1 / 2 | 1 => 1

/-- First `z`-block vertex `(5/2, 0)` of `nontrivialMILP` (non-integer continuous coordinate). -/
noncomputable def nzA : Fin 2 → ℝ := fun | 0 => 5 / 2 | 1 => 0

/-- Second `z`-block vertex `(3/2, 1)` of `nontrivialMILP` (primal-optimal `z` coordinate). -/
noncomputable def nzB : Fin 2 → ℝ := fun | 0 => 3 / 2 | 1 => 1

/-- Third `z`-block vertex `(1/2, 2)` of `nontrivialMILP` (second feasible `z` coordinate). -/
noncomputable def nzC : Fin 2 → ℝ := fun | 0 => 1 / 2 | 1 => 2

private def nE : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
private def nf : Fin 1 → ℚ := fun _ ↦ 3 / 2
private def nG : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
private def nh : Fin 1 → ℚ := fun _ ↦ 5 / 2

/-- Non-degenerate mixed-integer two-block MILP in `TwoBlockMILP 1 2 2` with one continuous and
one integer variable in each block (`x₀ + x₁ = 3/2`, `z₀ + z₁ = 5/2`), nontrivial rational
coupling `A = [-2, 2]`, `B = [-2, 2]`, and rational objectives `c = (2, 1)`, `g = (1, 3)`. -/
def nontrivialMILP : TwoBlockMILP 1 2 2 where
  c := fun | 0 => 2 | 1 => 1
  g := fun | 0 => 1 | 1 => 3
  A := Matrix.of fun _ j ↦ match j with | 0 => -2 | 1 => 2
  B := Matrix.of fun _ j ↦ match j with | 0 => -2 | 1 => 2
  X := milConstraintSet nE nf (trailingCoords 2 1)
  Z := milConstraintSet nG nh (trailingCoords 2 1)

private lemma mem_nontrivialMILP_X_iff {x : Fin 2 → ℝ} :
    x ∈ nontrivialMILP.X ↔ x = nxA ∨ x = nxB := by
  change x ∈ milConstraintSet nE nf (trailingCoords 2 1) ↔ x = nxA ∨ x = nxB
  rw [mem_milConstraintSet_iff, mem_mixedIntPoints_iff]
  constructor
  · rintro ⟨hnn, hint, heq⟩
    obtain ⟨k, hk⟩ := hint 1 (by rw [mem_trailingCoords_iff]; decide)
    have hsum : x 0 + x 1 = 3 / 2 := by
      have h0 := congrFun heq 0
      simpa [nE, nf, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hk0 : 0 ≤ k := by
      have h1 : (0 : ℝ) ≤ (k : ℝ) := hk.symm ▸ hnn 1
      exact_mod_cast h1
    have hk1 : k < 2 := by
      have h1 : (k : ℝ) < 2 := by linarith [hnn 0]
      exact_mod_cast h1
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · left
      have hx1 : x 1 = 0 := by simpa using hk.symm
      have hx0 : x 0 = 3 / 2 := by linarith
      ext j; fin_cases j
      · exact hx0
      · exact hx1
    · right
      have hx1 : x 1 = 1 := by simpa using hk.symm
      have hx0 : x 0 = 1 / 2 := by linarith
      ext j; fin_cases j
      · exact hx0
      · exact hx1
  · rintro (rfl | rfl)
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [nxA], fun j hj ↦ ?_, ?_⟩
      · rw [mem_trailingCoords_iff] at hj
        fin_cases j
        · exact absurd hj (by decide)
        · exact ⟨0, by simp [nxA]⟩
      · ext i; fin_cases i
        simp [nE, nf, nxA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [nxB], fun j hj ↦ ?_, ?_⟩
      · rw [mem_trailingCoords_iff] at hj
        fin_cases j
        · exact absurd hj (by decide)
        · exact ⟨1, by simp [nxB]⟩
      · ext i; fin_cases i
        simp [nE, nf, nxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num

private lemma mem_nontrivialMILP_Z_iff {z : Fin 2 → ℝ} :
    z ∈ nontrivialMILP.Z ↔ z = nzA ∨ z = nzB ∨ z = nzC := by
  change z ∈ milConstraintSet nG nh (trailingCoords 2 1) ↔ z = nzA ∨ z = nzB ∨ z = nzC
  rw [mem_milConstraintSet_iff, mem_mixedIntPoints_iff]
  constructor
  · rintro ⟨hnn, hint, heq⟩
    obtain ⟨k, hk⟩ := hint 1 (by rw [mem_trailingCoords_iff]; decide)
    have hsum : z 0 + z 1 = 5 / 2 := by
      have h0 := congrFun heq 0
      simpa [nG, nh, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hk0 : 0 ≤ k := by
      have h1 : (0 : ℝ) ≤ (k : ℝ) := hk.symm ▸ hnn 1
      exact_mod_cast h1
    have hk2 : k < 3 := by
      have h1 : (k : ℝ) < 3 := by linarith [hnn 0]
      exact_mod_cast h1
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · left
      have hz1 : z 1 = 0 := by simpa using hk.symm
      have hz0 : z 0 = 5 / 2 := by linarith
      ext j; fin_cases j
      · exact hz0
      · exact hz1
    · right; left
      have hz1 : z 1 = 1 := by simpa using hk.symm
      have hz0 : z 0 = 3 / 2 := by linarith
      ext j; fin_cases j
      · exact hz0
      · exact hz1
    · right; right
      have hz1 : z 1 = 2 := by simpa using hk.symm
      have hz0 : z 0 = 1 / 2 := by linarith
      ext j; fin_cases j
      · exact hz0
      · exact hz1
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [nzA], fun j hj ↦ ?_, ?_⟩
      · rw [mem_trailingCoords_iff] at hj
        fin_cases j
        · exact absurd hj (by decide)
        · exact ⟨0, by simp [nzA]⟩
      · ext i; fin_cases i
        simp [nG, nh, nzA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [nzB], fun j hj ↦ ?_, ?_⟩
      · rw [mem_trailingCoords_iff] at hj
        fin_cases j
        · exact absurd hj (by decide)
        · exact ⟨1, by simp [nzB]⟩
      · ext i; fin_cases i
        simp [nG, nh, nzB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [nzC], fun j hj ↦ ?_, ?_⟩
      · rw [mem_trailingCoords_iff] at hj
        fin_cases j
        · exact absurd hj (by decide)
        · exact ⟨2, by simp [nzC]⟩
      · ext i; fin_cases i
        simp [nG, nh, nzC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num

private lemma nontrivialMILP_res_eq (x z : Fin 2 → ℝ) :
    nontrivialMILP.residual x z = fun _ ↦ -2 * x 0 + 2 * x 1 + (-2 * z 0 + 2 * z 1) := by
  rw [TwoBlockMILP.residual_def]; ext i; fin_cases i
  simp [nontrivialMILP, TwoBlockMILP.aReal_apply, TwoBlockMILP.bReal_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma nontrivialMILP_obj_eq (x z : Fin 2 → ℝ) :
    nontrivialMILP.obj x z = 2 * x 0 + x 1 + (z 0 + 3 * z 1) := by
  rw [TwoBlockMILP.obj_def]
  simp [nontrivialMILP, TwoBlockMILP.cReal_apply, TwoBlockMILP.gReal_apply,
    dotProduct, Fin.sum_univ_two]

/-- `nontrivialMILP` satisfies the standing feasibility, compactness, and MIL-representability
assumptions. -/
theorem nontrivialMILP_isAssumption21 : nontrivialMILP.IsAssumption21 := by
  rw [TwoBlockMILP.isAssumption21_iff]
  refine ⟨⟨(nxB, nzB), mem_nontrivialMILP_X_iff.mpr (Or.inr rfl),
      mem_nontrivialMILP_Z_iff.mpr (Or.inr (Or.inl rfl)), ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [nontrivialMILP_res_eq]; ext i; norm_num [nxB, nzB]
  · rw [show nontrivialMILP.X = {nxA, nxB} from Set.ext fun _ ↦ mem_nontrivialMILP_X_iff]
    exact (Set.finite_singleton nxB |>.insert nxA).isCompact
  · rw [show nontrivialMILP.Z = {nzA, nzB, nzC} from Set.ext fun _ ↦ mem_nontrivialMILP_Z_iff]
    exact ((Set.finite_singleton nzC |>.insert nzB).insert nzA).isCompact
  · rw [isMILRepresentable_iff]
    exact ⟨1, 1, nE, nf, by omega, rfl⟩
  · rw [isMILRepresentable_iff]
    exact ⟨1, 1, nG, nh, by omega, rfl⟩

private lemma nontrivialMILP_couplingFeasible :
    nontrivialMILP.CouplingFeasible = {(nxA, nzC), (nxB, nzB)} := by
  ext ⟨x, z⟩
  rw [TwoBlockMILP.mem_couplingFeasible_iff, mem_nontrivialMILP_X_iff, mem_nontrivialMILP_Z_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl | rfl, hres⟩ <;> rw [nontrivialMILP_res_eq] at hres
    · have h0 := congrFun hres 0; norm_num [nxA, nzA] at h0
    · have h0 := congrFun hres 0; norm_num [nxA, nzB] at h0
    · exact Or.inl ⟨rfl, rfl⟩
    · have h0 := congrFun hres 0; norm_num [nxB, nzA] at h0
    · exact Or.inr ⟨rfl, rfl⟩
    · have h0 := congrFun hres 0; norm_num [nxB, nzC] at h0
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl),
        by rw [nontrivialMILP_res_eq]; ext i; norm_num [nxA, nzC]⟩
    · exact ⟨Or.inr rfl, Or.inr (Or.inl rfl),
        by rw [nontrivialMILP_res_eq]; ext i; norm_num [nxB, nzB]⟩

private lemma nontrivialMILP_optVal : nontrivialMILP.optVal = 13 / 2 := by
  have hA := nontrivialMILP_isAssumption21
  refine le_antisymm ?_ ?_
  · have hobj : nontrivialMILP.obj nxB nzB = 13 / 2 := by
      rw [nontrivialMILP_obj_eq]; norm_num [nxB, nzB]
    rw [← hobj]
    exact nontrivialMILP.optVal_le_of_feasible hA
      (nontrivialMILP_couplingFeasible ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · refine nontrivialMILP.le_optVal_of_forall hA fun x z hf ↦ ?_
    rw [nontrivialMILP_couplingFeasible] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [nontrivialMILP_obj_eq] <;> norm_num [nxA, nxB, nzB, nzC]

private lemma nontrivialMILP_primalArgmin :
    nontrivialMILP.primalArgmin = {(nxB, nzB)} := by
  have hA := nontrivialMILP_isAssumption21
  ext ⟨x, z⟩
  rw [TwoBlockMILP.mem_primalArgmin_iff, nontrivialMILP.isPrimalOptimal_iff_obj_eq_optVal hA,
    nontrivialMILP_couplingFeasible, nontrivialMILP_optVal]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hobj⟩
    · rw [nontrivialMILP_obj_eq] at hobj; norm_num [nxA, nzC] at hobj
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨Or.inr ⟨rfl, rfl⟩, by rw [nontrivialMILP_obj_eq]; norm_num [nxB, nzB]⟩

private lemma nontrivialMILP_exactPenalization {rho : ℝ} (hrho : 1 / 2 < rho) :
    nontrivialMILP.PairSupportsExactPenalization 0 rho := by
  rw [TwoBlockMILP.pairSupportsExactPenalization_iff, nontrivialMILP_primalArgmin]
  have hal_BB : nontrivialMILP.alFun nxB nzB 0 rho = 13 / 2 := by
    rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
      zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
    norm_num [nxB, nzB]
  have hgt : ∀ x ∈ nontrivialMILP.X, ∀ z ∈ nontrivialMILP.Z, (x, z) ≠ (nxB, nzB) →
      13 / 2 < nontrivialMILP.alFun x z 0 rho := by
    intro x hx z hz hne
    rw [mem_nontrivialMILP_X_iff] at hx
    rw [mem_nontrivialMILP_Z_iff] at hz
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl
    · rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
        zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxA, nzA]; linarith
    · rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
        zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxA, nzB]; linarith
    · rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
        zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxA, nzC]
    · rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
        zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxB, nzA]; linarith
    · exact False.elim (hne rfl)
    · rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
        zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxB, nzC]; linarith
  ext ⟨x, z⟩
  rw [Set.mem_singleton_iff, Prod.mk.injEq, TwoBlockMILP.mem_alArgmin_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨mem_nontrivialMILP_X_iff.mpr (Or.inr rfl),
      mem_nontrivialMILP_Z_iff.mpr (Or.inr (Or.inl rfl)), fun x' hx' z' hz' ↦ ?_⟩
    by_cases hne : (x', z') = (nxB, nzB)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne; exact le_rfl
    · rw [hal_BB]; exact (hgt x' hx' z' hz' hne).le
  · rintro ⟨hx, hz, hmin⟩
    by_contra hne
    have h1 := hmin nxB (mem_nontrivialMILP_X_iff.mpr (Or.inr rfl))
      nzB (mem_nontrivialMILP_Z_iff.mpr (Or.inr (Or.inl rfl)))
    linarith [hgt x hx z hz (fun h ↦ hne (Prod.mk.inj h))]

private lemma nontrivialMILP_diamLinfty_X_le : diamLinfty nontrivialMILP.X ≤ 1 := by
  rw [diamLinfty_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
  rw [mem_nontrivialMILP_X_iff] at hx₁ hx₂
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;>
    fin_cases j <;> norm_num [nxA, nxB]

private lemma nontrivialMILP_diamLinfty_Z_le : diamLinfty nontrivialMILP.Z ≤ 2 := by
  rw [diamLinfty_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
  rw [mem_nontrivialMILP_Z_iff] at hz₁ hz₂
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_
  rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with rfl | rfl | rfl <;>
    fin_cases j <;> norm_num [nzA, nzB, nzC]

private lemma nontrivialMILP_Z_subset_ball :
    nontrivialMILP.Z ⊆ closedL1Ball 0 (5 / 2) := by
  intro z hz
  rw [mem_closedL1Ball_iff, sub_zero, l1Norm_def, Fin.sum_univ_two]
  rw [mem_nontrivialMILP_Z_iff] at hz
  rcases hz with rfl | rfl | rfl <;> norm_num [nzA, nzB, nzC]

/-- Genuine mixed-integer structure witness for `nontrivialMILP`: both `X` and `Z` contain points
with non-integer continuous coordinates and multiple distinct integer coordinates, coupling has
multiple feasible points, `optVal = 13 / 2`, and exact penalization holds at `0` for
`rho > 1 / 2`. -/
theorem nontrivialMILP_mixedInt_witness :
    nontrivialMILP.IsAssumption21 ∧
    nxA ∈ nontrivialMILP.X ∧ nxB ∈ nontrivialMILP.X ∧
    (¬ ∃ k : ℤ, (k : ℝ) = nxA 0) ∧ nxA 1 ≠ nxB 1 ∧
    nzA ∈ nontrivialMILP.Z ∧ nzB ∈ nontrivialMILP.Z ∧ nzC ∈ nontrivialMILP.Z ∧
    (¬ ∃ k : ℤ, (k : ℝ) = nzA 0) ∧ nzA 1 ≠ nzC 1 ∧
    (nxA, nzC) ∈ nontrivialMILP.CouplingFeasible ∧
    (nxB, nzB) ∈ nontrivialMILP.CouplingFeasible ∧
    nontrivialMILP.optVal = 13 / 2 ∧
    (∀ rho : ℝ, 1 / 2 < rho → nontrivialMILP.PairSupportsExactPenalization 0 rho) := by
  refine ⟨nontrivialMILP_isAssumption21,
    mem_nontrivialMILP_X_iff.mpr (Or.inl rfl),
    mem_nontrivialMILP_X_iff.mpr (Or.inr rfl),
    ?_, by norm_num [nxA, nxB],
    mem_nontrivialMILP_Z_iff.mpr (Or.inl rfl),
    mem_nontrivialMILP_Z_iff.mpr (Or.inr (Or.inl rfl)),
    mem_nontrivialMILP_Z_iff.mpr (Or.inr (Or.inr rfl)),
    ?_, by norm_num [nzA, nzC],
    nontrivialMILP_couplingFeasible ▸ Set.mem_insert _ _,
    nontrivialMILP_couplingFeasible ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _),
    nontrivialMILP_optVal,
    fun _ hrho ↦ nontrivialMILP_exactPenalization hrho⟩
  · rintro ⟨k, hk⟩
    have h1 : ((1 : ℤ) : ℝ) < (k : ℝ) := by rw [hk]; norm_num [nxA]
    have h2 : (k : ℝ) < ((2 : ℤ) : ℝ) := by rw [hk]; norm_num [nxA]
    have hk1 : (1 : ℤ) < k := Int.cast_lt.mp h1
    have hk2 : k < (2 : ℤ) := Int.cast_lt.mp h2
    omega
  · rintro ⟨k, hk⟩
    have h1 : ((2 : ℤ) : ℝ) < (k : ℝ) := by rw [hk]; norm_num [nzA]
    have h2 : (k : ℝ) < ((3 : ℤ) : ℝ) := by rw [hk]; norm_num [nzA]
    have hk1 : (2 : ℤ) < k := Int.cast_lt.mp h1
    have hk2 : k < (3 : ℤ) := Int.cast_lt.mp h2
    omega

/-- Joint non-vacuity witness showing that the hypotheses and conclusions of both
exact-penalization and large-penalty AUSAL theorems are jointly satisfiable on
`nontrivialMILP`. -/
theorem nontrivialMILP_ausal_nonvacuous :
    nontrivialMILP.IsAssumption21 ∧
    (∃ z t ub zBest T xStar zStar,
      z 0 = nzA ∧
      IsAUSALRun nontrivialMILP 0 2 1 z t ub zBest T xStar zStar ∧
      (T : ℝ) ≤ (1 + 4 * 2 * matrixL1OpNorm nontrivialMILP.bReal * (5 / 2) / 1) ^ 2 ∧
      nontrivialMILP.IsEpsSolution xStar zStar 1) ∧
    (let rho : ℝ :=
      (l1Norm nontrivialMILP.cReal * diamLinfty nontrivialMILP.X +
        l1Norm nontrivialMILP.gReal * diamLinfty nontrivialMILP.Z) / 1 +
      ‖(0 : Fin 1 → ℝ)‖ + 1
    0 < rho ∧ ‖(0 : Fin 1 → ℝ)‖ ≤ rho ∧
    ∃ z t ub zBest T xStar zStar,
      z 0 = nzA ∧
      IsAUSALRun nontrivialMILP 0 rho 1 z t ub zBest T xStar zStar ∧
      1 ≤ T ∧
      (T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm nontrivialMILP.bReal * (5 / 2) / 1) ^ 2 ∧
      nontrivialMILP.IsEpsSolution xStar zStar 1) := by
  have hA := nontrivialMILP_isAssumption21
  have hzA : nzA ∈ nontrivialMILP.Z := mem_nontrivialMILP_Z_iff.mpr (Or.inl rfl)
  have hExact := ausal_exactPenalization_epsSolution nontrivialMILP hA
    (lam := 0) (rho := 2) (eps := 1) (by simp)
    (nontrivialMILP_exactPenalization (by norm_num))
    one_pos hzA (by norm_num) nontrivialMILP_Z_subset_ball
  obtain ⟨hrho_pos, hnorm_le, _, z, t, ub, zBest, T, xStar, zStar, hz0, hRun, hT1, hTbd, hEps⟩ :=
    ausal_penalty_epsSolution nontrivialMILP hA 0 one_pos
      (zBar₀ := 0) (z₀ := nzA) (R := 5 / 2) (by norm_num) nontrivialMILP_Z_subset_ball hzA
  exact ⟨hA, hExact, hrho_pos, hnorm_le, z, t, ub, zBest, T, xStar, zStar,
    hz0, hRun, hT1, hTbd, hEps⟩

/-- Joint non-vacuity witness showing that `IsADMMSeq`, `IsADMMDualAssumption`, and every
hypothesis and conclusion of the ADMM complexity and finite-convergence theorems are jointly
satisfiable on `nontrivialMILP`. -/
theorem nontrivialMILP_admm_nonvacuous :
    ∃ x z t mu beta,
      let rhoUnder : ℝ := 22
      let rhoBar : ℝ := 32
      nontrivialMILP.IsAssumption21 ∧
      IsADMMSeq nontrivialMILP x z t mu beta ∧
      IsADMMDualAssumption nontrivialMILP mu beta rhoUnder rhoBar ∧
      1 < rhoUnder ∧
      nontrivialMILP.PairSupportsExactPenalization 0 (rhoUnder - 1) ∧
      (∀ k ≥ 1, rhoUnder ≤ beta k - ‖mu k‖) ∧
      nontrivialMILP.Z ⊆ closedL1Ball 0 (5 / 2) ∧
      2 * (l1Norm nontrivialMILP.cReal * diamLinfty nontrivialMILP.X +
        l1Norm nontrivialMILP.gReal * diamLinfty nontrivialMILP.Z) / 1 ≤ rhoUnder ∧
      rhoBar ≤ (3 / 2 : ℝ) * rhoUnder - 1 ∧
      (l1Norm nontrivialMILP.cReal * diamLinfty nontrivialMILP.X +
        l1Norm nontrivialMILP.gReal * diamLinfty nontrivialMILP.Z) / 1 + 1 ≤ rhoUnder ∧
      (∃ K : ℕ, 1 ≤ K ∧
        (K : ℝ) ≤ (1 + 2 * (rhoUnder + rhoBar) * matrixL1OpNorm nontrivialMILP.bReal *
          (5 / 2) / 1) ^ 2 ∧
        nontrivialMILP.optVal - (nontrivialMILP.gReal ⬝ᵥ z K + t K) ≤ 1 ∧
        nontrivialMILP.gReal ⬝ᵥ z K + nontrivialMILP.penaltyValueFun rhoUnder (z K) -
          nontrivialMILP.optVal ≤ 1 ∧
        l1Norm (nontrivialMILP.residual (x (K + 1)) (z K)) ≤ 1 ∧
        nontrivialMILP.obj (x (K + 1)) (z K) ≤
          nontrivialMILP.optVal + 1 +
            l1Norm nontrivialMILP.cReal * diamLinfty nontrivialMILP.X) ∧
      (∃ K ≥ 1, nontrivialMILP.IsEpsSolution (x (K + 1)) (z K) 1) := by
  have hA := nontrivialMILP_isAssumption21
  have hzA : nzA ∈ nontrivialMILP.Z := mem_nontrivialMILP_Z_iff.mpr (Or.inl rfl)
  let muLo : Fin 1 → ℝ := fun _ ↦ -2
  let muHi : Fin 1 → ℝ := fun _ ↦ 2
  have hbox : ∀ i, muLo i ≤ muHi i := fun i ↦ by norm_num [muLo, muHi]
  have hmax : max ‖muLo‖ ‖muHi‖ = 2 := by
    have h1 : ‖muLo‖ = 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · norm_num [muLo]
      · simp [muLo]
    have h2 : ‖muHi‖ = 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · norm_num [muHi]
      · simp [muHi]
    rw [h1, h2, max_self]
  obtain ⟨_, x, z, t, mu, beta, _, hmu1, hbeta1, hSeq, hmu_upd, hbeta_upd, hDual⟩ :=
    exists_projectedUpdate_isADMMDualAssumption nontrivialMILP hA hzA muLo muHi (0 : Fin 1 → ℝ)
      hbox (rhoUnder := 22) (betaBar := 30) (beta₁ := 25) (gamma := 2) (by norm_num)
      (nontrivialMILP_exactPenalization (by norm_num)) (by rw [hmax]; norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hrhoBar_eq : (30 : ℝ) + max ‖(0 : Fin 1 → ℝ)‖ (max ‖muLo‖ ‖muHi‖) = 32 := by
    rw [hmax]; simp; norm_num
  rw [hrhoBar_eq] at hDual
  have hlowAll : ∀ k ≥ 1, (22 : ℝ) ≤ beta k - ‖mu k‖ := by
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hgt
    · rw [hmu1, hbeta1]; simp; norm_num
    · obtain ⟨j, hj, rfl⟩ : ∃ j ≥ 1, k = j + 1 := ⟨k - 1, by omega, by omega⟩
      have hbk : beta (j + 1) = 30 := hbeta_upd j hj
      have hmk : ‖mu (j + 1)‖ ≤ 2 := by
        rw [hmu_upd j hj, ← hmax]
        exact norm_boxClamp_le muLo muHi _ hbox
      linarith
  have hc_norm : l1Norm nontrivialMILP.cReal = 3 := by
    rw [l1Norm_def, Fin.sum_univ_two]
    simp [nontrivialMILP, TwoBlockMILP.cReal_apply]; norm_num
  have hg_norm : l1Norm nontrivialMILP.gReal = 4 := by
    rw [l1Norm_def, Fin.sum_univ_two]
    simp [nontrivialMILP, TwoBlockMILP.gReal_apply]; norm_num
  have hdiam_bd : l1Norm nontrivialMILP.cReal * diamLinfty nontrivialMILP.X +
      l1Norm nontrivialMILP.gReal * diamLinfty nontrivialMILP.Z ≤ 11 := by
    rw [hc_norm, hg_norm]
    linarith [nontrivialMILP_diamLinfty_X_le, nontrivialMILP_diamLinfty_Z_le]
  have hExactPrev : nontrivialMILP.PairSupportsExactPenalization 0 ((22 : ℝ) - 1) :=
    nontrivialMILP_exactPenalization (by norm_num)
  have h43_diam : 2 * (l1Norm nontrivialMILP.cReal * diamLinfty nontrivialMILP.X +
      l1Norm nontrivialMILP.gReal * diamLinfty nontrivialMILP.Z) / 1 ≤ 22 := by linarith
  have h43_bar : (32 : ℝ) ≤ (3 / 2 : ℝ) * 22 - 1 := by norm_num
  have h44_rho : (l1Norm nontrivialMILP.cReal * diamLinfty nontrivialMILP.X +
      l1Norm nontrivialMILP.gReal * diamLinfty nontrivialMILP.Z) / 1 + 1 ≤ 22 := by linarith
  obtain ⟨K, hK1, hKbd, hKlo, hKpen, _, _, hKpart2⟩ :=
    admm_complexity hA hSeq hDual (by norm_num) hExactPrev hlowAll (zCenter := 0) (R := 5 / 2)
      (eps := 1) (by norm_num) nontrivialMILP_Z_subset_ball one_pos
  obtain ⟨hKres, hKobj⟩ := hKpart2 h43_diam h43_bar
  have h44 := admm_finite_convergence hA hSeq hDual one_pos h44_rho
  exact ⟨x, z, t, mu, beta, hA, hSeq, hDual, by norm_num, hExactPrev, hlowAll,
    nontrivialMILP_Z_subset_ball, h43_diam, h43_bar, h44_rho,
    ⟨K, hK1, hKbd, hKlo, hKpen, hKres, hKobj⟩, h44⟩

private lemma nontrivialMILP_alDualResidualMax_eq :
    nontrivialMILP.alDualResidualMax = 8 := by
  have hA := nontrivialMILP_isAssumption21
  refine le_antisymm ?_ ?_
  · rw [TwoBlockMILP.alDualResidualMax_def]
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    dsimp only
    rw [mem_nontrivialMILP_X_iff] at hx
    rw [mem_nontrivialMILP_Z_iff] at hz
    rw [nontrivialMILP_res_eq, l1Norm_def, Fin.sum_univ_one]
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      norm_num [nxA, nxB, nzA, nzB, nzC]
  · have h8 : l1Norm (nontrivialMILP.residual nxA nzA) = 8 := by
      rw [nontrivialMILP_res_eq, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxA, nzA]
    exact h8 ▸ nontrivialMILP.l1Norm_residual_le_alDualResidualMax hA
      (mem_nontrivialMILP_X_iff.mpr (Or.inl rfl)) (mem_nontrivialMILP_Z_iff.mpr (Or.inl rfl))

private lemma nontrivialMILP_alDualFun_zero_quarter :
    nontrivialMILP.alDualFun 0 (1 / 4 : ℝ) = 11 / 2 := by
  have hA := nontrivialMILP_isAssumption21
  refine le_antisymm ?_ ?_
  · have hal : nontrivialMILP.alFun nxB nzA 0 (1 / 4 : ℝ) = 11 / 2 := by
      rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
        zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxB, nzA]
    exact hal ▸ nontrivialMILP.alDualFun_le_alFun hA.compact_X hA.compact_Z
      (mem_nontrivialMILP_X_iff.mpr (Or.inr rfl)) (mem_nontrivialMILP_Z_iff.mpr (Or.inl rfl))
      0 (1 / 4)
  · refine nontrivialMILP.le_alDualFun_of_forall (nontrivialMILP.nonempty_X hA)
      (nontrivialMILP.nonempty_Z hA) fun x hx z hz ↦ ?_
    rw [mem_nontrivialMILP_X_iff] at hx
    rw [mem_nontrivialMILP_Z_iff] at hz
    rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
      zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      norm_num [nxA, nxB, nzA, nzB, nzC]

private lemma nontrivialMILP_dualOptSet_zero_half :
    ((0 : Fin 1 → ℝ), (1 / 2 : ℝ)) ∈ nontrivialMILP.dualOptSet := by
  have hA := nontrivialMILP_isAssumption21
  rw [nontrivialMILP.mem_dualOptSet_iff_eq_optVal hA, nontrivialMILP_optVal]
  refine ⟨by norm_num, le_antisymm ?_ ?_⟩
  · have hle := nontrivialMILP.alDualFun_le_alFun hA.compact_X hA.compact_Z
      (mem_nontrivialMILP_X_iff.mpr (Or.inr rfl))
      (mem_nontrivialMILP_Z_iff.mpr (Or.inr (Or.inl rfl))) 0 (1 / 2)
    have hal : nontrivialMILP.alFun nxB nzB 0 (1 / 2 : ℝ) = 13 / 2 := by
      rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
        zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxB, nzB]
    linarith
  · refine nontrivialMILP.le_alDualFun_of_forall (nontrivialMILP.nonempty_X hA)
      (nontrivialMILP.nonempty_Z hA) fun x hx z hz ↦ ?_
    rw [mem_nontrivialMILP_X_iff] at hx
    rw [mem_nontrivialMILP_Z_iff] at hz
    rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
      zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      norm_num [nxA, nxB, nzA, nzB, nzC]

/-- Joint non-vacuity witness for the ALM subgradient methods on `nontrivialMILP`:
1. `IsALMSubgrad1Prefix` and `almSubgrad1Prefix_complexity` are jointly inhabited on
   `nontrivialMILP`;
2. `tau k = 1 / k` satisfies `∀ k ≥ 1, 0 < tau k`, `Summable (fun k ↦ tau k ^ 2)`, and
   `¬ Summable tau`, under which infinite non-terminating `IsALMSubgrad1Seq` is impossible
   (`almSubgrad1_zero_inconsistent`) while the repaired finite-termination theorem
   (`almSubgrad1_zero_finite_termination`) is satisfied;
3. `IsALMSubgrad2Seq` and `almSubgrad2_finite_terminate` are jointly satisfied. -/
theorem nontrivialMILP_almSubgrad_nonvacuous :
    (∃ (lam₁ : Fin 1 → ℝ) (rho₁ epsD : ℝ)
        (x : ℕ → Fin 2 → ℝ) (z : ℕ → Fin 2 → ℝ)
        (lam : ℕ → Fin 1 → ℝ) (rho : ℕ → ℝ),
      0 < epsD ∧
      0 < nontrivialMILP.dualOptL1Dist lam₁ rho₁ ∧
      0 < nontrivialMILP.alDualResidualMax ∧
      lam 1 = lam₁ ∧ rho 1 = rho₁ ∧
      let K := Nat.ceil (2 * nontrivialMILP.alDualResidualMax ^ 2 *
        nontrivialMILP.dualOptL1Dist lam₁ rho₁ ^ 2 / epsD ^ 2)
      let tau : ℕ → ℝ := fun _ ↦ nontrivialMILP.dualOptL1Dist lam₁ rho₁ / Real.sqrt K
      IsALMSubgrad1Prefix nontrivialMILP K 0 tau x z lam rho ∧
      1 ≤ K ∧ ∃ k ∈ Finset.Icc 1 K,
        nontrivialMILP.optVal - nontrivialMILP.alDualFun (lam k) (rho k) ≤ 0 + epsD) ∧
    (let tau : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / (k : ℝ)
    (∀ k ≥ 1, 0 < tau k) ∧
    Summable (fun k ↦ tau k ^ 2) ∧
    ¬ Summable tau ∧
    (∀ x z lam rho, ¬ IsALMSubgrad1Seq nontrivialMILP 0 tau x z lam rho) ∧
    ∃ (x : ℕ → Fin 2 → ℝ) (z : ℕ → Fin 2 → ℝ) (lam : ℕ → Fin 1 → ℝ) (rho : ℕ → ℝ),
      (∀ k ≥ 1, x k ∈ nontrivialMILP.X ∧ z k ∈ nontrivialMILP.Z ∧
        nontrivialMILP.alFun (x k) (z k) (lam k) (rho k) ≤
          nontrivialMILP.alDualFun (lam k) (rho k)) ∧
      (∀ k ≥ 1, nontrivialMILP.residual (x k) (z k) ≠ 0 →
        let alpha := tau k / (Real.sqrt 2 * l1Norm (nontrivialMILP.residual (x k) (z k)))
        lam (k + 1) = lam k + alpha • nontrivialMILP.residual (x k) (z k) ∧
        rho (k + 1) = rho k + alpha * l1Norm (nontrivialMILP.residual (x k) (z k))) ∧
      ∃ k ≥ 1, nontrivialMILP.residual (x k) (z k) = 0 ∧
        nontrivialMILP.IsPrimalOptimal (x k) (z k)) ∧
    (∃ x z lam rho,
      IsALMSubgrad2Seq nontrivialMILP 1 1 x z lam rho ∧
      ∃ k ≥ 1, l1Norm (nontrivialMILP.residual (x k) (z k)) ≤ 1 ∧
        nontrivialMILP.IsEpsSolution (x k) (z k) 1) := by
  have hA := nontrivialMILP_isAssumption21
  have hPart1 :
      ∃ (lam₁ : Fin 1 → ℝ) (rho₁ epsD : ℝ)
        (x : ℕ → Fin 2 → ℝ) (z : ℕ → Fin 2 → ℝ)
        (lam : ℕ → Fin 1 → ℝ) (rho : ℕ → ℝ),
      0 < epsD ∧
      0 < nontrivialMILP.dualOptL1Dist lam₁ rho₁ ∧
      0 < nontrivialMILP.alDualResidualMax ∧
      lam 1 = lam₁ ∧ rho 1 = rho₁ ∧
      let K := Nat.ceil (2 * nontrivialMILP.alDualResidualMax ^ 2 *
        nontrivialMILP.dualOptL1Dist lam₁ rho₁ ^ 2 / epsD ^ 2)
      let tau : ℕ → ℝ := fun _ ↦ nontrivialMILP.dualOptL1Dist lam₁ rho₁ / Real.sqrt K
      IsALMSubgrad1Prefix nontrivialMILP K 0 tau x z lam rho ∧
      1 ≤ K ∧ ∃ k ∈ Finset.Icc 1 K,
        nontrivialMILP.optVal - nontrivialMILP.alDualFun (lam k) (rho k) ≤ 0 + epsD := by
    let lam₁ : Fin 1 → ℝ := 0
    let rho₁ : ℝ := 1 / 4
    let epsD : ℝ := 100
    let d₀ := nontrivialMILP.dualOptL1Dist lam₁ rho₁
    let M := nontrivialMILP.alDualResidualMax
    have hM_eq : M = 8 := nontrivialMILP_alDualResidualMax_eq
    have hd₀_pos : 0 < d₀ := by
      refine lt_of_le_of_ne (nontrivialMILP.dualOptL1Dist_nonneg lam₁ rho₁) fun heq ↦ ?_
      have hval := nontrivialMILP.alDualFun_eq_optVal_of_dualOptL1Dist_zero hA heq.symm
      rw [nontrivialMILP_alDualFun_zero_quarter, nontrivialMILP_optVal] at hval
      norm_num at hval
    have hd₀_le : d₀ ≤ 1 / 4 := by
      have hle := nontrivialMILP.dualOptL1Dist_le lam₁ rho₁ nontrivialMILP_dualOptSet_zero_half
      have heq : l1Norm (lam₁ - ((0 : Fin 1 → ℝ), (1 / 2 : ℝ)).1) +
          |rho₁ - ((0 : Fin 1 → ℝ), (1 / 2 : ℝ)).2| = 1 / 4 := by
        norm_num [lam₁, rho₁]
      exact hle.trans heq.le
    let K := Nat.ceil (2 * M ^ 2 * d₀ ^ 2 / epsD ^ 2)
    have hK_eq : K = 1 := by
      have harg_pos : 0 < 2 * M ^ 2 * d₀ ^ 2 / epsD ^ 2 := by
        change 0 < 2 * nontrivialMILP.alDualResidualMax ^ 2 * d₀ ^ 2 / epsD ^ 2
        rw [show nontrivialMILP.alDualResidualMax = 8 from hM_eq]
        dsimp only [epsD]
        positivity
      have harg_le : 2 * M ^ 2 * d₀ ^ 2 / epsD ^ 2 ≤ 1 := by
        change 2 * nontrivialMILP.alDualResidualMax ^ 2 * d₀ ^ 2 / epsD ^ 2 ≤ 1
        rw [show nontrivialMILP.alDualResidualMax = 8 from hM_eq]
        dsimp only [epsD]
        have hsq : d₀ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          nlinarith [nontrivialMILP.dualOptL1Dist_nonneg lam₁ rho₁]
        linarith
      exact (Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)).mpr
        ⟨by rw [Nat.sub_self, Nat.cast_zero]; exact harg_pos,
         by rw [Nat.cast_one]; exact harg_le⟩
    let tau : ℕ → ℝ := fun _ ↦ d₀ / Real.sqrt K
    let x : ℕ → Fin 2 → ℝ := fun _ ↦ nxB
    let z : ℕ → Fin 2 → ℝ := fun _ ↦ nzA
    let lam : ℕ → Fin 1 → ℝ := fun k ↦
      if k ≤ 1 then lam₁
      else lam₁ + (tau 1 / (Real.sqrt 2 * l1Norm (nontrivialMILP.residual nxB nzA))) •
        nontrivialMILP.residual nxB nzA
    let rho : ℕ → ℝ := fun k ↦
      if k ≤ 1 then rho₁
      else rho₁ + (tau 1 / (Real.sqrt 2 * l1Norm (nontrivialMILP.residual nxB nzA))) *
        l1Norm (nontrivialMILP.residual nxB nzA)
    have hres_eq : l1Norm (nontrivialMILP.residual nxB nzA) = 4 := by
      rw [nontrivialMILP_res_eq, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxB, nzA]
    have hal_eq : nontrivialMILP.alFun nxB nzA lam₁ rho₁ =
        nontrivialMILP.alDualFun lam₁ rho₁ := by
      rw [show lam₁ = 0 from rfl, show rho₁ = (1 / 4 : ℝ) from rfl,
        nontrivialMILP_alDualFun_zero_quarter, TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq,
        nontrivialMILP_res_eq, zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
      norm_num [nxB, nzA]
    have hpref : IsALMSubgrad1Prefix nontrivialMILP K 0 tau x z lam rho := by
      refine ⟨hK_eq ▸ le_rfl, le_rfl, by norm_num [rho, rho₁], fun k hk ↦ ?_, fun k hk ↦ ?_,
        fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have hKpos : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.mpr (by rw [hK_eq]; norm_num)
        exact div_pos hd₀_pos hKpos
      · rw [hK_eq, Finset.Icc_self, Finset.mem_singleton] at hk
        subst hk
        refine ⟨mem_nontrivialMILP_X_iff.mpr (Or.inr rfl),
          mem_nontrivialMILP_Z_iff.mpr (Or.inl rfl), ?_⟩
        simp only [x, z, lam, rho, le_rfl, ↓reduceIte, add_zero]
        exact hal_eq.le
      · rw [hK_eq, Finset.Icc_self, Finset.mem_singleton] at hk
        subst hk
        simp only [x, z, hres_eq]
        norm_num
      · rw [hK_eq, Finset.Icc_self, Finset.mem_singleton] at hk
        subst hk
        simp [lam, x, z]
      · rw [hK_eq, Finset.Icc_self, Finset.mem_singleton] at hk
        subst hk
        simp [rho, x, z]
    have hM_pos : 0 < nontrivialMILP.alDualResidualMax := by
      change 0 < M; rw [hM_eq]; norm_num
    have hlam1 : lam 1 = lam₁ := by simp [lam]
    have hrho1 : rho 1 = rho₁ := by simp [rho]
    have hd₀' : 0 < nontrivialMILP.dualOptL1Dist (lam 1) (rho 1) := by
      rw [hlam1, hrho1]; exact hd₀_pos
    have hpref' : IsALMSubgrad1Prefix nontrivialMILP
        (Nat.ceil (2 * nontrivialMILP.alDualResidualMax ^ 2 *
          nontrivialMILP.dualOptL1Dist (lam 1) (rho 1) ^ 2 / epsD ^ 2))
        0
        (fun _ ↦ nontrivialMILP.dualOptL1Dist (lam 1) (rho 1) /
          Real.sqrt (Nat.ceil (2 * nontrivialMILP.alDualResidualMax ^ 2 *
            nontrivialMILP.dualOptL1Dist (lam 1) (rho 1) ^ 2 / epsD ^ 2)))
        x z lam rho := by
      rw [hlam1, hrho1]; exact hpref
    obtain ⟨hK1, hcomp⟩ := almSubgrad1Prefix_complexity nontrivialMILP hA
      (by norm_num : (0 : ℝ) < epsD) hd₀' hM_pos hpref'
    rw [hlam1, hrho1] at hK1 hcomp
    exact ⟨lam₁, rho₁, epsD, x, z, lam, rho, by norm_num, hd₀_pos, hM_pos,
      hlam1, hrho1, hpref, hK1, hcomp⟩
  have hPart2 :
      let tau : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / (k : ℝ)
      (∀ k ≥ 1, 0 < tau k) ∧
      Summable (fun k ↦ tau k ^ 2) ∧
      ¬ Summable tau ∧
      (∀ x z lam rho, ¬ IsALMSubgrad1Seq nontrivialMILP 0 tau x z lam rho) ∧
      ∃ (x : ℕ → Fin 2 → ℝ) (z : ℕ → Fin 2 → ℝ) (lam : ℕ → Fin 1 → ℝ) (rho : ℕ → ℝ),
        (∀ k ≥ 1, x k ∈ nontrivialMILP.X ∧ z k ∈ nontrivialMILP.Z ∧
          nontrivialMILP.alFun (x k) (z k) (lam k) (rho k) ≤
            nontrivialMILP.alDualFun (lam k) (rho k)) ∧
        (∀ k ≥ 1, nontrivialMILP.residual (x k) (z k) ≠ 0 →
          let alpha := tau k / (Real.sqrt 2 * l1Norm (nontrivialMILP.residual (x k) (z k)))
          lam (k + 1) = lam k + alpha • nontrivialMILP.residual (x k) (z k) ∧
          rho (k + 1) = rho k + alpha * l1Norm (nontrivialMILP.residual (x k) (z k))) ∧
        ∃ k ≥ 1, nontrivialMILP.residual (x k) (z k) = 0 ∧
          nontrivialMILP.IsPrimalOptimal (x k) (z k) := by
    let tau : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / (k : ℝ)
    have htau : ∀ k ≥ 1, 0 < tau k := fun k hk ↦ by
      have hk0 : k ≠ 0 := by omega
      simp only [tau, hk0, ↓reduceIte, one_div, inv_pos]
      exact_mod_cast (by omega : 0 < k)
    have hs2 : Summable (fun k ↦ tau k ^ 2) := by
      have h1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff (k := 1)).mpr
          ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
      have heq : (fun k : ℕ ↦ tau (k + 1) ^ 2) = fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        ext k
        simp [tau]
      exact (summable_nat_add_iff (k := 1)).mp (heq ▸ h1)
    have hns : ¬ Summable tau := by
      intro hsum
      have hshift : Summable (fun k : ℕ ↦ tau (k + 1)) := (summable_nat_add_iff 1).mpr hsum
      have heq : (fun k : ℕ ↦ tau (k + 1)) = fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        ext k
        simp [tau]
      have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
        (summable_nat_add_iff (k := 1)).mp (heq ▸ hshift)
      exact Real.not_summable_one_div_natCast hharm
    have hIncons : ∀ x z lam rho, ¬ IsALMSubgrad1Seq nontrivialMILP 0 tau x z lam rho :=
      fun x z lam rho hseq ↦ almSubgrad1_zero_inconsistent nontrivialMILP hA hseq hs2 hns
    let x₀ : ℕ → Fin 2 → ℝ := fun _ ↦ nxB
    let z₀ : ℕ → Fin 2 → ℝ := fun _ ↦ nzB
    let lam₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let rho₀ : ℕ → ℝ := fun _ ↦ 1
    have hstep₀ : ∀ k ≥ 1, x₀ k ∈ nontrivialMILP.X ∧ z₀ k ∈ nontrivialMILP.Z ∧
        nontrivialMILP.alFun (x₀ k) (z₀ k) (lam₀ k) (rho₀ k) ≤
          nontrivialMILP.alDualFun (lam₀ k) (rho₀ k) := by
      intro k _
      refine ⟨mem_nontrivialMILP_X_iff.mpr (Or.inr rfl),
        mem_nontrivialMILP_Z_iff.mpr (Or.inr (Or.inl rfl)), ?_⟩
      have hal : nontrivialMILP.alFun nxB nzB 0 1 = 13 / 2 := by
        rw [TwoBlockMILP.alFun_def, nontrivialMILP_obj_eq, nontrivialMILP_res_eq,
          zero_dotProduct, l1Norm_def, Fin.sum_univ_one]
        norm_num [nxB, nzB]
      have hdual : 13 / 2 ≤ nontrivialMILP.alDualFun 0 1 := by
        rw [nontrivialMILP.alDualFun_eq_optVal_of_pairSupportsExactPenalization hA
          (nontrivialMILP_exactPenalization (rho := 1) (by norm_num)), nontrivialMILP_optVal]
      change nontrivialMILP.alFun nxB nzB 0 1 ≤ nontrivialMILP.alDualFun 0 1
      linarith
    have hupd₀ : ∀ k ≥ 1, nontrivialMILP.residual (x₀ k) (z₀ k) ≠ 0 →
        let alpha := tau k / (Real.sqrt 2 * l1Norm (nontrivialMILP.residual (x₀ k) (z₀ k)))
        lam₀ (k + 1) = lam₀ k + alpha • nontrivialMILP.residual (x₀ k) (z₀ k) ∧
        rho₀ (k + 1) = rho₀ k + alpha * l1Norm (nontrivialMILP.residual (x₀ k) (z₀ k)) := by
      intro k _ hne
      exfalso
      apply hne
      rw [nontrivialMILP_res_eq]
      ext i
      norm_num [x₀, z₀, nxB, nzB]
    have hfin := almSubgrad1_zero_finite_termination nontrivialMILP hA htau hs2 hns hstep₀ hupd₀
    exact ⟨htau, hs2, hns, hIncons, x₀, z₀, lam₀, rho₀, hstep₀, hupd₀, hfin⟩
  have hPart3 :
      ∃ x z lam rho,
        IsALMSubgrad2Seq nontrivialMILP 1 1 x z lam rho ∧
        ∃ k ≥ 1, l1Norm (nontrivialMILP.residual (x k) (z k)) ≤ 1 ∧
          nontrivialMILP.IsEpsSolution (x k) (z k) 1 := by
    obtain ⟨x, z, lam, rho, _, _, hseq, _⟩ :=
      exists_isALMSubgrad2Seq nontrivialMILP hA (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 1) 0 (rho1 := 1) (by norm_num) (by simp)
        (mem_nontrivialMILP_Z_iff.mpr (Or.inl rfl)) (by norm_num) nontrivialMILP_Z_subset_ball
    exact ⟨x, z, lam, rho, hseq, almSubgrad2_finite_terminate nontrivialMILP hA hseq⟩
  exact ⟨hPart1, hPart2, hPart3⟩

end NontrivialNonVacuity

end Papers.arxiv_2102_11980
