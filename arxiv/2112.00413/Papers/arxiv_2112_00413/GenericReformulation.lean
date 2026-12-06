module

/- Source paper attribution (adapted work):
   Title: A derivative-free approach to optimal control problems with a piecewise constant
          Mayer cost function
   Authors: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin
   Source: arXiv:2112.00413 (v1, 2021-12-01), https://arxiv.org/abs/2112.00413
   Copyright © 2021 GERAD, Bouchet, Audet, Bourdin
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
            legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
     source preprint; no endorsement by the original authors or GERAD is implied. -/
public import Papers.arxiv_2112_00413.Defs

/-!
# Reformulation of a Generic Singular Optimization Problem

Formalization of the generic singular finite-dimensional nonlinear programming reformulation,
$\varepsilon$-feasibility and minimal infeasibility characterizations, unconditional infimum
equalities, bidirectional well-definedness equivalences, sharpness counterexamples, and two-phase
subproblem resolution.

## Main declarations

- **Section 2.1 ($\varepsilon$-feasibility and minimal infeasibility)**: `feasibleSetEps_zero_eq`,
  `feasibleSetEps_top_eq`, `exists_eps_feasibleSetEps_nonempty`,
  `exists_finite_eps_feasibleSetEps_nonempty`, `isOpt_iff_isFWD_exists`,
  `minInfeasibilityNLP`, `hasMinInfeasibility_iff_minInfeasibilityNLP`,
  `remark2_3_infeasible_no_minInfeasibility`.
- **Section 2.2 (infimum equality and equivalence)**: `sInf_primal_eq_sInf_reform_univ`,
  `sInf_primal_eq_sInf_reform`, `isReformF_iff_isF`, `isReformFD_iff_isFD`,
  `prop2_4_equivalence_fwd`, `prop2_4_equivalence_bwd`,
  `prop2_4_nonvacuous_piecewiseConst_witness`.
- **Counterexamples and sharpness witnesses**: `example25NLP`, `example2_5_props`,
  `example26NLP`, `example2_6_props`, `example27NLP`, `example2_7_props`, `example28NLP`,
  `example2_8_props`.
- **Parametric minimal infeasibility and $\mu_y$-FD**: `prop2_9_minInfeasibility`,
  `prop2_9_subproblem_mu_fd`.
- **Section 2.3 (two-phase subproblem resolution)**: `twoPhase_phase1_minInfeasibility`,
  `twoPhase_phase2_isFD`, `twoPhase_exact_feasible_eq`, `example2_10_twoPhase_exact`,
  `example2_10_neg_y_counterexample`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`,
):
- Section 2.1 (,
  ): `feasibleSetEps_zero_eq`, `feasibleSetEps_top_eq`,
  `exists_eps_feasibleSetEps_nonempty`, `exists_finite_eps_feasibleSetEps_nonempty`,
  `isOpt_iff_isFWD_exists`, `minInfeasibilityNLP`, `hasMinInfeasibility_iff_minInfeasibilityNLP`,
  `remark2_3_infeasible_no_minInfeasibility`.
- Section 2.2 (, ,
  , ,
  , ):
  `sInf_primal_eq_sInf_reform_univ`, `sInf_primal_eq_sInf_reform`, `isReformF_iff_isF`,
  `isReformFD_iff_isFD`, `prop2_4_equivalence_fwd`, `prop2_4_equivalence_bwd`,
  `prop2_4_nonvacuous_piecewiseConst_witness`, `example25NLP`, `example2_5_props`,
  `example26NLP`, `example2_6_props`, `example27NLP`, `example2_7_props`, `example28NLP`,
  `example2_8_props`, `prop2_9_minInfeasibility`, `prop2_9_subproblem_mu_fd`.
- Section 2.3 (,
  , ): `twoPhase_phase1_minInfeasibility`,
  `twoPhase_phase2_isFD`, `twoPhase_exact_feasible_eq`, `example2_10_twoPhase_exact`,
  `example2_10_neg_y_counterexample`.

## Formalization Notes

Statement note in `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 2.3 (line 713) writes `\varphi(y, \tilde{z}^*_y) = y` for
  `y < 1`; in general `\varphi(y, 0) = |y|` (refuted at `y = -1 < 1` in
  `example2_10_neg_y_counterexample`), agreeing with `y` on `y \in [0, 1)`.
-/

public section

namespace Papers.arxiv_2112_00413

open Set
open scoped BigOperators ENNReal

/-! ### 1. Feasible and Well-Defined Optimization Problems -/

section Section2_1

/-- The `0`-feasible set of `P` equals the exact feasible set `{x | ∀ k, P.con x k ≤ 0}`. -/
theorem feasibleSetEps_zero_eq {n d : ℕ} (P : SingularNLP n d) :
    P.feasibleSetEps 0 = {x | ∀ k : Fin d, P.con x k ≤ 0} :=
  P.feasibleSetEps_zero

/-- The `⊤`-feasible set of `P` equals the ambient space `Set.univ`. -/
theorem feasibleSetEps_top_eq {n d : ℕ} (P : SingularNLP n d) :
    P.feasibleSetEps ⊤ = Set.univ :=
  P.feasibleSetEps_top

/-- Every `SingularNLP n d` admits a tolerance `ε : ℝ≥0∞` with nonempty `ε`-feasible set. -/
theorem exists_eps_feasibleSetEps_nonempty {n d : ℕ} (P : SingularNLP n d) :
    ∃ ε : ℝ≥0∞, (P.feasibleSetEps ε).Nonempty :=
  ⟨⊤, ⟨0, by rw [P.feasibleSetEps_top]; exact Set.mem_univ 0⟩⟩

/-- Every `SingularNLP n d` admits a finite tolerance `ε ≥ 0` with nonempty `ε`-feasible set. -/
theorem exists_finite_eps_feasibleSetEps_nonempty {n d : ℕ} (P : SingularNLP n d) :
    ∃ ε : ℝ, 0 ≤ ε ∧ (P.feasibleSetEps (ENNReal.ofReal ε)).Nonempty :=
  ⟨P.violation 0, P.violation_nonneg 0, ⟨0, (P.mem_feasibleSetEps_iff _).mpr le_rfl⟩⟩

/-- `P` admits an optimal solution iff `P` is feasible-well-defined (`FWD`). -/
theorem isOpt_iff_isFWD_exists {n d : ℕ} (P : SingularNLP n d) :
    (∃ x : EuclideanSpace ℝ (Fin n), P.IsOpt x) ↔ P.IsFWD :=
  P.isFWD_iff_exists_isOpt.symm

/-- Unconstrained minimal-infeasibility auxiliary nonlinear program `(H)` minimizing `P.violation`
over `ℝⁿ`. -/
@[expose] noncomputable def minInfeasibilityNLP {n d : ℕ} (P : SingularNLP n d) :
    SingularNLP n 1 where
  obj := P.violation
  con := fun _ ↦ 0

@[simp, grind =] theorem minInfeasibilityNLP_obj {n d : ℕ} (P : SingularNLP n d)
    (x : EuclideanSpace ℝ (Fin n)) :
    (minInfeasibilityNLP P).obj x = P.violation x := rfl

@[simp, grind =] theorem minInfeasibilityNLP_con {n d : ℕ} (P : SingularNLP n d)
    (x : EuclideanSpace ℝ (Fin n)) :
    (minInfeasibilityNLP P).con x = 0 := rfl

/-- The exact feasible set of `minInfeasibilityNLP P` is `Set.univ`. -/
theorem minInfeasibilityNLP_feasibleSetEps_zero {n d : ℕ} (P : SingularNLP n d) :
    (minInfeasibilityNLP P).feasibleSetEps 0 = Set.univ := by
  ext x
  rw [SingularNLP.mem_feasibleSetEps_zero_iff]
  simp

/-- Optimality for `minInfeasibilityNLP P` is equivalent to global minimization of `P.violation`
on `Set.univ`. -/
theorem minInfeasibilityNLP_isOpt_iff {n d : ℕ} (P : SingularNLP n d)
    (x : EuclideanSpace ℝ (Fin n)) :
    (minInfeasibilityNLP P).IsOpt x ↔ IsMinOn P.violation Set.univ x := by
  rw [SingularNLP.isOpt_iff_forall]
  simp [isMinOn_univ_iff]

/-- `P` has minimal infeasibility `μ` iff `minInfeasibilityNLP P` is `FWD` and attains `μ` as the
`ENNReal.ofReal` image of its optimal value. -/
theorem hasMinInfeasibility_iff_minInfeasibilityNLP {n d : ℕ} (P : SingularNLP n d) (μ : ℝ≥0∞) :
    P.HasMinInfeasibility μ ↔
      (minInfeasibilityNLP P).IsFWD ∧
        ∃ x : EuclideanSpace ℝ (Fin n),
          (minInfeasibilityNLP P).IsOpt x ∧ μ = ENNReal.ofReal ((minInfeasibilityNLP P).obj x) := by
  rw [P.hasMinInfeasibility_iff_isMinOn_violation]
  constructor
  · rintro ⟨x, hx, hμ⟩
    have hxOpt : (minInfeasibilityNLP P).IsOpt x := (minInfeasibilityNLP_isOpt_iff P x).mpr hx
    exact ⟨hxOpt.isFWD, x, hxOpt, hμ⟩
  · rintro ⟨_, x, hxOpt, hμ⟩
    exact ⟨x, (minInfeasibilityNLP_isOpt_iff P x).mp hxOpt, hμ⟩

/-- Concrete infeasible `SingularNLP 1 1` witness (`φ ≡ 0`, `c(x) = exp x`) admitting no minimal
infeasibility. -/
theorem remark2_3_infeasible_no_minInfeasibility :
    let P : SingularNLP 1 1 :=
      { obj := fun _ ↦ 0, con := fun x ↦ WithLp.toLp 2 ![Real.exp (x 0)] }
    P.IsInfeasible ∧ ¬ ∃ μ : ℝ≥0∞, P.HasMinInfeasibility μ := by
  dsimp only
  let P : SingularNLP 1 1 :=
    { obj := fun _ ↦ 0, con := fun x ↦ WithLp.toLp 2 ![Real.exp (x 0)] }
  refine ⟨?_, ?_⟩
  · rw [P.isInfeasible_iff_not_isF, P.isF_iff_exists]
    rintro ⟨x, hx⟩
    exact absurd (hx 0) (not_le_of_gt (Real.exp_pos (x 0)))
  · rintro ⟨μ, hμ⟩
    obtain ⟨x, hx, _⟩ := (P.hasMinInfeasibility_iff_isMinOn_violation μ).mp hμ
    let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x 0 - 1]
    have hle := isMinOn_univ_iff.mp hx x'
    have hviol (y : EuclideanSpace ℝ (Fin 1)) : P.violation y = (Real.exp (y 0)) ^ 2 := by
      rw [P.violation_apply, Optimization.l2SqViolation_apply, Fin.sum_univ_one]
      simp [P, max_eq_left (Real.exp_pos (y 0)).le]
    rw [hviol x, hviol x'] at hle
    have hlt : Real.exp (x' 0) < Real.exp (x 0) := Real.exp_lt_exp.mpr (by simp [x'])
    have hsq_lt : (Real.exp (x' 0)) ^ 2 < (Real.exp (x 0)) ^ 2 :=
      sq_lt_sq' (by linarith [Real.exp_pos (x' 0), Real.exp_pos (x 0)]) hlt
    exact absurd hle (not_le_of_gt hsq_lt)

end Section2_1

/-! ### 2. Unconditional Infimum Equivalence, Reformulation Equivalence, and Examples -/

section Section2_2

private theorem partition_objEReal_eq {p q d : ℕ} (P : SingularNLP (p + q) d) :
    (fun yz ↦ (P.partitionObj yz : EReal)) =
      fun yz ↦ P.objEReal ((splitEuclideanEquiv p q).symm yz) := by
  funext yz
  rw [P.objEReal_apply, P.partitionObj_apply, splitEuclideanEquiv_symm_apply]

private theorem partition_conFamily_eq {p q d : ℕ} (P : SingularNLP (p + q) d) :
    P.partitionCon = fun k yz ↦ P.conFamily k ((splitEuclideanEquiv p q).symm yz) := by
  funext k yz
  rw [P.partitionCon_apply, splitEuclideanEquiv_symm_apply]

private theorem subproblemVal_eq_partitionSubValue {p q d : ℕ} (P : SingularNLP (p + q) d) :
    P.subproblemVal =
      Optimization.partitionSubValue (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon := by
  funext y
  exact P.subproblemVal_def y

private theorem subproblem_objEReal_eq {p q d : ℕ} (P : SingularNLP (p + q) d)
    (y : EuclideanSpace ℝ (Fin p)) :
    (P.subproblem y).objEReal = fun z ↦ (P.partitionObj (y, z) : EReal) := by
  funext z
  exact P.subproblem_objEReal y z

private theorem primal_image_feasibleSetEps_zero_eq {p q d : ℕ} (P : SingularNLP (p + q) d) :
    P.objEReal '' P.feasibleSetEps 0 =
      (fun yz ↦ (P.partitionObj yz : EReal)) ''
        Optimization.epsilonFeasibleSet P.partitionCon 0 := by
  rw [P.feasibleSetEps_def, partition_objEReal_eq P, partition_conFamily_eq P]
  exact (Optimization.image_epsilonFeasibleSet_equiv
    (splitEuclideanEquiv p q) P.objEReal P.conFamily 0).symm

/-- Unconditional `EReal` infimum equality between the primal problem `(P)` and the
unconstrained minimization of `P.subproblemVal` over `ℝᵖ`. -/
theorem sInf_primal_eq_sInf_reform_univ {p q d : ℕ} (P : SingularNLP (p + q) d) :
    sInf (P.objEReal '' P.feasibleSetEps 0) = sInf (P.subproblemVal '' Set.univ) := by
  rw [primal_image_feasibleSetEps_zero_eq P, subproblemVal_eq_partitionSubValue P]
  exact Optimization.sInf_image_epsilonFeasibleSet_eq_sInf_partitionSubValue_univ _ _

/-- Unconditional `EReal` infimum equality between the primal problem `(P)` and the
variable-partition reformulation `(R)` over `P.reformFeasibleSet`. -/
theorem sInf_primal_eq_sInf_reform {p q d : ℕ} (P : SingularNLP (p + q) d) :
    sInf (P.objEReal '' P.feasibleSetEps 0) = sInf (P.subproblemVal '' P.reformFeasibleSet) := by
  rw [primal_image_feasibleSetEps_zero_eq P, subproblemVal_eq_partitionSubValue P,
    P.reformFeasibleSet_def]
  exact Optimization.sInf_image_epsilonFeasibleSet_eq_sInf_partitionSubValue _ _

/-- The variable-partition reformulation `(R)` is feasible iff the primal problem `(P)` is
feasible. -/
theorem isReformF_iff_isF {p q d : ℕ} (P : SingularNLP (p + q) d) :
    P.IsReformF ↔ P.IsF := by
  rw [P.isReformF_iff, Optimization.isPartitionReformFeasible_iff_isFeasible,
    partition_conFamily_eq P, Optimization.isFeasible_equiv_iff (splitEuclideanEquiv p q),
    P.isF_iff]

/-- The variable-partition reformulation `(R)` is `FD` iff the primal problem `(P)` is `FD`. -/
theorem isReformFD_iff_isFD {p q d : ℕ} (P : SingularNLP (p + q) d) :
    P.IsReformFD ↔ P.IsFD := by
  rw [P.isReformFD_iff, Optimization.isPartitionReformFeasibleDefined_iff_isFeasibleDefined,
    partition_objEReal_eq P, partition_conFamily_eq P,
    Optimization.isFeasibleDefined_equiv_iff (splitEuclideanEquiv p q), P.isFD_iff]

private theorem subproblem_objEReal_eq_equiv {p q d : ℕ} (P : SingularNLP (p + q) d)
    (y : EuclideanSpace ℝ (Fin p)) :
    (P.subproblem y).objEReal =
      fun z ↦ P.objEReal ((splitEuclideanEquiv p q).symm (y, z)) := by
  funext z
  rw [P.subproblem_objEReal, P.partitionObj_apply, P.objEReal_apply,
    splitEuclideanEquiv_symm_apply]

private theorem subproblem_conFamily_eq_equiv {p q d : ℕ} (P : SingularNLP (p + q) d)
    (y : EuclideanSpace ℝ (Fin p)) :
    (P.subproblem y).conFamily =
      Optimization.partitionSubConstraint
        (fun k yz ↦ P.conFamily k ((splitEuclideanEquiv p q).symm yz)) y := by
  funext k z
  simp only [P.subproblem_conFamily, Optimization.partitionSubConstraint_apply,
    P.partitionCon_apply, splitEuclideanEquiv_symm_apply]

/-- Forward equivalence: if `(P)` is `FWD` with optimal solution `xStar`, then `(R)` is `FWD`
with optimal solution `(splitEuclideanCLE p q xStar).1`, and the subproblem at
`(splitEuclideanCLE p q xStar).1` is `FWD` with optimal solution
`(splitEuclideanCLE p q xStar).2`. -/
theorem prop2_4_equivalence_fwd {p q d : ℕ} (P : SingularNLP (p + q) d)
    {xStar : EuclideanSpace ℝ (Fin (p + q))} (hFWD : P.IsFWD) (hOpt : P.IsOpt xStar) :
    P.IsReformFWD ∧
      P.IsReformOpt (splitEuclideanCLE p q xStar).1 ∧
      (P.subproblem (splitEuclideanCLE p q xStar).1).IsFWD ∧
      (P.subproblem (splitEuclideanCLE p q xStar).1).IsOpt (splitEuclideanCLE p q xStar).2 := by
  have h := Optimization.partition_reformulation_fwd_of_primal_equiv (splitEuclideanEquiv p q)
    ((P.isFWD_iff).mp hFWD) ((P.isOpt_iff xStar).mp hOpt)
  have he1 : (splitEuclideanEquiv p q xStar).1 = (splitEuclideanCLE p q xStar).1 := rfl
  have he2 : (splitEuclideanEquiv p q xStar).2 = (splitEuclideanCLE p q xStar).2 := rfl
  rw [he1, he2] at h
  rcases h with ⟨hR_FWD, hR_Opt, hS_FWD, hS_Opt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [P.isReformFWD_iff, partition_objEReal_eq P, partition_conFamily_eq P]; exact hR_FWD
  · rw [P.isReformOpt_iff, partition_objEReal_eq P, partition_conFamily_eq P]; exact hR_Opt
  · rw [SingularNLP.isFWD_iff, subproblem_objEReal_eq_equiv P, subproblem_conFamily_eq_equiv P]
    exact hS_FWD
  · rw [SingularNLP.isOpt_iff, subproblem_objEReal_eq_equiv P, subproblem_conFamily_eq_equiv P]
    exact hS_Opt

/-- Backward equivalence: if `(R)` is `FWD` with optimal solution `yStar`, and `zStar` is optimal
for the subproblem at `yStar`, then `(P)` is `FWD` with optimal solution
`(splitEuclideanCLE p q).symm (yStar, zStar)`, and the subproblem at `yStar` is `FWD`. -/
theorem prop2_4_equivalence_bwd {p q d : ℕ} (P : SingularNLP (p + q) d)
    {yStar : EuclideanSpace ℝ (Fin p)} {zStar : EuclideanSpace ℝ (Fin q)}
    (hR : P.IsReformFWD) (hy : P.IsReformOpt yStar) (hz : (P.subproblem yStar).IsOpt zStar) :
    P.IsFWD ∧ P.IsOpt ((splitEuclideanCLE p q).symm (yStar, zStar)) ∧
      (P.subproblem yStar).IsFWD := by
  have hR' := (P.isReformFWD_iff).mp hR
  have hy' := (P.isReformOpt_iff yStar).mp hy
  have hz' := (SingularNLP.isOpt_iff _ zStar).mp hz
  rw [partition_objEReal_eq P, partition_conFamily_eq P] at hR' hy'
  rw [subproblem_objEReal_eq_equiv P, subproblem_conFamily_eq_equiv P] at hz'
  obtain ⟨hP_FWD, hP_Opt⟩ :=
    Optimization.primal_fwd_of_partition_reformulation_equiv (splitEuclideanEquiv p q) hR' hy' hz'
  have he : (splitEuclideanEquiv p q).symm (yStar, zStar) =
      (splitEuclideanCLE p q).symm (yStar, zStar) := rfl
  rw [he] at hP_Opt
  exact ⟨(P.isFWD_iff).mpr hP_FWD, (P.isOpt_iff _).mpr hP_Opt, hz.isFWD⟩

/-- Non-vacuous piecewise-constant `SingularNLP 2 1` witness (`p = 1, q = 1`) jointly satisfying
primal, reformulated, and subproblem `FWD` and optimality at `(3 / 4, 1 / 4)`. -/
theorem prop2_4_nonvacuous_piecewiseConst_witness :
    let P : SingularNLP (1 + 1) 1 :=
      { obj := fun x ↦ (Int.floor |x 0| : ℝ) + (x 0 - 1 / 2) ^ 2 + x 1 ^ 2
        con := fun x ↦ WithLp.toLp 2 ![1 - x 0 - x 1] }
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 4]
    let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
    P.IsFWD ∧ P.IsOpt xStar ∧ P.IsReformFWD ∧ P.IsReformOpt yStar ∧
      (P.subproblem yStar).IsFWD ∧ (P.subproblem yStar).IsOpt zStar ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), P.IsOpt x → x = xStar) := by
  dsimp only
  let P : SingularNLP (1 + 1) 1 :=
    { obj := fun x ↦ (Int.floor |x 0| : ℝ) + (x 0 - 1 / 2) ^ 2 + x 1 ^ 2
      con := fun x ↦ WithLp.toLp 2 ![1 - x 0 - x 1] }
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 4]
  let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
  have hxStar_obj : P.obj xStar = 1 / 8 := by
    have hfl : Int.floor |(3 / 4 : ℝ)| = 0 := Int.floor_eq_iff.mpr (by norm_num)
    simp only [P, xStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hfl]
    norm_num
  have hxStar_con : ∀ k : Fin 1, P.con xStar k ≤ 0 := by
    intro k; fin_cases k
    simp only [P, xStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hle : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ k : Fin 1, P.con x k ≤ 0) →
      P.obj xStar ≤ P.obj x := by
    intro x hx
    have hx0 : 1 - x 0 - x 1 ≤ 0 := hx 0
    rw [hxStar_obj]
    by_cases h1 : 1 ≤ |x 0|
    · have hfl : (1 : ℝ) ≤ (Int.floor |x 0| : ℝ) := by
        exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h1)
      change 1 / 8 ≤ (Int.floor |x 0| : ℝ) + (x 0 - 1 / 2) ^ 2 + x 1 ^ 2
      nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1)]
    · push Not at h1
      have hfl0 : (0 : ℝ) ≤ (Int.floor |x 0| : ℝ) := by
        exact_mod_cast Int.floor_nonneg.mpr (abs_nonneg (x 0))
      have hx0_lt : x 0 < 1 := (abs_lt.mp h1).2
      have hsq_le : (1 - x 0) ^ 2 ≤ x 1 ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hid : (x 0 - 1 / 2) ^ 2 + (1 - x 0) ^ 2 = 1 / 8 + 2 * (x 0 - 3 / 4) ^ 2 := by ring
      change 1 / 8 ≤ (Int.floor |x 0| : ℝ) + (x 0 - 1 / 2) ^ 2 + x 1 ^ 2
      nlinarith [sq_nonneg (x 0 - 3 / 4)]
  have hOpt : P.IsOpt xStar := (P.isOpt_iff_forall xStar).mpr ⟨hxStar_con, hle⟩
  have hFWD : P.IsFWD := hOpt.isFWD
  obtain ⟨hR_FWD, hR_Opt, hS_FWD, hS_Opt⟩ := prop2_4_equivalence_fwd P hFWD hOpt
  have hsplit1 : (splitEuclideanCLE 1 1 xStar).1 = yStar := by ext i; fin_cases i; rfl
  have hsplit2 : (splitEuclideanCLE 1 1 xStar).2 = zStar := by ext j; fin_cases j; rfl
  rw [hsplit1] at hR_Opt hS_FWD hS_Opt
  rw [hsplit2] at hS_Opt
  have huniq : ∀ x : EuclideanSpace ℝ (Fin 2), P.IsOpt x → x = xStar := by
    intro x hxOpt
    have hx_obj : P.obj x ≤ P.obj xStar := SingularNLP.IsOpt.le_of_con_le P hxOpt hxStar_con
    rw [hxStar_obj] at hx_obj
    have hcon0 : 1 - x 0 - x 1 ≤ 0 := SingularNLP.IsOpt.con_le P hxOpt 0
    have habs : |x 0| < 1 := by
      by_contra hge; push Not at hge
      have hfl : (1 : ℝ) ≤ (Int.floor |x 0| : ℝ) := by
        exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hge)
      change (Int.floor |x 0| : ℝ) + (x 0 - 1 / 2) ^ 2 + x 1 ^ 2 ≤ 1 / 8 at hx_obj
      nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1)]
    have hfl0 : (0 : ℝ) ≤ (Int.floor |x 0| : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (abs_nonneg (x 0))
    have hx0_lt : x 0 < 1 := (abs_lt.mp habs).2
    have hsq_le : (1 - x 0) ^ 2 ≤ x 1 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hid : (x 0 - 1 / 2) ^ 2 + (1 - x 0) ^ 2 = 1 / 8 + 2 * (x 0 - 3 / 4) ^ 2 := by ring
    change (Int.floor |x 0| : ℝ) + (x 0 - 1 / 2) ^ 2 + x 1 ^ 2 ≤ 1 / 8 at hx_obj
    have hx0_eq : x 0 = 3 / 4 := by nlinarith [sq_nonneg (x 0 - 3 / 4)]
    have hx1_eq : x 1 = 1 / 4 := by rw [hx0_eq] at hx_obj hcon0; nlinarith [sq_nonneg (x 1 - 1 / 4)]
    ext i; fin_cases i <;> assumption
  exact ⟨hFWD, hOpt, hR_FWD, hR_Opt, hS_FWD, hS_Opt, huniq⟩

private lemma splitEuclideanCLE_1_1_symm_zero (y z : EuclideanSpace ℝ (Fin 1)) :
    (splitEuclideanCLE 1 1).symm (y, z) 0 = y 0 :=
  splitEuclideanCLE_symm_apply_castAdd 1 1 y z 0

private lemma splitEuclideanCLE_1_1_symm_one (y z : EuclideanSpace ℝ (Fin 1)) :
    (splitEuclideanCLE 1 1).symm (y, z) 1 = z 0 :=
  splitEuclideanCLE_symm_apply_natAdd 1 1 y z 0

private lemma zero_con_feasibleSetEps {n d : ℕ} (P : SingularNLP n d)
    (hcon : ∀ x, P.con x = 0) :
    P.feasibleSetEps 0 = Set.univ := by
  ext x; rw [P.mem_feasibleSetEps_zero_iff]; simp [hcon x]

private lemma zero_con_mem_reformFeasibleSet {p q d : ℕ} (P : SingularNLP (p + q) d)
    (hcon : ∀ x, P.con x = 0) (y : EuclideanSpace ℝ (Fin p)) :
    y ∈ P.reformFeasibleSet := by
  rw [SingularNLP.mem_reformFeasibleSet_iff, SingularNLP.isF_iff_exists]
  exact ⟨0, fun k ↦ by rw [SingularNLP.subproblem_con, hcon]; simp⟩

private lemma exp_subproblem_isFD_not_isFWD (S : SingularNLP 1 1) (a : ℝ) (ha : 0 < a)
    (hobj : ∀ z, S.obj z = a * Real.exp (z 0)) (hcon : ∀ z, S.con z = 0) :
    S.IsFD ∧ ¬ S.IsFWD := by
  refine ⟨?_, ?_⟩
  · rw [SingularNLP.isFD_iff_bddBelow]
    refine ⟨(SingularNLP.isF_iff_exists _).mpr ⟨0, fun _ ↦ by simp [hcon]⟩, 0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    rw [hobj z]
    exact mul_nonneg ha.le (Real.exp_pos _).le
  · rw [SingularNLP.isFWD_iff_exists_isOpt]
    rintro ⟨z, hz⟩
    let z' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![z 0 - 1]
    have hle := SingularNLP.IsOpt.le_of_con_le S hz (fun _ ↦ by simp [hcon]) (y := z')
    rw [hobj z, hobj z', mul_le_mul_iff_right₀ ha, Real.exp_le_exp] at hle
    simp only [z', Matrix.cons_val_fin_one] at hle
    linarith

private lemma exp_subproblemVal_eq_zero {p d : ℕ} (P : SingularNLP (p + 1) d)
    (y : EuclideanSpace ℝ (Fin p)) (a : ℝ) (ha : 0 < a)
    (hfeas : (P.subproblem y).feasibleSetEps 0 = Set.univ)
    (hobj : ∀ z, (P.subproblem y).obj z = a * Real.exp (z 0)) :
    P.subproblemVal y = 0 := by
  rw [SingularNLP.subproblemVal_eq_sInf, hfeas]
  refine le_antisymm ?_ ?_
  · rw [← not_lt]
    intro hpos
    obtain ⟨δ, hδ0, hδ_lt⟩ := EReal.exists_between_coe_real hpos
    have hδ_pos : 0 < δ := EReal.coe_pos.mp hδ0
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.log (δ / (2 * a))]
    have hz_lt : (P.subproblem y).objEReal z < (δ : EReal) := by
      rw [SingularNLP.objEReal_apply, hobj z]
      have harg : z 0 = Real.log (δ / (2 * a)) := rfl
      rw [harg, Real.exp_log (div_pos hδ_pos (by linarith)), EReal.coe_lt_coe_iff]
      have hmul : a * (δ / (2 * a)) = δ / 2 := by field_simp [ha.ne']
      linarith
    exact ((sInf_le (Set.mem_image_of_mem _ (Set.mem_univ z)) :
        _ ≤ (P.subproblem y).objEReal z).trans_lt hz_lt).not_ge hδ_lt.le
  · rw [le_sInf_iff]
    rintro _ ⟨z, _, rfl⟩
    rw [SingularNLP.objEReal_apply, hobj z]
    exact EReal.coe_nonneg.mpr (mul_nonneg ha.le (Real.exp_pos _).le)

/-- Unconstrained `SingularNLP 2 1` with objective `φ(y, z) = exp(|y| + z)` and `c ≡ 0`. -/
@[expose] noncomputable def example25NLP : SingularNLP 2 1 where
  obj x := Real.exp (|x 0| + x 1)
  con _ := 0

@[simp, grind =] theorem example25NLP_obj (x : EuclideanSpace ℝ (Fin 2)) :
    example25NLP.obj x = Real.exp (|x 0| + x 1) := rfl

@[simp, grind =] theorem example25NLP_con (x : EuclideanSpace ℝ (Fin 2)) :
    example25NLP.con x = 0 := rfl

/-- Properties of `example25NLP`: `(R)` is `FWD` with every `y` optimal and `subproblemVal y = 0`,
while every subproblem `S(y)` and the primal `(P)` are `FD` and not `FWD`. -/
theorem example2_5_props :
    example25NLP.IsReformFWD (p := 1) (q := 1) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1), example25NLP.IsReformOpt (p := 1) (q := 1) y) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1), example25NLP.subproblemVal (p := 1) (q := 1) y = 0) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        (example25NLP.subproblem (p := 1) (q := 1) y).IsFD ∧
          ¬ (example25NLP.subproblem (p := 1) (q := 1) y).IsFWD) ∧
      example25NLP.IsFD ∧ ¬ example25NLP.IsFWD := by
  have hsub_obj (y z : EuclideanSpace ℝ (Fin 1)) :
      (example25NLP.subproblem (p := 1) (q := 1) y).obj z =
        Real.exp |y 0| * Real.exp (z 0) := by
    rw [SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply, example25NLP_obj,
      splitEuclideanCLE_1_1_symm_zero, splitEuclideanCLE_1_1_symm_one, Real.exp_add]
  have hfeasS (y : EuclideanSpace ℝ (Fin 1)) :
      (example25NLP.subproblem (p := 1) (q := 1) y).feasibleSetEps 0 = Set.univ :=
    zero_con_feasibleSetEps _ (fun _ ↦ rfl)
  have hval (y : EuclideanSpace ℝ (Fin 1)) :
      example25NLP.subproblemVal (p := 1) (q := 1) y = 0 :=
    exp_subproblemVal_eq_zero (p := 1) example25NLP y (Real.exp |y 0|) (Real.exp_pos _)
      (hfeasS y) (hsub_obj y)
  have hR_opt (y : EuclideanSpace ℝ (Fin 1)) :
      example25NLP.IsReformOpt (p := 1) (q := 1) y := by
    rw [SingularNLP.isReformOpt_iff_mem_and_le]
    refine ⟨zero_con_mem_reformFeasibleSet (p := 1) (q := 1) example25NLP (fun _ ↦ rfl) y,
      by rw [hval y]; exact EReal.bot_lt_zero, fun y' _ ↦ by rw [hval y, hval y']⟩
  have hR_FWD : example25NLP.IsReformFWD (p := 1) (q := 1) :=
    (SingularNLP.isReformFWD_iff_exists_isReformOpt (p := 1) (q := 1) example25NLP).mpr
      ⟨0, hR_opt 0⟩
  have hS (y : EuclideanSpace ℝ (Fin 1)) :
      (example25NLP.subproblem (p := 1) (q := 1) y).IsFD ∧
        ¬ (example25NLP.subproblem (p := 1) (q := 1) y).IsFWD :=
    exp_subproblem_isFD_not_isFWD _ (Real.exp |y 0|) (Real.exp_pos _) (hsub_obj y) (fun _ ↦ rfl)
  have hP_FD : example25NLP.IsFD :=
    (isReformFD_iff_isFD (p := 1) (q := 1) example25NLP).mp
      ((example25NLP.isReformFWD_iff (p := 1) (q := 1)).mp hR_FWD).1
  have hP_not_FWD : ¬ example25NLP.IsFWD := by
    rw [example25NLP.isFWD_iff_exists_isOpt]
    rintro ⟨x, hx⟩
    let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1 - 1]
    have hle := SingularNLP.IsOpt.le_of_con_le example25NLP hx (fun _ ↦ by simp) (y := x')
    simp only [example25NLP_obj, Real.exp_le_exp, x', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    linarith
  exact ⟨hR_FWD, hR_opt, hval, hS, hP_FD, hP_not_FWD⟩

/-- Unconstrained `SingularNLP 2 1` with objective `φ(y, z) = |y| * exp z + |y - 1| * z ^ 2`
and `c ≡ 0`. -/
@[expose] noncomputable def example26NLP : SingularNLP 2 1 where
  obj x := |x 0| * Real.exp (x 1) + |x 0 - 1| * x 1 ^ 2
  con _ := 0

@[simp, grind =] theorem example26NLP_obj (x : EuclideanSpace ℝ (Fin 2)) :
    example26NLP.obj x = |x 0| * Real.exp (x 1) + |x 0 - 1| * x 1 ^ 2 := rfl

@[simp, grind =] theorem example26NLP_con (x : EuclideanSpace ℝ (Fin 2)) :
    example26NLP.con x = 0 := rfl

/-- Properties of `example26NLP`: `(P)` is `FWD` with unique optimal solution `0`, `(R)` is
`FWD` with exactly two optimal solutions `0` and `1`, `S(0)` is `FWD` at `0`, and `S(1)` is `FD`
and not `FWD`. -/
theorem example2_6_props :
    example26NLP.IsFWD ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), example26NLP.IsOpt x ↔ x = 0) ∧
      example26NLP.IsReformFWD (p := 1) (q := 1) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        example26NLP.IsReformOpt (p := 1) (q := 1) y ↔
          y = 0 ∨ y = WithLp.toLp 2 ![1]) ∧
      ((example26NLP.subproblem (p := 1) (q := 1) 0).IsFWD ∧
        (example26NLP.subproblem (p := 1) (q := 1) 0).IsOpt 0) ∧
      ((example26NLP.subproblem (p := 1) (q := 1) (WithLp.toLp 2 ![1])).IsFD ∧
        ¬ (example26NLP.subproblem (p := 1) (q := 1) (WithLp.toLp 2 ![1])).IsFWD) := by
  have hnonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ example26NLP.obj x := by
    rw [example26NLP_obj]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hzero : example26NLP.obj 0 = 0 := by simp
  have hP_opt : ∀ x : EuclideanSpace ℝ (Fin 2), example26NLP.IsOpt x ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      have hle := SingularNLP.IsOpt.le_of_con_le example26NLP hx (fun _ ↦ by simp) (y := 0)
      rw [hzero, example26NLP_obj] at hle
      have h1 : 0 ≤ |x 0| * Real.exp (x 1) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      have h2 : 0 ≤ |x 0 - 1| * x 1 ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
      have h1z : |x 0| * Real.exp (x 1) = 0 := by linarith
      have h2z : |x 0 - 1| * x 1 ^ 2 = 0 := by linarith
      have hx0 : x 0 = 0 := by
        rcases mul_eq_zero.mp h1z with ha | hb
        · exact abs_eq_zero.mp ha
        · exact absurd hb (Real.exp_pos _).ne'
      rw [hx0] at h2z
      have hx1 : x 1 = 0 := by
        simp only [zero_sub, abs_neg, abs_one, one_mul, sq_eq_zero_iff] at h2z; exact h2z
      ext i; fin_cases i <;> assumption
    · rintro rfl
      rw [example26NLP.isOpt_iff_forall]
      exact ⟨fun _ ↦ by simp, fun y _ ↦ by rw [hzero]; exact hnonneg y⟩
  have hP_FWD : example26NLP.IsFWD :=
    (example26NLP.isFWD_iff_exists_isOpt).mpr ⟨0, (hP_opt 0).mpr rfl⟩
  have hS0_opt : (example26NLP.subproblem (p := 1) (q := 1) 0).IsOpt 0 := by
    rw [SingularNLP.isOpt_iff_forall]
    refine ⟨fun _ ↦ by simp, fun z _ ↦ ?_⟩
    rw [SingularNLP.subproblem_obj, SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply,
      SingularNLP.partitionObj_apply]
    have h00 : (splitEuclideanCLE 1 1).symm (0, (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by simp
    rw [h00, hzero]; exact hnonneg _
  have hS0_FWD : (example26NLP.subproblem (p := 1) (q := 1) 0).IsFWD := hS0_opt.isFWD
  have hfeasS (y : EuclideanSpace ℝ (Fin 1)) :
      (example26NLP.subproblem (p := 1) (q := 1) y).feasibleSetEps 0 = Set.univ :=
    zero_con_feasibleSetEps _ (fun _ ↦ rfl)
  let y1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hS1_obj (z : EuclideanSpace ℝ (Fin 1)) :
      (example26NLP.subproblem (p := 1) (q := 1) y1).obj z = 1 * Real.exp (z 0) := by
    rw [SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply, example26NLP_obj,
      splitEuclideanCLE_1_1_symm_zero, splitEuclideanCLE_1_1_symm_one]
    simp [y1]
  have hS1_props := exp_subproblem_isFD_not_isFWD _ 1 zero_lt_one hS1_obj (fun _ ↦ rfl)
  have hval0 : example26NLP.subproblemVal (p := 1) (q := 1) 0 = 0 := by
    rw [SingularNLP.subproblemVal_eq_sInf, hfeasS 0]
    refine le_antisymm ?_ ?_
    · have hmem : ((example26NLP.subproblem (p := 1) (q := 1) 0).objEReal 0) = 0 := by
        rw [SingularNLP.objEReal_apply, SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply]
        have h00 : (splitEuclideanCLE 1 1).symm (0, (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
          simp
        rw [h00, hzero]; rfl
      exact (sInf_le (Set.mem_image_of_mem _
        (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1))))).trans_eq hmem
    · rw [le_sInf_iff]
      rintro _ ⟨z, _, rfl⟩
      rw [SingularNLP.objEReal_apply, SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply]
      exact EReal.coe_nonneg.mpr (hnonneg _)
  have hval1 : example26NLP.subproblemVal (p := 1) (q := 1) y1 = 0 :=
    exp_subproblemVal_eq_zero (p := 1) example26NLP y1 1 zero_lt_one (hfeasS y1) hS1_obj
  have hfeasR (y : EuclideanSpace ℝ (Fin 1)) :
      y ∈ example26NLP.reformFeasibleSet (p := 1) (q := 1) :=
    zero_con_mem_reformFeasibleSet (p := 1) (q := 1) example26NLP (fun _ ↦ rfl) y
  have hR_opt : ∀ y : EuclideanSpace ℝ (Fin 1),
      example26NLP.IsReformOpt (p := 1) (q := 1) y ↔ y = 0 ∨ y = y1 := by
    intro y
    rw [SingularNLP.isReformOpt_iff_mem_and_le]
    constructor
    · rintro ⟨_, _, hmin⟩
      by_contra hne; push Not at hne
      have ha : 0 < |y 0| := abs_pos.mpr fun h ↦ hne.1 (by ext i; fin_cases i; exact h)
      have hb : 0 < |y 0 - 1| :=
        abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne.2 (by ext i; fin_cases i; exact h))
      let m : ℝ := min (|y 0| * Real.exp (-1)) |y 0 - 1|
      have hm_pos : 0 < m := lt_min (mul_pos ha (Real.exp_pos (-1))) hb
      have hbound : (m : EReal) ≤ example26NLP.subproblemVal (p := 1) (q := 1) y := by
        rw [SingularNLP.le_subproblemVal_iff]
        intro z _
        rw [SingularNLP.objEReal_apply, SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply,
          example26NLP_obj, splitEuclideanCLE_1_1_symm_zero, splitEuclideanCLE_1_1_symm_one,
          EReal.coe_le_coe_iff]
        by_cases hz1 : -1 ≤ z 0
        · have hmul : m ≤ |y 0| * Real.exp (z 0) :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz1) ha.le)
          nlinarith [mul_nonneg hb.le (sq_nonneg (z 0))]
        · push Not at hz1
          have hmul : m ≤ |y 0 - 1| * z 0 ^ 2 :=
            (min_le_right _ _).trans (le_mul_of_one_le_right hb.le (by nlinarith))
          nlinarith [mul_nonneg ha.le (Real.exp_pos (z 0)).le]
      have hle0 := (hbound.trans (hmin 0 (hfeasR 0))).trans_eq hval0
      exact absurd (EReal.coe_le_coe_iff.mp hle0) (not_le_of_gt hm_pos)
    · rintro (rfl | rfl)
      · refine ⟨hfeasR 0, by rw [hval0]; exact EReal.bot_lt_zero, fun y' _ ↦ ?_⟩
        rw [hval0, SingularNLP.le_subproblemVal_iff]
        exact fun z _ ↦ EReal.coe_nonneg.mpr (hnonneg _)
      · refine ⟨hfeasR y1, by rw [hval1]; exact EReal.bot_lt_zero, fun y' _ ↦ ?_⟩
        rw [hval1, SingularNLP.le_subproblemVal_iff]
        exact fun z _ ↦ EReal.coe_nonneg.mpr (hnonneg _)
  have hR_FWD : example26NLP.IsReformFWD (p := 1) (q := 1) :=
    (SingularNLP.isReformFWD_iff_exists_isReformOpt (p := 1) (q := 1) example26NLP).mpr
      ⟨0, (hR_opt 0).mpr (Or.inl rfl)⟩
  exact ⟨hP_FWD, hP_opt, hR_FWD, hR_opt, ⟨hS0_FWD, hS0_opt⟩, hS1_props⟩

/-- Unconstrained `SingularNLP 2 1` with objective `φ(y, z) = |y| * exp z` and `c ≡ 0`. -/
@[expose] noncomputable def example27NLP : SingularNLP 2 1 where
  obj x := |x 0| * Real.exp (x 1)
  con _ := 0

@[simp, grind =] theorem example27NLP_obj (x : EuclideanSpace ℝ (Fin 2)) :
    example27NLP.obj x = |x 0| * Real.exp (x 1) := rfl

@[simp, grind =] theorem example27NLP_con (x : EuclideanSpace ℝ (Fin 2)) :
    example27NLP.con x = 0 := rfl

/-- Properties of `example27NLP`: `(P)` is `FWD` with `0` optimal, `S(0)` is `FWD`, and for all
`y ≠ 0`, `S(y)` is `FD` and not `FWD`. -/
theorem example2_7_props :
    (example27NLP.IsFWD ∧ example27NLP.IsOpt 0) ∧
      (example27NLP.subproblem (p := 1) (q := 1) 0).IsFWD ∧
      (∀ y : EuclideanSpace ℝ (Fin 1), y ≠ 0 →
        (example27NLP.subproblem (p := 1) (q := 1) y).IsFD ∧
          ¬ (example27NLP.subproblem (p := 1) (q := 1) y).IsFWD) := by
  have hP_opt0 : example27NLP.IsOpt 0 := by
    rw [example27NLP.isOpt_iff_forall]
    refine ⟨fun _ ↦ by simp, fun x _ ↦ ?_⟩
    simp only [example27NLP_obj, PiLp.zero_apply, abs_zero, Real.exp_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hS0_opt0 : (example27NLP.subproblem (p := 1) (q := 1) 0).IsOpt 0 := by
    rw [SingularNLP.isOpt_iff_forall]
    refine ⟨fun _ ↦ by simp, fun z _ ↦ ?_⟩
    rw [SingularNLP.subproblem_obj, SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply,
      SingularNLP.partitionObj_apply, example27NLP_obj, example27NLP_obj]
    have h00 : (splitEuclideanCLE 1 1).symm (0, (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by simp
    rw [h00]
    simp only [PiLp.zero_apply, abs_zero, Real.exp_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hSy (y : EuclideanSpace ℝ (Fin 1)) (hy : y ≠ 0) :
      (example27NLP.subproblem (p := 1) (q := 1) y).IsFD ∧
        ¬ (example27NLP.subproblem (p := 1) (q := 1) y).IsFWD := by
    have hy0 : y 0 ≠ 0 := fun h ↦ hy (by ext i; fin_cases i; exact h)
    refine exp_subproblem_isFD_not_isFWD _ |y 0| (abs_pos.mpr hy0) (fun z ↦ ?_) (fun _ ↦ rfl)
    rw [SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply, example27NLP_obj,
      splitEuclideanCLE_1_1_symm_zero, splitEuclideanCLE_1_1_symm_one]
  exact ⟨⟨hP_opt0.isFWD, hP_opt0⟩, hS0_opt0.isFWD, hSy⟩

/-- Constrained `SingularNLP 2 2` with objective `φ(y, z) = |y| + z ^ 2` and
`c(y, z) = (1 - y - z, 1 - y + z)`. -/
@[expose] noncomputable def example28NLP : SingularNLP 2 2 where
  obj x := |x 0| + x 1 ^ 2
  con x := WithLp.toLp 2 ![1 - x 0 - x 1, 1 - x 0 + x 1]

@[simp, grind =] theorem example28NLP_obj (x : EuclideanSpace ℝ (Fin 2)) :
    example28NLP.obj x = |x 0| + x 1 ^ 2 := rfl

@[simp, grind =] theorem example28NLP_con (x : EuclideanSpace ℝ (Fin 2)) :
    example28NLP.con x = WithLp.toLp 2 ![1 - x 0 - x 1, 1 - x 0 + x 1] := rfl

private lemma example2_8_subproblem_con0 (y z : EuclideanSpace ℝ (Fin 1)) :
    (example28NLP.subproblem (p := 1) (q := 1) y).con z 0 = 1 - y 0 - z 0 := by
  rw [SingularNLP.subproblem_con, example28NLP_con]
  change 1 - (splitEuclideanCLE 1 1).symm (y, z) 0 - (splitEuclideanCLE 1 1).symm (y, z) 1 = _
  rw [splitEuclideanCLE_1_1_symm_zero, splitEuclideanCLE_1_1_symm_one]

private lemma example2_8_subproblem_con1 (y z : EuclideanSpace ℝ (Fin 1)) :
    (example28NLP.subproblem (p := 1) (q := 1) y).con z 1 = 1 - y 0 + z 0 := by
  rw [SingularNLP.subproblem_con, example28NLP_con]
  change 1 - (splitEuclideanCLE 1 1).symm (y, z) 0 + (splitEuclideanCLE 1 1).symm (y, z) 1 = _
  rw [splitEuclideanCLE_1_1_symm_zero, splitEuclideanCLE_1_1_symm_one]

private lemma example2_8_subproblem_obj (y z : EuclideanSpace ℝ (Fin 1)) :
    (example28NLP.subproblem (p := 1) (q := 1) y).obj z = |y 0| + z 0 ^ 2 := by
  rw [SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply, example28NLP_obj]
  change |(splitEuclideanCLE 1 1).symm (y, z) 0| + ((splitEuclideanCLE 1 1).symm (y, z) 1) ^ 2 = _
  rw [splitEuclideanCLE_1_1_symm_zero, splitEuclideanCLE_1_1_symm_one]

/-- Properties of `example28NLP`: `(P)` is `FWD` with unique optimal solution `(1, 0)`,
`S(y)` is infeasible for `y < 1`, and `S(y)` is `FWD` for `1 ≤ y`. -/
theorem example2_8_props :
    example28NLP.IsFWD ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), example28NLP.IsOpt x ↔ x = WithLp.toLp 2 ![1, 0]) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1), y 0 < 1 →
        (example28NLP.subproblem (p := 1) (q := 1) y).IsInfeasible) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1), 1 ≤ y 0 →
        (example28NLP.subproblem (p := 1) (q := 1) y).IsFWD) := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxStar_con : ∀ k : Fin 2, example28NLP.con xStar k ≤ 0 := by
    intro k; fin_cases k <;> simp [xStar]
  have hxStar_obj : example28NLP.obj xStar = 1 := by simp [xStar]
  have hP_opt : ∀ x : EuclideanSpace ℝ (Fin 2), example28NLP.IsOpt x ↔ x = xStar := by
    intro x
    constructor
    · intro hx
      have h0 : 1 - x 0 - x 1 ≤ 0 := by simpa using SingularNLP.IsOpt.con_le example28NLP hx 0
      have h1 : 1 - x 0 + x 1 ≤ 0 := by simpa using SingularNLP.IsOpt.con_le example28NLP hx 1
      have hx0_ge : 1 ≤ x 0 := by linarith
      have hle := SingularNLP.IsOpt.le_of_con_le example28NLP hx hxStar_con
      rw [hxStar_obj, example28NLP_obj, abs_of_nonneg (by linarith : 0 ≤ x 0)] at hle
      have hx0_eq : x 0 = 1 := by nlinarith [sq_nonneg (x 1)]
      have hx1_eq : x 1 = 0 := by nlinarith
      ext i; fin_cases i <;> assumption
    · rintro rfl
      rw [example28NLP.isOpt_iff_forall]
      refine ⟨hxStar_con, fun y hy ↦ ?_⟩
      have h0 : 1 - y 0 - y 1 ≤ 0 := by simpa using hy 0
      have h1 : 1 - y 0 + y 1 ≤ 0 := by simpa using hy 1
      rw [hxStar_obj, example28NLP_obj, abs_of_nonneg (by linarith : 0 ≤ y 0)]
      nlinarith [sq_nonneg (y 1)]
  have hP_FWD : example28NLP.IsFWD :=
    (example28NLP.isFWD_iff_exists_isOpt).mpr ⟨xStar, (hP_opt xStar).mpr rfl⟩
  have hS_infeas (y : EuclideanSpace ℝ (Fin 1)) (hy : y 0 < 1) :
      (example28NLP.subproblem (p := 1) (q := 1) y).IsInfeasible := by
    rw [SingularNLP.isInfeasible_iff_not_isF, SingularNLP.isF_iff_exists]
    rintro ⟨z, hz⟩
    have h0 : 1 - y 0 - z 0 ≤ 0 := (example2_8_subproblem_con0 y z) ▸ hz 0
    have h1 : 1 - y 0 + z 0 ≤ 0 := (example2_8_subproblem_con1 y z) ▸ hz 1
    linarith
  have hS_FWD (y : EuclideanSpace ℝ (Fin 1)) (hy : 1 ≤ y 0) :
      (example28NLP.subproblem (p := 1) (q := 1) y).IsFWD := by
    rw [SingularNLP.isFWD_iff_exists_isOpt]
    refine ⟨0, (SingularNLP.isOpt_iff_forall _ 0).mpr ⟨?_, fun z _ ↦ ?_⟩⟩
    · have h0 : (example28NLP.subproblem (p := 1) (q := 1) y).con 0 0 ≤ 0 := by
        rw [example2_8_subproblem_con0]; simp only [PiLp.zero_apply, sub_zero]; linarith
      have h1 : (example28NLP.subproblem (p := 1) (q := 1) y).con 0 1 ≤ 0 := by
        rw [example2_8_subproblem_con1]; simp only [PiLp.zero_apply, add_zero]; linarith
      intro k; fin_cases k
      · exact h0
      · exact h1
    · rw [example2_8_subproblem_obj, example2_8_subproblem_obj]
      simp only [PiLp.zero_apply]
      nlinarith [sq_nonneg (z 0)]
  exact ⟨hP_FWD, hP_opt, hS_infeas, hS_FWD⟩

private lemma isPhase1Opt_iff_isMinOn_partitionSub {p q d : ℕ} (P : SingularNLP (p + q) d)
    (hmin : ∀ y : EuclideanSpace ℝ (Fin p), ∃ z : EuclideanSpace ℝ (Fin q), P.IsPhase1Opt y z)
    (y : EuclideanSpace ℝ (Fin p)) :
    ∃ z : EuclideanSpace ℝ (Fin q),
      IsMinOn (Optimization.l2SqViolation (Optimization.partitionSubConstraint P.partitionCon y))
        Set.univ z := by
  obtain ⟨z, hz⟩ := hmin y
  rw [P.isPhase1Opt_iff, P.phase1ViolationObj_def, SingularNLP.violation_def,
    P.subproblem_conFamily] at hz
  exact ⟨z, hz⟩

/-- If every subproblem constraint violation attains a global minimum, then every subproblem
`P.subproblem y` admits a unique minimal infeasibility `μ`. -/
theorem prop2_9_minInfeasibility {p q d : ℕ} (P : SingularNLP (p + q) d)
    (hmin : ∀ y : EuclideanSpace ℝ (Fin p), ∃ z : EuclideanSpace ℝ (Fin q), P.IsPhase1Opt y z) :
    ∀ y : EuclideanSpace ℝ (Fin p), ∃! μ : ℝ≥0∞, (P.subproblem y).HasMinInfeasibility μ := by
  intro y
  obtain ⟨μ, hμ, huniq⟩ := Optimization.exists_minimalInfeasibility_partitionSubConstraint
    P.partitionCon (isPhase1Opt_iff_isMinOn_partitionSub P hmin) y
  refine ⟨μ, ?_, fun μ' hμ' ↦ huniq μ' ?_⟩
  · dsimp only; rw [SingularNLP.hasMinInfeasibility_iff, P.subproblem_conFamily]; exact hμ
  · dsimp only at hμ'; rw [SingularNLP.hasMinInfeasibility_iff, P.subproblem_conFamily] at hμ'
    exact hμ'

private lemma isEpsFD_top_partition {p q d : ℕ} (P : SingularNLP (p + q) d)
    (htop : P.IsEpsFD ⊤) :
    Optimization.IsEpsilonFeasibleDefined
      (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon ⊤ := by
  rw [partition_objEReal_eq P, partition_conFamily_eq P,
    Optimization.isEpsilonFeasibleDefined_equiv_iff (splitEuclideanEquiv p q)]
  exact (P.isEpsFD_iff ⊤).mp htop

/-- If every subproblem constraint violation attains a global minimum and `P` is `⊤`-FD, then every
subproblem `P.subproblem y` has a unique minimal infeasibility `μ` and is `μ`-FD. -/
theorem prop2_9_subproblem_mu_fd {p q d : ℕ} (P : SingularNLP (p + q) d)
    (hmin : ∀ y : EuclideanSpace ℝ (Fin p), ∃ z : EuclideanSpace ℝ (Fin q), P.IsPhase1Opt y z)
    (htop : P.IsEpsFD ⊤) :
    ∀ y : EuclideanSpace ℝ (Fin p),
      ∃! μ : ℝ≥0∞, (P.subproblem y).HasMinInfeasibility μ ∧ (P.subproblem y).IsEpsFD μ := by
  intro y
  obtain ⟨μ, ⟨hμ, hFD⟩, huniq⟩ :=
    Optimization.existsUnique_minimalInfeasibility_defined_partitionSubConstraint
      (isEpsFD_top_partition P htop) (isPhase1Opt_iff_isMinOn_partitionSub P hmin) y
  refine ⟨μ, ⟨?_, ?_⟩, fun μ' ⟨hμ', _⟩ ↦ huniq μ' ⟨?_, ?_⟩⟩
  · rw [SingularNLP.hasMinInfeasibility_iff, P.subproblem_conFamily]; exact hμ
  · rw [SingularNLP.isEpsFD_iff, subproblem_objEReal_eq P y, P.subproblem_conFamily]; exact hFD
  · rw [SingularNLP.hasMinInfeasibility_iff, P.subproblem_conFamily] at hμ'; exact hμ'
  · exact Optimization.isEpsilonFeasibleDefined_minimalInfeasibility_of_top_feasibleDefined
      (isEpsFD_top_partition P htop)
      (by rw [SingularNLP.hasMinInfeasibility_iff, P.subproblem_conFamily] at hμ'; exact hμ')

end Section2_2

/-! ### 3. Two-Phase Numerical Resolution and Example -/

section Section2_3

/-- A Phase-1 minimizer `zTilde` of `(H_y)` yields the exact minimal infeasibility
`ENNReal.ofReal (P.phase1ViolationObj y zTilde)` of `P.subproblem y`. -/
theorem twoPhase_phase1_minInfeasibility {p q d : ℕ} (P : SingularNLP (p + q) d)
    {y : EuclideanSpace ℝ (Fin p)} {zTilde : EuclideanSpace ℝ (Fin q)}
    (hz : P.IsPhase1Opt y zTilde) :
    (P.subproblem y).HasMinInfeasibility (ENNReal.ofReal (P.phase1ViolationObj y zTilde)) := by
  rw [P.isPhase1Opt_iff, P.phase1ViolationObj_def, SingularNLP.violation_def] at hz
  rw [SingularNLP.hasMinInfeasibility_iff, P.phase1ViolationObj_apply, SingularNLP.violation_apply]
  exact Optimization.hasMinimalInfeasibility_of_isMinOn_l2SqViolation hz

/-- When `P` is `⊤`-FD and `zTilde` solves Phase 1 `(H_y)`, the Phase-2 subproblem `(S~_y)` at
level `P.phase1ViolationObj y zTilde` is `FD`. -/
theorem twoPhase_phase2_isFD {p q d : ℕ} (P : SingularNLP (p + q) d)
    {y : EuclideanSpace ℝ (Fin p)} {zTilde : EuclideanSpace ℝ (Fin q)}
    (htop : P.IsEpsFD ⊤) (hz : P.IsPhase1Opt y zTilde) :
    (P.phase2Subproblem y (P.phase1ViolationObj y zTilde)).IsFD := by
  have hμ := twoPhase_phase1_minInfeasibility P hz
  have hnonneg : 0 ≤ P.phase1ViolationObj y zTilde := by
    rw [P.phase1ViolationObj_apply]; exact (P.subproblem y).violation_nonneg zTilde
  have hset :
      (P.phase2Subproblem y (P.phase1ViolationObj y zTilde)).feasibleSetEps 0 =
        (P.subproblem y).feasibleSetEps (ENNReal.ofReal (P.phase1ViolationObj y zTilde)) := by
    rw [P.phase2Subproblem_feasibleSetEps_zero, P.phase2FeasibleSet_eq_epsilonFeasibleSet y hnonneg]
  have hμ' :
      Optimization.HasMinimalInfeasibility (Optimization.partitionSubConstraint P.partitionCon y)
        (ENNReal.ofReal (P.phase1ViolationObj y zTilde)) := by
    rw [SingularNLP.hasMinInfeasibility_iff, P.subproblem_conFamily] at hμ; exact hμ
  have hFD : (P.subproblem y).IsEpsFD (ENNReal.ofReal (P.phase1ViolationObj y zTilde)) := by
    rw [SingularNLP.isEpsFD_iff, subproblem_objEReal_eq P y, P.subproblem_conFamily]
    exact Optimization.isEpsilonFeasibleDefined_minimalInfeasibility_of_top_feasibleDefined
      (isEpsFD_top_partition P htop) hμ'
  rw [SingularNLP.isEpsFD_iff_bddBelow] at hFD
  rw [SingularNLP.isFD_iff_bddBelow]
  refine ⟨?_, ?_⟩
  · rw [SingularNLP.isF_iff, Optimization.isFeasible_iff, Optimization.isEpsilonFeasible_iff,
      ← SingularNLP.feasibleSetEps_def, hset]
    exact ((P.subproblem y).isEpsF_iff _).mp hFD.1
  · rw [hset]
    have hobj :
        (P.phase2Subproblem y (P.phase1ViolationObj y zTilde)).obj = (P.subproblem y).obj := by
      funext z; exact P.phase2Subproblem_obj y _ z
    rw [hobj]; exact hFD.2

/-- When `P.subproblem y` is feasible and `zTilde` solves Phase 1 `(H_y)`, the Phase-1 optimal value
is `0`, `zTilde` is exact-feasible for `P.subproblem y`, and Phase 2 at level `0` coincides in
feasible set and optimal solutions with `P.subproblem y`. -/
theorem twoPhase_exact_feasible_eq {p q d : ℕ} (P : SingularNLP (p + q) d)
    {y : EuclideanSpace ℝ (Fin p)} {zTilde : EuclideanSpace ℝ (Fin q)}
    (hF : (P.subproblem y).IsF) (hz : P.IsPhase1Opt y zTilde) :
    P.phase1ViolationObj y zTilde = 0 ∧
      zTilde ∈ (P.subproblem y).feasibleSetEps 0 ∧
      (P.phase2Subproblem y 0).feasibleSetEps 0 = (P.subproblem y).feasibleSetEps 0 ∧
      ∀ z : EuclideanSpace ℝ (Fin q),
        (P.phase2Subproblem y 0).IsOpt z ↔ (P.subproblem y).IsOpt z := by
  obtain ⟨z0, hz0⟩ := hF
  have hz0_viol : (P.subproblem y).violation z0 = 0 := by
    rw [(P.subproblem y).violation_eq_zero_iff]
    exact (P.subproblem y).mem_feasibleSetEps_zero_iff.mp hz0
  have hle : (P.subproblem y).violation zTilde ≤ (P.subproblem y).violation z0 :=
    (P.isPhase1Opt_iff_forall y zTilde).mp hz z0
  have hviol0 : P.phase1ViolationObj y zTilde = 0 := by
    rw [P.phase1ViolationObj_apply]
    exact le_antisymm (hle.trans_eq hz0_viol) ((P.subproblem y).violation_nonneg zTilde)
  have hzTilde_mem : zTilde ∈ (P.subproblem y).feasibleSetEps 0 := by
    rw [(P.subproblem y).mem_feasibleSetEps_zero_iff, ← (P.subproblem y).violation_eq_zero_iff,
      ← P.phase1ViolationObj_apply]
    exact hviol0
  have hset : (P.phase2Subproblem y 0).feasibleSetEps 0 = (P.subproblem y).feasibleSetEps 0 := by
    rw [P.phase2Subproblem_feasibleSetEps_zero,
      P.phase2FeasibleSet_eq_epsilonFeasibleSet y (le_refl 0), ENNReal.ofReal_zero]
  have hopt_iff : ∀ z : EuclideanSpace ℝ (Fin q),
      (P.phase2Subproblem y 0).IsOpt z ↔ (P.subproblem y).IsOpt z := by
    intro z; rw [SingularNLP.isOpt_iff_isMinOn, SingularNLP.isOpt_iff_isMinOn, hset]
    have hobj : (P.phase2Subproblem y 0).obj = (P.subproblem y).obj := by
      funext w; exact P.phase2Subproblem_obj y 0 w
    rw [hobj]
  exact ⟨hviol0, hzTilde_mem, hset, hopt_iff⟩

/-- Exact two-phase behavior on `example28NLP`: for `y 0 < 1`, `S(y)` is infeasible, Phase 1
`(H_y)` has unique minimizer `z = 0` with value `2 * (1 - y 0) ^ 2`, Phase 2 `(S~_y)` has unique
minimizer `z = 0` with objective `|y 0|`, and moving from `y = 0` into `(0, 1]` strictly decreases
infeasibility while raising the objective, reaching the primal optimum at `(1, 0)`. -/
theorem example2_10_twoPhase_exact :
    (∀ y : EuclideanSpace ℝ (Fin 1), y 0 < 1 →
      (example28NLP.subproblem (p := 1) (q := 1) y).IsInfeasible ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        example28NLP.IsPhase1Opt (p := 1) (q := 1) y z ↔ z = 0) ∧
      example28NLP.phase1ViolationObj (p := 1) (q := 1) y 0 = 2 * (1 - y 0) ^ 2 ∧
      (example28NLP.phase2Subproblem (p := 1) (q := 1) y (2 * (1 - y 0) ^ 2)).IsOpt 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        (example28NLP.phase2Subproblem (p := 1) (q := 1) y
          (2 * (1 - y 0) ^ 2)).IsOpt z ↔ z = 0) ∧
      example28NLP.partitionObj (p := 1) (q := 1) (y, 0) = |y 0|) ∧
    (∀ y : EuclideanSpace ℝ (Fin 1), y 0 ∈ Set.Ico 0 1 →
      example28NLP.partitionObj (p := 1) (q := 1) (y, 0) = y 0) ∧
    (∀ y : EuclideanSpace ℝ (Fin 1), y 0 ∈ Set.Ioc 0 1 →
      example28NLP.partitionObj (p := 1) (q := 1) (0, 0) <
        example28NLP.partitionObj (p := 1) (q := 1) (y, 0) ∧
      (example28NLP.subproblem (p := 1) (q := 1) y).violation 0 <
        (example28NLP.subproblem (p := 1) (q := 1) 0).violation 0) ∧
    ((example28NLP.subproblem (p := 1) (q := 1) (WithLp.toLp 2 ![1])).violation 0 = 0 ∧
      example28NLP.IsOpt ((splitEuclideanCLE 1 1).symm (WithLp.toLp 2 ![1], 0))) := by
  have hviol_eq (y z : EuclideanSpace ℝ (Fin 1)) :
      (example28NLP.subproblem (p := 1) (q := 1) y).violation z =
        (max (1 - y 0 - z 0) 0) ^ 2 + (max (1 - y 0 + z 0) 0) ^ 2 := by
    rw [SingularNLP.violation_apply, Optimization.l2SqViolation_apply, Fin.sum_univ_two,
      SingularNLP.conFamily_apply, SingularNLP.conFamily_apply,
      example2_8_subproblem_con0, example2_8_subproblem_con1]
  have hviol_zero (y : EuclideanSpace ℝ (Fin 1)) (hy : y 0 ≤ 1) :
      (example28NLP.subproblem (p := 1) (q := 1) y).violation 0 = 2 * (1 - y 0) ^ 2 := by
    rw [hviol_eq y 0]
    simp only [PiLp.zero_apply, sub_zero, add_zero, max_eq_left (sub_nonneg.mpr hy)]
    ring
  have hviol_lb (y z : EuclideanSpace ℝ (Fin 1)) (hy : y 0 < 1) :
      2 * (1 - y 0) ^ 2 ≤ (example28NLP.subproblem (p := 1) (q := 1) y).violation z := by
    rw [hviol_eq y z]
    have hsum : 2 * (1 - y 0) ≤ max (1 - y 0 - z 0) 0 + max (1 - y 0 + z 0) 0 := by
      linarith [le_max_left (1 - y 0 - z 0) 0, le_max_left (1 - y 0 + z 0) 0]
    nlinarith [sq_nonneg (max (1 - y 0 - z 0) 0 - max (1 - y 0 + z 0) 0)]
  have hviol_eq_iff (y z : EuclideanSpace ℝ (Fin 1)) (hy : y 0 < 1) :
      (example28NLP.subproblem (p := 1) (q := 1) y).violation z ≤ 2 * (1 - y 0) ^ 2 ↔
        z = 0 := by
    constructor
    · intro hle; rw [hviol_eq y z] at hle
      have ha : 0 < 1 - y 0 := sub_pos.mpr hy
      set u := max (1 - y 0 - z 0) 0; set v := max (1 - y 0 + z 0) 0
      have hu : 1 - y 0 - z 0 ≤ u := le_max_left _ _
      have hv : 1 - y 0 + z 0 ≤ v := le_max_left _ _
      have huv_eq : u = v := by
        have hdiff_sq : (u - v) ^ 2 ≤ 0 := by nlinarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _)))
      have huv_sum : u + v = 2 * (1 - y 0) := by nlinarith
      have hz0 : z 0 = 0 := by linarith
      ext i; fin_cases i; exact hz0
    · rintro rfl; exact (hviol_zero y hy.le).le
  have hpart_zero (y : EuclideanSpace ℝ (Fin 1)) :
      example28NLP.partitionObj (p := 1) (q := 1) (y, 0) = |y 0| := by
    rw [← SingularNLP.subproblem_obj, example2_8_subproblem_obj]; simp
  have hprops := example2_8_props
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    have hph1 : ∀ z : EuclideanSpace ℝ (Fin 1),
        example28NLP.IsPhase1Opt (p := 1) (q := 1) y z ↔ z = 0 := fun z ↦ by
      rw [SingularNLP.isPhase1Opt_iff_forall]
      refine ⟨fun hmin ↦ (hviol_eq_iff y z hy).mp ((hmin 0).trans_eq (hviol_zero y hy.le)),
        fun h z' ↦ by subst h; rw [hviol_zero y hy.le]; exact hviol_lb y z' hy⟩
    have hval0 :
        example28NLP.phase1ViolationObj (p := 1) (q := 1) y 0 = 2 * (1 - y 0) ^ 2 := by
      rw [SingularNLP.phase1ViolationObj_apply]; exact hviol_zero y hy.le
    have hph2 : ∀ z : EuclideanSpace ℝ (Fin 1),
        (example28NLP.phase2Subproblem (p := 1) (q := 1) y
          (2 * (1 - y 0) ^ 2)).IsOpt z ↔ z = 0 := fun z ↦ by
      rw [SingularNLP.isOpt_iff_forall]
      refine ⟨fun ⟨hcon, _⟩ ↦ (hviol_eq_iff y z hy).mp
        (by simpa [SingularNLP.phase2Subproblem_con] using hcon 0), ?_⟩
      rintro rfl
      refine ⟨fun _ ↦ by rw [SingularNLP.phase2Subproblem_con, hviol_zero y hy.le, sub_self],
        fun z' hz' ↦ ?_⟩
      have hz'_le : (example28NLP.subproblem (p := 1) (q := 1) y).violation z' ≤
          2 * (1 - y 0) ^ 2 := by simpa [SingularNLP.phase2Subproblem_con] using hz' 0
      rw [(hviol_eq_iff y z' hy).mp hz'_le]
    exact ⟨hprops.2.2.1 y hy, hph1, hval0, (hph2 0).mpr rfl, hph2, hpart_zero y⟩
  · intro y hy; rw [hpart_zero y, abs_of_nonneg hy.1]
  · intro y hy
    rw [hpart_zero 0, hpart_zero y]
    simp only [PiLp.zero_apply, abs_zero]
    rw [abs_of_pos hy.1, hviol_zero y hy.2, hviol_zero 0 (by norm_num)]
    have h00 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    rw [h00]; refine ⟨hy.1, ?_⟩
    have h1 : 0 ≤ 1 - y 0 := sub_nonneg.mpr hy.2
    have h2 : 1 - y 0 < 1 := by linarith [hy.1]
    nlinarith
  · have hy1 : (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1 := by simp
    refine ⟨by rw [hviol_zero _ hy1]; simp, ?_⟩
    have heq :
        (splitEuclideanCLE 1 1).symm
          (WithLp.toLp 2 ![(1 : ℝ)], (0 : EuclideanSpace ℝ (Fin 1))) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i
      · exact splitEuclideanCLE_1_1_symm_zero (WithLp.toLp 2 ![1]) 0
      · exact splitEuclideanCLE_1_1_symm_one (WithLp.toLp 2 ![1]) 0
    rw [heq]; exact (hprops.2.1 (WithLp.toLp 2 ![1, 0])).mpr rfl

/-- Counterexample showing `φ(y, z~*_y) = y` fails without sign restriction `0 ≤ y` for the
two-phase benchmark problem `example28NLP`: at `y = -1 < 1`, `S(y)` is infeasible, `z = 0` is the
unique Phase-1 and Phase-2 minimizer, and `φ(y, 0) = |y| = 1 ≠ -1`. -/
theorem example2_10_neg_y_counterexample :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    y 0 < 1 ∧
      (example28NLP.subproblem (p := 1) (q := 1) y).IsInfeasible ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        (example28NLP.phase2Subproblem (p := 1) (q := 1) y (2 * (1 - y 0) ^ 2)).IsOpt z ↔
          z = 0) ∧
      example28NLP.partitionObj (p := 1) (q := 1) (y, 0) = 1 ∧
      example28NLP.partitionObj (p := 1) (q := 1) (y, 0) ≠ y 0 := by
  dsimp only
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hy : y 0 < 1 := by simp [y]
  obtain ⟨hinf, _, _, _, hph2, hpart⟩ := example2_10_twoPhase_exact.1 y hy
  have hval : example28NLP.partitionObj (p := 1) (q := 1) (y, 0) = 1 := by
    rw [hpart]; simp [y]
  refine ⟨hy, hinf, hph2, hval, ?_⟩
  rw [hval]
  norm_num

end Section2_3

end Papers.arxiv_2112_00413
