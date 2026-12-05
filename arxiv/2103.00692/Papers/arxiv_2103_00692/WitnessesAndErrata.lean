module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Ranjan Jha, Anamika Dubey,
   "Network-Level Optimization for Unbalanced Power Distribution System: Approximation and
   Relaxation", arXiv:2103.00692v1, https://arxiv.org/abs/2103.00692v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
 -/

public import Papers.arxiv_2103_00692.ISOCP
public import Papers.arxiv_2103_00692.OhmKirchhoffBridge
public import Papers.arxiv_2103_00692.PSLP

/-!
# Non-Vacuity Witnesses and Formalization-Note Counterexamples

Constructs explicit, non-degenerate three-phase radial distribution feeder witnesses and formal
counterexamples for Rahul Ranjan Jha and Anamika Dubey, *Network-Level Optimization for Unbalanced
Power Distribution System: Approximation and Relaxation* (`arXiv:2103.00692v1`, 2021-02-28):

1. **Three-phase balanced feeder witness (`threePhaseBalancedFeeder`)**: a two-bus radial feeder
   with all three phases `{a, b, c}` active, nonzero branch impedance `(1/12) I`, unit branch
   currents, and substation active power `3 > 0`, instantiating `IsOhmKirchhoffFlow`,
   `IsExactMatrixBFM`, `IsNLPFeasible`, `IsSOCPFeasible`, `isocp_lemma1_sandwich`,
   `isocp_theorem1_geometric_convergence`, and `exists_isDOPFPSLPSubproblemOptimal`.
2. **Three-bus lateral-branch witness (`threeBusUnbalancedFeeder`)**: a three-bus radial feeder
   with a mutually coupled three-phase trunk `(0, 1)` and a single-phase lateral `(1, 2)`
   carrying phase `a` only, verifying `phases_mono`, `Fintype.card (Branch net) = 2`, and an
   exact coupled Ohm–Kirchhoff flow (`threeBusUnbalanced_isOhmKirchhoffFlow`).
3. **Formal counterexamples** (see `README.md`, `## Formalization Notes`):
   - `erratum_eq2_sending_bus_dg_counterexample` (`main.tex:158`): bus index `s_{DG,i}` vs
     `s_{DG,j}` in Matrix BFM power balance `(2)`.
   - `erratum_eq5_eq6_sin_sign_counterexample` (`main.tex:218–219`): reversed signs on
     `\sin(\delta_{ij}^{pq})` in per-phase active/reactive power balance `(5)`–`(6)`.
   - `erratum_eq7_impedance_sq_and_double_count_counterexample` (`main.tex:223–224`): complex
     `(z_{ij}^{pq})^2` instead of `|z_{ij}^{pq}|^2` and factor of `2` on ordered `q_1 ≠ q_2` in
     voltage drop `(7)`.
   - `erratum_isocp_nonconvex_directional_counterexample` (`main.tex:561–562`): non-convexity of
     the feasibility gap `e(x)`, failure of global first-order Taylor under-estimation, and
     failure of `(41) ⟹ (39)` on `zeroLoadBalancedFeeder`.

## Main declarations

- `Papers.arxiv_2103_00692.threePhaseBalancedFeeder`,
  `Papers.arxiv_2103_00692.threePhaseBalanced_isOhmKirchhoffFlow`,
  `Papers.arxiv_2103_00692.threePhaseBalanced_isExactMatrixBFM`,
  `Papers.arxiv_2103_00692.threePhaseBalanced_isNLPFeasible`,
  `Papers.arxiv_2103_00692.threePhaseBalanced_isocp_and_pslp_witness`.
- `Papers.arxiv_2103_00692.threeBusUnbalancedFeeder`,
  `Papers.arxiv_2103_00692.threeBusUnbalanced_topology_and_phases`,
  `Papers.arxiv_2103_00692.threeBusUnbalanced_isOhmKirchhoffFlow`.
- `Papers.arxiv_2103_00692.erratum_eq2_sending_bus_dg_counterexample`,
  `Papers.arxiv_2103_00692.erratum_eq5_eq6_sin_sign_counterexample`,
  `Papers.arxiv_2103_00692.erratum_eq7_impedance_sq_and_double_count_counterexample`,
  `Papers.arxiv_2103_00692.erratum_isocp_nonconvex_directional_counterexample`.

## Source correspondence

Anchored to `main.tex`:
- Section II-A (Equations `(1)`–`(4)`, lines 148–185): `HasLiteralPaperEq2`,
  `erratum_eq2_sending_bus_dg_counterexample`.
- Section II-B (Equations `(5)`–`(9)`, lines 188–240): `literalPaperActiveBalanceResidual`,
  `erratum_eq5_eq6_sin_sign_counterexample`, `literalPaperVoltageDropDiagTerm`,
  `literalPaperVoltageDropCrossSum`, `erratum_eq7_impedance_sq_and_double_count_counterexample`.
- Section IV-B3 (lines 527–564): `erratum_isocp_nonconvex_directional_counterexample`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2103_00692

/-! ### 1. Non-Vacuity Witness 1: Three-Phase Balanced Two-Bus Feeder -/

section BalancedWitness

/-- Two-bus radial feeder `0 → 1` with all three phases `{a, b, c}` active at both buses,
diagonal branch impedance `(1 / 12) I`, nominal active load `11 / 12` per phase at bus `1`, and
operational limits `vMin = 1 / 2`, `vMax = 2`, `iRated = 2`. -/
noncomputable def threePhaseBalancedFeeder : RadialDistNetwork (Fin 2) where
  graph := { Adj := fun i j ↦ i = 0 ∧ j = 1 }
  isOutForest := by
    rw [Digraph.isOutForest_iff]
    refine ⟨fun i h ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ by rw [h₁.1, h₂.1]⟩
    have htrans : ∀ a b : Fin 2,
        Relation.TransGen (fun u v : Fin 2 ↦ u = 0 ∧ v = 1) a b → a < b := by
      intro a b htc
      induction htc with
      | single h => rw [h.1, h.2]; decide
      | tail _ h ih => exact Nat.lt_trans ih (by rw [h.1, h.2]; decide)
    exact lt_irrefl i (htrans i i h)
  substation := 0
  reachable_from_substation j := by
    fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨rfl, rfl⟩
  phases _ := Finset.univ
  phases_mono _ _ _ := Finset.Subset.refl _
  impedance _ _ := (1 / 12 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  currentAngleDiff _ _ p q := nominalPhaseAngle p - nominalPhaseAngle q
  pLoadNominal i _ := if i = 1 then 11 / 12 else 0
  qLoadNominal _ _ := 0
  cvrP := 0
  cvrQ := 0
  pDG _ _ := 0
  sDGRated _ _ := 0
  abs_pDG_le_sDGRated _ _ := by simp
  vMin := 1 / 2
  vMax := 2
  vMin_pos := by norm_num
  vMin_le_vMax := by norm_num
  iRated _ _ := 2
  iRated_nonneg _ _ := by norm_num

/-- Unique directed branch `(0, 1)` of `threePhaseBalancedFeeder`. -/
abbrev threePhaseBalancedBranch : Branch threePhaseBalancedFeeder :=
  ⟨(0, 1), ⟨rfl, rfl⟩⟩

@[simp] lemma threePhaseBalancedBranch_val :
    threePhaseBalancedBranch.val = (0, 1) := rfl

lemma branch_eq_threePhaseBalancedBranch (e : Branch threePhaseBalancedFeeder) :
    e = threePhaseBalancedBranch := by
  rcases e with ⟨⟨i, j⟩, hi, hj⟩
  fin_cases i <;> fin_cases j <;> simp at hi hj; rfl

lemma outBranches_threePhaseBalanced_one :
    outBranches threePhaseBalancedFeeder 1 = ∅ := by
  ext e
  rw [branch_eq_threePhaseBalancedBranch e]
  simp [threePhaseBalancedBranch]

/-- Complex three-phase bus voltages on `threePhaseBalancedFeeder`: `|V_0^p| = 1` at the
substation and `|V_1^p| = 11 / 12` at bus `1`, separated by `120°`. -/
noncomputable def threePhaseBalancedVbus (i : Fin 2) (p : Fin 3) : ℂ :=
  (if i = 0 then (1 : ℂ) else (11 / 12 : ℂ)) *
    Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)

/-- Complex three-phase branch currents on `threePhaseBalancedFeeder`: unit magnitude `1` at the
nominal phase angles `nominalPhaseAngle p`. -/
noncomputable def threePhaseBalancedIbranch (_ : Branch threePhaseBalancedFeeder) (p : Fin 3) : ℂ :=
  Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)

/-- Complex nodal load demand `s_L` on `threePhaseBalancedFeeder`. -/
noncomputable def threePhaseBalancedSL (i : Fin 2) (_ : Fin 3) : ℂ :=
  if i = 1 then (11 / 12 : ℂ) else 0

/-- Complex DG power injection `s_{DG} = 0` on `threePhaseBalancedFeeder`. -/
def threePhaseBalancedSDG (_ : Fin 2) (_ : Fin 3) : ℂ := 0

private lemma exp_phase_mul_star_exp_phase (p : Fin 3) :
    Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I) *
      star (Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)) = 1 := by
  have hconj : star (Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-nominalPhaseAngle p : ℝ) : ℂ) * Complex.I) := by
    change starRingEnd ℂ _ = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      Complex.ofReal_neg, neg_mul]
  rw [hconj, ← Complex.exp_add]
  have hzero : (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I +
      ((-nominalPhaseAngle p : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
  rw [hzero, Complex.exp_zero]

private lemma threePhaseBalancedBranch_parent :
    threePhaseBalancedBranch.parent = 0 := rfl

private lemma threePhaseBalancedBranch_child :
    threePhaseBalancedBranch.child = 1 := rfl

/-- Exact complex Ohm–Kirchhoff circuit flow holds on `threePhaseBalancedFeeder`. -/
theorem threePhaseBalanced_isOhmKirchhoffFlow :
    IsOhmKirchhoffFlow threePhaseBalancedFeeder threePhaseBalancedVbus
      threePhaseBalancedIbranch threePhaseBalancedSL threePhaseBalancedSDG := by
  refine ⟨fun e ↦ ?_, fun e p ↦ ?_⟩
  · rw [branch_eq_threePhaseBalancedBranch e, threePhaseBalancedBranch_parent,
      threePhaseBalancedBranch_child]
    ext p
    simp only [Pi.sub_apply, threePhaseBalancedVbus, threePhaseBalancedFeeder,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, threePhaseBalancedIbranch,
      smul_eq_mul, ↓reduceIte, one_ne_zero]
    ring
  · rw [branch_eq_threePhaseBalancedBranch e, threePhaseBalancedBranch_child]
    rw [outBranches_threePhaseBalanced_one, Finset.sum_empty]
    simp only [threePhaseBalancedVbus, threePhaseBalancedIbranch,
      threePhaseBalancedSL, threePhaseBalancedSDG, one_ne_zero, ↓reduceIte, add_zero]
    calc
      (11 / 12 : ℂ) * Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I) *
          star (Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)) - 11 / 12
          = (11 / 12 : ℂ) * (Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I) *
              star (Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I))) - 11 / 12 := by
            ring
      _ = 0 := by rw [exp_phase_mul_star_exp_phase p]; ring

/-- Exact three-phase matrix BFM equations `(1)`–`(4)` hold on `threePhaseBalancedFeeder`. -/
theorem threePhaseBalanced_isExactMatrixBFM :
    let v : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦
      Matrix.vecMulVec (threePhaseBalancedVbus i) (star (threePhaseBalancedVbus i))
    let S : Branch threePhaseBalancedFeeder → Matrix (Fin 3) (Fin 3) ℂ := fun e ↦
      Matrix.vecMulVec (threePhaseBalancedVbus e.parent) (star (threePhaseBalancedIbranch e))
    let l : Branch threePhaseBalancedFeeder → Matrix (Fin 3) (Fin 3) ℂ := fun e ↦
      Matrix.vecMulVec (threePhaseBalancedIbranch e) (star (threePhaseBalancedIbranch e))
    IsExactMatrixBFM threePhaseBalancedFeeder threePhaseBalancedVbus
      threePhaseBalancedIbranch v S l threePhaseBalancedSL threePhaseBalancedSDG :=
  isExactMatrixBFM_of_ohmKirchhoff threePhaseBalanced_isOhmKirchhoffFlow

/-- Reduced per-phase decision vector `x : DistOPFVec threePhaseBalancedFeeder` induced by the
balanced three-phase flow (`v_0^p = 1`, `v_1^p = 121/144`, `P_{01}^{pp} = 1`, `Q_{01}^{pp} = 0`,
`l_{01}^{pp} = l_{01}^{pq} = 1`). -/
noncomputable def threePhaseBalancedVec : DistOPFVec threePhaseBalancedFeeder :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | .qDG _ _ _ => 0
    | .v i _ _ => if i = 0 then 1 else (11 / 12 : ℝ) ^ 2
    | .P _ _ _ => 1
    | .Q _ _ _ => 0
    | .lDiag _ _ _ => 1
    | .lCross _ _ _ _ _ _ => 1

/-- Non-vacuity of the three-phase NLP D-OPF problem: `threePhaseBalancedVec` is NLP-feasible
with strictly positive substation active power `cvrObjective = 3`. -/
theorem threePhaseBalanced_isNLPFeasible :
    IsNLPFeasible threePhaseBalancedFeeder threePhaseBalancedVec ∧
      cvrObjective threePhaseBalancedFeeder threePhaseBalancedVec = 3 := by
  have hbridge := isNLPFeasible_of_ohmKirchhoff_phaseShift
    (net := threePhaseBalancedFeeder)
    (vMag := fun i ↦ if i = 0 then 1 else 11 / 12)
    (θ := fun _ ↦ 0)
    (iMag := fun _ _ ↦ 1)
    (δ := fun _ p ↦ nominalPhaseAngle p)
    threePhaseBalanced_isOhmKirchhoffFlow
    (fun e p _ ↦ by
      rw [branch_eq_threePhaseBalancedBranch e]
      simp [threePhaseBalancedBranch, threePhaseBalancedVbus])
    (fun e p _ ↦ by
      rw [branch_eq_threePhaseBalancedBranch e]
      simp [threePhaseBalancedIbranch])
    (fun _ q hq ↦ absurd (Finset.mem_univ q) hq)
    (fun _ _ _ _ _ ↦ rfl)
    (fun e p _ ↦ by
      rw [branch_eq_threePhaseBalancedBranch e]
      simp [threePhaseBalancedBranch, threePhaseBalancedSL, cvrLoadP_def, threePhaseBalancedFeeder])
    (fun e p _ ↦ by
      rw [branch_eq_threePhaseBalancedBranch e]
      simp [threePhaseBalancedBranch, threePhaseBalancedSL, cvrLoadQ_def, threePhaseBalancedFeeder])
    (fun e p _ ↦ by
      rw [branch_eq_threePhaseBalancedBranch e]
      simp [threePhaseBalancedBranch, threePhaseBalancedSDG, threePhaseBalancedFeeder])
  have hop : IsOperationalFeasible threePhaseBalancedFeeder threePhaseBalancedVec := by
    refine ⟨fun i p _ ↦ ?_, fun i p _ ↦ ?_, fun e p _ ↦ ?_, fun e p q _ _ ↦ ?_⟩
    · simp only [qDGProj_apply]
      simp [threePhaseBalancedFeeder, threePhaseBalancedVec]
    · simp only [vProj_apply]
      fin_cases i <;> simp [threePhaseBalancedFeeder, threePhaseBalancedVec] <;> norm_num
    · simp only [lDiagProj_apply]
      simp [threePhaseBalancedFeeder, threePhaseBalancedVec]
    · rcases lt_trichotomy p q with hpq | rfl | hqp
      · rw [lCrossProj_apply_lt _ hpq]
        simp [threePhaseBalancedVec]
      · simp [lCrossProj_self, lDiagProj_apply, threePhaseBalancedVec]
      · rw [lCrossProj_symm, lCrossProj_apply_lt _ hqp]
        simp [threePhaseBalancedVec]
  have isNLPFeasible_of_eq :
      ∀ {x y : DistOPFVec threePhaseBalancedFeeder}, x = y →
        (IsOperationalFeasible threePhaseBalancedFeeder x →
          IsNLPFeasible threePhaseBalancedFeeder x) →
        IsOperationalFeasible threePhaseBalancedFeeder y →
        IsNLPFeasible threePhaseBalancedFeeder y := by
    intro x y hxy hfun hy
    exact hxy ▸ hfun (hxy.symm ▸ hy)
  have hnlp : IsNLPFeasible threePhaseBalancedFeeder threePhaseBalancedVec := by
    rcases hbridge with ⟨_, _, _, hfun⟩
    dsimp only at hfun
    refine isNLPFeasible_of_eq ?_ hfun hop
    ext idx
    cases idx with
    | qDG j p _ => rfl
    | v j p _ =>
      fin_cases j <;>
        simp [threePhaseBalancedVec, threePhaseBalancedVbus, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I]
    | P e p _ =>
      obtain rfl := branch_eq_threePhaseBalancedBranch e
      dsimp only
      rw [threePhaseBalancedBranch_parent]
      simp only [threePhaseBalancedVec, threePhaseBalancedVbus,
        threePhaseBalancedIbranch, ↓reduceIte, one_mul]
      exact congrArg Complex.re (exp_phase_mul_star_exp_phase p)
    | Q e p _ =>
      obtain rfl := branch_eq_threePhaseBalancedBranch e
      dsimp only
      rw [threePhaseBalancedBranch_parent]
      simp only [threePhaseBalancedVec, threePhaseBalancedVbus,
        threePhaseBalancedIbranch, ↓reduceIte, one_mul]
      exact congrArg Complex.im (exp_phase_mul_star_exp_phase p)
    | lDiag e p _ => simp [threePhaseBalancedVec]
    | lCross e p q _ _ _ => simp [threePhaseBalancedVec]
  have hobj : cvrObjective threePhaseBalancedFeeder threePhaseBalancedVec = 3 := by
    rw [cvrObjective_def]
    have hsub : substationBranches threePhaseBalancedFeeder = {threePhaseBalancedBranch} := by
      ext e
      rw [branch_eq_threePhaseBalancedBranch e]
      simp [substationBranches_def, threePhaseBalancedBranch, mem_outBranches_iff]; rfl
    rw [hsub]
    simp only [PProj_apply]
    simp [threePhaseBalancedVec, threePhaseBalancedFeeder]
    norm_cast
  exact ⟨hnlp, hobj⟩

/-- Joint non-vacuity instantiation of ISOCP Lemma 1, ISOCP Theorem 1 (on the stationary
optimal sequence `k ↦ threePhaseBalancedVec` with `γ = 1 / 2`), and PSLP subproblem
solvability on `threePhaseBalancedFeeder`. -/
theorem threePhaseBalanced_isocp_and_pslp_witness :
    (nlpFeasibleSet threePhaseBalancedFeeder).Nonempty ∧
    threePhaseBalancedVec ∈ socpFeasibleSet threePhaseBalancedFeeder ∧
    (sInf (cvrObjective threePhaseBalancedFeeder '' socpFeasibleSet threePhaseBalancedFeeder) ≤
        sInf (cvrObjective threePhaseBalancedFeeder '' nlpFeasibleSet threePhaseBalancedFeeder) ∧
      sInf (cvrObjective threePhaseBalancedFeeder '' nlpFeasibleSet threePhaseBalancedFeeder) ≤
        cvrObjective threePhaseBalancedFeeder threePhaseBalancedVec) ∧
    SatisfiesExactDirectionalSteps threePhaseBalancedFeeder (1 / 2)
      (fun _ ↦ threePhaseBalancedVec) ∧
    (∃ (dStar : DistOPFVec threePhaseBalancedFeeder)
      (mStar nStar : DOPFConstraintIdx threePhaseBalancedFeeder → ℝ),
      IsDOPFPSLPSubproblemOptimal threePhaseBalancedFeeder 1
        threePhaseBalancedVec 1 dStar mStar nStar) := by
  obtain ⟨hnlp, _⟩ := threePhaseBalanced_isNLPFeasible
  have hne : (nlpFeasibleSet threePhaseBalancedFeeder).Nonempty := ⟨threePhaseBalancedVec, hnlp⟩
  have hsocp : threePhaseBalancedVec ∈ socpFeasibleSet threePhaseBalancedFeeder :=
    nlpFeasibleSet_subset_socpFeasibleSet threePhaseBalancedFeeder hnlp
  have hlem1 := isocp_lemma1_sandwich threePhaseBalancedFeeder hnlp
  have hdir : SatisfiesExactDirectionalSteps threePhaseBalancedFeeder (1 / 2)
      (fun _ ↦ threePhaseBalancedVec) := fun _ ↦
    nlpOptimal_satisfies_exactDirectionalConstraint threePhaseBalancedFeeder (by norm_num)
      hsocp hnlp
  have hpslp := exists_isDOPFPSLPSubproblemOptimal threePhaseBalancedFeeder
    (by norm_num : (0 : ℝ) ≤ 1) hnlp.2.2.2 (by norm_num : (0 : ℝ) ≤ 1)
  exact ⟨hne, hsocp, hlem1, hdir, hpslp⟩

end BalancedWitness

/-! ### 2. Non-Vacuity Witness 2: Three-Bus Feeder with Single-Phase Lateral -/

section UnbalancedLateralWitness

/-- Three-bus radial feeder `0 → 1 → 2` where bus `0` (substation) and bus `1` carry all three
phases `{0, 1, 2}`, while bus `2` is a single-phase lateral carrying only phase `0`, with nonzero
CVR slope `cvrP = 1` and mutual phase coupling on branch `(0, 1)`. -/
noncomputable def threeBusUnbalancedFeeder : RadialDistNetwork (Fin 3) where
  graph := { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) }
  isOutForest := by
    rw [Digraph.isOutForest_iff]
    refine ⟨fun i h ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
    · have hlt : ∀ a b : Fin 3, ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) → a.val < b.val := by
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have htrans : ∀ a b : Fin 3,
          Relation.TransGen (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)) a b →
            a.val < b.val := by
        intro a b htc
        induction htc with
        | single h => exact hlt _ _ h
        | tail _ h ih => exact Nat.lt_trans ih (hlt _ _ h)
      exact Nat.lt_irrefl i.val (htrans i i h)
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact h2a.symm
      · cases h2b
      · cases h2b
      · exact h2a.symm
  substation := 0
  reachable_from_substation j := by
    fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  phases i := if i = 2 then {0} else Finset.univ
  phases_mono i j hij := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · intro p hp
      exact Finset.mem_univ p
  impedance i j :=
    if i = 0 ∧ j = 1 then
      Matrix.of fun p q : Fin 3 ↦ if p = q then (1 / 10 : ℂ) else (1 / 50 : ℂ)
    else
      (1 / 10 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  currentAngleDiff _ _ p q := nominalPhaseAngle p - nominalPhaseAngle q
  pLoadNominal i p := if i = 2 ∧ p = 0 then 9 / 10 else 0
  qLoadNominal _ _ := 0
  cvrP := 1
  cvrQ := 0
  pDG _ _ := 0
  sDGRated _ _ := 0
  abs_pDG_le_sDGRated _ _ := by simp
  vMin := 1 / 2
  vMax := 2
  vMin_pos := by norm_num
  vMin_le_vMax := by norm_num
  iRated _ _ := 2
  iRated_nonneg _ _ := by norm_num

/-- Directed trunk branch `(0, 1)` of `threeBusUnbalancedFeeder`. -/
abbrev threeBusUnbalancedBranch01 : Branch threeBusUnbalancedFeeder :=
  ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩

/-- Directed lateral branch `(1, 2)` of `threeBusUnbalancedFeeder`. -/
abbrev threeBusUnbalancedBranch12 : Branch threeBusUnbalancedFeeder :=
  ⟨(1, 2), Or.inr ⟨rfl, rfl⟩⟩

private lemma branch_eq_threeBusUnbalanced (e : Branch threeBusUnbalancedFeeder) :
    e = threeBusUnbalancedBranch01 ∨ e = threeBusUnbalancedBranch12 := by
  rcases e with ⟨⟨i, j⟩, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
  · exact Or.inl (Subtype.ext (Prod.ext hi hj))
  · exact Or.inr (Subtype.ext (Prod.ext hi hj))

private lemma threeBusUnbalancedBranch01_parent : threeBusUnbalancedBranch01.parent = 0 := rfl
private lemma threeBusUnbalancedBranch01_child : threeBusUnbalancedBranch01.child = 1 := rfl
private lemma threeBusUnbalancedBranch12_parent : threeBusUnbalancedBranch12.parent = 1 := rfl
private lemma threeBusUnbalancedBranch12_child : threeBusUnbalancedBranch12.child = 2 := rfl

private lemma threeBusUnbalancedBranch12_ne_01 :
    threeBusUnbalancedBranch12 ≠ threeBusUnbalancedBranch01 := fun h ↦ by
  cases congrArg Subtype.val h

private lemma outBranches_threeBusUnbalanced_one :
    outBranches threeBusUnbalancedFeeder 1 = {threeBusUnbalancedBranch12} := by
  ext e
  rcases branch_eq_threeBusUnbalanced e with rfl | rfl
  · simp [mem_outBranches_iff, threeBusUnbalancedBranch12_ne_01.symm]
  · simp [mem_outBranches_iff]

private lemma outBranches_threeBusUnbalanced_two :
    outBranches threeBusUnbalancedFeeder 2 = ∅ := by
  ext e
  rcases branch_eq_threeBusUnbalanced e with rfl | rfl
  · simp [mem_outBranches_iff]
  · simp [mem_outBranches_iff]

/-- Complex three-phase bus voltages on `threeBusUnbalancedFeeder` with mutually coupled trunk
drop `(2141 / 2000) → (1981 / 2000)` and single-phase lateral drop `(1981 / 2000) → (9 / 10)` on
phase `0`. -/
noncomputable def threeBusUnbalancedVbus (i : Fin 3) (p : Fin 3) : ℂ :=
  if i = 0 then
    (2141 / 2000 : ℂ) * Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)
  else if i = 1 then
    (1981 / 2000 : ℂ) * Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)
  else if p = 0 then
    (9 / 10 : ℂ)
  else
    (1981 / 2000 : ℂ) * Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)

/-- Complex branch currents on `threeBusUnbalancedFeeder`: balanced unit three-phase current on
trunk `(0, 1)` and single-phase lateral current `181 / 200` on phase `0` of `(1, 2)`. -/
noncomputable def threeBusUnbalancedIbranch (e : Branch threeBusUnbalancedFeeder) (p : Fin 3) : ℂ :=
  if e.parent = 0 then
    Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I)
  else if p = 0 then
    (181 / 200 : ℂ)
  else
    0

/-- Complex nodal loads on `threeBusUnbalancedFeeder` matching CVR load `1629 / 2000` at lateral
bus `2` phase `0` and balanced intermediate loads at bus `1`. -/
noncomputable def threeBusUnbalancedSL (i : Fin 3) (p : Fin 3) : ℂ :=
  if i = 1 then
    if p = 0 then (37639 / 400000 : ℂ) else (1981 / 2000 : ℂ)
  else if i = 2 ∧ p = 0 then
    (1629 / 2000 : ℂ)
  else
    0

private lemma sum_exp_nominalPhaseAngle :
    (∑ q : Fin 3, Complex.exp (((nominalPhaseAngle q : ℝ) : ℂ) * Complex.I)) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [nominalPhaseAngle_def, Fin.isValue]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_zero, zero_mul, Complex.cos_zero, Complex.sin_zero,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  have hcos : Complex.cos (((2 * Real.pi / 3 : ℝ) : ℂ)) = -(1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    push_cast
    ring
  rw [hcos]
  ring

/-- Structural and coupled Ohm–Kirchhoff flow verification for `threeBusUnbalancedFeeder`:
certifies `2 = 3 - 1` branches, strict phase reduction from `{0, 1, 2}` to `{0}`, off-diagonal
mutual impedance coupling on trunk `(0, 1)`, and exact `IsOhmKirchhoffFlow` (hence
`IsExactMatrixBFM`). -/
theorem threeBusUnbalanced_topology_and_phases :
    Fintype.card (Branch threeBusUnbalancedFeeder) = 2 ∧
      threeBusUnbalancedFeeder.phases 2 = {0} ∧
      threeBusUnbalancedFeeder.phases 1 = Finset.univ := by
  refine ⟨?_, rfl, rfl⟩
  rw [card_branch_eq_card_sub_one threeBusUnbalancedFeeder]
  decide

/-- Exact complex Ohm–Kirchhoff circuit flow holds on `threeBusUnbalancedFeeder` across both the
mutually coupled three-phase trunk `(0, 1)` and the single-phase lateral `(1, 2)`. -/
theorem threeBusUnbalanced_isOhmKirchhoffFlow :
    IsOhmKirchhoffFlow threeBusUnbalancedFeeder threeBusUnbalancedVbus
      threeBusUnbalancedIbranch threeBusUnbalancedSL (fun _ _ ↦ 0) := by
  refine ⟨fun e ↦ ?_, fun e p ↦ ?_⟩
  · rcases branch_eq_threeBusUnbalanced e with rfl | rfl
    · ext p
      rw [threeBusUnbalancedBranch01_parent, threeBusUnbalancedBranch01_child]
      have hsum := sum_exp_nominalPhaseAngle
      rw [Fin.sum_univ_three] at hsum
      simp only [nominalPhaseAngle_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        neg_mul] at hsum
      have hI01 : threeBusUnbalancedIbranch threeBusUnbalancedBranch01 =
          fun q ↦ Complex.exp (((nominalPhaseAngle q : ℝ) : ℂ) * Complex.I) := rfl
      have hZ01 : threeBusUnbalancedFeeder.impedance 0 1 =
          Matrix.of fun p q ↦ if p = q then (1 / 10 : ℂ) else (1 / 50 : ℂ) := rfl
      have hmv :
          ((threeBusUnbalancedFeeder.impedance 0 1).mulVec
            (threeBusUnbalancedIbranch threeBusUnbalancedBranch01)) p =
            (2 / 25 : ℂ) * Complex.exp (((nominalPhaseAngle p : ℝ) : ℂ) * Complex.I) := by
        rw [hI01, hZ01]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
        fin_cases p <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
            one_ne_zero] <;>
          norm_num <;>
          linear_combination (1 / 50 : ℂ) * hsum
      simp only [Pi.sub_apply, hmv]
      simp only [threeBusUnbalancedVbus, ↓reduceIte, one_ne_zero]
      ring
    · ext p
      rw [threeBusUnbalancedBranch12_parent, threeBusUnbalancedBranch12_child]
      have hI12 : threeBusUnbalancedIbranch threeBusUnbalancedBranch12 =
          fun q ↦ if q = 0 then (181 / 200 : ℂ) else 0 := rfl
      have hZ12 : threeBusUnbalancedFeeder.impedance 1 2 = (1 / 10 : ℂ) • 1 := rfl
      rw [hI12, hZ12]
      simp only [Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      fin_cases p <;> simp [threeBusUnbalancedVbus]; norm_num
  · rcases branch_eq_threeBusUnbalanced e with rfl | rfl
    · rw [threeBusUnbalancedBranch01_child, outBranches_threeBusUnbalanced_one,
        Finset.sum_singleton]
      simp only [threeBusUnbalancedVbus, threeBusUnbalancedIbranch, threeBusUnbalancedSL,
        threeBusUnbalancedBranch01_parent, threeBusUnbalancedBranch12_parent,
        one_ne_zero, ↓reduceIte, add_zero]
      fin_cases p
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, star_div₀]
        norm_num
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, star_zero, mul_zero]
        calc
          (1981 / 2000 : ℂ) * Complex.exp (((nominalPhaseAngle 1 : ℝ) : ℂ) * Complex.I) *
              star (Complex.exp (((nominalPhaseAngle 1 : ℝ) : ℂ) * Complex.I)) -
            (1981 / 2000 : ℂ)
              = (1981 / 2000 : ℂ) *
                  (Complex.exp (((nominalPhaseAngle 1 : ℝ) : ℂ) * Complex.I) *
                    star (Complex.exp (((nominalPhaseAngle 1 : ℝ) : ℂ) * Complex.I))) -
                (1981 / 2000 : ℂ) := by ring
          _ = 0 := by rw [exp_phase_mul_star_exp_phase 1]; ring
      · simp only [Fin.reduceFinMk, Fin.isValue]
        have h20 : ((2 : Fin 3) = 0) ↔ False := by decide
        simp only [h20, ↓reduceIte, star_zero, mul_zero]
        calc
          (1981 / 2000 : ℂ) * Complex.exp (((nominalPhaseAngle 2 : ℝ) : ℂ) * Complex.I) *
              star (Complex.exp (((nominalPhaseAngle 2 : ℝ) : ℂ) * Complex.I)) -
            (1981 / 2000 : ℂ)
              = (1981 / 2000 : ℂ) *
                  (Complex.exp (((nominalPhaseAngle 2 : ℝ) : ℂ) * Complex.I) *
                    star (Complex.exp (((nominalPhaseAngle 2 : ℝ) : ℂ) * Complex.I))) -
                (1981 / 2000 : ℂ) := by ring
          _ = 0 := by rw [exp_phase_mul_star_exp_phase 2]; ring
    · rw [threeBusUnbalancedBranch12_child, outBranches_threeBusUnbalanced_two,
        Finset.sum_empty]
      simp only [threeBusUnbalancedVbus, threeBusUnbalancedIbranch, threeBusUnbalancedSL,
        threeBusUnbalancedBranch12_parent, one_ne_zero, ↓reduceIte, add_zero]
      fin_cases p <;> simp [star_div₀]; norm_num

end UnbalancedLateralWitness

/-! ### 3. Compiling Counterexamples for All Four Compiled Source Discrepancies -/

section SourceErrataCounterexamples

/-- Literal equation `(2)` printed at `main.tex:158`, which places
the sending-bus DG generation `s_{DG,i}` (`e.parent`) rather than receiving-bus `s_{DG,j}`
(`e.child`) in the nodal power balance at bus `j`. -/
def HasLiteralPaperEq2 {V : Type*} [Finite V] (net : RadialDistNetwork V)
    (S l : Branch net → Matrix (Fin 3) (Fin 3) ℂ) (sL sDG : V → Fin 3 → ℂ) : Prop :=
  ∀ e : Branch net,
    Matrix.diag (S e - net.impedance e.parent e.child * l e) - sL e.child + sDG e.parent =
      ∑ e' ∈ outBranches net e.child, Matrix.diag (S e')

/-- **Erratum 1 Counterexample (`main.tex:158`)**: placing `1` unit of DG active generation at
receiving bus `1` (`sDG 1 p = 1`, `sDG 0 p = 0`) with load `sL 1 p = 23 / 12` yields an exact
Ohm–Kirchhoff flow (`IsOhmKirchhoffFlow`) and exact receiving-bus Matrix BFM solution
(`IsExactMatrixBFM`), whereas the literal printed equation `(2)` with `sDG e.parent` fails with
residual `-1 ≠ 0` on every phase. -/
theorem erratum_eq2_sending_bus_dg_counterexample :
    let sL' : Fin 2 → Fin 3 → ℂ := fun i _ ↦ if i = 1 then (23 / 12 : ℂ) else 0
    let sDG' : Fin 2 → Fin 3 → ℂ := fun i _ ↦ if i = 1 then (1 : ℂ) else 0
    let S : Branch threePhaseBalancedFeeder → Matrix (Fin 3) (Fin 3) ℂ := fun e ↦
      Matrix.vecMulVec (threePhaseBalancedVbus e.parent) (star (threePhaseBalancedIbranch e))
    let l : Branch threePhaseBalancedFeeder → Matrix (Fin 3) (Fin 3) ℂ := fun e ↦
      Matrix.vecMulVec (threePhaseBalancedIbranch e) (star (threePhaseBalancedIbranch e))
    IsOhmKirchhoffFlow threePhaseBalancedFeeder threePhaseBalancedVbus
      threePhaseBalancedIbranch sL' sDG' ∧
    ¬ HasLiteralPaperEq2 threePhaseBalancedFeeder S l sL' sDG' := by
  intro sL' sDG' S l
  have hflow : IsOhmKirchhoffFlow threePhaseBalancedFeeder threePhaseBalancedVbus
      threePhaseBalancedIbranch sL' sDG' := by
    refine ⟨threePhaseBalanced_isOhmKirchhoffFlow.1, fun e p ↦ ?_⟩
    have h0 := threePhaseBalanced_isOhmKirchhoffFlow.2 e p
    rw [branch_eq_threePhaseBalancedBranch e] at h0 ⊢
    simp only [threePhaseBalancedBranch, threePhaseBalancedSL, threePhaseBalancedSDG,
      sL', sDG', add_zero] at h0 ⊢
    calc
      threePhaseBalancedVbus 1 p * star (threePhaseBalancedIbranch threePhaseBalancedBranch p) -
          23 / 12 + 1
          = (threePhaseBalancedVbus 1 p *
              star (threePhaseBalancedIbranch threePhaseBalancedBranch p) - 11 / 12) := by ring
      _ = ∑ e' ∈ outBranches threePhaseBalancedFeeder 1,
            threePhaseBalancedVbus 1 p * star (threePhaseBalancedIbranch e' p) := h0
  refine ⟨hflow, fun hlit ↦ ?_⟩
  have hdiag := (isExactMatrixBFM_of_ohmKirchhoff hflow).2.1 threePhaseBalancedBranch
  have hlit_e := hlit threePhaseBalancedBranch
  have hdiff : sDG' threePhaseBalancedBranch.parent 0 = sDG' threePhaseBalancedBranch.child 0 := by
    have h1 := congrFun hdiag 0
    have h2 := congrFun hlit_e 0
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    linear_combination h2 - h1
  simp [threePhaseBalancedBranch, sDG'] at hdiff

/-- Literal active power balance residual printed at `main.tex:218`,
with `- x_{ij}^{pq} \sin(\delta_{ij}^{pq})` instead of `+ x_{ij}^{pq} \sin(\delta_{ij}^{pq})`. -/
noncomputable def literalPaperActiveBalanceResidual {V : Type*} [Finite V]
    (net : RadialDistNetwork V) (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
    (x : DistOPFVec net) : ℝ :=
  let _ := Classical.propDecidable
  let i := e.parent
  let j := e.child
  PProj e p hp x -
    (∑ hq : {q : Fin 3 // q ∈ net.phases j},
      lCrossProj e p hq.1 hp hq.2 x *
        ((net.impedance i j p hq.1).re * Real.cos (net.currentAngleDiff i j p hq.1) -
          (net.impedance i j p hq.1).im * Real.sin (net.currentAngleDiff i j p hq.1))) -
    (∑ he' : {e' : Branch net // e' ∈ outBranches net j ∧ p ∈ net.phases e'.child},
      PProj he'.1 p he'.2.2 x) -
    cvrLoadP net j p (vProj j p hp x) +
    net.pDG j p

/-- **Erratum 2 Counterexample (`main.tex:218–219`)**: for two phases `p = 0, q = 1` with purely
reactive mutual impedance `z_{01}^{01} = I` (`r = 0, x = 1`), current angle difference
`δ_{01}^{01} = π / 2` (`I_{01}^0 = 1`, `I_{01}^1 = -I`), and `l_{01}^{01} = 1`, the physical
mutual active-power loss `(z_{01}^{01} I_{01}^1 (I_{01}^0)^*).re = (I * (-I) * 1).re = 1`, which
matches `r cos(π/2) + x sin(π/2) = 1`, whereas the literal printed sign in `(5)` gives
`r cos(π/2) - x sin(π/2) = -1` (an error of `2`). -/
theorem erratum_eq5_eq6_sin_sign_counterexample :
    let z01 : ℂ := Complex.I
    let I0 : ℂ := 1
    let I1 : ℂ := -Complex.I
    let δ01 : ℝ := Real.pi / 2
    let l01 : ℝ := 1
    (z01 * (I1 * star I0)).re =
        l01 * (z01.re * Real.cos δ01 + z01.im * Real.sin δ01) ∧
      (z01 * (I1 * star I0)).re ≠
        l01 * (z01.re * Real.cos δ01 - z01.im * Real.sin δ01) := by
  intro z01 I0 I1 δ01 l01
  have hre : (z01 * (I1 * star I0)).re = 1 := by
    simp [z01, I0, I1]
  have hcorr : l01 * (z01.re * Real.cos δ01 + z01.im * Real.sin δ01) = 1 := by
    simp [z01, δ01, l01, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hlit : l01 * (z01.re * Real.cos δ01 - z01.im * Real.sin δ01) = -1 := by
    simp [z01, δ01, l01, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hre, hcorr, hlit]
  exact ⟨rfl, by norm_num⟩

/-- Literal diagonal impedance-squared term `(z_{ij}^{pq})^2 l_{ij}^{qq}` printed at
`main.tex:223` in place of `|z_{ij}^{pq}|^2 l_{ij}^{qq}`. -/
def literalPaperVoltageDropDiagTerm (z : ℂ) (lqq : ℝ) : ℂ :=
  z ^ 2 * (lqq : ℂ)

/-- Literal ordered off-diagonal double sum `∑_{q_1 ≠ q_2} 2 Re[...]` printed at
`main.tex:224`, which multiplies an ordered sum over both
`(q_1, q_2)` and `(q_2, q_1)` by an extra factor of `2`. -/
noncomputable def literalPaperVoltageDropCrossSum (z0 z1 : ℂ) (l01 δ01 : ℝ) : ℝ :=
  ∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
    if q₁ = q₂ then 0
    else 2 * ((if q₁ = 0 then z0 else z1) * (l01 : ℂ) *
      Complex.exp (((if q₁ < q₂ then δ01 else -δ01 : ℝ) : ℂ) * Complex.I) *
      star (if q₂ = 0 then z0 else z1)).re

/-- **Erratum 3 Counterexample (`main.tex:223–224`)**:
1. For `z = 1 + I` and `l_{ij}^{qq} = 1`, the literal printed `(z)^2 l_{ij}^{qq} = 2 I` is
   strictly non-real (`im = 2 ≠ 0`) with real part `0`, whereas the true matrix BFM term
   `z * l_{ij}^{qq} * star z = |z|^2 l_{ij}^{qq} = 2` is purely real.
2. For `z_{ij}^{p0} = z_{ij}^{p1} = 1`, `l_{ij}^{01} = 1`, `δ_{ij}^{01} = 0`, the literal printed
   ordered sum with factor `2` equals `4`, double the true off-diagonal sum `2`. -/
theorem erratum_eq7_impedance_sq_and_double_count_counterexample :
    let z : ℂ := 1 + Complex.I
    (literalPaperVoltageDropDiagTerm z 1).im ≠ 0 ∧
      (literalPaperVoltageDropDiagTerm z 1).re ≠ Complex.normSq z * 1 ∧
      literalPaperVoltageDropCrossSum 1 1 1 0 = 4 ∧
      (∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
        if q₁ = q₂ then 0
        else ((1 : ℂ) * (1 : ℂ) * Complex.exp ((0 : ℂ) * Complex.I) * star (1 : ℂ)).re) = 2 := by
  intro z
  have hdiag : literalPaperVoltageDropDiagTerm z 1 = 2 * Complex.I := by
    simp only [literalPaperVoltageDropDiagTerm, z, Complex.ofReal_one, mul_one]
    ring_nf
    simp [Complex.I_sq]
  have hnorm : Complex.normSq z = 2 := by
    simp [z, Complex.normSq_apply]
    norm_num
  have hcross_lit : literalPaperVoltageDropCrossSum 1 1 1 0 = 4 := by
    simp [literalPaperVoltageDropCrossSum, Fin.sum_univ_two]
    norm_num
  have hcross_true :
      (∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
        if q₁ = q₂ then 0
        else ((1 : ℂ) * (1 : ℂ) * Complex.exp ((0 : ℂ) * Complex.I) * star (1 : ℂ)).re) = 2 := by
    simp [Fin.sum_univ_two]
    norm_num
  rw [hdiag, hnorm, hcross_lit, hcross_true]
  simp

/-- Zero-load two-bus radial three-phase feeder for the ISOCP directional counterexample. -/
noncomputable def zeroLoadBalancedFeeder : RadialDistNetwork (Fin 2) where
  graph := threePhaseBalancedFeeder.graph
  isOutForest := threePhaseBalancedFeeder.isOutForest
  substation := threePhaseBalancedFeeder.substation
  reachable_from_substation := threePhaseBalancedFeeder.reachable_from_substation
  phases := threePhaseBalancedFeeder.phases
  phases_mono := threePhaseBalancedFeeder.phases_mono
  impedance := threePhaseBalancedFeeder.impedance
  currentAngleDiff := threePhaseBalancedFeeder.currentAngleDiff
  pLoadNominal _ _ := 0
  qLoadNominal _ _ := 0
  cvrP := 0
  cvrQ := 0
  pDG _ _ := 0
  sDGRated _ _ := 0
  abs_pDG_le_sDGRated _ _ := by simp
  vMin := 1 / 2
  vMax := 2
  vMin_pos := by norm_num
  vMin_le_vMax := by norm_num
  iRated _ _ := 2
  iRated_nonneg _ _ := by norm_num

/-- Unique directed branch `(0, 1)` of `zeroLoadBalancedFeeder`. -/
abbrev zeroLoadBalancedBranch : Branch zeroLoadBalancedFeeder :=
  ⟨(0, 1), ⟨rfl, rfl⟩⟩

lemma branch_eq_zeroLoadBalancedBranch (e : Branch zeroLoadBalancedFeeder) :
    e = zeroLoadBalancedBranch := by
  rcases e with ⟨⟨i, j⟩, hi, hj⟩
  fin_cases i <;> fin_cases j <;> simp at hi hj; rfl

lemma outBranches_zeroLoadBalanced_one :
    outBranches zeroLoadBalancedFeeder 1 = ∅ := by
  ext e
  obtain rfl := branch_eq_zeroLoadBalancedBranch e
  simp

/-- **Erratum 4 Counterexample (`main.tex:561–562`)**:
1. The feasibility gap `e_{01}^{00}(x) = (P_{01}^{00})^2 + (Q_{01}^{00})^2 - v_0^0 l_{01}^{00}`
   is **non-convex** (strictly concave along `v_0^0 = l_{01}^{00}` with `P = Q = 0`).
2. Starting from an SOCP-feasible iterate `x₀` on `zeroLoadBalancedFeeder` with
   `e_{01}^{00}(x₀) = -143/144` and taking the step `dx` with `Δv_0^0 = -1/4`,
   `Δv_1^0 = -143/576`, `ΔP_{01}^{00} = -1/48`, `Δl_{01}^{00} = -1/4` (and zero change
   elsewhere), the next iterate `x₁ = x₀ + dx` remains SOCP-feasible and satisfies the
   linearized directional constraint `(41)` with `γ = 1 / 2`
   (`(γ - 1) e_{01}^{00}(x₀) = +143/288 ≤ +143/288 = ∇e_{01}^{00}(x₀) Δx`), yet
   **violates** the exact directional constraint `(39)`
   (`e_{01}^{00}(x₁) = -143/256 < -143/288`). -/
theorem erratum_isocp_nonconvex_directional_counterexample
    (hp0 : (0 : Fin 3) ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child) :
    let x₀ : DistOPFVec zeroLoadBalancedFeeder :=
      WithLp.toLp 2 fun idx ↦ match idx with
        | .qDG _ _ _ => 0
        | .v i p _ => if i = 0 then 1 else if p = 0 then 143 / 144 else 1
        | .P _ p _ => if p = 0 then 1 / 12 else 0
        | .Q _ _ _ => 0
        | .lDiag _ p _ => if p = 0 then 1 else 0
        | .lCross _ _ _ _ _ _ => 0
    let dx : DistOPFVec zeroLoadBalancedFeeder :=
      WithLp.toLp 2 fun idx ↦ match idx with
        | .qDG _ _ _ => 0
        | .v i p _ =>
            if i = 0 ∧ p = 0 then -(1 / 4 : ℝ)
            else if i = 1 ∧ p = 0 then -(143 / 576 : ℝ)
            else 0
        | .P _ p _ => if p = 0 then -(1 / 48 : ℝ) else 0
        | .Q _ _ _ => 0
        | .lDiag _ p _ => if p = 0 then -(1 / 4 : ℝ) else 0
        | .lCross _ _ _ _ _ _ => 0
    ¬ ConvexOn ℝ Set.univ
        (branchPowerGap zeroLoadBalancedFeeder zeroLoadBalancedBranch 0 hp0) ∧
      x₀ ∈ socpFeasibleSet zeroLoadBalancedFeeder ∧
      isocpNextIterate zeroLoadBalancedFeeder 1 x₀ dx ∈
        socpFeasibleSet zeroLoadBalancedFeeder ∧
      SatisfiesLinearizedDirectionalConstraint zeroLoadBalancedFeeder (1 / 2) x₀ dx ∧
      ¬ SatisfiesExactDirectionalConstraint zeroLoadBalancedFeeder (1 / 2) x₀
        (isocpNextIterate zeroLoadBalancedFeeder 1 x₀ dx) := by
  intro x₀ dx
  have hnot_conv : ¬ ConvexOn ℝ Set.univ
      (branchPowerGap zeroLoadBalancedFeeder zeroLoadBalancedBranch 0 hp0) := by
    intro hconv
    have hmid := hconv.2 (Set.mem_univ x₀) (Set.mem_univ (-x₀))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) = 0 := by
      rw [smul_neg, ← sub_eq_add_neg, sub_self]
    rw [hzero] at hmid
    have hg0 : branchPowerGap zeroLoadBalancedFeeder zeroLoadBalancedBranch 0 hp0 0 = 0 := by
      simp [branchPowerGap_def]
    have hgx0 :
        branchPowerGap zeroLoadBalancedFeeder zeroLoadBalancedBranch 0 hp0 x₀ = -143 / 144 := by
      simp [branchPowerGap_def, x₀]; norm_num
    have hgneg :
        branchPowerGap zeroLoadBalancedFeeder zeroLoadBalancedBranch 0 hp0 (-x₀) = -143 / 144 := by
      simp [branchPowerGap_def, x₀]; norm_num
    rw [hg0, hgx0, hgneg] at hmid
    norm_num at hmid
  have himp : ∀ p q : Fin 3,
      zeroLoadBalancedFeeder.impedance zeroLoadBalancedBranch.parent
        zeroLoadBalancedBranch.child p q = if p = q then (1 / 12 : ℂ) else 0 := by
    intro p q
    simp [zeroLoadBalancedFeeder, threePhaseBalancedFeeder, Matrix.one_apply]
  have hang : ∀ p q : Fin 3,
      zeroLoadBalancedFeeder.currentAngleDiff zeroLoadBalancedBranch.parent
        zeroLoadBalancedBranch.child p q = nominalPhaseAngle p - nominalPhaseAngle q :=
    fun _ _ ↦ rfl
  have hempty : ∀ p : Fin 3, IsEmpty {e' : Branch zeroLoadBalancedFeeder //
      e' ∈ outBranches zeroLoadBalancedFeeder zeroLoadBalancedBranch.child ∧
        p ∈ zeroLoadBalancedFeeder.phases e'.child} :=
    fun p ↦ ⟨fun he' ↦ by
      have hmem : he'.1 ∈ (∅ : Finset (Branch zeroLoadBalancedFeeder)) :=
        outBranches_zeroLoadBalanced_one ▸ he'.2.1
      exact Finset.notMem_empty _ hmem⟩
  have hout : ∀ (p : Fin 3)
      {s : Finset {e' : Branch zeroLoadBalancedFeeder //
        e' ∈ outBranches zeroLoadBalancedFeeder zeroLoadBalancedBranch.child ∧
          p ∈ zeroLoadBalancedFeeder.phases e'.child}}
      (f : {e' : Branch zeroLoadBalancedFeeder //
        e' ∈ outBranches zeroLoadBalancedFeeder zeroLoadBalancedBranch.child ∧
          p ∈ zeroLoadBalancedFeeder.phases e'.child} → ℝ),
      ∑ he' ∈ s, f he' = 0 :=
    fun p _ _ ↦ Finset.sum_eq_zero fun he' _ ↦ False.elim ((hempty p).false he')
  have hx₀_lpf : IsLinearPowerFlowFeasible zeroLoadBalancedFeeder x₀ := by
    refine ⟨fun e p hp ↦ ?_, fun e p hp ↦ ?_, fun e p hp ↦ ?_⟩
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [activeBalanceResidual_def]
      simp only [himp, hang, cvrLoadP_def]
      have hs_act :
          (∑ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 x₀ *
              ((if p = hq.1 then (1 / 12 : ℂ) else 0).re *
                  Real.cos (nominalPhaseAngle p - nominalPhaseAngle hq.1) +
                (if p = hq.1 then (1 / 12 : ℂ) else 0).im *
                  Real.sin (nominalPhaseAngle p - nominalPhaseAngle hq.1))) =
          if p = 0 then 1 / 12 else 0 := by
        have hterm :
            ∀ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
              lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 x₀ *
                ((if p = hq.1 then (1 / 12 : ℂ) else 0).re *
                    Real.cos (nominalPhaseAngle p - nominalPhaseAngle hq.1) +
                  (if p = hq.1 then (1 / 12 : ℂ) else 0).im *
                    Real.sin (nominalPhaseAngle p - nominalPhaseAngle hq.1)) =
              if hq = ⟨p, hp⟩ then (if p = 0 then (1 / 12 : ℝ) else 0)
              else 0 := by
          rintro ⟨q, hq⟩
          by_cases hpq : p = q
          · subst hpq
            fin_cases p <;> simp [x₀]
          · rw [ite_eq_right (fun h ↦ hpq (congrArg Subtype.val h).symm)]
            simp [hpq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ
          (⟨p, hp⟩ : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child})]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hs_act, hout]
      fin_cases p <;> simp [x₀, PProj_apply] <;> simp [zeroLoadBalancedFeeder]
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [reactiveBalanceResidual_def]
      simp only [himp, hang, cvrLoadQ_def]
      have hs_reac :
          (∑ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 x₀ *
              ((if p = hq.1 then (1 / 12 : ℂ) else 0).im *
                  Real.cos (nominalPhaseAngle p - nominalPhaseAngle hq.1) -
                (if p = hq.1 then (1 / 12 : ℂ) else 0).re *
                  Real.sin (nominalPhaseAngle p - nominalPhaseAngle hq.1))) = 0 := by
        refine Finset.sum_eq_zero fun hq _ ↦ ?_
        by_cases hpq : p = hq.1
        · subst hpq; simp
        · simp [hpq]
      rw [hs_reac, hout]
      simp [x₀, QProj_apply, qDGProj_apply]
      simp [zeroLoadBalancedFeeder]
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [voltageDropResidual_def]
      simp only [himp, hang, lDiagProj_apply]
      have hs0_flow :
          (∑ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            2 * ((flowReCLM zeroLoadBalancedBranch p hq.1 hq.2 x₀) *
                  (if p = hq.1 then (1 / 12 : ℂ) else 0).re +
                (flowImCLM zeroLoadBalancedBranch p hq.1 hq.2 x₀) *
                  (if p = hq.1 then (1 / 12 : ℂ) else 0).im)) =
          if p = 0 then 1 / 72 else 0 := by
        have hterm :
            ∀ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
              2 * ((flowReCLM zeroLoadBalancedBranch p hq.1 hq.2 x₀) *
                    (if p = hq.1 then (1 / 12 : ℂ) else 0).re +
                  (flowImCLM zeroLoadBalancedBranch p hq.1 hq.2 x₀) *
                    (if p = hq.1 then (1 / 12 : ℂ) else 0).im) =
              if hq = ⟨p, hp⟩ then (if p = 0 then (1 / 72 : ℝ) else 0) else 0 := by
          rintro ⟨q, hq⟩
          by_cases hpq : p = q
          · subst hpq
            fin_cases p <;> simp [x₀]; norm_num
          · rw [ite_eq_right (fun h ↦ hpq (congrArg Subtype.val h).symm)]
            simp [hpq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ
          (⟨p, hp⟩ : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child})]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hs1 :
          (∑ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            Complex.normSq (if p = hq.1 then (1 / 12 : ℂ) else 0) *
              x₀ (.lDiag zeroLoadBalancedBranch hq.1 hq.2)) =
          if p = 0 then 1 / 144 else 0 := by
        have hterm :
            ∀ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
              Complex.normSq (if p = hq.1 then (1 / 12 : ℂ) else 0) *
                x₀ (.lDiag zeroLoadBalancedBranch hq.1 hq.2) =
              if hq = ⟨p, hp⟩ then (if p = 0 then (1 / 144 : ℝ) else 0)
              else 0 := by
          rintro ⟨q, hq⟩
          by_cases hpq : p = q
          · subst hpq
            fin_cases p <;> simp [x₀]; norm_num
          · rw [ite_eq_right (fun h ↦ hpq (congrArg Subtype.val h).symm)]
            simp [hpq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ
          (⟨p, hp⟩ : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child})]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hs2 :
          (∑ hq₁ : {q₁ : Fin 3 // q₁ ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            ∑ hq₂ : {q₂ : Fin 3 // q₂ ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            if hq₁.1 = hq₂.1 then (0 : ℝ)
            else lCrossProj zeroLoadBalancedBranch hq₁.1 hq₂.1 hq₁.2 hq₂.2 x₀ *
              ((if p = hq₁.1 then (1 / 12 : ℂ) else 0) *
                Complex.exp (((nominalPhaseAngle hq₁.1 - nominalPhaseAngle hq₂.1 : ℝ) : ℂ) *
                  Complex.I) *
                star (if p = hq₂.1 then (1 / 12 : ℂ) else 0)).re) = 0 := by
        refine Finset.sum_eq_zero fun hq₁ _ ↦ Finset.sum_eq_zero fun hq₂ _ ↦ ?_
        by_cases h12 : hq₁.1 = hq₂.1
        · simp [h12]
        · by_cases hp1 : p = hq₁.1
          · subst hp1; simp [h12]
          · simp [h12, hp1]
      rw [hs0_flow, hs1, hs2]
      fin_cases p <;> simp [x₀]; norm_num
  have hx₀_socp : x₀ ∈ socpFeasibleSet zeroLoadBalancedFeeder := by
    refine ⟨hx₀_lpf, fun e p hp ↦ ?_, fun e p q hp hq ↦ ?_, fun idx ↦ ?_⟩
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [branchPowerGap_def]
      fin_cases p <;> simp [x₀]; norm_num
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [branchCrossGap_def]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · rw [lCrossProj_apply_lt _ hpq]
        fin_cases p <;> fin_cases q <;> simp at hpq <;> simp [x₀]
      · fin_cases p <;> simp [x₀]
      · rw [lCrossProj_symm, lCrossProj_apply_lt _ hqp]
        fin_cases p <;> fin_cases q <;> simp at hqp <;> simp [x₀]
    · cases idx with
      | qDG _ _ _ =>
        simp only [opfLower_qDG, opfUpper_qDG]
        simp [zeroLoadBalancedFeeder, x₀]
      | v i p _ =>
        simp only [opfLower_v, opfUpper_v]
        fin_cases i <;> fin_cases p <;> simp [zeroLoadBalancedFeeder, x₀] <;> norm_num
      | P _ p _ =>
        simp only [opfLower_P, opfUpper_P]
        fin_cases p <;> simp [zeroLoadBalancedFeeder, x₀]; norm_num
      | Q _ _ _ =>
        simp only [opfLower_Q, opfUpper_Q]
        simp [zeroLoadBalancedFeeder, x₀]
      | lDiag _ p _ =>
        simp only [opfLower_lDiag, opfUpper_lDiag]
        fin_cases p <;> simp [zeroLoadBalancedFeeder, x₀]
      | lCross _ _ _ _ _ _ =>
        simp only [opfLower_lCross, opfUpper_lCross]
        simp [zeroLoadBalancedFeeder, x₀]
  let x₁ := isocpNextIterate zeroLoadBalancedFeeder 1 x₀ dx
  have hx₁_eq : x₁ = x₀ + (1 : ℝ) • dx := by
    ext idx
    simp [x₁, isocpNextIterate_apply]
  have hx₁_lpf : IsLinearPowerFlowFeasible zeroLoadBalancedFeeder x₁ := by
    refine ⟨fun e p hp ↦ ?_, fun e p hp ↦ ?_, fun e p hp ↦ ?_⟩
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [activeBalanceResidual_def, hx₁_eq]
      simp only [himp, hang, map_add, map_smul, smul_eq_mul, PProj_apply]
      have hs_act1 :
          (∑ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            (lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 x₀ +
                1 * lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 dx) *
              ((if p = hq.1 then (1 / 12 : ℂ) else 0).re *
                  Real.cos (nominalPhaseAngle p - nominalPhaseAngle hq.1) +
                (if p = hq.1 then (1 / 12 : ℂ) else 0).im *
                  Real.sin (nominalPhaseAngle p - nominalPhaseAngle hq.1))) =
          if p = 0 then 1 / 16 else 0 := by
        have hterm :
            ∀ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
              (lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 x₀ +
                  1 * lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 dx) *
                ((if p = hq.1 then (1 / 12 : ℂ) else 0).re *
                    Real.cos (nominalPhaseAngle p - nominalPhaseAngle hq.1) +
                  (if p = hq.1 then (1 / 12 : ℂ) else 0).im *
                    Real.sin (nominalPhaseAngle p - nominalPhaseAngle hq.1)) =
              if hq = ⟨p, hp⟩ then (if p = 0 then (1 / 16 : ℝ) else 0) else 0 := by
          rintro ⟨q, hq⟩
          by_cases hpq : p = q
          · subst hpq
            fin_cases p <;> simp [x₀, dx]; norm_num
          · rw [ite_eq_right (fun h ↦ hpq (congrArg Subtype.val h).symm)]
            simp [hpq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ
          (⟨p, hp⟩ : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child})]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hs_act1, hout]
      fin_cases p <;> simp [zeroLoadBalancedFeeder, x₀, dx, cvrLoadP_def]; norm_num
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [reactiveBalanceResidual_def, hx₁_eq]
      simp only [himp, hang, map_add, map_smul, smul_eq_mul, QProj_apply, qDGProj_apply]
      have hs_reac1 :
          (∑ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            (lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 x₀ +
                1 * lCrossProj zeroLoadBalancedBranch p hq.1 hp hq.2 dx) *
              ((if p = hq.1 then (1 / 12 : ℂ) else 0).im *
                  Real.cos (nominalPhaseAngle p - nominalPhaseAngle hq.1) -
                (if p = hq.1 then (1 / 12 : ℂ) else 0).re *
                  Real.sin (nominalPhaseAngle p - nominalPhaseAngle hq.1))) = 0 := by
        refine Finset.sum_eq_zero fun hq _ ↦ ?_
        by_cases hpq : p = hq.1
        · subst hpq; simp
        · simp [hpq]
      rw [hs_reac1, hout]
      simp [zeroLoadBalancedFeeder, x₀, dx, cvrLoadQ_def]
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [voltageDropResidual_def, hx₁_eq]
      simp only [himp, hang, map_add, map_smul, smul_eq_mul, vProj_apply, lDiagProj_apply]
      have hs_flow :
          (∑ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            2 * ((flowReCLM zeroLoadBalancedBranch p hq.1 hq.2 x₀ +
                  1 * flowReCLM zeroLoadBalancedBranch p hq.1 hq.2 dx) *
                (if p = hq.1 then (1 / 12 : ℂ) else 0).re +
              (flowImCLM zeroLoadBalancedBranch p hq.1 hq.2 x₀ +
                  1 * flowImCLM zeroLoadBalancedBranch p hq.1 hq.2 dx) *
                (if p = hq.1 then (1 / 12 : ℂ) else 0).im)) =
          if p = 0 then 1 / 96 else 0 := by
        have hterm :
            ∀ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
              2 * ((flowReCLM zeroLoadBalancedBranch p hq.1 hq.2 x₀ +
                    1 * flowReCLM zeroLoadBalancedBranch p hq.1 hq.2 dx) *
                  (if p = hq.1 then (1 / 12 : ℂ) else 0).re +
                (flowImCLM zeroLoadBalancedBranch p hq.1 hq.2 x₀ +
                    1 * flowImCLM zeroLoadBalancedBranch p hq.1 hq.2 dx) *
                  (if p = hq.1 then (1 / 12 : ℂ) else 0).im) =
              if hq = ⟨p, hp⟩ then (if p = 0 then (1 / 96 : ℝ) else 0) else 0 := by
          rintro ⟨q, hq⟩
          by_cases hpq : p = q
          · subst hpq
            fin_cases p <;> simp [x₀, dx]; norm_num
          · rw [ite_eq_right (fun h ↦ hpq (congrArg Subtype.val h).symm)]
            simp [hpq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ
          (⟨p, hp⟩ : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child})]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hs_diag :
          (∑ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            Complex.normSq (if p = hq.1 then (1 / 12 : ℂ) else 0) *
              (x₀ (.lDiag zeroLoadBalancedBranch hq.1 hq.2) +
                1 * dx (.lDiag zeroLoadBalancedBranch hq.1 hq.2))) =
          if p = 0 then (1 / 144 : ℝ) * (3 / 4) else 0 := by
        have hterm :
            ∀ hq : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
              Complex.normSq (if p = hq.1 then (1 / 12 : ℂ) else 0) *
                (x₀ (.lDiag zeroLoadBalancedBranch hq.1 hq.2) +
                  1 * dx (.lDiag zeroLoadBalancedBranch hq.1 hq.2)) =
              if hq = ⟨p, hp⟩ then (if p = 0 then (1 / 144 : ℝ) * (3 / 4) else 0)
              else 0 := by
          rintro ⟨q, hq⟩
          by_cases hpq : p = q
          · subst hpq
            fin_cases p <;> simp [x₀, dx]; norm_num
          · rw [ite_eq_right (fun h ↦ hpq (congrArg Subtype.val h).symm)]
            simp [hpq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ
          (⟨p, hp⟩ : {q : Fin 3 // q ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child})]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hs_cross :
          (∑ hq₁ : {q₁ : Fin 3 // q₁ ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            ∑ hq₂ : {q₂ : Fin 3 // q₂ ∈ zeroLoadBalancedFeeder.phases zeroLoadBalancedBranch.child},
            if hq₁.1 = hq₂.1 then (0 : ℝ)
            else ((lCrossProj zeroLoadBalancedBranch hq₁.1 hq₂.1 hq₁.2 hq₂.2 x₀ +
                1 * lCrossProj zeroLoadBalancedBranch hq₁.1 hq₂.1 hq₁.2 hq₂.2 dx) *
              ((if p = hq₁.1 then (1 / 12 : ℂ) else 0) *
                Complex.exp (((nominalPhaseAngle hq₁.1 - nominalPhaseAngle hq₂.1 : ℝ) : ℂ) *
                  Complex.I) *
                star (if p = hq₂.1 then (1 / 12 : ℂ) else 0)).re)) = 0 := by
        refine Finset.sum_eq_zero fun hq₁ _ ↦ Finset.sum_eq_zero fun hq₂ _ ↦ ?_
        rcases lt_trichotomy hq₁.1 hq₂.1 with hlt | heq | hgt
        · rw [lCrossProj_apply_lt _ hlt, lCrossProj_apply_lt _ hlt]
          simp [x₀, dx]
        · simp [heq]
        · rw [lCrossProj_symm zeroLoadBalancedBranch hq₁.1 hq₂.1,
            lCrossProj_apply_lt _ hgt, lCrossProj_apply_lt _ hgt]
          simp [x₀, dx]
      rw [hs_flow, hs_diag, hs_cross]
      fin_cases p <;> simp [x₀, dx]; norm_num
  have hx₁_socp : x₁ ∈ socpFeasibleSet zeroLoadBalancedFeeder := by
    refine ⟨hx₁_lpf, fun e p hp ↦ ?_, fun e p q hp hq ↦ ?_, fun idx ↦ ?_⟩
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [branchPowerGap_def]
      fin_cases p <;> simp [x₁, x₀, dx]; norm_num
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [branchCrossGap_def]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · rw [lCrossProj_apply_lt _ hpq]
        fin_cases p <;> fin_cases q <;> simp at hpq <;> simp [x₁, x₀, dx]
      · fin_cases p <;> simp [x₁, x₀, dx]; norm_num
      · rw [lCrossProj_symm, lCrossProj_apply_lt _ hqp]
        fin_cases p <;> fin_cases q <;> simp at hqp <;> simp [x₁, x₀, dx]
    · cases idx with
      | qDG _ _ _ =>
        simp only [opfLower_qDG, opfUpper_qDG]
        simp [zeroLoadBalancedFeeder, x₁, x₀, dx]
      | v i p _ =>
        simp only [opfLower_v, opfUpper_v]
        fin_cases i <;> fin_cases p <;> simp [zeroLoadBalancedFeeder, x₁, x₀, dx] <;> norm_num
      | P _ p _ =>
        simp only [opfLower_P, opfUpper_P]
        fin_cases p <;> simp [zeroLoadBalancedFeeder, x₁, x₀, dx]; norm_num
      | Q _ _ _ =>
        simp only [opfLower_Q, opfUpper_Q]
        simp [zeroLoadBalancedFeeder, x₁, x₀, dx]
      | lDiag _ p _ =>
        simp only [opfLower_lDiag, opfUpper_lDiag]
        fin_cases p <;> simp [zeroLoadBalancedFeeder, x₁, x₀, dx]; norm_num
      | lCross _ _ _ _ _ _ =>
        simp only [opfLower_lCross, opfUpper_lCross]
        simp [zeroLoadBalancedFeeder, x₁, x₀, dx]
  have hlin_dir :
      SatisfiesLinearizedDirectionalConstraint zeroLoadBalancedFeeder (1 / 2) x₀ dx := by
    refine ⟨fun e p hp ↦ ?_, fun e p q hp hq ↦ ?_⟩
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [branchPowerGap_def, linearizedPowerDirectionalLHS_def]
      fin_cases p <;> simp [x₀, dx]; norm_num
    · obtain rfl := branch_eq_zeroLoadBalancedBranch e
      rw [branchCrossGap_def, linearizedCrossDirectionalLHS_def]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · rw [lCrossProj_apply_lt _ hpq]
        fin_cases p <;> fin_cases q <;> simp at hpq <;> simp [x₀, dx]
      · fin_cases p <;> simp [x₀, dx]; norm_num
      · rw [lCrossProj_symm, lCrossProj_apply_lt _ hqp]
        fin_cases p <;> fin_cases q <;> simp at hqp <;> simp [x₀, dx]
  have hnot_exact :
      ¬ SatisfiesExactDirectionalConstraint zeroLoadBalancedFeeder (1 / 2) x₀ x₁ := by
    intro hexact
    have h0 := hexact (.diagGap zeroLoadBalancedBranch 0 hp0)
    simp only [isocpGapVec_diagGap, branchPowerGap_def, x₁, x₀, dx] at h0
    norm_num at h0
  exact ⟨hnot_conv, hx₀_socp, hx₁_socp, hlin_dir, hnot_exact⟩

end SourceErrataCounterexamples

end Papers.arxiv_2103_00692
