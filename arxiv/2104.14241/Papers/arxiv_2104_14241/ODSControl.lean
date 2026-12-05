module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mark W. Spong, "Integral
   Line-of-Sight Path Following Control of Magnetic Helical Microswimmers Subject to Step-Out
   Frequencies", arXiv:2104.14241 (v1), https://arxiv.org/abs/2104.14241, DOI:
   https://doi.org/10.1016/j.automatica.2021.109554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14241.Model
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Optimal Decision Strategy Trust-Region Control Law and Secular Quartic Algebra

Formalizes the optimal decision strategy (ODS) pointwise quadratic program for a magnetic helical
microswimmer subject to step-out frequency constraints, its reduction to a two-dimensional
Euclidean trust-region subproblem (TRS), its Karush–Kuhn–Tucker (KKT) characterization, and the
explicit interior and boundary diagonal TRS solutions and secular quartic equation.

## Main declarations

- **Permissible velocities & ODS QP reduction**: `permissibleVelocities`,
  `mem_permissibleVelocities_iff`, `odsVelocityObj`, `odsControlObj`, `odsMatA`, `odsVecG`,
  `odsControlObj_eq_two_mul_trQuadModel`, `isMinOn_odsVelocityObj_iff_odsControlObj`,
  `isMinOn_odsControlObj_iff_trQuadModel`, `odsMatA_posDef`, `odsDiagQ`, `odsDiagQ_apply`,
  `odsDiagQ_posDef`.
- **Trust-region KKT characterization**: `ods_trs_kkt_iff`, `ods_trs_kkt_odsControlObj_iff`.
- **Diagonal TRS minimizer & secular algebra**: `odsOptimalControl`, `odsOptimalControl_norm_le`,
  `odsOptimalControl_isMinOn`, `odsOptimalControl_unique`, `odsOptimalControl_exists_isTrBallKKT`,
  `prop_trsSol_interior`, `norm_odsOptimalControl_lt_iff`, `prop_trsSol_boundary`,
  `secular_eq_iff_quartic_repaired`.

## Source correspondence

Corresponds to Section 4.2 (`\label{subsec:ods}`) of
`microIFAC.tex` (`arXiv:2104.14241v1`):
- Step-out constraint, permissible velocity set, and ODS QP reduction: `\label{eq:ineq}`,
  `\label{eq:permissible}`, `\label{eq:permissible2}`, `\label{eq:tempODS}`, `\label{eq:ODS}`,
  `\label{eq:ODS2}`.
- Trust-region KKT optimality conditions: `\label{eq:TRSiff2}` (`\label{eq:a}`–`\label{eq:d}`).
- Diagonal TRS solution, secular equation, and quartic transformation: `\label{prop:TRSsol}`
  (`\label{eq:rawSol}`, `\label{eq:algSol}`) and `\label{eq:tempn2}`.

## Formalization notes

Two algebraic statement discrepancies in Section 4.2 of `arXiv:2104.14241v1` are repaired here
(with genuine-carrier counterexamples and the third discrepancy on anisotropic regularity
formalized in `Papers.arxiv_2104_14241.ODSRegularity`):
1. In `\label{eq:ODS2}`, the linear gradient is printed with a leading minus sign
   `-(A_μ / e_{11})(d_μ - v^d)`, whereas expanding `\label{eq:tempODS}` yields
   `+(A_μ / e_{11})(d_μ - v^d) = e_{11} Q (d_μ - v^d)` (`odsVecG`,
   `odsControlObj_eq_two_mul_trQuadModel`).
2. In `\label{eq:tempn2}`, clearing denominators in `\label{eq:algSol}` omits the factor
   `1 / Ω_{SO}^2` in the linear coefficient and `G_{1μ}^2 / Ω_{SO}^2` in the constant term
   (`secular_eq_iff_quartic_repaired`).
-/

public section

namespace Papers.arxiv_2104_14241

open Matrix Set

/-! ### Permissible Velocities and ODS Quadratic Program Equivalence -/

/-- Set of permissible planar microswimmer velocities `v = d_μ + e11 • w` achievable under the
step-out rotational frequency bound `‖w‖ ≤ Ω_SO`. -/
def permissibleVelocities (e11 Ω_SO : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ Ω_SO ∧ v = d_μ + e11 • w}

/-- Definitional unfolding of `permissibleVelocities`. -/
lemma permissibleVelocities_def (e11 Ω_SO : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    permissibleVelocities e11 Ω_SO d_μ =
      {v | ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ Ω_SO ∧ v = d_μ + e11 • w} := by rfl

/-- Membership characterization for `permissibleVelocities`. -/
@[simp]
theorem mem_permissibleVelocities_iff (e11 Ω_SO : ℝ) (d_μ v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ permissibleVelocities e11 Ω_SO d_μ ↔
      ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ Ω_SO ∧ v = d_μ + e11 • w := by rfl

/-- Pointwise quadratic velocity-tracking error `(v - v_d)ᵀ Q (v - v_d)` weighted by `Q`. -/
def odsVelocityObj (Q : Matrix (Fin 2) (Fin 2) ℝ) (v_d v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dotProduct (v - v_d).ofLp (Q.mulVec (v - v_d).ofLp)

/-- Definitional unfolding of `odsVelocityObj`. -/
lemma odsVelocityObj_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (v_d v : EuclideanSpace ℝ (Fin 2)) :
    odsVelocityObj Q v_d v = dotProduct (v - v_d).ofLp (Q.mulVec (v - v_d).ofLp) := by rfl

/-- Explicit ODS control objective `(e11 • u + d_μ - v_d)ᵀ Q (e11 • u + d_μ - v_d)` as a
function of the planar angular velocity command `u`. -/
def odsControlObj (Q : Matrix (Fin 2) (Fin 2) ℝ) (e11 : ℝ)
    (d_μ v_d u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  odsVelocityObj Q v_d (e11 • u + d_μ)

/-- Definitional unfolding of `odsControlObj`. -/
lemma odsControlObj_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (e11 : ℝ)
    (d_μ v_d u : EuclideanSpace ℝ (Fin 2)) :
    odsControlObj Q e11 d_μ v_d u = odsVelocityObj Q v_d (e11 • u + d_μ) := by rfl

/-- Quadratic curvature matrix `A_μ = e11² • Q` of the ODS trust-region subproblem. -/
def odsMatA (e11 : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  e11 ^ 2 • Q

/-- Definitional unfolding of `odsMatA`. -/
lemma odsMatA_def (e11 : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    odsMatA e11 Q = e11 ^ 2 • Q := by rfl

/-- Linear gradient vector `G_μ = (e11 • Q) *ᵥ (d_μ - v_d)` of the ODS trust-region subproblem
with the exact expansion sign `+(A_μ / e11)(d_μ - v_d)`. -/
def odsVecG (e11 : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (d_μ v_d : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  (e11 • Q).mulVec (d_μ - v_d).ofLp

/-- Definitional unfolding of `odsVecG`. -/
lemma odsVecG_def (e11 : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (d_μ v_d : EuclideanSpace ℝ (Fin 2)) :
    odsVecG e11 Q d_μ v_d = (e11 • Q).mulVec (d_μ - v_d).ofLp := by rfl

/-- For symmetric `Q`, the ODS control objective equals twice the quadratic trust-region model
`Optimization.trQuadModel (odsMatA e11 Q) (odsVecG e11 Q d_μ v_d)` plus the constant residual
`odsVelocityObj Q v_d d_μ`. -/
theorem odsControlObj_eq_two_mul_trQuadModel {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm)
    (e11 : ℝ) (d_μ v_d u : EuclideanSpace ℝ (Fin 2)) :
    odsControlObj Q e11 d_μ v_d u =
      2 * Optimization.trQuadModel (odsMatA e11 Q) (odsVecG e11 Q d_μ v_d) u.ofLp +
        odsVelocityObj Q v_d d_μ := by
  rw [odsControlObj_def, odsVelocityObj_def, odsVelocityObj_def,
    Optimization.trQuadModel_def, odsMatA_def, odsVecG_def]
  set δ : Fin 2 → ℝ := (d_μ - v_d).ofLp
  have hvec : (e11 • u + d_μ - v_d).ofLp = e11 • u.ofLp + δ := by
    ext i
    simp only [δ, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply]
    ring
  have hsym : dotProduct δ (Q.mulVec u.ofLp) = dotProduct (Q.mulVec δ) u.ofLp := by
    calc
      dotProduct δ (Q.mulVec u.ofLp) = dotProduct (δ ᵥ* Q) u.ofLp := dotProduct_mulVec δ Q u.ofLp
      _ = dotProduct (Qᵀ.mulVec δ) u.ofLp := by rw [mulVec_transpose]
      _ = dotProduct (Q.mulVec δ) u.ofLp := by rw [hQ.eq]
  have hcomm : dotProduct u.ofLp (Q.mulVec δ) = dotProduct (Q.mulVec δ) u.ofLp :=
    dotProduct_comm u.ofLp (Q.mulVec δ)
  rw [hvec]
  simp only [mulVec_add, mulVec_smul, smul_mulVec, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, hcomm]
  ring

/-- Equivalence between minimizing `odsVelocityObj` over `permissibleVelocities` and minimizing
`odsControlObj` over the step-out ball `{w | ‖w‖ ≤ Ω_SO}`. -/
theorem isMinOn_odsVelocityObj_iff_odsControlObj (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (e11 Ω_SO : ℝ) (d_μ v_d u : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (odsVelocityObj Q v_d) (permissibleVelocities e11 Ω_SO d_μ) (e11 • u + d_μ) ↔
      IsMinOn (odsControlObj Q e11 d_μ v_d) {w | ‖w‖ ≤ Ω_SO} u := by
  simp only [isMinOn_iff, mem_permissibleVelocities_iff]
  constructor
  · intro hmin w hw
    rw [odsControlObj_def, odsControlObj_def]
    exact hmin (e11 • w + d_μ) ⟨w, hw, add_comm (e11 • w) d_μ⟩
  · rintro hmin _ ⟨w, hw, rfl⟩
    have hle := hmin w hw
    rw [odsControlObj_def, odsControlObj_def, add_comm (e11 • w) d_μ] at hle
    exact hle

/-- For symmetric `Q`, minimizing `odsControlObj` over `{w | ‖w‖ ≤ Ω_SO}` is equivalent to
minimizing `Optimization.trQuadModel (odsMatA e11 Q) (odsVecG e11 Q d_μ v_d)` over the Euclidean
ball `{w : Fin 2 → ℝ | ‖WithLp.toLp 2 w‖ ≤ Ω_SO}`. -/
theorem isMinOn_odsControlObj_iff_trQuadModel {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm)
    (e11 Ω_SO : ℝ) (d_μ v_d u : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (odsControlObj Q e11 d_μ v_d) {w | ‖w‖ ≤ Ω_SO} u ↔
      IsMinOn (Optimization.trQuadModel (odsMatA e11 Q) (odsVecG e11 Q d_μ v_d))
        {w : Fin 2 → ℝ | ‖WithLp.toLp 2 w‖ ≤ Ω_SO} u.ofLp := by
  simp only [isMinOn_iff]
  constructor
  · intro hmin w hw
    have hle : odsControlObj Q e11 d_μ v_d u ≤ odsControlObj Q e11 d_μ v_d (WithLp.toLp 2 w) :=
      hmin (WithLp.toLp 2 w) hw
    rw [odsControlObj_eq_two_mul_trQuadModel hQ, odsControlObj_eq_two_mul_trQuadModel hQ] at hle
    change 2 * Optimization.trQuadModel (odsMatA e11 Q) (odsVecG e11 Q d_μ v_d) u.ofLp +
        odsVelocityObj Q v_d d_μ ≤
      2 * Optimization.trQuadModel (odsMatA e11 Q) (odsVecG e11 Q d_μ v_d) w +
        odsVelocityObj Q v_d d_μ at hle
    linarith
  · intro hmin w hw
    have hle := hmin w.ofLp hw
    rw [odsControlObj_eq_two_mul_trQuadModel hQ, odsControlObj_eq_two_mul_trQuadModel hQ]
    linarith

/-- Positive definiteness of `odsMatA e11 Q = e11² • Q` when `e11 ≠ 0` and `Q` is positive
definite. -/
theorem odsMatA_posDef {e11 : ℝ} (he11 : e11 ≠ 0) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) : (odsMatA e11 Q).PosDef := by
  rw [odsMatA_def]
  exact hQ.smul (sq_pos_of_ne_zero he11)

/-- Diagonal weighting matrix `Q = diag(q₁, q₂)` for the planar ODS tracking objective. -/
def odsDiagQ (q₁ q₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then q₁ else q₂

/-- Definitional unfolding of `odsDiagQ`. -/
lemma odsDiagQ_def (q₁ q₂ : ℝ) :
    odsDiagQ q₁ q₂ = Matrix.diagonal fun i ↦ if i = 0 then q₁ else q₂ := by rfl

/-- Entrywise evaluation of `odsDiagQ`. -/
@[simp]
lemma odsDiagQ_apply (q₁ q₂ : ℝ) (i j : Fin 2) :
    odsDiagQ q₁ q₂ i j = if i = j then (if i = 0 then q₁ else q₂) else 0 := by
  rw [odsDiagQ_def, Matrix.diagonal_apply]

/-- Positive definiteness of `odsDiagQ q₁ q₂` when `0 < q₁` and `0 < q₂`. -/
theorem odsDiagQ_posDef {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    (odsDiagQ q₁ q₂).PosDef := by
  rw [odsDiagQ_def]
  exact Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨hq₁, hq₂⟩)

/-! ### Trust-Region KKT Equivalence -/

/-- Necessary and sufficient trust-region KKT optimality conditions for the ODS quadratic model
when `Q` is positive definite, `e11 ≠ 0`, and `0 < Ω_SO`. -/
theorem ods_trs_kkt_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) {e11 Ω_SO : ℝ}
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (G u : Fin 2 → ℝ) :
    (‖WithLp.toLp 2 u‖ ≤ Ω_SO ∧
      IsMinOn (Optimization.trQuadModel (odsMatA e11 Q) G) {w | ‖WithLp.toLp 2 w‖ ≤ Ω_SO} u) ↔
      ∃ lam, Optimization.IsTrBallKKT (odsMatA e11 Q) G Ω_SO u lam ∧
        (odsMatA e11 Q + lam • 1).PosSemidef := by
  have hA : (odsMatA e11 Q).PosDef := odsMatA_posDef he11 hQ
  constructor
  · rintro ⟨hu, hmin⟩
    obtain ⟨lam, hKKT⟩ :=
      (Optimization.isMinOn_trQuadModel_iff_exists_isTrBallKKT hA G hΩ hu).mp hmin
    exact ⟨lam, hKKT, (hA.add_posSemidef (Matrix.PosSemidef.one.smul hKKT.lam_nonneg)).posSemidef⟩
  · rintro ⟨lam, hKKT, -⟩
    exact ⟨hKKT.norm_le,
      (Optimization.isMinOn_trQuadModel_iff_exists_isTrBallKKT hA G hΩ hKKT.norm_le).mpr
        ⟨lam, hKKT⟩⟩

/-- Necessary and sufficient trust-region KKT optimality conditions directly for minimizing
`odsControlObj Q e11 d_μ v_d` over the step-out ball `{w | ‖w‖ ≤ Ω_SO}`. -/
theorem ods_trs_kkt_odsControlObj_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    {e11 Ω_SO : ℝ} (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO)
    (d_μ v_d u : EuclideanSpace ℝ (Fin 2)) :
    (‖u‖ ≤ Ω_SO ∧ IsMinOn (odsControlObj Q e11 d_μ v_d) {w | ‖w‖ ≤ Ω_SO} u) ↔
      ∃ lam, Optimization.IsTrBallKKT (odsMatA e11 Q) (odsVecG e11 Q d_μ v_d) Ω_SO u.ofLp lam ∧
        (odsMatA e11 Q + lam • 1).PosSemidef := by
  have hQsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  rw [isMinOn_odsControlObj_iff_trQuadModel hQsymm]
  exact ods_trs_kkt_iff hQ he11 hΩ (odsVecG e11 Q d_μ v_d) u.ofLp


/-! ### Diagonal TRS Minimizer and Secular Quartic Characterization -/

/-- Unique global minimizer of the diagonal ODS trust-region subproblem with weights `(q₁, q₂)`,
propulsion gain `e11`, step-out bound `Ω_SO`, and linear gradient `G` (defaulting to `0` outside
the positive-definite parameter regime). -/
noncomputable def odsOptimalControl (q₁ q₂ e11 Ω_SO : ℝ) (G : Fin 2 → ℝ) : Fin 2 → ℝ := by
  classical
  exact if h : 0 < q₁ ∧ 0 < q₂ ∧ e11 ≠ 0 ∧ 0 < Ω_SO then
    Classical.choose
      (Optimization.existsUnique_isMinOn_trQuadModel
        (odsMatA_posDef h.2.2.1 (odsDiagQ_posDef h.1 h.2.1)) G h.2.2.2)
  else 0

private lemma odsOptimalControl_spec {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (G : Fin 2 → ℝ) :
    (‖WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G)‖ ≤ Ω_SO ∧
      IsMinOn (Optimization.trQuadModel (odsMatA e11 (odsDiagQ q₁ q₂)) G)
        {w | ‖WithLp.toLp 2 w‖ ≤ Ω_SO} (odsOptimalControl q₁ q₂ e11 Ω_SO G)) ∧
    ∀ w, ‖WithLp.toLp 2 w‖ ≤ Ω_SO ∧
        IsMinOn (Optimization.trQuadModel (odsMatA e11 (odsDiagQ q₁ q₂)) G)
          {v | ‖WithLp.toLp 2 v‖ ≤ Ω_SO} w →
      w = odsOptimalControl q₁ q₂ e11 Ω_SO G := by
  classical
  have hcond : 0 < q₁ ∧ 0 < q₂ ∧ e11 ≠ 0 ∧ 0 < Ω_SO := ⟨hq₁, hq₂, he11, hΩ⟩
  have heq : odsOptimalControl q₁ q₂ e11 Ω_SO G =
      Classical.choose
        (Optimization.existsUnique_isMinOn_trQuadModel
          (odsMatA_posDef he11 (odsDiagQ_posDef hq₁ hq₂)) G hΩ) := by
    change (if h : 0 < q₁ ∧ 0 < q₂ ∧ e11 ≠ 0 ∧ 0 < Ω_SO then _ else 0) = _
    split_ifs
    rfl
  rw [heq]
  exact Classical.choose_spec
    (Optimization.existsUnique_isMinOn_trQuadModel
      (odsMatA_posDef he11 (odsDiagQ_posDef hq₁ hq₂)) G hΩ)

/-- Step-out norm bound `‖odsOptimalControl q₁ q₂ e11 Ω_SO G‖ ≤ Ω_SO`. -/
theorem odsOptimalControl_norm_le {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (G : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G)‖ ≤ Ω_SO :=
  (odsOptimalControl_spec hq₁ hq₂ he11 hΩ G).1.1

/-- Global optimality of `odsOptimalControl` over `{w | ‖WithLp.toLp 2 w‖ ≤ Ω_SO}`. -/
theorem odsOptimalControl_isMinOn {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (G : Fin 2 → ℝ) :
    IsMinOn (Optimization.trQuadModel (odsMatA e11 (odsDiagQ q₁ q₂)) G)
      {w | ‖WithLp.toLp 2 w‖ ≤ Ω_SO} (odsOptimalControl q₁ q₂ e11 Ω_SO G) :=
  (odsOptimalControl_spec hq₁ hq₂ he11 hΩ G).1.2

/-- Uniqueness of `odsOptimalControl` as the constrained TRS minimizer. -/
theorem odsOptimalControl_unique {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) {G u : Fin 2 → ℝ}
    (hu_norm : ‖WithLp.toLp 2 u‖ ≤ Ω_SO)
    (hu_min : IsMinOn (Optimization.trQuadModel (odsMatA e11 (odsDiagQ q₁ q₂)) G)
      {w | ‖WithLp.toLp 2 w‖ ≤ Ω_SO} u) :
    u = odsOptimalControl q₁ q₂ e11 Ω_SO G :=
  (odsOptimalControl_spec hq₁ hq₂ he11 hΩ G).2 u ⟨hu_norm, hu_min⟩

/-- Existence of a Moré–Sorensen KKT multiplier for `odsOptimalControl`. -/
theorem odsOptimalControl_exists_isTrBallKKT {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (G : Fin 2 → ℝ) :
    ∃ lam, Optimization.IsTrBallKKT (odsMatA e11 (odsDiagQ q₁ q₂)) G Ω_SO
      (odsOptimalControl q₁ q₂ e11 Ω_SO G) lam := by
  have hA := odsMatA_posDef he11 (odsDiagQ_posDef hq₁ hq₂)
  exact (Optimization.isMinOn_trQuadModel_iff_exists_isTrBallKKT hA G hΩ
    (odsOptimalControl_norm_le hq₁ hq₂ he11 hΩ G)).mp
    (odsOptimalControl_isMinOn hq₁ hq₂ he11 hΩ G)

private lemma ite_fin2_zero {α : Type*} (a b : α) :
    (if (0 : Fin 2) = 0 then a else b) = a := rfl

private lemma ite_fin2_one {α : Type*} (a b : α) :
    (if (1 : Fin 2) = 0 then a else b) = b := rfl

private lemma norm_toLp_fin2_sq (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma shifted_odsMatA_eq_diagonal (q₁ q₂ e11 lam : ℝ) :
    odsMatA e11 (odsDiagQ q₁ q₂) + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then e11 ^ 2 * q₁ + lam else e11 ^ 2 * q₂ + lam := by
  ext i j
  rw [odsMatA_def]
  fin_cases i <;> fin_cases j <;> simp

private lemma coords_of_shifted_stationarity {q₁ q₂ e11 lam : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hlam : 0 ≤ lam) {G u : Fin 2 → ℝ}
    (hstat : (odsMatA e11 (odsDiagQ q₁ q₂) + lam • 1).mulVec u = -G) :
    u 0 = -G 0 / (e11 ^ 2 * q₁ + lam) ∧
      u 1 = -G 1 / (e11 ^ 2 * q₂ + lam) ∧
      u = -((odsMatA e11 (odsDiagQ q₁ q₂) + lam • 1)⁻¹.mulVec G) := by
  have hd₀ : e11 ^ 2 * q₁ + lam ≠ 0 := by
    have : 0 < e11 ^ 2 * q₁ := mul_pos (sq_pos_of_ne_zero he11) hq₁
    linarith
  have hd₁ : e11 ^ 2 * q₂ + lam ≠ 0 := by
    have : 0 < e11 ^ 2 * q₂ := mul_pos (sq_pos_of_ne_zero he11) hq₂
    linarith
  have hdiag := hstat
  rw [shifted_odsMatA_eq_diagonal] at hdiag
  have h0 := congrFun hdiag 0
  have h1 := congrFun hdiag 1
  rw [Matrix.mulVec_diagonal, ite_fin2_zero, Pi.neg_apply] at h0
  rw [Matrix.mulVec_diagonal, ite_fin2_one, Pi.neg_apply] at h1
  have hu0 : u 0 = -G 0 / (e11 ^ 2 * q₁ + lam) := by rw [eq_div_iff hd₀]; linarith
  have hu1 : u 1 = -G 1 / (e11 ^ 2 * q₂ + lam) := by rw [eq_div_iff hd₁]; linarith
  let D : Matrix (Fin 2) (Fin 2) ℝ := odsMatA e11 (odsDiagQ q₁ q₂) + lam • 1
  have hD : D.PosDef :=
    (odsMatA_posDef he11 (odsDiagQ_posDef hq₁ hq₂)).add_posSemidef
      (Matrix.PosSemidef.one.smul hlam)
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have humat : u = -(D⁻¹.mulVec G) := by
    calc
      u = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec u := (one_mulVec u).symm
      _ = (D⁻¹ * D).mulVec u := by rw [Matrix.nonsing_inv_mul D hdet]
      _ = D⁻¹.mulVec (D.mulVec u) := (mulVec_mulVec u D⁻¹ D).symm
      _ = D⁻¹.mulVec (-G) := by rw [hstat]
      _ = -(D⁻¹.mulVec G) := by rw [mulVec_neg]
  exact ⟨hu0, hu1, humat⟩

/-- Interior closed-form solution of the diagonal ODS trust-region subproblem: when
`‖odsOptimalControl q₁ q₂ e11 Ω_SO G‖ < Ω_SO`, the KKT multiplier vanishes and the optimal
control equals the unconstrained Newton step `-A_μ⁻¹ G`. -/
theorem prop_trsSol_interior {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) {G : Fin 2 → ℝ}
    (hint : ‖WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G)‖ < Ω_SO) :
    (odsOptimalControl q₁ q₂ e11 Ω_SO G 0 = -G 0 / (e11 ^ 2 * q₁) ∧
      odsOptimalControl q₁ q₂ e11 Ω_SO G 1 = -G 1 / (e11 ^ 2 * q₂)) ∧
      odsOptimalControl q₁ q₂ e11 Ω_SO G =
        -((odsMatA e11 (odsDiagQ q₁ q₂))⁻¹.mulVec G) := by
  obtain ⟨lam, hKKT⟩ := odsOptimalControl_exists_isTrBallKKT hq₁ hq₂ he11 hΩ G
  have hlam : lam = 0 :=
    (mul_eq_zero.mp hKKT.compl).resolve_right (by linarith)
  subst hlam
  obtain ⟨hu0, hu1, humat⟩ :=
    coords_of_shifted_stationarity hq₁ hq₂ he11 le_rfl hKKT.stationarity
  simp only [add_zero, zero_smul] at hu0 hu1 humat
  exact ⟨⟨hu0, hu1⟩, humat⟩

/-- Exact algebraic characterization of the strict interior regime
`‖odsOptimalControl q₁ q₂ e11 Ω_SO G‖ < Ω_SO` in terms of the unconstrained step norm. -/
theorem norm_odsOptimalControl_lt_iff {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (G : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G)‖ < Ω_SO ↔
      G 0 ^ 2 / (e11 ^ 2 * q₁) ^ 2 + G 1 ^ 2 / (e11 ^ 2 * q₂) ^ 2 < Ω_SO ^ 2 := by
  constructor
  · intro hint
    obtain ⟨⟨hu0, hu1⟩, -⟩ := prop_trsSol_interior hq₁ hq₂ he11 hΩ hint
    have hsq : ‖WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G)‖ ^ 2 < Ω_SO ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G))]
    rw [norm_toLp_fin2_sq, hu0, hu1, div_pow, div_pow, neg_sq, neg_sq] at hsq
    exact hsq
  · intro hlt
    let u₀ : Fin 2 → ℝ := fun i ↦
      if i = 0 then -G 0 / (e11 ^ 2 * q₁) else -G 1 / (e11 ^ 2 * q₂)
    have hd₀ : e11 ^ 2 * q₁ ≠ 0 := ne_of_gt (mul_pos (sq_pos_of_ne_zero he11) hq₁)
    have hd₁ : e11 ^ 2 * q₂ ≠ 0 := ne_of_gt (mul_pos (sq_pos_of_ne_zero he11) hq₂)
    have hnorm_sq : ‖WithLp.toLp 2 u₀‖ ^ 2 < Ω_SO ^ 2 := by
      rw [norm_toLp_fin2_sq]
      change (-G 0 / (e11 ^ 2 * q₁)) ^ 2 + (-G 1 / (e11 ^ 2 * q₂)) ^ 2 < Ω_SO ^ 2
      simpa only [div_pow, neg_sq] using hlt
    have hnorm_lt : ‖WithLp.toLp 2 u₀‖ < Ω_SO := by
      nlinarith [norm_nonneg (WithLp.toLp 2 u₀)]
    have hstat : (odsMatA e11 (odsDiagQ q₁ q₂) + (0 : ℝ) • 1).mulVec u₀ = -G := by
      rw [shifted_odsMatA_eq_diagonal, funext_iff, Fin.forall_fin_two]
      constructor
      · rw [Matrix.mulVec_diagonal, ite_fin2_zero, Pi.neg_apply]
        change (e11 ^ 2 * q₁ + 0) * (-G 0 / (e11 ^ 2 * q₁)) = -G 0
        field_simp [hd₀]; ring
      · rw [Matrix.mulVec_diagonal, ite_fin2_one, Pi.neg_apply]
        change (e11 ^ 2 * q₂ + 0) * (-G 1 / (e11 ^ 2 * q₂)) = -G 1
        field_simp [hd₁]; ring
    have hKKT : Optimization.IsTrBallKKT (odsMatA e11 (odsDiagQ q₁ q₂)) G Ω_SO u₀ 0 := by
      rw [Optimization.isTrBallKKT_iff]
      exact ⟨le_rfl, hstat, hnorm_lt.le, by ring⟩
    have hA := odsMatA_posDef he11 (odsDiagQ_posDef hq₁ hq₂)
    have hmin := (Optimization.isMinOn_trQuadModel_iff_exists_isTrBallKKT hA G hΩ hnorm_lt.le).mpr
      ⟨0, hKKT⟩
    rw [← odsOptimalControl_unique hq₁ hq₂ he11 hΩ hnorm_lt.le hmin]
    exact hnorm_lt

/-- Boundary solution of the diagonal ODS trust-region subproblem: when
`‖odsOptimalControl q₁ q₂ e11 Ω_SO G‖ = Ω_SO`, there exists a unique nonnegative root `lam` of
the secular equation, and `odsOptimalControl` is given by `-(A_μ + lam • 1)⁻¹ G`. -/
theorem prop_trsSol_boundary {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) {G : Fin 2 → ℝ}
    (hbd : ‖WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G)‖ = Ω_SO) :
    ∃! lam : ℝ,
      0 ≤ lam ∧
      G 0 ^ 2 / (e11 ^ 2 * q₁ + lam) ^ 2 + G 1 ^ 2 / (e11 ^ 2 * q₂ + lam) ^ 2 = Ω_SO ^ 2 ∧
      odsOptimalControl q₁ q₂ e11 Ω_SO G 0 = -G 0 / (e11 ^ 2 * q₁ + lam) ∧
      odsOptimalControl q₁ q₂ e11 Ω_SO G 1 = -G 1 / (e11 ^ 2 * q₂ + lam) ∧
      odsOptimalControl q₁ q₂ e11 Ω_SO G =
        -((odsMatA e11 (odsDiagQ q₁ q₂) + lam • 1)⁻¹.mulVec G) := by
  obtain ⟨lam, hKKT⟩ := odsOptimalControl_exists_isTrBallKKT hq₁ hq₂ he11 hΩ G
  obtain ⟨hu0, hu1, humat⟩ :=
    coords_of_shifted_stationarity hq₁ hq₂ he11 hKKT.lam_nonneg hKKT.stationarity
  have hsec :
      G 0 ^ 2 / (e11 ^ 2 * q₁ + lam) ^ 2 + G 1 ^ 2 / (e11 ^ 2 * q₂ + lam) ^ 2 = Ω_SO ^ 2 := by
    have hsq : ‖WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G)‖ ^ 2 = Ω_SO ^ 2 := by
      rw [hbd]
    rw [norm_toLp_fin2_sq, hu0, hu1, div_pow, div_pow, neg_sq, neg_sq] at hsq
    exact hsq
  refine ⟨lam, ⟨hKKT.lam_nonneg, hsec, hu0, hu1, humat⟩, ?_⟩
  rintro lam' ⟨hlam', hsec', -, -, -⟩
  let β : Fin 2 → ℝ := fun i ↦ if i = 0 then e11 ^ 2 * q₁ else e11 ^ 2 * q₂
  have hβ : ∀ i, 0 < β i := Fin.forall_fin_two.mpr
    ⟨mul_pos (sq_pos_of_ne_zero he11) hq₁, mul_pos (sq_pos_of_ne_zero he11) hq₂⟩
  have hG_ne : G ≠ 0 := by
    intro hG0
    rw [hG0] at hsec
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] at hsec
    nlinarith
  have hanti := Optimization.strictAntiOn_secularFun hβ hG_ne Ω_SO
  have hsec_eq : ∀ μ : ℝ,
      Optimization.secularFun β G Ω_SO μ =
        G 0 ^ 2 / (e11 ^ 2 * q₁ + μ) ^ 2 + G 1 ^ 2 / (e11 ^ 2 * q₂ + μ) ^ 2 - Ω_SO ^ 2 := by
    intro μ
    rw [Optimization.secularFun_def, Fin.sum_univ_two]
    rfl
  have hf_lam : Optimization.secularFun β G Ω_SO lam = 0 := by
    rw [hsec_eq, hsec, sub_self]
  have hf_lam' : Optimization.secularFun β G Ω_SO lam' = 0 := by
    rw [hsec_eq, hsec', sub_self]
  rcases lt_trichotomy lam' lam with hlt | heq | hgt
  · have := hanti hlam' hKKT.lam_nonneg hlt; linarith
  · exact heq
  · have := hanti hKKT.lam_nonneg hlam' hgt; linarith

/-- Equivalence between the two-dimensional secular equation and the monic quartic equation in
`lam_tilde = lam + q₁ * e11²` with `Ω_tilde = q₂ * e11² - q₁ * e11²` (with exact `1 / Ω_SO²`
scaling on the linear and constant coefficients). -/
theorem secular_eq_iff_quartic_repaired {q₁ q₂ e11 lam Ω_SO : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he11 : e11 ≠ 0) (hlam : 0 ≤ lam) (hΩ : 0 < Ω_SO)
    (G : Fin 2 → ℝ) :
    let Ω₁ := q₁ * e11 ^ 2
    let Ω₂ := q₂ * e11 ^ 2
    let Ω_tilde := Ω₂ - Ω₁
    let lam_tilde := lam + Ω₁
    G 0 ^ 2 / (Ω₁ + lam) ^ 2 + G 1 ^ 2 / (Ω₂ + lam) ^ 2 = Ω_SO ^ 2 ↔
      lam_tilde ^ 4 + 2 * Ω_tilde * lam_tilde ^ 3 +
        (Ω_tilde ^ 2 - (G 0 ^ 2 + G 1 ^ 2) / Ω_SO ^ 2) * lam_tilde ^ 2 -
        (2 * Ω_tilde * G 0 ^ 2 / Ω_SO ^ 2) * lam_tilde -
        Ω_tilde ^ 2 * G 0 ^ 2 / Ω_SO ^ 2 = 0 := by
  intro Ω₁ Ω₂ Ω_tilde lam_tilde
  have hΩ₁ : 0 < Ω₁ := mul_pos hq₁ (sq_pos_of_ne_zero he11)
  have hΩ₂ : 0 < Ω₂ := mul_pos hq₂ (sq_pos_of_ne_zero he11)
  have hd₁ : Ω₁ + lam ≠ 0 := by linarith
  have hd₂ : Ω₂ + lam ≠ 0 := by linarith
  have hΩ_ne : Ω_SO ≠ 0 := hΩ.ne'
  have hsub₁ : Ω₁ + lam = lam_tilde := add_comm Ω₁ lam
  have hsub₂ : Ω₂ + lam = lam_tilde + Ω_tilde := by
    change Ω₂ + lam = (lam + Ω₁) + (Ω₂ - Ω₁); ring
  have ht₁ : lam_tilde ≠ 0 := by rw [← hsub₁]; exact hd₁
  have ht₂ : lam_tilde + Ω_tilde ≠ 0 := by rw [← hsub₂]; exact hd₂
  rw [hsub₁, hsub₂]
  constructor
  · intro hsec
    have hmul :
        (G 0 ^ 2 / lam_tilde ^ 2 + G 1 ^ 2 / (lam_tilde + Ω_tilde) ^ 2 - Ω_SO ^ 2) *
          (lam_tilde ^ 2 * (lam_tilde + Ω_tilde) ^ 2 / Ω_SO ^ 2) = 0 := by
      rw [hsec, sub_self, zero_mul]
    have hid :
        lam_tilde ^ 4 + 2 * Ω_tilde * lam_tilde ^ 3 +
          (Ω_tilde ^ 2 - (G 0 ^ 2 + G 1 ^ 2) / Ω_SO ^ 2) * lam_tilde ^ 2 -
          (2 * Ω_tilde * G 0 ^ 2 / Ω_SO ^ 2) * lam_tilde -
          Ω_tilde ^ 2 * G 0 ^ 2 / Ω_SO ^ 2 =
        -((G 0 ^ 2 / lam_tilde ^ 2 + G 1 ^ 2 / (lam_tilde + Ω_tilde) ^ 2 - Ω_SO ^ 2) *
          (lam_tilde ^ 2 * (lam_tilde + Ω_tilde) ^ 2 / Ω_SO ^ 2)) := by
      field_simp [ht₁, ht₂, hΩ_ne]
      ring
    rw [hid, hmul, neg_zero]
  · intro hq
    have hid :
        (lam_tilde ^ 4 + 2 * Ω_tilde * lam_tilde ^ 3 +
          (Ω_tilde ^ 2 - (G 0 ^ 2 + G 1 ^ 2) / Ω_SO ^ 2) * lam_tilde ^ 2 -
          (2 * Ω_tilde * G 0 ^ 2 / Ω_SO ^ 2) * lam_tilde -
          Ω_tilde ^ 2 * G 0 ^ 2 / Ω_SO ^ 2) *
          (Ω_SO ^ 2 / (lam_tilde ^ 2 * (lam_tilde + Ω_tilde) ^ 2)) =
        Ω_SO ^ 2 - (G 0 ^ 2 / lam_tilde ^ 2 + G 1 ^ 2 / (lam_tilde + Ω_tilde) ^ 2) := by
      field_simp [ht₁, ht₂, hΩ_ne]
      ring
    have hzero :
        Ω_SO ^ 2 - (G 0 ^ 2 / lam_tilde ^ 2 + G 1 ^ 2 / (lam_tilde + Ω_tilde) ^ 2) = 0 := by
      rw [← hid, hq, zero_mul]
    linarith

end Papers.arxiv_2104_14241
