module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00951.QuadcopterModel
public import PaperLib.Optimization.Control.BoxControl

import Mathlib.Tactic.FinCases

/-!
# Reduced 6D Dynamics, `CBF-QP` Formulation, Closed-Form Minimizer, and Lipschitz Stability

This module formalizes the control-theoretic setup and optimization structure for Section V of
Freire and Xu (`arXiv:2111.00951v1`):

1. **Double-integrator reduced dynamics & tracking tube**: `mkReducedState`, `doubleIntA`,
   `doubleIntB`, `safeTube` (`S_h(t)`), candidate CBFs `hUpper`/`hLower` (`\eqref{CBF}`), and
   `CBF-QP` constraint set `cbfFeasibleSet` (`\eqref{phiup1}`–`\eqref{philow2}`).
2. **Closed-form `CBF-QP` minimizer & Lipschitz continuity**: exact box-QP minimization via
   `Dynamics.separableQuadMinimizer`, uniqueness `eq_cbfQpSol_of_isMinOn`, and global Lipschitz
   stability `cbfQpSol_lipschitz` for Lipschitz nominal virtual inputs.
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_00951

/-! ### 1. Double-Integrator Reduced Dynamics, Tracking Tube, and `CBF-QP` Constraints -/

/-- Pack reduced 6D position-velocity state `z = (r, v) ∈ ℝ⁶` (`\eqref{lin_sys}`). -/
def mkReducedState (r v : Vec3) : Fin 6 → ℝ := ![r 0, r 1, r 2, v 0, v 1, v 2]

/-- Extract 3D position `r` from a 6D reduced state `z`. -/
noncomputable def reducedPos (z : Fin 6 → ℝ) : Vec3 := vec3 (z 0) (z 1) (z 2)

/-- Extract 3D linear velocity `v` from a 6D reduced state `z`. -/
noncomputable def reducedVel (z : Fin 6 → ℝ) : Vec3 := vec3 (z 3) (z 4) (z 5)

@[simp] theorem reducedPos_mkReducedState (r v : Vec3) :
    reducedPos (mkReducedState r v) = r := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem reducedVel_mkReducedState (r v : Vec3) :
    reducedVel (mkReducedState r v) = v := by
  ext i
  fin_cases i <;> rfl

/-- Double-integrator drift matrix `A = [[0_3, I_3], [0_3, 0_3]]` (`\eqref{lin_sys}`). -/
def doubleIntA : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 3 = j.1 then 1 else 0

/-- Double-integrator input matrix `B = [[0_3], [I_3]]` (`\eqref{lin_sys}`). -/
def doubleIntB : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 3 then 1 else 0

/-- Exact double-integrator vector field identity `A z + B μ = (v, μ)` (`\eqref{lin_sys}`). -/
theorem doubleInt_rhs_eq (r v μ : Vec3) :
    Matrix.mulVec doubleIntA (mkReducedState r v) + Matrix.mulVec doubleIntB μ =
      mkReducedState v μ := by
  ext i
  dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_six, Fin.sum_univ_three]
  fin_cases i <;> simp [doubleIntA, doubleIntB, mkReducedState]

/-- Time-varying `L^∞` safe tracking tube
`S_h(t) = {z ∈ ℝ⁶ | ‖r - r^{ref}(t)‖_∞ ≤ δ}` (`\eqref{eqS}`). -/
def safeTube (rRef : ℝ → Vec3) (δ t : ℝ) : Set (Fin 6 → ℝ) :=
  {z | ∀ q : Fin 3, |reducedPos z q - rRef t q| ≤ δ}

/-- World-frame coordinate axis vector `q_W` for `q ∈ {x, y, z}` (`\eqref{phiup1}`). -/
noncomputable def worldAxis (q : Fin 3) : Vec3 := ![xW, yW, zW] q

@[simp] theorem inner_worldAxis (q : Fin 3) (μ : Vec3) :
    inner ℝ (worldAxis q) μ = μ q := by
  fin_cases q <;> rw [inner_vec3] <;> simp [worldAxis, xW_def, yW_def, zW_def]

/-- Upper candidate CBF `h_{\overline{q}}(t, z) = δ + q^{ref}(t) - q` (`\eqref{CBF}`). -/
noncomputable def hUpper (δ : ℝ) (rRef : ℝ → Vec3) (q : Fin 3) (t : ℝ) (z : Fin 6 → ℝ) : ℝ :=
  δ + rRef t q - reducedPos z q

theorem hUpper_def (δ : ℝ) (rRef : ℝ → Vec3) (q : Fin 3) (t : ℝ) (z : Fin 6 → ℝ) :
    hUpper δ rRef q t z = δ + rRef t q - reducedPos z q := rfl

/-- Lower candidate CBF `h_{\underline{q}}(t, z) = δ + q - q^{ref}(t)` (`\eqref{CBF}`). -/
noncomputable def hLower (δ : ℝ) (rRef : ℝ → Vec3) (q : Fin 3) (t : ℝ) (z : Fin 6 → ℝ) : ℝ :=
  δ + reducedPos z q - rRef t q

theorem hLower_def (δ : ℝ) (rRef : ℝ → Vec3) (q : Fin 3) (t : ℝ) (z : Fin 6 → ℝ) :
    hLower δ rRef q t z = δ + reducedPos z q - rRef t q := rfl

theorem mem_safeTube_iff_cbf_nonneg (rRef : ℝ → Vec3) (δ t : ℝ) (z : Fin 6 → ℝ) :
    z ∈ safeTube rRef δ t ↔ ∀ q : Fin 3, 0 ≤ hUpper δ rRef q t z ∧ 0 ≤ hLower δ rRef q t z := by
  simp only [safeTube, Set.mem_ofPred_eq, hUpper, hLower, abs_le]
  constructor
  · intro h q; obtain ⟨h1, h2⟩ := h q; exact ⟨by linarith, by linarith⟩
  · intro h q; obtain ⟨h1, h2⟩ := h q; exact ⟨by linarith, by linarith⟩

/-- Upper CBF constraint linear vector `φ_{\overline{q}}^1 = q_W` (`\eqref{phiup1}`). -/
noncomputable def phiUpper1 (q : Fin 3) : Vec3 := worldAxis q

/-- Lower CBF constraint linear vector `φ_{\underline{q}}^1 = -q_W` (`\eqref{philow1}`). -/
noncomputable def phiLower1 (q : Fin 3) : Vec3 := -worldAxis q

/-- Upper CBF constraint scalar term `φ_{\overline{q}}^2` (`\eqref{phiup2}`). -/
noncomputable def phiUpper2 (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (q : Fin 3) (t : ℝ) (z : Fin 6 → ℝ) : ℝ :=
  -(rRef'' t q) + a₁ * (reducedVel z q - rRef' t q) + a₂ * (reducedPos z q - rRef t q - δ)

/-- Lower CBF constraint scalar term `φ_{\underline{q}}^2` (`\eqref{philow2}`). -/
noncomputable def phiLower2 (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (q : Fin 3) (t : ℝ) (z : Fin 6 → ℝ) : ℝ :=
  rRef'' t q + a₁ * (rRef' t q - reducedVel z q) + a₂ * (rRef t q - reducedPos z q - δ)

/-- Lower box bound on virtual acceleration `μ_q` from `h_{\underline{q}}`. -/
noncomputable def cbfLow (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) (q : Fin 3) : ℝ :=
  rRef'' t q + a₁ * (rRef' t q - reducedVel z q) + a₂ * (rRef t q - reducedPos z q - δ)

theorem cbfLow_def (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) (q : Fin 3) :
    cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q =
      rRef'' t q + a₁ * (rRef' t q - reducedVel z q) + a₂ * (rRef t q - reducedPos z q - δ) := rfl

/-- Upper box bound on virtual acceleration `μ_q` from `h_{\overline{q}}`. -/
noncomputable def cbfHigh (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) (q : Fin 3) : ℝ :=
  rRef'' t q + a₁ * (rRef' t q - reducedVel z q) + a₂ * (rRef t q - reducedPos z q + δ)

theorem cbfHigh_def (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) (q : Fin 3) :
    cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q =
      rRef'' t q + a₁ * (rRef' t q - reducedVel z q) + a₂ * (rRef t q - reducedPos z q + δ) := rfl

/-- Admissible virtual input set of `\eqref{CBF_QP}` formed by the 6 linear CBF constraints. -/
def cbfFeasibleSet (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) : Set Vec3 :=
  {μ | ∀ q : Fin 3,
    inner ℝ (phiUpper1 q) μ + phiUpper2 a₁ a₂ δ rRef rRef' rRef'' q t z ≤ 0 ∧
    inner ℝ (phiLower1 q) μ + phiLower2 a₁ a₂ δ rRef rRef' rRef'' q t z ≤ 0}

theorem mem_cbfFeasibleSet_iff (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) (μ : Vec3) :
    μ ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z ↔
      ∀ q : Fin 3, μ q ∈ Icc (cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q)
        (cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q) := by
  simp only [cbfFeasibleSet, Set.mem_ofPred_eq, phiUpper1, phiLower1, phiUpper2, phiLower2,
    inner_neg_left, inner_worldAxis, cbfLow, cbfHigh, mem_Icc]
  refine forall_congr' fun q ↦ ?_
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · intro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

theorem cbfHigh_sub_cbfLow (a₁ a₂ δ : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) (q : Fin 3) :
    cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q =
      2 * a₂ * δ := by
  simp only [cbfHigh, cbfLow]; ring

theorem cbfLow_le_cbfHigh {a₂ δ : ℝ} (ha₂ : 0 ≤ a₂) (hδ : 0 ≤ δ) (a₁ : ℝ)
    (rRef rRef' rRef'' : ℝ → Vec3) (t : ℝ) (z : Fin 6 → ℝ) (q : Fin 3) :
    cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q ≤ cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q := by
  have hdiff := cbfHigh_sub_cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q
  nlinarith [mul_nonneg ha₂ hδ]

/-! ### 2. Closed-Form `CBF-QP` Solution, Optimality, Uniqueness, and Lipschitz Continuity -/

/-- Quadratic objective `‖μ_{nom} - μ‖₂²` of `\eqref{CBF_QP}`. -/
noncomputable def cbfQpObj (μNom μ : Vec3) : ℝ := ‖μNom - μ‖ ^ 2

theorem cbfQpObj_def (μNom μ : Vec3) : cbfQpObj μNom μ = ‖μNom - μ‖ ^ 2 := rfl

theorem cbfQpObj_eq_separableQuadObjective (μNom μ : Vec3) :
    cbfQpObj μNom μ =
      Dynamics.separableQuadObjective (fun _ : Fin 3 ↦ 1) (fun q ↦ 2 * μNom q)
        (∑ q : Fin 3, μNom q ^ 2) μ.ofLp := by
  rw [cbfQpObj, ← real_inner_self_eq_norm_sq, inner_vec3, Dynamics.separableQuadObjective_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, one_mul]
  ring

/-- Unique global minimizer `μ*(t, z)` of `\eqref{CBF_QP}` obtained via
`Dynamics.separableQuadMinimizer`. -/
noncomputable def cbfQpSol (a₁ a₂ δ : ℝ) (ha₂ : 0 ≤ a₂) (hδ : 0 ≤ δ)
    (rRef rRef' rRef'' : ℝ → Vec3) (μNom : ℝ → (Fin 6 → ℝ) → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) : Vec3 :=
  WithLp.toLp 2 (Dynamics.separableQuadMinimizer
    (cbfLow_le_cbfHigh ha₂ hδ a₁ rRef rRef' rRef'' t z) (fun _ ↦ 1) (fun q ↦ 2 * μNom t z q))

@[simp] theorem cbfQpSol_apply {a₁ a₂ δ : ℝ} (ha₂ : 0 ≤ a₂) (hδ : 0 ≤ δ)
    (rRef rRef' rRef'' : ℝ → Vec3) (μNom : ℝ → (Fin 6 → ℝ) → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) (q : Fin 3) :
    cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z q =
      Dynamics.quadControlMinimizer (cbfLow_le_cbfHigh ha₂ hδ a₁ rRef rRef' rRef'' t z q) 1
        (2 * μNom t z q) := rfl

theorem cbfQpSol_mem {a₁ a₂ δ : ℝ} (ha₂ : 0 ≤ a₂) (hδ : 0 ≤ δ)
    (rRef rRef' rRef'' : ℝ → Vec3) (μNom : ℝ → (Fin 6 → ℝ) → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) :
    cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z ∈
      cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z := by
  rw [mem_cbfFeasibleSet_iff]
  intro q
  rw [cbfQpSol_apply, ← Dynamics.separableQuadMinimizer_apply
    (cbfLow_le_cbfHigh ha₂ hδ a₁ rRef rRef' rRef'' t z) (fun _ ↦ 1) (fun q ↦ 2 * μNom t z q) q]
  exact Dynamics.separableQuadMinimizer_mem
    (cbfLow_le_cbfHigh ha₂ hδ a₁ rRef rRef' rRef'' t z) _ _ q

theorem isMinOn_cbfQpSol {a₁ a₂ δ : ℝ} (ha₂ : 0 ≤ a₂) (hδ : 0 ≤ δ)
    (rRef rRef' rRef'' : ℝ → Vec3) (μNom : ℝ → (Fin 6 → ℝ) → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) :
    IsMinOn (cbfQpObj (μNom t z)) (cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z)
      (cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z) := by
  rw [isMinOn_iff]
  intro μ hμ
  rw [mem_cbfFeasibleSet_iff] at hμ
  have hbox := isMinOn_iff.mp (Dynamics.isMinOn_separableQuadObjective
    (cbfLow_le_cbfHigh ha₂ hδ a₁ rRef rRef' rRef'' t z) (fun _ ↦ zero_lt_one)
    (fun q ↦ 2 * μNom t z q) (∑ q : Fin 3, μNom t z q ^ 2)) μ.ofLp hμ
  rw [cbfQpObj_eq_separableQuadObjective, cbfQpObj_eq_separableQuadObjective]
  exact hbox

theorem eq_cbfQpSol_of_isMinOn {a₁ a₂ δ : ℝ} (ha₂ : 0 ≤ a₂) (hδ : 0 ≤ δ)
    (rRef rRef' rRef'' : ℝ → Vec3) (μNom : ℝ → (Fin 6 → ℝ) → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) {μ : Vec3}
    (hμ : μ ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z)
    (hmin : IsMinOn (cbfQpObj (μNom t z)) (cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z) μ) :
    μ = cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z := by
  rw [mem_cbfFeasibleSet_iff] at hμ
  have hbox_min : IsMinOn
      (Dynamics.separableQuadObjective (fun _ : Fin 3 ↦ 1) (fun q ↦ 2 * μNom t z q)
        (∑ q : Fin 3, μNom t z q ^ 2))
      {w : Fin 3 → ℝ | ∀ q, w q ∈ Icc (cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q)
        (cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q)} μ.ofLp := by
    rw [isMinOn_iff]
    intro w hw
    have hw_feas : WithLp.toLp 2 w ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z := by
      rw [mem_cbfFeasibleSet_iff]
      exact hw
    have hle := isMinOn_iff.mp hmin (WithLp.toLp 2 w) hw_feas
    simpa only [cbfQpObj_eq_separableQuadObjective] using hle
  have hofLp := Dynamics.eq_separableQuadMinimizer_of_isMinOn
    (cbfLow_le_cbfHigh ha₂ hδ a₁ rRef rRef' rRef'' t z) (fun _ ↦ zero_lt_one)
    (∑ q : Fin 3, μNom t z q ^ 2) hμ hbox_min
  ext q
  exact congrArg (fun f : Fin 3 → ℝ ↦ f q) hofLp

private lemma projIcc_upper_eq {l u₁ u₂ : ℝ} (h₁ : l ≤ u₁) (h₂ : l ≤ u₂)
    (heq : u₁ = u₂) (x : ℝ) : (Set.projIcc l u₁ h₁ x : ℝ) = Set.projIcc l u₂ h₂ x := by
  subst heq; rfl

private lemma quadControlMinimizer_shift {l w : ℝ} (hw : 0 ≤ w) (hl : l ≤ l + w) (y : ℝ) :
    Dynamics.quadControlMinimizer hl 1 (2 * y) =
      l + Dynamics.quadControlMinimizer hw 1 (2 * (y - l)) := by
  simp only [Dynamics.quadControlMinimizer_apply, show (2 * y) / (2 * (1 : ℝ)) = y by ring,
    show (2 * (y - l)) / (2 * (1 : ℝ)) = y - l by ring]
  rcases le_total y l with hyl | hly
  · rw [Set.projIcc_of_le_left hl hyl, Set.projIcc_of_le_left hw (sub_nonpos.mpr hyl), add_zero]
  · rcases le_total y (l + w) with hyu | huy
    · rw [Set.projIcc_of_mem hl ⟨hly, hyu⟩,
        Set.projIcc_of_mem hw ⟨sub_nonneg.mpr hly, sub_le_iff_le_add'.mpr hyu⟩]
      ring
    · rw [Set.projIcc_of_right_le hl huy,
        Set.projIcc_of_right_le hw (le_sub_iff_add_le'.mpr huy)]

/-- Explicit Lipschitz continuity of `cbfQpSol` in `z`: if `μNom t` is `L_μ`-Lipschitz in `z`
(with respect to the `L^∞` distance `dist z₁ z₂`), then `cbfQpSol` is Lipschitz in `z` with
constant `√3 * (2 * (|a₁| + |a₂|) + L_μ)`. -/
theorem cbfQpSol_lipschitz {a₁ a₂ δ : ℝ} (ha₂ : 0 ≤ a₂) (hδ : 0 ≤ δ)
    (rRef rRef' rRef'' : ℝ → Vec3) (μNom : ℝ → (Fin 6 → ℝ) → Vec3)
    (t : ℝ) {L_μ : ℝ} (hLip : ∀ z₁ z₂, dist (μNom t z₁) (μNom t z₂) ≤ L_μ * dist z₁ z₂)
    (z₁ z₂ : Fin 6 → ℝ) :
    dist (cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₁)
      (cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₂) ≤
      Real.sqrt 3 * (2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂ := by
  let s := fun z q ↦
    Dynamics.quadControlMinimizer (by nlinarith [mul_nonneg ha₂ hδ] : 0 ≤ 2 * a₂ * δ) 1
      (2 * (μNom t z q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q))
  have hcomp : ∀ q : Fin 3,
      |cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₁ q -
        cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₂ q| ≤
      (2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂ := by
    intro q
    have hw : (0 : ℝ) ≤ 2 * a₂ * δ := by nlinarith [mul_nonneg ha₂ hδ]
    have hl1 : cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q ≤
        cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q + 2 * a₂ * δ := by linarith
    have hl2 : cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q ≤
        cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q + 2 * a₂ * δ := by linarith
    have heq1 : cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₁ q =
        cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q + s z₁ q := by
      have hhigh : cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z₁ q =
          cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q + 2 * a₂ * δ := by
        linarith [cbfHigh_sub_cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q]
      rw [cbfQpSol_apply, Dynamics.quadControlMinimizer_apply, projIcc_upper_eq _ hl1 hhigh]
      simpa only [Dynamics.quadControlMinimizer_apply, s] using
        quadControlMinimizer_shift hw hl1 (μNom t z₁ q)
    have heq2 : cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₂ q =
        cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q + s z₂ q := by
      have hhigh : cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z₂ q =
          cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q + 2 * a₂ * δ := by
        linarith [cbfHigh_sub_cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q]
      rw [cbfQpSol_apply, Dynamics.quadControlMinimizer_apply, projIcc_upper_eq _ hl2 hhigh]
      simpa only [Dynamics.quadControlMinimizer_apply, s] using
        quadControlMinimizer_shift hw hl2 (μNom t z₂ q)
    have hs_le : |s z₁ q - s z₂ q| ≤
        |(μNom t z₁ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q) -
          (μNom t z₂ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q)| := by
      have hbox := Dynamics.abs_quadControlMinimizer_sub_le hw zero_lt_one
        (2 * (μNom t z₁ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q))
        (2 * (μNom t z₂ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q))
      have habs : |2 * (μNom t z₁ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q) -
            2 * (μNom t z₂ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q)| / (2 * 1) =
          |(μNom t z₁ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q) -
            (μNom t z₂ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      exact hbox.trans_eq habs
    have hl_le : |cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q -
        cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q| ≤ (|a₁| + |a₂|) * dist z₁ z₂ := by
      have hdiff : cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q -
          cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q =
          a₁ * (reducedVel z₂ q - reducedVel z₁ q) +
            a₂ * (reducedPos z₂ q - reducedPos z₁ q) := by
        simp only [cbfLow]; ring
      have hv : |reducedVel z₂ q - reducedVel z₁ q| ≤ dist z₁ z₂ := by
        rw [abs_sub_comm]
        fin_cases q
        · simpa [reducedVel, vec3_def, Real.dist_eq] using dist_le_pi_dist z₁ z₂ 3
        · simpa [reducedVel, vec3_def, Real.dist_eq] using dist_le_pi_dist z₁ z₂ 4
        · simpa [reducedVel, vec3_def, Real.dist_eq] using dist_le_pi_dist z₁ z₂ 5
      have hr : |reducedPos z₂ q - reducedPos z₁ q| ≤ dist z₁ z₂ := by
        rw [abs_sub_comm]
        fin_cases q
        · simpa [reducedPos, vec3_def, Real.dist_eq] using dist_le_pi_dist z₁ z₂ 0
        · simpa [reducedPos, vec3_def, Real.dist_eq] using dist_le_pi_dist z₁ z₂ 1
        · simpa [reducedPos, vec3_def, Real.dist_eq] using dist_le_pi_dist z₁ z₂ 2
      rw [hdiff]
      calc
        |a₁ * (reducedVel z₂ q - reducedVel z₁ q) + a₂ * (reducedPos z₂ q - reducedPos z₁ q)|
            ≤ |a₁ * (reducedVel z₂ q - reducedVel z₁ q)| +
              |a₂ * (reducedPos z₂ q - reducedPos z₁ q)| := abs_add_le _ _
        _ = |a₁| * |reducedVel z₂ q - reducedVel z₁ q| +
              |a₂| * |reducedPos z₂ q - reducedPos z₁ q| := by rw [abs_mul, abs_mul]
        _ ≤ |a₁| * dist z₁ z₂ + |a₂| * dist z₁ z₂ := by gcongr
        _ = (|a₁| + |a₂|) * dist z₁ z₂ := by ring
    have hμ_le : |μNom t z₁ q - μNom t z₂ q| ≤ L_μ * dist z₁ z₂ := by
      have hcoord : |μNom t z₁ q - μNom t z₂ q| ≤ ‖μNom t z₁ - μNom t z₂‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le (p := 2) (μNom t z₁ - μNom t z₂) q
      rw [← dist_eq_norm] at hcoord
      exact hcoord.trans (hLip z₁ z₂)
    calc
      |cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₁ q -
          cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₂ q|
          = |(cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q -
              cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q) + (s z₁ q - s z₂ q)| := by
              rw [heq1, heq2]; ring_nf
      _ ≤ |cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q -
            cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q| + |s z₁ q - s z₂ q| := abs_add_le _ _
      _ ≤ |cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q -
            cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q| +
            (|μNom t z₁ q - μNom t z₂ q| + |cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q -
              cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q|) := by
            gcongr
            refine hs_le.trans ?_
            rw [show (μNom t z₁ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q) -
                (μNom t z₂ q - cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q) =
                (μNom t z₁ q - μNom t z₂ q) -
                  (cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₁ q -
                    cbfLow a₁ a₂ δ rRef rRef' rRef'' t z₂ q) by ring]
            exact abs_sub _ _
      _ ≤ (2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂ := by linarith
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  have hsq : ∑ q : Fin 3, ‖(cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₁ -
      cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₂) q‖ ^ 2 ≤
      3 * ((2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂) ^ 2 := by
    have hterm : ∀ q : Fin 3, ‖(cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₁ -
        cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₂) q‖ ^ 2 ≤
        ((2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂) ^ 2 := fun q ↦ by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcomp q) 2
    calc
      ∑ q : Fin 3, ‖(cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₁ -
          cbfQpSol a₁ a₂ δ ha₂ hδ rRef rRef' rRef'' μNom t z₂) q‖ ^ 2
          ≤ ∑ _ : Fin 3, ((2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂) ^ 2 :=
            Finset.sum_le_sum fun q _ ↦ hterm q
      _ = 3 * ((2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂) ^ 2 := by simp
  refine (Real.sqrt_le_sqrt hsq).trans ?_
  have hL_nn : 0 ≤ (2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂ := by
    by_cases hz : z₁ = z₂
    · simp [hz]
    · have hdpos : 0 < dist z₁ z₂ := dist_pos.mpr hz
      have h0 : 0 ≤ 2 * (|a₁| + |a₂|) + L_μ := by
        have hcomp0 := hcomp 0
        have hnn : 0 ≤ (2 * (|a₁| + |a₂|) + L_μ) * dist z₁ z₂ := (abs_nonneg _).trans hcomp0
        exact nonneg_of_mul_nonneg_left hnn hdpos
      exact mul_nonneg h0 hdpos.le
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hL_nn, mul_assoc]

end Papers.arxiv_2111_00951
