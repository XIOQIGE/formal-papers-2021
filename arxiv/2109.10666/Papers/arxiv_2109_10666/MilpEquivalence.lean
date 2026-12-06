module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Kwesi Rutledge, Raphaël M. Jungers, Benoit Macq, and Necmiye Özay,
"Optimal Control for Linear Networked Control Systems with Information Transmission Constraints",
arXiv:2109.10666 (2021-09-22), https://arxiv.org/abs/2109.10666.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10666.SystemSetup

/-!
# Robustness Constraints, Binary Compatibility in Q-Coordinates, and Main MILP Equivalence

This module formalizes Sections III-B–III-E of Antoine Aspeel, Kwesi Rutledge, Raphaël M. Jungers,
Benoit Macq, and Necmiye Özay, *Optimal Control for Linear Networked Control Systems with
Information Transmission Constraints* (`arXiv:2109.10666v1`):

## Main declarations

- **Affine trajectory maps in Q-coordinates (Section III-B)**:
  `Papers.arxiv_2109_10666.Pzw`, `Papers.arxiv_2109_10666.Pzv`, `Papers.arxiv_2109_10666.Pzx0`,
  `Papers.arxiv_2109_10666.Puw`, `Papers.arxiv_2109_10666.Puv`, `Papers.arxiv_2109_10666.Pux0`,
  `Papers.arxiv_2109_10666.zTilde`, `Papers.arxiv_2109_10666.uTilde`,
  `Papers.arxiv_2109_10666.PzAll`, `Papers.arxiv_2109_10666.PuAll`,
  `Papers.arxiv_2109_10666.stackUncertainty`, `Papers.arxiv_2109_10666.uncertaintyMatrix`,
  `Papers.arxiv_2109_10666.uncertaintyRhs`,
  `Papers.arxiv_2109_10666.stackVec_prohibitedOutput_eq_PzAll`,
  `Papers.arxiv_2109_10666.stackVec_prohibitedInput_eq_PuAll`.
- **Lemma 2 (Section III-C)**: `Papers.arxiv_2109_10666.hpoly_in_hpoly_iff`.
- **Lemma 3 (Section III-C)**: `Papers.arxiv_2109_10666.SatisfiesSafetyDual`,
  `Papers.arxiv_2109_10666.safety_constraint_iff_exists_lambda`.
- **Lemma 4 (Section III-C)**: `Papers.arxiv_2109_10666.SatisfiesInputDual`,
  `Papers.arxiv_2109_10666.bounded_inputs_iff_exists_gamma`.
- **Lemma 5 (Section III-D)**: `Papers.arxiv_2109_10666.MeasCompatibilityQ`,
  `Papers.arxiv_2109_10666.measCompatibilityF_iff_measCompatibilityQ`.
- **Lemma 6 (Section III-D)**: `Papers.arxiv_2109_10666.CtrlCompatibilityQ`,
  `Papers.arxiv_2109_10666.ctrlCompatibilityF_iff_ctrlCompatibilityQ`.
- **Theorem 1 (Section III-E) and Big-$M$ indicator linearization**:
  `Papers.arxiv_2109_10666.IsMilpSolution`, `Papers.arxiv_2109_10666.MilpFeasible`,
  `Papers.arxiv_2109_10666.safetyProblem_milp_correspondence`,
  `Papers.arxiv_2109_10666.safetyProblemFeasible_iff_milpFeasible`,
  `Papers.arxiv_2109_10666.isSafetySolution_of_isMilpSolution`,
  `Papers.arxiv_2109_10666.indicator_constraints_iff_exists_bigM`.

## Source correspondence

- Section III-B (`sections/trajectories_Q_parametrization.tex`): Q-parameterization and affine
  disturbance maps $P_{zw}, P_{zv}, P_{zx_0}, P_{uw}, P_{uv}, P_{ux_0}, \tilde{z}, \tilde{u}$.
- Section III-C (`sections/handlingRobustness.tex`): Lemmas 2–4 (Hennet's H-polyhedron
  containment, robust safety dual, and bounded-input dual).
- Section III-D (`sections/binaryVariables.tex`): Lemmas 5–6 (missing-measurement and
  missing-control indicator constraints in `(Q, r)`-coordinates).
- Section III-E (`sections/thm_control_ASAP.tex`): Theorem 1 and Big-$M$ indicator linearization.

## Formalization notes

See `README.md#formalization-notes` for:
1. The nonemptiness requirement on $\mathcal{A}$ (respectively $\mathcal{X}_0, \mathcal{W},
   \mathcal{V}$) in Lemmas 2–4 and Theorem 1.
2. The block-dimension typo $n_x \times n_y \to n_u \times n_y$ for $Q$ in Section III-B and
   Theorem 1.
-/

public section

namespace Papers.arxiv_2109_10666

open Matrix

section QTrajectoriesAndPolyhedra

variable {n_x n_u n_y n_z m_X m_W m_V m_U m_Z : ℕ}

/-- Stacked disturbance index type `(Fin T × Fin n_x) ⊕ (Fin T × Fin n_y) ⊕ Fin n_x` representing
$\eta = [w^\top \;\; v^\top \;\; x_0^\top]^\top$. -/
abbrev UncertaintyIdx (T n_x n_y : ℕ) :=
  (Fin T × Fin n_x) ⊕ (Fin T × Fin n_y) ⊕ Fin n_x

/-- Stacked inequality row index type `(Fin T × Fin m_W) ⊕ (Fin T × Fin m_V) ⊕ Fin m_X` for the
joint uncertainty polyhedron $\mathcal{W}^T \times \mathcal{V}^T \times \mathcal{X}_0$. -/
abbrev UncertaintyRowIdx (T m_W m_V m_X : ℕ) :=
  (Fin T × Fin m_W) ⊕ (Fin T × Fin m_V) ⊕ Fin m_X

/-- Stack `(w, v, x₀)` into the combined uncertainty vector
$\eta = [w^\top \; v^\top \; x_0^\top]^\top$. -/
def stackUncertainty {T : ℕ} (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ)
    (x₀ : Fin n_x → ℝ) : UncertaintyIdx T n_x n_y → ℝ :=
  Sum.elim (stackVec w) (Sum.elim (stackVec v) x₀)

/-- Definitional unfolding of `stackUncertainty`. -/
lemma stackUncertainty_def {T : ℕ} (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ)
    (x₀ : Fin n_x → ℝ) :
    stackUncertainty w v x₀ = Sum.elim (stackVec w) (Sum.elim (stackVec v) x₀) :=
  by rfl

/-- Block-diagonal constraint matrix
$\mathrm{diag}(I_T \otimes H_{\mathcal{W}},\; I_T \otimes H_{\mathcal{V}},\; H_{\mathcal{X}_0})$
for the product uncertainty polyhedron $\mathcal{W}^T \times \mathcal{V}^T \times \mathcal{X}_0$.
-/
def uncertaintyMatrix (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T : ℕ) :
    Matrix (UncertaintyRowIdx T m_W m_V m_X) (UncertaintyIdx T n_x n_y) ℝ :=
  Matrix.fromBlocks
    (blockDiagRepeat (κ := Fin T) sys.procNoiseMat) 0
    0 (Matrix.fromBlocks (blockDiagRepeat (κ := Fin T) sys.measNoiseMat) 0 0 sys.initMat)

/-- Definitional unfolding of `uncertaintyMatrix`. -/
lemma uncertaintyMatrix_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T : ℕ) :
    uncertaintyMatrix sys T =
      Matrix.fromBlocks
        (blockDiagRepeat (κ := Fin T) sys.procNoiseMat) 0
        0 (Matrix.fromBlocks (blockDiagRepeat (κ := Fin T) sys.measNoiseMat) 0 0 sys.initMat) :=
  by rfl

/-- Stacked right-hand side vector
$[\mathbb{1}_T \otimes h_{\mathcal{W}};\; \mathbb{1}_T \otimes h_{\mathcal{V}};\;
h_{\mathcal{X}_0}]$ for the product uncertainty polyhedron. -/
def uncertaintyRhs (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T : ℕ) :
    UncertaintyRowIdx T m_W m_V m_X → ℝ :=
  Sum.elim (stackRepeat (Fin T) sys.procNoiseRhs)
    (Sum.elim (stackRepeat (Fin T) sys.measNoiseRhs) sys.initRhs)

/-- Definitional unfolding of `uncertaintyRhs`. -/
lemma uncertaintyRhs_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T : ℕ) :
    uncertaintyRhs sys T =
      Sum.elim (stackRepeat (Fin T) sys.procNoiseRhs)
        (Sum.elim (stackRepeat (Fin T) sys.measNoiseRhs) sys.initRhs) :=
  by rfl

/-- Membership in the joint uncertainty polyhedron is equivalent to
$w_t \in \mathcal{W}$, $v_t \in \mathcal{V}$, and $x_0 \in \mathcal{X}_0$. -/
theorem stackUncertainty_mem_iff
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ) (x₀ : Fin n_x → ℝ) :
    stackUncertainty w v x₀ ∈ matrixPolyhedron (uncertaintyMatrix sys T) (uncertaintyRhs sys T) ↔
      (∀ t, w t ∈ sys.setW) ∧ (∀ t, v t ∈ sys.setV) ∧ x₀ ∈ sys.setX₀ := by
  have hmul :
      uncertaintyMatrix sys T *ᵥ stackUncertainty w v x₀ =
        Sum.elim (blockDiagRepeat (κ := Fin T) sys.procNoiseMat *ᵥ stackVec w)
          (Sum.elim (blockDiagRepeat (κ := Fin T) sys.measNoiseMat *ᵥ stackVec v)
            (sys.initMat *ᵥ x₀)) := by
    simp [uncertaintyMatrix, stackUncertainty, fromBlocks_mulVec]
  rw [mem_matrixPolyhedron_iff, hmul, uncertaintyRhs]
  constructor
  · intro hle
    refine ⟨?_, ?_, ?_⟩
    · have hw : stackVec w ∈
          matrixPolyhedron (blockDiagRepeat (κ := Fin T) sys.procNoiseMat)
            (stackRepeat (Fin T) sys.procNoiseRhs) :=
        fun p ↦ by simpa using hle (Sum.inl p)
      exact stackVec_mem_matrixPolyhedron_iff.mp hw
    · have hv : stackVec v ∈
          matrixPolyhedron (blockDiagRepeat (κ := Fin T) sys.measNoiseMat)
            (stackRepeat (Fin T) sys.measNoiseRhs) :=
        fun p ↦ by simpa using hle (Sum.inr (Sum.inl p))
      exact stackVec_mem_matrixPolyhedron_iff.mp hv
    · intro i
      simpa using hle (Sum.inr (Sum.inr i))
  · rintro ⟨hw, hv, hx₀⟩ r
    rcases r with p | q
    · exact (stackVec_mem_matrixPolyhedron_iff.mpr hw) p
    · rcases q with p | i
      · exact (stackVec_mem_matrixPolyhedron_iff.mpr hv) p
      · exact hx₀ i

/-- Every vector $\eta : \mathrm{UncertaintyIdx}\,T\,n_x\,n_y \to \mathbb{R}$ is of the form
`stackUncertainty w v x₀`. -/
theorem eq_stackUncertainty {T : ℕ} (η : UncertaintyIdx T n_x n_y → ℝ) :
    η = stackUncertainty (fun t i ↦ η (Sum.inl (t, i)))
      (fun t i ↦ η (Sum.inr (Sum.inl (t, i)))) (fun i ↦ η (Sum.inr (Sum.inr i))) := by
  ext r
  rcases r with ⟨t, i⟩ | q
  · rfl
  · rcases q with ⟨t, i⟩ | i <;> rfl

/-- When `sys.UncertaintyNonempty` holds, the joint uncertainty polyhedron
$\mathcal{W}^T \times \mathcal{V}^T \times \mathcal{X}_0$ is nonempty. -/
theorem uncertaintyPolyhedron_nonempty
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T : ℕ)
    (hne : sys.UncertaintyNonempty) :
    (matrixPolyhedron (uncertaintyMatrix sys T) (uncertaintyRhs sys T)).Nonempty := by
  rcases hne with ⟨⟨x₀, hx₀⟩, ⟨w₀, hw₀⟩, ⟨v₀, hv₀⟩⟩
  refine ⟨stackUncertainty (fun _ ↦ w₀) (fun _ ↦ v₀) x₀, ?_⟩
  exact (stackUncertainty_mem_iff sys _ _ _).mpr ⟨fun _ ↦ hw₀, fun _ ↦ hv₀, hx₀⟩

/-- Submatrix $P_{z w} = \bar{D}(H + S Q \bar{C} H)$ mapping process noise $w$ to outputs $z$. -/
def Pzw (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Matrix (Fin (T + 1) × Fin n_z) (Fin T × Fin n_x) ℝ :=
  perfLiftMatrix T sys.D *
    (disturbanceToeplitzMatrix T sys.A +
      inputToeplitzMatrix T sys.A sys.B * Q * outputLiftMatrix T sys.C *
        disturbanceToeplitzMatrix T sys.A)

/-- Definitional unfolding of `Pzw`. -/
lemma Pzw_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Pzw sys Q =
      perfLiftMatrix T sys.D *
        (disturbanceToeplitzMatrix T sys.A +
          inputToeplitzMatrix T sys.A sys.B * Q * outputLiftMatrix T sys.C *
            disturbanceToeplitzMatrix T sys.A) :=
  by rfl

/-- Submatrix $P_{z v} = \bar{D} S Q$ mapping measurement noise $v$ to outputs $z$. -/
def Pzv (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Matrix (Fin (T + 1) × Fin n_z) (Fin T × Fin n_y) ℝ :=
  perfLiftMatrix T sys.D * (inputToeplitzMatrix T sys.A sys.B * Q)

/-- Definitional unfolding of `Pzv`. -/
lemma Pzv_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Pzv sys Q = perfLiftMatrix T sys.D * (inputToeplitzMatrix T sys.A sys.B * Q) :=
  by rfl

/-- Submatrix $P_{z x_0} = \bar{D}(I + S Q \bar{C}) J$ mapping initial state $x_0$ to outputs $z$.
-/
def Pzx0 (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Matrix (Fin (T + 1) × Fin n_z) (Fin n_x) ℝ :=
  perfLiftMatrix T sys.D *
    ((1 + inputToeplitzMatrix T sys.A sys.B * Q * outputLiftMatrix T sys.C) *
      statePropMatrix T sys.A)

/-- Definitional unfolding of `Pzx0`. -/
lemma Pzx0_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Pzx0 sys Q =
      perfLiftMatrix T sys.D *
        ((1 + inputToeplitzMatrix T sys.A sys.B * Q * outputLiftMatrix T sys.C) *
          statePropMatrix T sys.A) :=
  by rfl

/-- Submatrix $P_{u w} = Q \bar{C} H$ mapping process noise $w$ to inputs $u$. -/
def Puw (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Matrix (Fin T × Fin n_u) (Fin T × Fin n_x) ℝ :=
  Q * outputLiftMatrix T sys.C * disturbanceToeplitzMatrix T sys.A

/-- Definitional unfolding of `Puw`. -/
lemma Puw_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Puw sys Q = Q * outputLiftMatrix T sys.C * disturbanceToeplitzMatrix T sys.A :=
  by rfl

/-- Submatrix $P_{u v} = Q$ mapping measurement noise $v$ to inputs $u$. -/
def Puv {T : ℕ} (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ :=
  Q

/-- Definitional unfolding of `Puv`. -/
lemma Puv_def {T : ℕ} (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Puv Q = Q :=
  by rfl

/-- Submatrix $P_{u x_0} = Q \bar{C} J$ mapping initial state $x_0$ to inputs $u$. -/
def Pux0 (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Matrix (Fin T × Fin n_u) (Fin n_x) ℝ :=
  Q * outputLiftMatrix T sys.C * statePropMatrix T sys.A

/-- Definitional unfolding of `Pux0`. -/
lemma Pux0_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Pux0 sys Q = Q * outputLiftMatrix T sys.C * statePropMatrix T sys.A :=
  by rfl

/-- Nominal performance output vector $\tilde{z} = \bar{D} S r + \bar{d}$. -/
def zTilde (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (r : Fin T × Fin n_u → ℝ) : Fin (T + 1) × Fin n_z → ℝ :=
  perfLiftMatrix T sys.D *ᵥ (inputToeplitzMatrix T sys.A sys.B *ᵥ r) +
    stackRepeat (Fin (T + 1)) sys.d

/-- Definitional unfolding of `zTilde`. -/
lemma zTilde_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (r : Fin T × Fin n_u → ℝ) :
    zTilde sys r =
      perfLiftMatrix T sys.D *ᵥ (inputToeplitzMatrix T sys.A sys.B *ᵥ r) +
        stackRepeat (Fin (T + 1)) sys.d :=
  by rfl

/-- Nominal input vector $\tilde{u} = r$. -/
def uTilde {T : ℕ} (r : Fin T × Fin n_u → ℝ) : Fin T × Fin n_u → ℝ := r

/-- Definitional unfolding of `uTilde`. -/
lemma uTilde_def {T : ℕ} (r : Fin T × Fin n_u → ℝ) : uTilde r = r := by rfl

/-- Combined performance disturbance map $P_{z,:} = [P_{z w} \;\; P_{z v} \;\; P_{z x_0}]$. -/
def PzAll (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Matrix (Fin (T + 1) × Fin n_z) (UncertaintyIdx T n_x n_y) ℝ :=
  Matrix.of fun r c ↦
    Sum.elim (Pzw sys Q r) (Sum.elim (Pzv sys Q r) (Pzx0 sys Q r)) c

/-- Definitional unfolding of `PzAll`. -/
lemma PzAll_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    PzAll sys Q =
      Matrix.of fun r c ↦ Sum.elim (Pzw sys Q r) (Sum.elim (Pzv sys Q r) (Pzx0 sys Q r)) c :=
  by rfl

/-- Evaluation of `PzAll` on the `x₀`-block (`Sum.inr (Sum.inr j)`). -/
@[simp, grind =]
lemma PzAll_apply_x0 (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin (T + 1) × Fin n_z) (j : Fin n_x) :
    PzAll sys Q r (Sum.inr (Sum.inr j)) = Pzx0 sys Q r j :=
  by rfl

/-- Combined input disturbance map $P_{u,:} = [P_{u w} \;\; P_{u v} \;\; P_{u x_0}]$. -/
def PuAll (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    Matrix (Fin T × Fin n_u) (UncertaintyIdx T n_x n_y) ℝ :=
  Matrix.of fun r c ↦
    Sum.elim (Puw sys Q r) (Sum.elim (Puv Q r) (Pux0 sys Q r)) c

/-- Definitional unfolding of `PuAll`. -/
lemma PuAll_def (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    PuAll sys Q =
      Matrix.of fun r c ↦ Sum.elim (Puw sys Q r) (Sum.elim (Puv Q r) (Pux0 sys Q r)) c :=
  by rfl

/-- Affine disturbance expression for the stacked performance output trajectory $z$ under
full-observation closed-loop feedback in Q-coordinates. -/
theorem stackVec_prohibitedOutput_eq_PzAll
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (f : Fin T → Fin n_u → ℝ) (F : Fin T → Fin T → Matrix (Fin n_u) (Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ) :
    let Q := qParamGain T sys.A sys.B sys.C (assembleGainMatrix F)
    let r := qParamOffset T sys.A sys.B sys.C (assembleGainMatrix F) (stackVec f)
    stackVec (prohibitedOutput sys f F x₀ w v) =
      PzAll sys Q *ᵥ stackUncertainty w v x₀ + zTilde sys r := by
  intro Q r
  have hx := stackVec_prohibitedState_eq sys f F x₀ w v
  have hu := stackVec_prohibitedInput_eq sys f F x₀ w v
  have hF : (assembleGainMatrix F).IsBlockLowerTriangular :=
    isBlockLowerTriangular_assembleGainMatrix F
  have hxQ := closedLoopState_eq_qParam T sys.A sys.B sys.C hF (stackVec f)
    x₀ (stackVec w) (stackVec v)
    (stackVec (prohibitedState sys f F x₀ w v)) (stackVec (prohibitedInput sys f F x₀ w v)) hx hu
  have hz : stackVec (prohibitedOutput sys f F x₀ w v) =
      perfLiftMatrix T sys.D *ᵥ stackVec (prohibitedState sys f F x₀ w v) +
        stackRepeat (Fin (T + 1)) sys.d := by
    ext ⟨t, i⟩
    simp only [stackVec_apply, prohibitedOutput_apply, Pi.add_apply, perfLiftMatrix_mulVec_stackVec,
      stackRepeat_apply]
  rw [hz, hxQ]
  have hPmul :
      PzAll sys Q *ᵥ stackUncertainty w v x₀ =
        Pzw sys Q *ᵥ stackVec w + Pzv sys Q *ᵥ stackVec v + Pzx0 sys Q *ᵥ x₀ := by
    ext p
    simp only [PzAll, stackUncertainty, mulVec, dotProduct, of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    ring
  rw [hPmul]
  simp only [mulVec_add, mulVec_mulVec, Pzw, Pzv, Pzx0, zTilde, Q, r]
  abel

/-- Affine disturbance expression for the stacked control input trajectory $u$ under
full-observation closed-loop feedback in Q-coordinates. -/
theorem stackVec_prohibitedInput_eq_PuAll
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (f : Fin T → Fin n_u → ℝ) (F : Fin T → Fin T → Matrix (Fin n_u) (Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ) :
    let Q := qParamGain T sys.A sys.B sys.C (assembleGainMatrix F)
    let r := qParamOffset T sys.A sys.B sys.C (assembleGainMatrix F) (stackVec f)
    stackVec (prohibitedInput sys f F x₀ w v) =
      PuAll sys Q *ᵥ stackUncertainty w v x₀ + uTilde r := by
  intro Q r
  have hx := stackVec_prohibitedState_eq sys f F x₀ w v
  have hu := stackVec_prohibitedInput_eq sys f F x₀ w v
  have hF : (assembleGainMatrix F).IsBlockLowerTriangular :=
    isBlockLowerTriangular_assembleGainMatrix F
  have huQ := closedLoopInput_eq_qParam T sys.A sys.B sys.C hF (stackVec f)
    x₀ (stackVec w) (stackVec v)
    (stackVec (prohibitedState sys f F x₀ w v)) (stackVec (prohibitedInput sys f F x₀ w v)) hx hu
  have hPmul :
      PuAll sys Q *ᵥ stackUncertainty w v x₀ =
        Puw sys Q *ᵥ stackVec w + Puv Q *ᵥ stackVec v + Pux0 sys Q *ᵥ x₀ := by
    ext p
    simp only [PuAll, stackUncertainty, mulVec, dotProduct, of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    ring
  rw [huQ, hPmul]
  simp only [Puw, Puv, Pux0, uTilde, Q, r, mulVec_mulVec, Matrix.mul_assoc]

end QTrajectoriesAndPolyhedra

/-! ### Polytope containment, safety constraint, and bounded inputs -/

section RobustnessConstraints

variable {n_x n_u n_y n_z m_X m_W m_V m_U m_Z : ℕ}

/-- **H-polyhedron containment characterization (Hennet's Farkas extension)**: for two H-polyhedra
$\mathcal{A} = \{x \in \mathbb{R}^n \mid H_{\mathcal{A}} x \le h_{\mathcal{A}}\}$ and
$\mathcal{B} = \{x \in \mathbb{R}^n \mid H_{\mathcal{B}} x \le h_{\mathcal{B}}\}$ with
$\mathcal{A}$ nonempty, $\mathcal{A} \subseteq \mathcal{B}$ holds if and only if there exists an
entrywise nonnegative matrix $\Lambda \in \mathbb{R}_+^{n_{\mathcal{B}} \times n_{\mathcal{A}}}$
such that $\Lambda H_{\mathcal{A}} = H_{\mathcal{B}}$ and $\Lambda h_{\mathcal{A}} \le
h_{\mathcal{B}}$. -/
theorem hpoly_in_hpoly_iff {n_A n_B n : ℕ}
    {H_A : Matrix (Fin n_A) (Fin n) ℝ} {h_A : Fin n_A → ℝ}
    (hne : (matrixPolyhedron H_A h_A).Nonempty)
    (H_B : Matrix (Fin n_B) (Fin n) ℝ) (h_B : Fin n_B → ℝ) :
    matrixPolyhedron H_A h_A ⊆ matrixPolyhedron H_B h_B ↔
      ∃ Λ : Matrix (Fin n_B) (Fin n_A) ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_A = H_B ∧ Λ *ᵥ h_A ≤ h_B :=
  matrixPolyhedron_subset_iff hne H_B h_B

/-- Dual polyhedral containment constraint for robust output safety $z_t \in \mathcal{Z}$ in
`(Q, r, Λ)`-coordinates. -/
def SatisfiesSafetyDual
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
    (Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ) : Prop :=
  (∀ i j, 0 ≤ Λ i j) ∧
  Λ * uncertaintyMatrix sys T = blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat * PzAll sys Q ∧
  Λ *ᵥ uncertaintyRhs sys T ≤
    stackRepeat (Fin (T + 1)) sys.safetyRhs -
      blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat *ᵥ zTilde sys r

/-- Definitional unfolding of `SatisfiesSafetyDual`. -/
lemma satisfiesSafetyDual_def
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
    (Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ) :
    SatisfiesSafetyDual sys Q r Λ =
      ((∀ i j, 0 ≤ Λ i j) ∧
      Λ * uncertaintyMatrix sys T =
        blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat * PzAll sys Q ∧
      Λ *ᵥ uncertaintyRhs sys T ≤
        stackRepeat (Fin (T + 1)) sys.safetyRhs -
          blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat *ᵥ zTilde sys r) :=
  by rfl

@[simp, grind =]
lemma satisfiesSafetyDual_iff
    {sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z} {T : ℕ}
    {Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ} {r : Fin T × Fin n_u → ℝ}
    {Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ} :
    SatisfiesSafetyDual sys Q r Λ ↔
      (∀ i j, 0 ≤ Λ i j) ∧
      Λ * uncertaintyMatrix sys T =
        blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat * PzAll sys Q ∧
      Λ *ᵥ uncertaintyRhs sys T ≤
        stackRepeat (Fin (T + 1)) sys.safetyRhs -
          blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat *ᵥ zTilde sys r :=
  Iff.rfl

/-- Dual polyhedral containment constraint for robust input admissibility $u_t \in \mathcal{U}$ in
`(Q, r, Γ)`-coordinates. -/
def SatisfiesInputDual
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
    (Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ) : Prop :=
  (∀ i j, 0 ≤ Γ i j) ∧
  Γ * uncertaintyMatrix sys T = blockDiagRepeat (κ := Fin T) sys.inputMat * PuAll sys Q ∧
  Γ *ᵥ uncertaintyRhs sys T ≤
    stackRepeat (Fin T) sys.inputRhs - blockDiagRepeat (κ := Fin T) sys.inputMat *ᵥ uTilde r

/-- Definitional unfolding of `SatisfiesInputDual`. -/
lemma satisfiesInputDual_def
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
    (Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ) :
    SatisfiesInputDual sys Q r Γ =
      ((∀ i j, 0 ≤ Γ i j) ∧
      Γ * uncertaintyMatrix sys T = blockDiagRepeat (κ := Fin T) sys.inputMat * PuAll sys Q ∧
      Γ *ᵥ uncertaintyRhs sys T ≤
        stackRepeat (Fin T) sys.inputRhs - blockDiagRepeat (κ := Fin T) sys.inputMat *ᵥ uTilde r) :=
  by rfl

@[simp, grind =]
lemma satisfiesInputDual_iff
    {sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z} {T : ℕ}
    {Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ} {r : Fin T × Fin n_u → ℝ}
    {Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ} :
    SatisfiesInputDual sys Q r Γ ↔
      (∀ i j, 0 ≤ Γ i j) ∧
      Γ * uncertaintyMatrix sys T = blockDiagRepeat (κ := Fin T) sys.inputMat * PuAll sys Q ∧
      Γ *ᵥ uncertaintyRhs sys T ≤
        stackRepeat (Fin T) sys.inputRhs - blockDiagRepeat (κ := Fin T) sys.inputMat *ᵥ uTilde r :=
  Iff.rfl

/-- **Dual characterization of robust output safety**: assuming the uncertainty polyhedra
$\mathcal{X}_0, \mathcal{W}, \mathcal{V}$ are nonempty, the full-observation outputs
$\{z_t\}_{t=0}^T$ satisfy $z_t \in \mathcal{Z}$ for all $t \in \mathrm{Fin}\,(T + 1)$ and all
$x_0 \in \mathcal{X}_0$, $w_t \in \mathcal{W}$, $v_t \in \mathcal{V}$ if and only if there exists
an entrywise nonnegative matrix $\Lambda$ satisfying `SatisfiesSafetyDual sys Q r Λ`. -/
theorem safety_constraint_iff_exists_lambda
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (hne : sys.UncertaintyNonempty)
    (f : Fin T → Fin n_u → ℝ) (F : Fin T → Fin T → Matrix (Fin n_u) (Fin n_y) ℝ) :
    let Q := qParamGain T sys.A sys.B sys.C (assembleGainMatrix F)
    let r := qParamOffset T sys.A sys.B sys.C (assembleGainMatrix F) (stackVec f)
    (∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
      x₀ ∈ sys.setX₀ → (∀ t, w t ∈ sys.setW) → (∀ t, v t ∈ sys.setV) →
        ∀ t : Fin (T + 1), prohibitedOutput sys f F x₀ w v t ∈ sys.setZ) ↔
    ∃ Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ,
      SatisfiesSafetyDual sys Q r Λ := by
  intro Q r
  have hne_eta := uncertaintyPolyhedron_nonempty sys T hne
  have hsub_iff :
      (∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
        x₀ ∈ sys.setX₀ → (∀ t, w t ∈ sys.setW) → (∀ t, v t ∈ sys.setV) →
          ∀ t : Fin (T + 1), prohibitedOutput sys f F x₀ w v t ∈ sys.setZ) ↔
      matrixPolyhedron (uncertaintyMatrix sys T) (uncertaintyRhs sys T) ⊆
        matrixPolyhedron (blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat * PzAll sys Q)
          (stackRepeat (Fin (T + 1)) sys.safetyRhs -
            blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat *ᵥ zTilde sys r) := by
    constructor
    · intro hsafe η hη
      rw [eq_stackUncertainty η] at hη ⊢
      obtain ⟨hw, hv, hx₀⟩ := (stackUncertainty_mem_iff sys _ _ _).mp hη
      have hz := hsafe _ _ _ hx₀ hw hv
      have hstack : stackVec (prohibitedOutput sys f F
          (fun i ↦ η (Sum.inr (Sum.inr i)))
          (fun t i ↦ η (Sum.inl (t, i)))
          (fun t i ↦ η (Sum.inr (Sum.inl (t, i))))) ∈
          matrixPolyhedron (blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat)
            (stackRepeat (Fin (T + 1)) sys.safetyRhs) :=
        stackVec_mem_matrixPolyhedron_iff.mpr hz
      rw [mem_matrixPolyhedron_iff, stackVec_prohibitedOutput_eq_PzAll, mulVec_add,
        mulVec_mulVec] at hstack
      intro p
      exact le_sub_iff_add_le.mpr (hstack p)
    · intro hsub x₀ w v hx₀ hw hv
      have hη : stackUncertainty w v x₀ ∈
          matrixPolyhedron (uncertaintyMatrix sys T) (uncertaintyRhs sys T) :=
        (stackUncertainty_mem_iff sys w v x₀).mpr ⟨hw, hv, hx₀⟩
      have hle := hsub hη
      rw [mem_matrixPolyhedron_iff] at hle
      have hstack : stackVec (prohibitedOutput sys f F x₀ w v) ∈
          matrixPolyhedron (blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat)
            (stackRepeat (Fin (T + 1)) sys.safetyRhs) := by
        rw [mem_matrixPolyhedron_iff, stackVec_prohibitedOutput_eq_PzAll, mulVec_add, mulVec_mulVec]
        intro p
        exact le_sub_iff_add_le.mp (hle p)
      exact stackVec_mem_matrixPolyhedron_iff.mp hstack
  rw [hsub_iff]
  exact matrixPolyhedron_subset_iff hne_eta _ _

/-- **Dual characterization of robust input admissibility**: assuming the uncertainty polyhedra
$\mathcal{X}_0, \mathcal{W}, \mathcal{V}$ are nonempty, the full-observation inputs
$\{u_t\}_{t=0}^{T-1}$ satisfy $u_t \in \mathcal{U}$ for all $t \in \mathrm{Fin}\,T$ and all
$x_0 \in \mathcal{X}_0$, $w_t \in \mathcal{W}$, $v_t \in \mathcal{V}$ if and only if there exists
an entrywise nonnegative matrix $\Gamma$ satisfying `SatisfiesInputDual sys Q r Γ`. -/
theorem bounded_inputs_iff_exists_gamma
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (hne : sys.UncertaintyNonempty)
    (f : Fin T → Fin n_u → ℝ) (F : Fin T → Fin T → Matrix (Fin n_u) (Fin n_y) ℝ) :
    let Q := qParamGain T sys.A sys.B sys.C (assembleGainMatrix F)
    let r := qParamOffset T sys.A sys.B sys.C (assembleGainMatrix F) (stackVec f)
    (∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
      x₀ ∈ sys.setX₀ → (∀ t, w t ∈ sys.setW) → (∀ t, v t ∈ sys.setV) →
        ∀ t : Fin T, prohibitedInput sys f F x₀ w v t ∈ sys.setU) ↔
    ∃ Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ,
      SatisfiesInputDual sys Q r Γ := by
  intro Q r
  have hne_eta := uncertaintyPolyhedron_nonempty sys T hne
  have hsub_iff :
      (∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
        x₀ ∈ sys.setX₀ → (∀ t, w t ∈ sys.setW) → (∀ t, v t ∈ sys.setV) →
          ∀ t : Fin T, prohibitedInput sys f F x₀ w v t ∈ sys.setU) ↔
      matrixPolyhedron (uncertaintyMatrix sys T) (uncertaintyRhs sys T) ⊆
        matrixPolyhedron (blockDiagRepeat (κ := Fin T) sys.inputMat * PuAll sys Q)
          (stackRepeat (Fin T) sys.inputRhs -
            blockDiagRepeat (κ := Fin T) sys.inputMat *ᵥ uTilde r) := by
    constructor
    · intro hsafe η hη
      rw [eq_stackUncertainty η] at hη ⊢
      obtain ⟨hw, hv, hx₀⟩ := (stackUncertainty_mem_iff sys _ _ _).mp hη
      have hu := hsafe _ _ _ hx₀ hw hv
      have hstack : stackVec (prohibitedInput sys f F
          (fun i ↦ η (Sum.inr (Sum.inr i)))
          (fun t i ↦ η (Sum.inl (t, i)))
          (fun t i ↦ η (Sum.inr (Sum.inl (t, i))))) ∈
          matrixPolyhedron (blockDiagRepeat (κ := Fin T) sys.inputMat)
            (stackRepeat (Fin T) sys.inputRhs) :=
        stackVec_mem_matrixPolyhedron_iff.mpr hu
      rw [mem_matrixPolyhedron_iff, stackVec_prohibitedInput_eq_PuAll, mulVec_add,
        mulVec_mulVec] at hstack
      intro p
      exact le_sub_iff_add_le.mpr (hstack p)
    · intro hsub x₀ w v hx₀ hw hv
      have hη : stackUncertainty w v x₀ ∈
          matrixPolyhedron (uncertaintyMatrix sys T) (uncertaintyRhs sys T) :=
        (stackUncertainty_mem_iff sys w v x₀).mpr ⟨hw, hv, hx₀⟩
      have hle := hsub hη
      rw [mem_matrixPolyhedron_iff] at hle
      have hstack : stackVec (prohibitedInput sys f F x₀ w v) ∈
          matrixPolyhedron (blockDiagRepeat (κ := Fin T) sys.inputMat)
            (stackRepeat (Fin T) sys.inputRhs) := by
        rw [mem_matrixPolyhedron_iff, stackVec_prohibitedInput_eq_PuAll, mulVec_add, mulVec_mulVec]
        intro p
        exact le_sub_iff_add_le.mp (hle p)
      exact stackVec_mem_matrixPolyhedron_iff.mp hstack
  rw [hsub_iff]
  exact matrixPolyhedron_subset_iff hne_eta _ _

end RobustnessConstraints

/-! ### Missing measurements and controls in Q-coordinates -/

section BinaryCompatibility

variable {n_x n_u n_y n_z m_X m_W m_V m_U m_Z : ℕ}

/-- Measurement compatibility constraint in Q-coordinates:
$\sigma^m_\tau = 0 \Rightarrow Q_{:, \mathcal{J}_\tau} = 0$. -/
def MeasCompatibilityQ {T : ℕ} (σ_m : Fin T → ℝ)
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) : Prop :=
  ∀ τ : Fin T, σ_m τ = 0 → ∀ (t : Fin T) (i : Fin n_u) (j : Fin n_y), Q (t, i) (τ, j) = 0

/-- Definitional unfolding of `MeasCompatibilityQ`. -/
lemma measCompatibilityQ_def {T : ℕ} (σ_m : Fin T → ℝ)
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) :
    MeasCompatibilityQ σ_m Q =
      ∀ τ : Fin T, σ_m τ = 0 → ∀ (t : Fin T) (i : Fin n_u) (j : Fin n_y), Q (t, i) (τ, j) = 0 :=
  by rfl

@[simp, grind =]
lemma measCompatibilityQ_iff {T : ℕ} {σ_m : Fin T → ℝ}
    {Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ} :
    MeasCompatibilityQ σ_m Q ↔
      ∀ τ : Fin T, σ_m τ = 0 → ∀ (t : Fin T) (i : Fin n_u) (j : Fin n_y), Q (t, i) (τ, j) = 0 :=
  Iff.rfl

/-- Control compatibility constraint in `(Q, r)`-coordinates:
for every $t \in \mathrm{Fin}\,T$ with $\sigma^c_t = 0$, $Q_{\mathcal{I}_t, :} =
Q_{\mathcal{I}_{t-1}, :}$ and $r_{\mathcal{I}_t} = r_{\mathcal{I}_{t-1}}$, with
$Q_{\mathcal{I}_{-1}, :} = 0$ and $r_{\mathcal{I}_{-1}} = 0$. -/
def CtrlCompatibilityQ {T : ℕ} (σ_c : Fin T → ℝ)
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ) : Prop :=
  ∀ t : Fin T, σ_c t = 0 →
    if 0 < t.val then
      let tPrev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      (∀ (i : Fin n_u) (q : Fin T × Fin n_y), Q (t, i) q = Q (tPrev, i) q) ∧
      (∀ i : Fin n_u, r (t, i) = r (tPrev, i))
    else
      (∀ (i : Fin n_u) (q : Fin T × Fin n_y), Q (t, i) q = 0) ∧
      (∀ i : Fin n_u, r (t, i) = 0)

/-- Definitional unfolding of `CtrlCompatibilityQ`. -/
lemma ctrlCompatibilityQ_def {T : ℕ} (σ_c : Fin T → ℝ)
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ) :
    CtrlCompatibilityQ σ_c Q r =
      ∀ t : Fin T, σ_c t = 0 →
        if 0 < t.val then
          let tPrev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
          (∀ (i : Fin n_u) (q : Fin T × Fin n_y), Q (t, i) q = Q (tPrev, i) q) ∧
          (∀ i : Fin n_u, r (t, i) = r (tPrev, i))
        else
          (∀ (i : Fin n_u) (q : Fin T × Fin n_y), Q (t, i) q = 0) ∧
          (∀ i : Fin n_u, r (t, i) = 0) :=
  by rfl

@[simp, grind =]
lemma ctrlCompatibilityQ_iff {T : ℕ} {σ_c : Fin T → ℝ}
    {Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ} {r : Fin T × Fin n_u → ℝ} :
    CtrlCompatibilityQ σ_c Q r ↔
      ∀ t : Fin T, σ_c t = 0 →
        if 0 < t.val then
          let tPrev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
          (∀ (i : Fin n_u) (q : Fin T × Fin n_y), Q (t, i) q = Q (tPrev, i) q) ∧
          (∀ i : Fin n_u, r (t, i) = r (tPrev, i))
        else
          (∀ (i : Fin n_u) (q : Fin T × Fin n_y), Q (t, i) q = 0) ∧
          (∀ i : Fin n_u, r (t, i) = 0) :=
  Iff.rfl

/-- **Linear measurement-compatibility equivalence in Q-coordinates**: for any real-valued schedule
$\sigma^m : \mathrm{Fin}\,T \to \mathbb{R}$ and gain family $\{F_{(t, \tau)}\}$,
`MeasCompatibilityF σ_m F` holds if and only if `MeasCompatibilityQ σ_m Q` holds for
$Q = F (I - \bar{C} S F)^{-1}$. -/
theorem measCompatibilityF_iff_measCompatibilityQ
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (σ_m : Fin T → ℝ) (F : Fin T → Fin T → Matrix (Fin n_u) (Fin n_y) ℝ) :
    MeasCompatibilityF σ_m F ↔
      MeasCompatibilityQ σ_m (qParamGain T sys.A sys.B sys.C (assembleGainMatrix F)) := by
  set Fm := assembleGainMatrix F
  set Q := qParamGain T sys.A sys.B sys.C Fm
  have hF : Fm.IsBlockLowerTriangular := isBlockLowerTriangular_assembleGainMatrix F
  have hF_col : ∀ τ : Fin T,
      (∀ t : Fin T, τ ≤ t → F t τ = 0) ↔
        ∀ (t : Fin T) (i : Fin n_u) (j : Fin n_y), Fm (t, i) (τ, j) = 0 := by
    intro τ
    constructor
    · intro h t i j
      by_cases hle : τ ≤ t
      · simp [Fm, hle, h t hle]
      · simp [Fm, hle]
    · intro h t hle
      ext i j
      simpa [Fm, hle] using h t i j
  have hcol_equiv : ∀ τ : Fin T,
      (∀ (t : Fin T) (i : Fin n_u) (j : Fin n_y), Fm (t, i) (τ, j) = 0) ↔
        ∀ (t : Fin T) (i : Fin n_u) (j : Fin n_y), Q (t, i) (τ, j) = 0 := by
    intro τ
    set M := outputLiftMatrix T sys.C * inputToeplitzMatrix T sys.A sys.B
    have hFQ : Fm = (1 + Q * M)⁻¹ * Q := by
      have hinv := (qParamInvGain_qParamGain T sys.A sys.B sys.C hF).symm
      rwa [qParamInvGain_def] at hinv
    have hQF : Q = (1 - Fm * M)⁻¹ * Fm := qParamGain_eq_inv_mul T sys.A sys.B sys.C hF
    constructor
    · intro hFm t i j
      rw [hQF, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun ⟨s, k⟩ _ ↦ by rw [hFm s k j, mul_zero]
    · intro hQ0 t i j
      rw [hFQ, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun ⟨s, k⟩ _ ↦ by rw [hQ0 s k j, mul_zero]
  constructor
  · intro hmeas τ hτ0
    exact (hcol_equiv τ).mp ((hF_col τ).mp (hmeas τ hτ0))
  · intro hmeas τ hτ0
    exact (hF_col τ).mpr ((hcol_equiv τ).mpr (hmeas τ hτ0))

/-- **Linear control-compatibility equivalence in `(Q, r)`-coordinates**: for any real-valued
schedule $\sigma^c : \mathrm{Fin}\,T \to \mathbb{R}$, offsets $\{f_t\}$, and gains
$\{F_{(t, \tau)}\}$, `CtrlCompatibilityF σ_c f F` holds if and only if
`CtrlCompatibilityQ σ_c Q r` holds for $Q = F (I - \bar{C} S F)^{-1}$ and
$r = (I + Q \bar{C} S) f$. -/
theorem ctrlCompatibilityF_iff_ctrlCompatibilityQ
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T : ℕ}
    (σ_c : Fin T → ℝ) (f : Fin T → Fin n_u → ℝ)
    (F : Fin T → Fin T → Matrix (Fin n_u) (Fin n_y) ℝ) :
    CtrlCompatibilityF σ_c f F ↔
      CtrlCompatibilityQ σ_c
        (qParamGain T sys.A sys.B sys.C (assembleGainMatrix F))
        (qParamOffset T sys.A sys.B sys.C (assembleGainMatrix F) (stackVec f)) := by
  set Fm := assembleGainMatrix F
  set fm := stackVec f
  set M := outputLiftMatrix T sys.C * inputToeplitzMatrix T sys.A sys.B
  set Q := qParamGain T sys.A sys.B sys.C Fm
  set r := qParamOffset T sys.A sys.B sys.C Fm fm
  have hF : Fm.IsBlockLowerTriangular := isBlockLowerTriangular_assembleGainMatrix F
  have hdet : IsUnit (1 - M * Fm).det :=
    (isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_outputLift_mul_inputToeplitz_mul T sys.A sys.B sys.C hF)
  have hmul_inv : (1 - M * Fm)⁻¹ * (1 - M * Fm) = 1 := nonsing_inv_mul _ hdet
  have hQdef : Q = Fm * (1 - M * Fm)⁻¹ := qParamGain_def T sys.A sys.B sys.C Fm
  have hFmdef : Fm = Q * (1 - M * Fm) := by
    rw [hQdef, Matrix.mul_assoc, hmul_inv, Matrix.mul_one]
  have hrow_diff_iff : ∀ (t₁ t₂ : Fin T),
      (∀ (i : Fin n_u) (q : Fin T × Fin n_y), Fm (t₁, i) q = Fm (t₂, i) q) ↔
        ∀ (i : Fin n_u) (q : Fin T × Fin n_y), Q (t₁, i) q = Q (t₂, i) q := by
    intro t₁ t₂
    constructor
    · intro h i q
      rw [hQdef, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [h i k]
    · intro h i q
      rw [hFmdef, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [h i k]
  have hrow_zero_iff : ∀ (t : Fin T),
      (∀ (i : Fin n_u) (q : Fin T × Fin n_y), Fm (t, i) q = 0) ↔
        ∀ (i : Fin n_u) (q : Fin T × Fin n_y), Q (t, i) q = 0 := by
    intro t
    constructor
    · intro h i q
      rw [hQdef, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [h i k, zero_mul]
    · intro h i q
      rw [hFmdef, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [h i k, zero_mul]
  have hr_apply : ∀ (t : Fin T) (i : Fin n_u),
      r (t, i) = f t i + ∑ q : Fin T × Fin n_y, Q (t, i) q * (M *ᵥ fm) q := by
    intro t i
    have hrdef : r = fm + Q *ᵥ (M *ᵥ fm) := by
      rw [show r = (1 + Q * M) *ᵥ fm from qParamOffset_def T sys.A sys.B sys.C Fm fm,
        add_mulVec, one_mulVec, mulVec_mulVec]
    rw [hrdef, Pi.add_apply]
    rfl
  constructor
  · intro hctrl t ht0
    have hct := hctrl t ht0
    by_cases hpos : 0 < t.val
    · simp only [hpos, ↓reduceIte] at hct ⊢
      rcases hct with ⟨hft, hFlt, hFtt⟩
      let tPrev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      have hFrow : ∀ (i : Fin n_u) (q : Fin T × Fin n_y), Fm (t, i) q = Fm (tPrev, i) q := by
        intro i ⟨τ, j⟩
        by_cases hτlt : τ < t
        · have hτle_prev : τ ≤ tPrev := by
            have h1 : τ.val < t.val := Fin.lt_def.mp hτlt
            exact Fin.le_def.mpr (by dsimp [tPrev]; omega)
          have hτle_t : τ ≤ t := le_of_lt hτlt
          simp only [Fm, assembleGainMatrix_apply, hτle_t, hτle_prev, ↓reduceIte]
          rw [hFlt τ hτlt]
        · by_cases hτeq : τ = t
          · subst hτeq
            have hnot : ¬ τ ≤ tPrev := by
              intro hle
              have := Fin.le_def.mp hle
              dsimp [tPrev] at this
              omega
            simp [Fm, hnot, hFtt]
          · have hgt : t < τ := lt_of_le_of_ne (not_lt.mp hτlt) (Ne.symm hτeq)
            have hnot1 : ¬ τ ≤ t := not_le.mpr hgt
            have hnot2 : ¬ τ ≤ tPrev := by
              intro hle
              have := Fin.le_def.mp hle
              have := Fin.lt_def.mp hgt
              dsimp [tPrev] at *
              omega
            simp [Fm, hnot1, hnot2]
      have hQrow := (hrow_diff_iff t tPrev).mp hFrow
      refine ⟨hQrow, fun i ↦ ?_⟩
      rw [hr_apply t i, hr_apply tPrev i, congrFun hft i]
      congr 1
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hQrow i q]
    · simp only [hpos, ↓reduceIte] at hct ⊢
      rcases hct with ⟨hft, hFtt⟩
      have htv0 : t.val = 0 := Nat.eq_zero_of_not_pos hpos
      have hFrow : ∀ (i : Fin n_u) (q : Fin T × Fin n_y), Fm (t, i) q = 0 := by
        intro i ⟨τ, j⟩
        by_cases hτle : τ ≤ t
        · have hτeq : τ = t := Fin.ext (by have := Fin.le_def.mp hτle; omega)
          subst hτeq
          simp [Fm, hFtt]
        · simp [Fm, hτle]
      have hQrow := (hrow_zero_iff t).mp hFrow
      refine ⟨hQrow, fun i ↦ ?_⟩
      rw [hr_apply t i, congrFun hft i]
      simp [hQrow]
  · intro hctrl t ht0
    have hct := hctrl t ht0
    by_cases hpos : 0 < t.val
    · simp only [hpos, ↓reduceIte] at hct ⊢
      rcases hct with ⟨hQrow, hrrow⟩
      let tPrev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      have hFrow := (hrow_diff_iff t tPrev).mpr hQrow
      refine ⟨?_, ?_, ?_⟩
      · ext i
        have hri := hrrow i
        rw [hr_apply t i, hr_apply tPrev i] at hri
        have hsum_eq :
            (∑ q : Fin T × Fin n_y, Q (t, i) q * (M *ᵥ fm) q) =
              ∑ q : Fin T × Fin n_y, Q (tPrev, i) q * (M *ᵥ fm) q :=
          Finset.sum_congr rfl fun q _ ↦ by rw [hQrow i q]
        rw [hsum_eq] at hri
        exact add_right_cancel hri
      · intro τ hτlt
        ext i j
        have hτle_prev : τ ≤ tPrev := by
          have := Fin.lt_def.mp hτlt
          exact Fin.le_def.mpr (by dsimp [tPrev]; omega)
        have hτle_t : τ ≤ t := le_of_lt hτlt
        simpa [Fm, hτle_t, hτle_prev] using hFrow i (τ, j)
      · ext i j
        have hnot : ¬ t ≤ tPrev := by
          intro hle
          have := Fin.le_def.mp hle
          dsimp [tPrev] at this
          omega
        simpa [Fm, hnot] using hFrow i (t, j)
    · simp only [hpos, ↓reduceIte] at hct ⊢
      rcases hct with ⟨hQrow, hrrow⟩
      have hFrow := (hrow_zero_iff t).mpr hQrow
      refine ⟨?_, ?_⟩
      · ext i
        have hri := hrrow i
        rw [hr_apply t i] at hri
        simpa [hQrow] using hri
      · ext i j
        simpa [Fm] using hFrow i (t, j)

end BinaryCompatibility

/-! ### Main MILP equivalence and Big-M formulation -/

section MainTheorem

variable {n_x n_u n_y n_z m_X m_W m_V m_U m_Z : ℕ}

/-- A tuple `(σ_m, σ_c, Q, r, Λ, Γ)` is a feasible solution to the mixed-integer linear program in
Q-coordinates. -/
@[expose] def IsMilpSolution
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T N_m N_c : ℕ)
    (σ_m σ_c : Fin T → ℝ)
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
    (Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ)
    (Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ) : Prop :=
  IsBinarySchedule σ_m ∧ IsBinarySchedule σ_c ∧ SatisfiesBudget N_m N_c σ_m σ_c ∧
  Q.IsBlockLowerTriangular ∧
  SatisfiesSafetyDual sys Q r Λ ∧
  SatisfiesInputDual sys Q r Γ ∧
  MeasCompatibilityQ σ_m Q ∧
  CtrlCompatibilityQ σ_c Q r

/-- Definitional unfolding of `IsMilpSolution`. -/
lemma isMilpSolution_def
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T N_m N_c : ℕ)
    (σ_m σ_c : Fin T → ℝ)
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
    (Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ)
    (Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ) :
    IsMilpSolution sys T N_m N_c σ_m σ_c Q r Λ Γ =
      (IsBinarySchedule σ_m ∧ IsBinarySchedule σ_c ∧ SatisfiesBudget N_m N_c σ_m σ_c ∧
      Q.IsBlockLowerTriangular ∧
      SatisfiesSafetyDual sys Q r Λ ∧
      SatisfiesInputDual sys Q r Γ ∧
      MeasCompatibilityQ σ_m Q ∧
      CtrlCompatibilityQ σ_c Q r) :=
  by rfl

@[simp, grind =]
lemma isMilpSolution_iff
    {sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z} {T N_m N_c : ℕ}
    {σ_m σ_c : Fin T → ℝ}
    {Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ} {r : Fin T × Fin n_u → ℝ}
    {Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ}
    {Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ} :
    IsMilpSolution sys T N_m N_c σ_m σ_c Q r Λ Γ ↔
      IsBinarySchedule σ_m ∧ IsBinarySchedule σ_c ∧ SatisfiesBudget N_m N_c σ_m σ_c ∧
      Q.IsBlockLowerTriangular ∧
      SatisfiesSafetyDual sys Q r Λ ∧
      SatisfiesInputDual sys Q r Γ ∧
      MeasCompatibilityQ σ_m Q ∧
      CtrlCompatibilityQ σ_c Q r :=
  Iff.rfl

/-- Feasibility of the Q-parameterized mixed-integer linear program on horizon `T` with budgets
`(N_m, N_c)`. -/
@[expose] def MilpFeasible
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T N_m N_c : ℕ) : Prop :=
  ∃ (σ_m σ_c : Fin T → ℝ)
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
    (Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ)
    (Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ),
      IsMilpSolution sys T N_m N_c σ_m σ_c Q r Λ Γ

/-- Definitional unfolding of `MilpFeasible`. -/
lemma milpFeasible_def
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T N_m N_c : ℕ) :
    MilpFeasible sys T N_m N_c =
      ∃ (σ_m σ_c : Fin T → ℝ)
        (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
        (Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ)
        (Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ),
          IsMilpSolution sys T N_m N_c σ_m σ_c Q r Λ Γ :=
  by rfl

lemma milpFeasible_iff
    {sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z} {T N_m N_c : ℕ} :
    MilpFeasible sys T N_m N_c ↔
      ∃ (σ_m σ_c : Fin T → ℝ)
        (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
        (Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ)
        (Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ),
          IsMilpSolution sys T N_m N_c σ_m σ_c Q r Λ Γ :=
  Iff.rfl

/-- **Schedule-preserving MILP correspondence**: assuming the uncertainty polyhedra
$\mathcal{X}_0, \mathcal{W}, \mathcal{V}$ are nonempty, a fixed schedule pair $(\sigma^m,
\sigma^c)$ admits a robust safety controller `(f, F)` (`IsSafetySolution`) if and only if it
admits a Q-parameterized MILP solution `(Q, r, Λ, Γ)` (`IsMilpSolution`). -/
theorem safetyProblem_milp_correspondence
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T N_m N_c : ℕ}
    (hne : sys.UncertaintyNonempty) (σ_m σ_c : Fin T → ℝ) :
    (∃ (f : Fin T → Fin n_u → ℝ) (F : Fin T → Fin T → Matrix (Fin n_u) (Fin n_y) ℝ),
        IsSafetySolution sys T N_m N_c σ_m σ_c f F) ↔
    ∃ (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ)
      (Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ)
      (Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ),
        IsMilpSolution sys T N_m N_c σ_m σ_c Q r Λ Γ := by
  constructor
  · rintro ⟨f, F, hσm, hσc, hbud, hsafe⟩
    let f' := canonicalOffset σ_c f
    let F' := canonicalGain σ_m σ_c F
    have hmeasF : MeasCompatibilityF σ_m F' := measCompatibilityF_canonicalGain F
    have hctrlF : CtrlCompatibilityF σ_c f' F' := ctrlCompatibilityF_canonical f F
    let Q := qParamGain T sys.A sys.B sys.C (assembleGainMatrix F')
    let r := qParamOffset T sys.A sys.B sys.C (assembleGainMatrix F') (stackVec f')
    have hQtri : Q.IsBlockLowerTriangular :=
      isBlockLowerTriangular_qParamGain T sys.A sys.B sys.C
        (isBlockLowerTriangular_assembleGainMatrix F')
    have hproh_safe :
        ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
          x₀ ∈ sys.setX₀ → (∀ t, w t ∈ sys.setW) → (∀ t, v t ∈ sys.setV) →
            (∀ t : Fin (T + 1), prohibitedOutput sys f' F' x₀ w v t ∈ sys.setZ) ∧
            (∀ t : Fin T, prohibitedInput sys f' F' x₀ w v t ∈ sys.setU) := by
      intro x₀ w v hx₀ hw hv
      have hcan := scheduled_trajectories_canonical_eq sys σ_m σ_c f F x₀ w v
      have hproh := prohibited_trajectories_eq sys hσm hσc hmeasF hctrlF x₀ w v
      have horig := hsafe x₀ w v hx₀ hw hv
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · rw [← hproh.2.2, hcan.2.2]
        exact horig.1 t
      · rw [← hproh.2.1, hcan.2.1]
        exact horig.2 t
    obtain ⟨Λ, hΛ⟩ := (safety_constraint_iff_exists_lambda sys hne f' F').mp
      fun x₀ w v hx₀ hw hv ↦ (hproh_safe x₀ w v hx₀ hw hv).1
    obtain ⟨Γ, hΓ⟩ := (bounded_inputs_iff_exists_gamma sys hne f' F').mp
      fun x₀ w v hx₀ hw hv ↦ (hproh_safe x₀ w v hx₀ hw hv).2
    have hmeasQ : MeasCompatibilityQ σ_m Q :=
      (measCompatibilityF_iff_measCompatibilityQ sys σ_m F').mp hmeasF
    have hctrlQ : CtrlCompatibilityQ σ_c Q r :=
      (ctrlCompatibilityF_iff_ctrlCompatibilityQ sys σ_c f' F').mp hctrlF
    exact ⟨Q, r, Λ, Γ, hσm, hσc, hbud, hQtri, hΛ, hΓ, hmeasQ, hctrlQ⟩
  · rintro ⟨Q, r, Λ, Γ, hσm, hσc, hbud, hQtri, hΛ, hΓ, hmeasQ, hctrlQ⟩
    let Fm := qParamInvGain T sys.A sys.B sys.C Q
    let fm := qParamInvOffset T sys.A sys.B sys.C Q r
    have hFtri : Fm.IsBlockLowerTriangular :=
      isBlockLowerTriangular_qParamInvGain T sys.A sys.B sys.C hQtri
    let F : Fin T → Fin T → Matrix (Fin n_u) (Fin n_y) ℝ := gainBlock Fm
    let f : Fin T → Fin n_u → ℝ := fun t i ↦ fm (t, i)
    have hF_assm : assembleGainMatrix F = Fm := assembleGainMatrix_gainBlock hFtri
    have hf_stack : stackVec f = fm := by ext ⟨t, i⟩; rfl
    have hQ_rec : qParamGain T sys.A sys.B sys.C (assembleGainMatrix F) = Q := by
      rw [hF_assm]
      exact qParamGain_qParamInvGain T sys.A sys.B sys.C hQtri
    have hr_rec : qParamOffset T sys.A sys.B sys.C (assembleGainMatrix F) (stackVec f) = r := by
      rw [hF_assm, hf_stack]
      exact qParamOffset_qParamInvOffset T sys.A sys.B sys.C hQtri r
    have hmeasF : MeasCompatibilityF σ_m F :=
      (measCompatibilityF_iff_measCompatibilityQ sys σ_m F).mpr (hQ_rec ▸ hmeasQ)
    have hctrlF : CtrlCompatibilityF σ_c f F :=
      (ctrlCompatibilityF_iff_ctrlCompatibilityQ sys σ_c f F).mpr
        (by rw [hQ_rec, hr_rec]; exact hctrlQ)
    have hsafeZ := (safety_constraint_iff_exists_lambda sys hne f F).mpr
      ⟨Λ, by rw [hQ_rec, hr_rec]; exact hΛ⟩
    have hsafeU := (bounded_inputs_iff_exists_gamma sys hne f F).mpr
      ⟨Γ, by rw [hQ_rec, hr_rec]; exact hΓ⟩
    refine ⟨f, F, hσm, hσc, hbud, fun x₀ w v hx₀ hw hv ↦ ?_⟩
    have hproh := prohibited_trajectories_eq sys hσm hσc hmeasF hctrlF x₀ w v
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hproh.2.2]
      exact hsafeZ x₀ w v hx₀ hw hv t
    · rw [hproh.2.1]
      exact hsafeU x₀ w v hx₀ hw hv t

/-- **Main MILP equivalence**: assuming the uncertainty polyhedra $\mathcal{X}_0, \mathcal{W},
\mathcal{V}$ are nonempty, the finite-horizon robust safety problem (`SafetyProblemFeasible`) is
feasible if and only if the Q-parameterized MILP (`MilpFeasible`) is feasible. -/
theorem safetyProblemFeasible_iff_milpFeasible
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T N_m N_c : ℕ}
    (hne : sys.UncertaintyNonempty) :
    SafetyProblemFeasible sys T N_m N_c ↔ MilpFeasible sys T N_m N_c := by
  constructor
  · rintro ⟨σ_m, σ_c, f, F, hsol⟩
    obtain ⟨Q, r, Λ, Γ, hmilp⟩ :=
      (safetyProblem_milp_correspondence sys hne σ_m σ_c).mp ⟨f, F, hsol⟩
    exact ⟨σ_m, σ_c, Q, r, Λ, Γ, hmilp⟩
  · rintro ⟨σ_m, σ_c, Q, r, Λ, Γ, hmilp⟩
    obtain ⟨f, F, hsol⟩ :=
      (safetyProblem_milp_correspondence sys hne σ_m σ_c).mpr ⟨Q, r, Λ, Γ, hmilp⟩
    exact ⟨σ_m, σ_c, f, F, hsol⟩

/-- **Explicit inverse-transformation witness**: any MILP feasible solution
`(σ_m, σ_c, Q, r, Λ, Γ)` transforms unconditionally via $F = (I + Q \bar{C} S)^{-1} Q$ and
$f = (I + Q \bar{C} S)^{-1} r$ into a feasible robust safety controller (`IsSafetySolution`) with
the exact same schedules `(σ_m, σ_c)`. -/
theorem isSafetySolution_of_isMilpSolution
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T N_m N_c : ℕ}
    {σ_m σ_c : Fin T → ℝ}
    {Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ} {r : Fin T × Fin n_u → ℝ}
    {Λ : Matrix (Fin (T + 1) × Fin m_Z) (UncertaintyRowIdx T m_W m_V m_X) ℝ}
    {Γ : Matrix (Fin T × Fin m_U) (UncertaintyRowIdx T m_W m_V m_X) ℝ}
    (hmilp : IsMilpSolution sys T N_m N_c σ_m σ_c Q r Λ Γ) :
    IsSafetySolution sys T N_m N_c σ_m σ_c
      (fun t i ↦ qParamInvOffset T sys.A sys.B sys.C Q r (t, i))
      (gainBlock (qParamInvGain T sys.A sys.B sys.C Q)) := by
  rcases hmilp with ⟨hσm, hσc, hbud, hQtri, hΛ, hΓ, hmeasQ, hctrlQ⟩
  let Fm := qParamInvGain T sys.A sys.B sys.C Q
  let fm := qParamInvOffset T sys.A sys.B sys.C Q r
  have hFtri : Fm.IsBlockLowerTriangular :=
    isBlockLowerTriangular_qParamInvGain T sys.A sys.B sys.C hQtri
  let F := gainBlock Fm
  let f : Fin T → Fin n_u → ℝ := fun t i ↦ fm (t, i)
  have hF_assm : assembleGainMatrix F = Fm := assembleGainMatrix_gainBlock hFtri
  have hf_stack : stackVec f = fm := by ext ⟨t, i⟩; rfl
  have hQ_rec : qParamGain T sys.A sys.B sys.C (assembleGainMatrix F) = Q := by
    rw [hF_assm]
    exact qParamGain_qParamInvGain T sys.A sys.B sys.C hQtri
  have hr_rec : qParamOffset T sys.A sys.B sys.C (assembleGainMatrix F) (stackVec f) = r := by
    rw [hF_assm, hf_stack]
    exact qParamOffset_qParamInvOffset T sys.A sys.B sys.C hQtri r
  have hmeasF : MeasCompatibilityF σ_m F :=
    (measCompatibilityF_iff_measCompatibilityQ sys σ_m F).mpr (hQ_rec ▸ hmeasQ)
  have hctrlF : CtrlCompatibilityF σ_c f F :=
    (ctrlCompatibilityF_iff_ctrlCompatibilityQ sys σ_c f F).mpr
      (by rw [hQ_rec, hr_rec]; exact hctrlQ)
  refine ⟨hσm, hσc, hbud, fun x₀ w v hx₀ hw hv ↦ ?_⟩
  have hproh := prohibited_trajectories_eq sys hσm hσc hmeasF hctrlF x₀ w v
  have hη : stackUncertainty w v x₀ ∈
      matrixPolyhedron (uncertaintyMatrix sys T) (uncertaintyRhs sys T) :=
    (stackUncertainty_mem_iff sys w v x₀).mpr ⟨hw, hv, hx₀⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hproh.2.2]
    have hweak := forall_mem_matrixPolyhedron_mulVec_add_le_of_exists_nonneg
      (G := uncertaintyMatrix sys T) (g := uncertaintyRhs sys T)
      (H := blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat * PzAll sys Q)
      (h := blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat *ᵥ zTilde sys r)
      (d := stackRepeat (Fin (T + 1)) sys.safetyRhs)
      ⟨Λ, hΛ.1, hΛ.2.1, fun p ↦ le_sub_iff_add_le.mp (hΛ.2.2 p)⟩
      (stackUncertainty w v x₀) hη
    have hstack : stackVec (prohibitedOutput sys f F x₀ w v) ∈
        matrixPolyhedron (blockDiagRepeat (κ := Fin (T + 1)) sys.safetyMat)
          (stackRepeat (Fin (T + 1)) sys.safetyRhs) := by
      rw [mem_matrixPolyhedron_iff, stackVec_prohibitedOutput_eq_PzAll, hQ_rec, hr_rec,
        mulVec_add, mulVec_mulVec]
      exact hweak
    exact stackVec_mem_matrixPolyhedron_iff.mp hstack t
  · rw [hproh.2.1]
    have hweak := forall_mem_matrixPolyhedron_mulVec_add_le_of_exists_nonneg
      (G := uncertaintyMatrix sys T) (g := uncertaintyRhs sys T)
      (H := blockDiagRepeat (κ := Fin T) sys.inputMat * PuAll sys Q)
      (h := blockDiagRepeat (κ := Fin T) sys.inputMat *ᵥ uTilde r)
      (d := stackRepeat (Fin T) sys.inputRhs)
      ⟨Γ, hΓ.1, hΓ.2.1, fun p ↦ le_sub_iff_add_le.mp (hΓ.2.2 p)⟩
      (stackUncertainty w v x₀) hη
    have hstack : stackVec (prohibitedInput sys f F x₀ w v) ∈
        matrixPolyhedron (blockDiagRepeat (κ := Fin T) sys.inputMat)
          (stackRepeat (Fin T) sys.inputRhs) := by
      rw [mem_matrixPolyhedron_iff, stackVec_prohibitedInput_eq_PuAll, hQ_rec, hr_rec,
        mulVec_add, mulVec_mulVec]
      exact hweak
    exact stackVec_mem_matrixPolyhedron_iff.mp hstack t

/-- **Big-$M$ mixed-integer linear reformulation of the indicator constraints**: for binary
schedules $\sigma^m, \sigma^c \in \{0, 1\}^T$, the indicator constraints
`MeasCompatibilityQ σ_m Q` and `CtrlCompatibilityQ σ_c Q r` hold if and only if there exists
$\bar{M} \ge 0$ satisfying the linear Big-$M$ box inequalities
$-\sigma^m_\tau \bar{M} \le Q_{(t,i),(\tau,j)} \le \sigma^m_\tau \bar{M}$ and
$-\sigma^c_t \bar{M} \le Q_{(t,i),q} - Q_{(t-1,i),q} \le \sigma^c_t \bar{M}$,
$-\sigma^c_t \bar{M} \le r_{(t,i)} - r_{(t-1,i)} \le \sigma^c_t \bar{M}$ (with index $-1$ equal to
$0$). -/
theorem indicator_constraints_iff_exists_bigM {T : ℕ}
    {σ_m σ_c : Fin T → ℝ} (hσm : IsBinarySchedule σ_m) (hσc : IsBinarySchedule σ_c)
    (Q : Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ) (r : Fin T × Fin n_u → ℝ) :
    (MeasCompatibilityQ σ_m Q ∧ CtrlCompatibilityQ σ_c Q r) ↔
      ∃ M : ℝ, 0 ≤ M ∧
        (∀ (τ t : Fin T) (i : Fin n_u) (j : Fin n_y),
          -(σ_m τ * M) ≤ Q (t, i) (τ, j) ∧ Q (t, i) (τ, j) ≤ σ_m τ * M) ∧
        (∀ t : Fin T,
          if 0 < t.val then
            let tPrev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
            (∀ (i : Fin n_u) (q : Fin T × Fin n_y),
              -(σ_c t * M) ≤ Q (t, i) q - Q (tPrev, i) q ∧
                Q (t, i) q - Q (tPrev, i) q ≤ σ_c t * M) ∧
            (∀ i : Fin n_u,
              -(σ_c t * M) ≤ r (t, i) - r (tPrev, i) ∧ r (t, i) - r (tPrev, i) ≤ σ_c t * M)
          else
            (∀ (i : Fin n_u) (q : Fin T × Fin n_y),
              -(σ_c t * M) ≤ Q (t, i) q ∧ Q (t, i) q ≤ σ_c t * M) ∧
            (∀ i : Fin n_u, -(σ_c t * M) ≤ r (t, i) ∧ r (t, i) ≤ σ_c t * M)) := by
  constructor
  · rintro ⟨hmeas, hctrl⟩
    let M : ℝ :=
      (2 * ∑ p : Fin T × Fin n_u, ∑ q : Fin T × Fin n_y, |Q p q|) +
      (2 * ∑ p : Fin T × Fin n_u, |r p|)
    have hM_nonneg : 0 ≤ M := by
      have h1 : 0 ≤ ∑ p : Fin T × Fin n_u, ∑ q : Fin T × Fin n_y, |Q p q| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 : 0 ≤ ∑ p : Fin T × Fin n_u, |r p| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [M]
      linarith
    have hQle : ∀ p q, |Q p q| ≤ ∑ p' : Fin T × Fin n_u, ∑ q' : Fin T × Fin n_y, |Q p' q'| := by
      intro p q
      have h1 : |Q p q| ≤ ∑ q' : Fin T × Fin n_y, |Q p q'| :=
        Finset.single_le_sum (f := fun q' ↦ |Q p q'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
      have h2 : ∑ q' : Fin T × Fin n_y, |Q p q'| ≤
          ∑ p' : Fin T × Fin n_u, ∑ q' : Fin T × Fin n_y, |Q p' q'| :=
        Finset.single_le_sum (f := fun p' ↦ ∑ q' : Fin T × Fin n_y, |Q p' q'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
      exact le_trans h1 h2
    have hrle : ∀ p, |r p| ≤ ∑ p' : Fin T × Fin n_u, |r p'| := fun p ↦
      Finset.single_le_sum (f := fun p' ↦ |r p'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
    have h1_nonneg : 0 ≤ ∑ p : Fin T × Fin n_u, ∑ q : Fin T × Fin n_y, |Q p q| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2_nonneg : 0 ≤ ∑ p : Fin T × Fin n_u, |r p| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨M, hM_nonneg, ?_, ?_⟩
    · intro τ t i j
      rcases hσm τ with h0 | h1
      · simp [h0, hmeas τ h0 t i j]
      · rw [h1, one_mul]
        have habs : |Q (t, i) (τ, j)| ≤ M := by
          have := hQle (t, i) (τ, j)
          dsimp only [M]; linarith
        exact ⟨le_trans (neg_le_neg habs) (neg_abs_le _), le_trans (le_abs_self _) habs⟩
    · intro t
      by_cases hpos : 0 < t.val
      · simp only [hpos, ↓reduceIte]
        let tPrev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
        rcases hσc t with h0 | h1
        · have hct := hctrl t h0
          simp only [hpos, ↓reduceIte] at hct
          refine ⟨fun i q ↦ ?_, fun i ↦ ?_⟩
          · simp [h0, hct.1 i q]
          · simp [h0, hct.2 i]
        · rw [h1, one_mul]
          refine ⟨fun i q ↦ ?_, fun i ↦ ?_⟩
          · have htri : |Q (t, i) q - Q (tPrev, i) q| ≤ M := by
              have hle1 := hQle (t, i) q
              have hle2 := hQle (tPrev, i) q
              have habs := abs_sub (Q (t, i) q) (Q (tPrev, i) q)
              dsimp only [M]; linarith
            exact ⟨le_trans (neg_le_neg htri) (neg_abs_le _), le_trans (le_abs_self _) htri⟩
          · have htri : |r (t, i) - r (tPrev, i)| ≤ M := by
              have hle1 := hrle (t, i)
              have hle2 := hrle (tPrev, i)
              have habs := abs_sub (r (t, i)) (r (tPrev, i))
              dsimp only [M]; linarith
            exact ⟨le_trans (neg_le_neg htri) (neg_abs_le _), le_trans (le_abs_self _) htri⟩
      · simp only [hpos, ↓reduceIte]
        rcases hσc t with h0 | h1
        · have hct := hctrl t h0
          simp only [hpos, ↓reduceIte] at hct
          refine ⟨fun i q ↦ ?_, fun i ↦ ?_⟩
          · simp [h0, hct.1 i q]
          · simp [h0, hct.2 i]
        · rw [h1, one_mul]
          refine ⟨fun i q ↦ ?_, fun i ↦ ?_⟩
          · have habs : |Q (t, i) q| ≤ M := by
              have := hQle (t, i) q; dsimp only [M]; linarith
            exact ⟨le_trans (neg_le_neg habs) (neg_abs_le _), le_trans (le_abs_self _) habs⟩
          · have habs : |r (t, i)| ≤ M := by
              have := hrle (t, i); dsimp only [M]; linarith
            exact ⟨le_trans (neg_le_neg habs) (neg_abs_le _), le_trans (le_abs_self _) habs⟩
  · rintro ⟨M, _, hMmeas, hMctrl⟩
    refine ⟨?_, ?_⟩
    · intro τ hτ0 t i j
      exact eq_zero_of_binary_abs_le (hMmeas τ t i j).1 (hMmeas τ t i j).2 hτ0
    · intro t ht0
      have hct := hMctrl t
      by_cases hpos : 0 < t.val
      · simp only [hpos, ↓reduceIte] at hct ⊢
        refine ⟨fun i q ↦ sub_eq_zero.mp ?_, fun i ↦ sub_eq_zero.mp ?_⟩
        · exact eq_zero_of_binary_abs_le (hct.1 i q).1 (hct.1 i q).2 ht0
        · exact eq_zero_of_binary_abs_le (hct.2 i).1 (hct.2 i).2 ht0
      · simp only [hpos, ↓reduceIte] at hct ⊢
        refine ⟨fun i q ↦ ?_, fun i ↦ ?_⟩
        · exact eq_zero_of_binary_abs_le (hct.1 i q).1 (hct.1 i q).2 ht0
        · exact eq_zero_of_binary_abs_le (hct.2 i).1 (hct.2 i).2 ht0

end MainTheorem

end Papers.arxiv_2109_10666
