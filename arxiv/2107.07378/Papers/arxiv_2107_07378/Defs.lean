module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Funcke, Tobias Hartung, Karl Jansen,
   Stefan Kühn, Manuel Schneider, Paolo Stornati, "Best-approximation error for parametric
   quantum circuits", arXiv:2107.07378, https://arxiv.org/abs/2107.07378, DOI:
   https://doi.org/10.1109/ICWS53863.2021.00096. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Euclidean.Space

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Core Definitions for Best-Approximation Error of Parametric Quantum Circuits

Core carriers and basic API for the Lean 4 formalization of Lena Funcke, Tobias Hartung,
Karl Jansen, Stefan Kühn, Manuel Schneider, and Paolo Stornati, *"Best-approximation error for
parametric quantum circuits"* (`arXiv:2107.07378`), from `main.tex`.

## Main definitions

- `zeroState`, `ket0`, `ket1`: computational-basis reference states on `Cslib.Quantum.Qubits`.
- `pauliY`, `rotGateMat`, `rotGate`, `rotX`, `rotY`, `rotZ`: Pauli-$Y$ matrix, general matrix
  rotation gate $R_G(\theta) = \exp(-i \frac{\theta}{2} G)$, and single-qubit rotation gates
  $R_X, R_Y, R_Z$.
- `stateToReal`, `deaGramMatrix`: real coordinate embedding $C_\mathbb{R}(\theta)$ via
  `TauCeti.complexToRealEuclidean` and real Gram matrix $S_{k+1}$ from Section 2 (Eq. (1)).
- `OrthodromicSphere`: unit sphere in a real inner product space equipped with the orthodromic
  (great-circle) metric $d(x, y) = \arccos\langle x, y\rangle$ (Section 4).
- `blochVector`, `blochCoord`, `blochSpherePoint`: Bloch sphere mapping from Section 5 (Eq. (17)).
- `completeEllipticE`: complete elliptic integral of the second kind $E(m)$ from Section 12
  (Eq. (60)).
-/

public section

namespace Papers.arxiv_2107_07378

open scoped ComplexConjugate Matrix RealInnerProductSpace
open Cslib.Quantum Matrix

/-! ### Computational-basis reference states and Pauli matrices -/

/-- The all-zero computational basis state `|0⟩^{⊗ Q}` on `Q` qubits. -/
noncomputable def zeroState (Q : ℕ) : Qubits Q :=
  ket (fun _ : Fin Q ↦ false)

/-- Single-qubit computational basis state `|0⟩`. -/
noncomputable def ket0 : Qubits 1 :=
  ket (fun _ : Fin 1 ↦ false)

/-- Single-qubit computational basis state `|1⟩`. -/
noncomputable def ket1 : Qubits 1 :=
  ket (fun _ : Fin 1 ↦ true)

@[simp]
theorem norm_zeroState (Q : ℕ) : ‖zeroState Q‖ = 1 :=
  norm_ket _

@[simp]
theorem zeroState_ofLp (Q : ℕ) (x : Fin Q → Bool) :
    (zeroState Q).ofLp x = if x = fun _ : Fin Q ↦ false then 1 else 0 := by
  simp [zeroState, ket_apply]

theorem zeroState_one_eq_ket0 : zeroState 1 = ket0 := by
  rfl

@[simp]
theorem norm_ket0 : ‖ket0‖ = 1 :=
  norm_ket _

@[simp]
theorem norm_ket1 : ‖ket1‖ = 1 :=
  norm_ket _

@[simp]
theorem ket0_ofLp (b : Fin 1 → Bool) :
    ket0.ofLp b = if b 0 = false then 1 else 0 := by
  have h : (b = fun _ : Fin 1 ↦ false) ↔ b 0 = false := by
    constructor
    · intro hb; simp [hb]
    · intro hb; ext i; fin_cases i; exact hb
  simp [ket0, ket_apply, h]

@[simp]
theorem ket1_ofLp (b : Fin 1 → Bool) :
    ket1.ofLp b = if b 0 = true then 1 else 0 := by
  have h : (b = fun _ : Fin 1 ↦ true) ↔ b 0 = true := by
    constructor
    · intro hb; simp [hb]
    · intro hb; ext i; fin_cases i; exact hb
  simp [ket1, ket_apply, h]

/-- The Pauli matrix `Y = [[0, -i], [i, 0]]` on `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

@[simp]
theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rfl

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- `pauliY` is involutive (`Y^2 = I`). -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `pauliY` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliY * pauliYᴴ = 1
  rw [pauliY_isHermitian.eq, pauliY_mul_self]

@[simp]
theorem pauliY_mulVec (v : Bool → ℂ) (b : Bool) :
    (pauliY *ᵥ v) b = (if b then Complex.I else -Complex.I) * v (!b) := by
  cases b <;> simp [mulVec, dotProduct]

/-- Lift a single-qubit `Bool`-indexed matrix to a `(Fin 1 → Bool)`-indexed matrix. -/
noncomputable def liftOneQubitMatrix (A : Matrix Bool Bool ℂ) :
    Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  A.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)

@[simp]
theorem liftOneQubitMatrix_apply (A : Matrix Bool Bool ℂ) (y x : Fin 1 → Bool) :
    liftOneQubitMatrix A y x = A (y 0) (x 0) := by
  rfl

theorem liftOneQubitMatrix_mul (A B : Matrix Bool Bool ℂ) :
    liftOneQubitMatrix (A * B) = liftOneQubitMatrix A * liftOneQubitMatrix B := by
  ext y x
  simp only [liftOneQubitMatrix_apply, Matrix.mul_apply]
  exact ((Equiv.funUnique (Fin 1) Bool).sum_comp fun b : Bool ↦ A (y 0) b * B b (x 0)).symm

theorem liftOneQubitMatrix_one :
    liftOneQubitMatrix 1 = (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  have h : (y 0 = x 0) ↔ y = x := by
    constructor
    · intro h0; ext i; fin_cases i; exact h0
    · intro h; rw [h]
  simp [liftOneQubitMatrix, Matrix.one_apply, h]

theorem liftOneQubitMatrix_isHermitian {A : Matrix Bool Bool ℂ} (hA : A.IsHermitian) :
    (liftOneQubitMatrix A).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, liftOneQubitMatrix_apply]
  exact congr_fun (congr_fun hA (y 0)) (x 0)

theorem liftOneQubitMatrix_mul_self {A : Matrix Bool Bool ℂ} (hA : A * A = 1) :
    liftOneQubitMatrix A * liftOneQubitMatrix A = 1 := by
  rw [← liftOneQubitMatrix_mul, hA, liftOneQubitMatrix_one]

/-- Single-qubit Pauli-`X` matrix on `Fin 1 → Bool`. -/
noncomputable def pauliX₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  liftOneQubitMatrix pauliX

/-- Single-qubit Pauli-`Y` matrix on `Fin 1 → Bool`. -/
noncomputable def pauliY₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  liftOneQubitMatrix pauliY

/-- Single-qubit Pauli-`Z` matrix on `Fin 1 → Bool`. -/
noncomputable def pauliZ₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  liftOneQubitMatrix pauliZ

theorem pauliX₁_isHermitian : pauliX₁.IsHermitian :=
  liftOneQubitMatrix_isHermitian pauliX_isHermitian

theorem pauliY₁_isHermitian : pauliY₁.IsHermitian :=
  liftOneQubitMatrix_isHermitian pauliY_isHermitian

theorem pauliZ₁_isHermitian : pauliZ₁.IsHermitian :=
  liftOneQubitMatrix_isHermitian pauliZ_isHermitian

theorem pauliX₁_mul_self : pauliX₁ * pauliX₁ = 1 :=
  liftOneQubitMatrix_mul_self pauliX_mul_self

theorem pauliY₁_mul_self : pauliY₁ * pauliY₁ = 1 :=
  liftOneQubitMatrix_mul_self pauliY_mul_self

theorem pauliZ₁_mul_self : pauliZ₁ * pauliZ₁ = 1 :=
  liftOneQubitMatrix_mul_self pauliZ_mul_self

@[simp]
theorem pauliX₁_apply (y x : Fin 1 → Bool) : pauliX₁ y x = pauliX (y 0) (x 0) := by
  rfl

@[simp]
theorem pauliY₁_apply (y x : Fin 1 → Bool) : pauliY₁ y x = pauliY (y 0) (x 0) := by
  rfl

@[simp]
theorem pauliZ₁_apply (y x : Fin 1 → Bool) : pauliZ₁ y x = pauliZ (y 0) (x 0) := by
  rfl

/-! ### General rotation gates `R_G(θ) = exp(-i (θ/2) G)` -/

section RotationGates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous linear map on `EuclideanSpace ℂ ι` induced by a complex matrix `M`. -/
noncomputable def matToCLM (M : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

@[simp]
theorem matToCLM_apply_ofLp (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (matToCLM M ψ).ofLp = M *ᵥ ψ.ofLp := by
  rfl

theorem matToCLM_eq_unitaryEquiv (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    matToCLM (U : Matrix ι ι ℂ) ψ = unitaryEquiv U ψ := by
  ext i
  rw [matToCLM_apply_ofLp, unitaryEquiv_apply]

private theorem matToCLM_one : matToCLM (1 : Matrix ι ι ℂ) = 1 := by
  ext ψ i
  simp [matToCLM_apply_ofLp]

private theorem matToCLM_mul (A B : Matrix ι ι ℂ) :
    matToCLM (A * B) = matToCLM A * matToCLM B := by
  ext ψ i
  change ((A * B) *ᵥ ψ.ofLp) i = (A *ᵥ (B *ᵥ ψ.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private theorem matToCLM_add (A B : Matrix ι ι ℂ) :
    matToCLM (A + B) = matToCLM A + matToCLM B := by
  ext ψ i
  change ((A + B) *ᵥ ψ.ofLp) i = (A *ᵥ ψ.ofLp) i + (B *ᵥ ψ.ofLp) i
  simp [Matrix.add_mulVec]

private theorem matToCLM_sub (A B : Matrix ι ι ℂ) :
    matToCLM (A - B) = matToCLM A - matToCLM B := by
  ext ψ i
  change ((A - B) *ᵥ ψ.ofLp) i = (A *ᵥ ψ.ofLp) i - (B *ᵥ ψ.ofLp) i
  simp [Matrix.sub_mulVec]

private theorem matToCLM_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    matToCLM (c • A) = c • matToCLM A := by
  ext ψ i
  change ((c • A) *ᵥ ψ.ofLp) i = c * (A *ᵥ ψ.ofLp) i
  simp [Matrix.smul_mulVec]

private theorem matToCLM_pow (A : Matrix ι ι ℂ) (n : ℕ) :
    matToCLM (A ^ n) = matToCLM A ^ n := by
  induction n with
  | zero => simp [matToCLM_one]
  | succ k ih => rw [pow_succ, pow_succ, matToCLM_mul, ih]

private theorem matToCLM_injective : Function.Injective (matToCLM (ι := ι)) := by
  intro A B h
  ext i j
  have hv := congrFun (congrArg WithLp.ofLp (congrArg (fun f ↦ f (ket j)) h)) i
  simpa [matToCLM_apply_ofLp, Matrix.mulVec, dotProduct, ket_apply] using hv

private theorem continuous_matToCLM : Continuous (matToCLM (ι := ι)) := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    { toFun := matToCLM
      map_add' := matToCLM_add
      map_smul' := matToCLM_smul }
  exact L.continuous_of_finiteDimensional

private theorem matToCLM_exp (A : Matrix ι ι ℂ) :
    matToCLM (NormedSpace.exp A) = NormedSpace.exp (matToCLM A) := by
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  let Linv : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →ₗ[ℚ] Matrix ι ι ℂ :=
    { toFun := fun T i j ↦ (T (ket j)).ofLp i
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun q T ↦ by
        ext i j
        change ((q • T) (ket j)).ofLp i = q • (T (ket j)).ofLp i
        rw [← Rat.cast_smul_eq_qsmul ℂ, ← Rat.cast_smul_eq_qsmul ℂ]
        rfl }
  have hLinv_cont : Continuous Linv := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (PiLp.continuous_apply 2 (fun _ ↦ ℂ) i).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) (ket j)).continuous
  have hLinv_left : ∀ M : Matrix ι ι ℂ, Linv (matToCLM M) = M := by
    intro M
    ext i j
    change (matToCLM M (ket j)).ofLp i = M i j
    simp [matToCLM_apply_ofLp, Matrix.mulVec, dotProduct, ket_apply]
  have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℚ)⁻¹ • matToCLM A ^ n)
      (∑' n : ℕ, (n.factorial : ℚ)⁻¹ • matToCLM A ^ n) := by
    have hs : Summable (fun n : ℕ ↦ (n.factorial : ℚ)⁻¹ • matToCLM A ^ n) := by
      refine (NormedSpace.expSeries_summable' (𝕂 := ℝ) (matToCLM A)).congr fun n ↦ ?_
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      simp
    exact hs.hasSum
  have h2 : HasSum (fun n : ℕ ↦ (n.factorial : ℚ)⁻¹ • A ^ n)
      (Linv (∑' n : ℕ, (n.factorial : ℚ)⁻¹ • matToCLM A ^ n)) := by
    have hm := h1.map Linv.toAddMonoidHom hLinv_cont
    refine hm.congr_fun fun n ↦ ?_
    symm
    change Linv ((n.factorial : ℚ)⁻¹ • matToCLM A ^ n) = (n.factorial : ℚ)⁻¹ • A ^ n
    rw [← matToCLM_pow, ← Rat.cast_smul_eq_qsmul ℂ, ← matToCLM_smul,
      Rat.cast_smul_eq_qsmul ℂ, hLinv_left]
  have htsum : ∑' n : ℕ, (n.factorial : ℚ)⁻¹ • A ^ n =
      Linv (∑' n : ℕ, (n.factorial : ℚ)⁻¹ • matToCLM A ^ n) := h2.tsum_eq
  dsimp only
  rw [htsum]
  have hright : ∀ T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι, matToCLM (Linv T) = T := by
    intro T
    ext ψ i
    change ((Linv T) *ᵥ ψ.ofLp) i = (T ψ).ofLp i
    conv_rhs => rw [← sum_smul_ket ψ]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  exact hright _

/-- Matrix representation of the parametric rotation gate
`R_G(θ) = exp(-i (θ / 2) G)` (Section 2, line 136). -/
noncomputable def rotGateMat (G : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • G)

@[simp]
theorem rotGateMat_zero (G : Matrix ι ι ℂ) : rotGateMat G 0 = 1 := by
  simp [rotGateMat]

theorem rotGateMat_add (G : Matrix ι ι ℂ) (θ₁ θ₂ : ℝ) :
    rotGateMat G (θ₁ + θ₂) = rotGateMat G θ₁ * rotGateMat G θ₂ := by
  unfold rotGateMat
  have harg :
      -(Complex.I * (((θ₁ + θ₂) / 2 : ℝ) : ℂ)) • G =
        -(Complex.I * ((θ₁ / 2 : ℝ) : ℂ)) • G + -(Complex.I * ((θ₂ / 2 : ℝ) : ℂ)) • G := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [harg]
  exact Matrix.exp_add_of_commute _ _ (Commute.smul_left (Commute.smul_right rfl _) _)

theorem rotGateMat_conjTranspose {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    (rotGateMat G θ)ᴴ = rotGateMat G (-θ) := by
  unfold rotGateMat
  rw [← Matrix.exp_conjTranspose]
  congr 1
  rw [Matrix.conjTranspose_smul, hG.eq]
  simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

/-- Every rotation gate generated by a Hermitian matrix `G` is unitary. -/
theorem rotGateMat_mem_unitaryGroup {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    rotGateMat G θ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rotGateMat G θ * (rotGateMat G θ)ᴴ = 1
  rw [rotGateMat_conjTranspose hG, ← rotGateMat_add, add_neg_cancel, rotGateMat_zero]

/-- Derivative of `θ ↦ matToCLM (R_G(θ))`:
`d/dθ R_G(θ) = (-i/2) G R_G(θ)` (Section 2, line 146). -/
theorem hasDerivAt_matToCLM_rotGateMat (G : Matrix ι ι ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ matToCLM (rotGateMat G t))
      ((-(Complex.I / 2)) • (matToCLM G * matToCLM (rotGateMat G θ))) θ := by
  let A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := (-(Complex.I / 2)) • matToCLM G
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A))
      (NormedSpace.exp (θ • A) * A) θ :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A θ
  have hfun : (fun t : ℝ ↦ matToCLM (rotGateMat G t)) =
      fun t : ℝ ↦ NormedSpace.exp (t • A) := by
    funext t
    rw [rotGateMat, matToCLM_exp, matToCLM_smul]
    congr 1
    change -(Complex.I * ((t / 2 : ℝ) : ℂ)) • matToCLM G =
      t • ((-(Complex.I / 2)) • matToCLM G)
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hcomm : NormedSpace.exp (θ • A) * A =
      (-(Complex.I / 2)) • (matToCLM G * matToCLM (rotGateMat G θ)) := by
    have hc : Commute (θ • A) A := Commute.smul_left rfl _
    rw [hc.exp_left.eq, ← congrFun hfun θ]
    simp only [A, smul_mul_assoc]
  rw [← hfun, hcomm] at hexp
  exact hexp

/-- Derivative of `θ ↦ R_G(θ) ψ` in `EuclideanSpace ℂ ι`:
`d/dθ (R_G(θ) ψ) = (-i/2) G R_G(θ) ψ` (Section 2, line 146). -/
theorem hasDerivAt_rotGateMat_apply (G : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ matToCLM (rotGateMat G t) ψ)
      ((-(Complex.I / 2)) • matToCLM G (matToCLM (rotGateMat G θ) ψ)) θ := by
  let R : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ]
      (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι) :=
    ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) ℝ ℝ
  have h1 : HasDerivAt (fun t : ℝ ↦ R (matToCLM (rotGateMat G t)))
      (R ((-(Complex.I / 2)) • (matToCLM G * matToCLM (rotGateMat G θ)))) θ :=
    R.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_matToCLM_rotGateMat G θ)
  have h2 := h1.clm_apply (hasDerivAt_const θ ψ)
  simpa [R] using h2

/-- Euler formula for an involutive generator (`G * G = 1`):
`R_G(θ) = cos(θ/2) • 1 - (i sin(θ/2)) • G`. -/
theorem rotGateMat_eq_cos_sub_I_sin {G : Matrix ι ι ℂ} (hG : G * G = 1) (θ : ℝ) :
    rotGateMat G θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix ι ι ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • G := by
  apply matToCLM_injective
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := matToCLM G
  have hT2 : T * T = 1 := by
    rw [← matToCLM_mul, hG, matToCLM_one]
  let E : ℝ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun t ↦
    (Real.cos (t / 2) : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) -
      (Complex.I * (Real.sin (t / 2) : ℂ)) • T
  let F : ℝ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun t ↦
    matToCLM (rotGateMat G (-t)) * E t
  have hderiv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hR : HasDerivAt (fun s : ℝ ↦ matToCLM (rotGateMat G (-s)))
        ((Complex.I / 2) • (T * matToCLM (rotGateMat G (-t)))) t := by
      let A' : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := (Complex.I / 2) • T
      have hexp' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A'))
          (NormedSpace.exp (t • A') * A') t :=
        hasDerivAt_exp_smul_const (𝕂 := ℝ) A' t
      have hfun' : (fun s : ℝ ↦ matToCLM (rotGateMat G (-s))) =
          fun s : ℝ ↦ NormedSpace.exp (s • A') := by
        funext s
        rw [rotGateMat, matToCLM_exp, matToCLM_smul]
        congr 1
        change -(Complex.I * (((-s) / 2 : ℝ) : ℂ)) • T = s • ((Complex.I / 2) • T)
        rw [← Complex.coe_smul, smul_smul]
        congr 1
        push_cast
        ring
      have hcomm' : NormedSpace.exp (t • A') * A' =
          (Complex.I / 2) • (T * matToCLM (rotGateMat G (-t))) := by
        have hc : Commute (t • A') A' := Commute.smul_left rfl _
        rw [hc.exp_left.eq, ← congrFun hfun' t]
        simp only [A', smul_mul_assoc]
      rw [← hfun', hcomm'] at hexp'
      exact hexp'
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hcosR : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-(Real.sin (t / 2)) * (1 / 2)) t :=
      hhalf.cos
    have hsinR : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
      hhalf.sin
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos (s / 2) : ℂ))
        ((-(Real.sin (t / 2)) * (1 / 2) : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hcosR
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (s / 2) : ℂ))
        ((Real.cos (t / 2) * (1 / 2) : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsinR
    have hE : HasDerivAt E
        (((-(Real.sin (t / 2)) * (1 / 2) : ℝ) : ℂ) •
            (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) -
          (Complex.I * ((Real.cos (t / 2) * (1 / 2) : ℝ) : ℂ)) • T) t := by
      have h1 : HasDerivAt
          (fun s : ℝ ↦ (Real.cos (s / 2) : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
          (((-(Real.sin (t / 2)) * (1 / 2) : ℝ) : ℂ) •
            (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) t :=
        hcos.smul_const (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
      have h2 : HasDerivAt (fun s : ℝ ↦ (Complex.I * (Real.sin (s / 2) : ℂ)) • T)
          ((Complex.I * ((Real.cos (t / 2) * (1 / 2) : ℝ) : ℂ)) • T) t :=
        (hsin.const_mul Complex.I).smul_const T
      exact h1.sub h2
    have hprod := hR.mul hE
    convert hprod using 1
    have hEderiv :
        (((-(Real.sin (t / 2)) * (1 / 2) : ℝ) : ℂ) •
              (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) -
            (Complex.I * ((Real.cos (t / 2) * (1 / 2) : ℝ) : ℂ)) • T) =
          (-(Complex.I / 2)) • (T * E t) := by
      simp only [E, mul_sub, mul_smul_comm, mul_one, hT2, smul_sub, smul_smul]
      have hc1 : ((-(Real.sin (t / 2)) * (1 / 2) : ℝ) : ℂ) =
          -(-(Complex.I / 2) * (Complex.I * (Real.sin (t / 2) : ℂ))) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat]
        linear_combination -(Real.sin (t / 2) : ℂ) * (1 / 2 : ℂ) * hI2
      have hc2 : -(Complex.I * ((Real.cos (t / 2) * (1 / 2) : ℝ) : ℂ)) =
          -(Complex.I / 2) * (Real.cos (t / 2) : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, hc1, hc2, add_comm]
    have hRT : T * matToCLM (rotGateMat G (-t)) = matToCLM (rotGateMat G (-t)) * T := by
      rw [rotGateMat, matToCLM_exp, matToCLM_smul]
      exact (Commute.smul_right rfl _).exp_right.eq
    rw [hEderiv, hRT, mul_smul_comm, smul_mul_assoc, mul_assoc]
    ext ψ i
    simp
  have hconst : F θ = F 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv) θ 0
  have hF0 : F 0 = 1 := by
    simp [F, E, matToCLM_one]
  have hFθ : matToCLM (rotGateMat G (-θ)) * E θ = 1 := hconst.trans hF0
  have hmul : matToCLM (rotGateMat G θ) * matToCLM (rotGateMat G (-θ)) = 1 := by
    rw [← matToCLM_mul, ← rotGateMat_add, add_neg_cancel, rotGateMat_zero, matToCLM_one]
  calc matToCLM (rotGateMat G θ)
      = matToCLM (rotGateMat G θ) * (matToCLM (rotGateMat G (-θ)) * E θ) := by rw [hFθ, mul_one]
    _ = (matToCLM (rotGateMat G θ) * matToCLM (rotGateMat G (-θ))) * E θ := by rw [mul_assoc]
    _ = E θ := by rw [hmul, one_mul]
    _ = matToCLM ((Real.cos (θ / 2) : ℂ) • (1 : Matrix ι ι ℂ) -
          (Complex.I * (Real.sin (θ / 2) : ℂ)) • G) := by
      simp [E, T, matToCLM_sub, matToCLM_smul, matToCLM_one]

/-- Shifting a rotation angle by `2π` negates an involutive rotation gate:
`R_G(θ + 2π) = -R_G(θ)` (Section 6, line 314; Section 7, line 346). -/
theorem rotGateMat_add_two_pi {G : Matrix ι ι ℂ} (hG : G * G = 1) (θ : ℝ) :
    rotGateMat G (θ + 2 * Real.pi) = -rotGateMat G θ := by
  rw [rotGateMat_eq_cos_sub_I_sin hG, rotGateMat_eq_cos_sub_I_sin hG]
  have harg : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  rw [harg, Real.cos_add_pi, Real.sin_add_pi]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_neg]
  ring

/-- An involutive rotation gate is `4π`-periodic: `R_G(θ + 4π) = R_G(θ)` (Section 7, line 346). -/
theorem rotGateMat_add_four_pi {G : Matrix ι ι ℂ} (hG : G * G = 1) (θ : ℝ) :
    rotGateMat G (θ + 4 * Real.pi) = rotGateMat G θ := by
  have h : θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi := by ring
  rw [h, rotGateMat_add_two_pi hG, rotGateMat_add_two_pi hG, neg_neg]

/-- Unitary gate version of `rotGateMat` for a Hermitian generator. -/
noncomputable def rotGate {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    unitaryGroup ι ℂ :=
  ⟨rotGateMat G θ, rotGateMat_mem_unitaryGroup hG θ⟩

@[simp]
theorem coe_rotGate {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    (rotGate hG θ : Matrix ι ι ℂ) = rotGateMat G θ := by
  rfl

@[simp]
theorem rotGate_zero {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    rotGate hG 0 = 1 := by
  apply Subtype.ext
  change rotGateMat G 0 = 1
  exact rotGateMat_zero G

theorem rotGate_add {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (θ₁ θ₂ : ℝ) :
    rotGate hG (θ₁ + θ₂) = rotGate hG θ₁ * rotGate hG θ₂ := by
  apply Subtype.ext
  change rotGateMat G (θ₁ + θ₂) = rotGateMat G θ₁ * rotGateMat G θ₂
  exact rotGateMat_add G θ₁ θ₂

end RotationGates

/-- Single-qubit `X`-rotation gate `R_X(θ) = exp(-i (θ/2) X)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotX (θ : ℝ) : Gate 1 :=
  rotGate pauliX₁_isHermitian θ

/-- Single-qubit `Y`-rotation gate `R_Y(θ) = exp(-i (θ/2) Y)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotY (θ : ℝ) : Gate 1 :=
  rotGate pauliY₁_isHermitian θ

/-- Single-qubit `Z`-rotation gate `R_Z(θ) = exp(-i (θ/2) Z)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotZ (θ : ℝ) : Gate 1 :=
  rotGate pauliZ₁_isHermitian θ

theorem rotX_eq_rotGate (θ : ℝ) : rotX θ = rotGate pauliX₁_isHermitian θ := by
  rfl

theorem rotY_eq_rotGate (θ : ℝ) : rotY θ = rotGate pauliY₁_isHermitian θ := by
  rfl

theorem rotZ_eq_rotGate (θ : ℝ) : rotZ θ = rotGate pauliZ₁_isHermitian θ := by
  rfl

theorem rotY_mul_neg (θ : ℝ) : rotY θ * rotY (-θ) = 1 := by
  rw [rotY_eq_rotGate, rotY_eq_rotGate, ← rotGate_add, add_neg_cancel, rotGate_zero]

/-- Explicit action of `R_X(θ)` on a single-qubit state. -/
theorem unitaryEquiv_rotX_ofLp (θ : ℝ) (ψ : Qubits 1) (b : Fin 1 → Bool) :
    (unitaryEquiv (rotX θ) ψ).ofLp b =
      (Real.cos (θ / 2) : ℂ) * ψ.ofLp b -
        Complex.I * (Real.sin (θ / 2) : ℂ) * ψ.ofLp (fun _ ↦ !b 0) := by
  rw [unitaryEquiv_apply, rotX, coe_rotGate, rotGateMat_eq_cos_sub_I_sin pauliX₁_mul_self]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  have hmul : (pauliX₁ *ᵥ ψ.ofLp) b = ψ.ofLp (fun _ ↦ !b 0) := by
    rw [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single (fun _ : Fin 1 ↦ !b 0)]
    · simp [pauliX₁]
    · intro x hx
      have hne : b 0 ≠ !(x 0) := by
        intro h
        apply hx
        ext i
        fin_cases i
        simpa using congrArg Bool.not h.symm
      simp [pauliX₁, hne]
  rw [hmul, mul_assoc]

/-- Explicit action of `R_Y(θ)` on a single-qubit state. -/
theorem unitaryEquiv_rotY_ofLp (θ : ℝ) (ψ : Qubits 1) (b : Fin 1 → Bool) :
    (unitaryEquiv (rotY θ) ψ).ofLp b =
      (Real.cos (θ / 2) : ℂ) * ψ.ofLp b +
        (if b 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) *
          ψ.ofLp (fun _ ↦ !b 0) := by
  rw [unitaryEquiv_apply, rotY, coe_rotGate, rotGateMat_eq_cos_sub_I_sin pauliY₁_mul_self]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  have hmul : (pauliY₁ *ᵥ ψ.ofLp) b =
      (if b 0 then Complex.I else -Complex.I) * ψ.ofLp (fun _ ↦ !b 0) := by
    rw [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single (fun _ : Fin 1 ↦ !b 0)]
    · simp [pauliY₁]
    · intro x hx
      have hne : b 0 ≠ !(x 0) := by
        intro h
        apply hx
        ext i
        fin_cases i
        simpa using congrArg Bool.not h.symm
      simp [pauliY₁, hne]
  rw [hmul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases hb : b 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linear_combination (Real.sin (θ / 2) : ℂ) * ψ.ofLp (fun _ ↦ !false) * hI2
  · simp only [↓reduceIte]
    linear_combination -((Real.sin (θ / 2) : ℂ) * ψ.ofLp (fun _ ↦ !true)) * hI2

/-- Explicit action of `R_Z(θ)` on a single-qubit state. -/
theorem unitaryEquiv_rotZ_ofLp (θ : ℝ) (ψ : Qubits 1) (b : Fin 1 → Bool) :
    (unitaryEquiv (rotZ θ) ψ).ofLp b =
      Complex.exp (if b 0 then Complex.I * ((θ / 2 : ℝ) : ℂ)
        else -(Complex.I * ((θ / 2 : ℝ) : ℂ))) * ψ.ofLp b := by
  rw [unitaryEquiv_apply, rotZ, coe_rotGate, rotGateMat_eq_cos_sub_I_sin pauliZ₁_mul_self]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  have hmul : (pauliZ₁ *ᵥ ψ.ofLp) b = (if b 0 then (-1 : ℂ) else 1) * ψ.ofLp b := by
    rw [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single b]
    · simp [pauliZ₁]
    · intro x hx
      have hne : b 0 ≠ x 0 := by
        intro h
        apply hx
        ext i
        fin_cases i
        exact h.symm
      simp [pauliZ₁, hne]
  rw [hmul]
  cases hb : b 0
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hexp : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
        (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
      have h := Complex.exp_mul_I ((-(θ / 2 : ℝ) : ℝ) : ℂ)
      rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin] at h
      have harg : -((θ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) := by ring
      rw [← harg, h]
      ring
    rw [hexp]
    ring
  · simp only [↓reduceIte]
    have hexp : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
        (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
      have h := Complex.exp_mul_I ((θ / 2 : ℝ) : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
      rw [mul_comm Complex.I, h]
      ring
    rw [hexp]
    ring

@[simp]
theorem rotZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then
        Complex.exp (if y 0 then Complex.I * ((θ / 2 : ℝ) : ℂ)
          else -(Complex.I * ((θ / 2 : ℝ) : ℂ)))
      else 0 := by
  have h := unitaryEquiv_rotZ_ofLp θ (ket x) y
  have hket : (unitaryEquiv (rotZ θ) (ket x)).ofLp y =
      (rotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x := by
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_eq_single x]
    · simp [ket_apply]
    · intro z hz; simp [ket_apply, hz]
  rw [hket] at h
  by_cases hyx : y = x
  · subst hyx
    simpa [ket_apply] using h
  · simpa [ket_apply, hyx] using h

/-! ### Real coordinate embedding and DEA real Gram matrix -/

/-- Real linear isometric equivalence identifying `Q`-qubit complex states with real vectors
`C_ℝ(θ) = (Re C(θ), Im C(θ)) ∈ ℝ^{2^{Q+1}}`, wrapping `TauCeti.complexToRealEuclidean`
(Section 8, Eq. (29); Section 9, Eq. (33)). -/
noncomputable def stateToReal (Q : ℕ) :
    Qubits Q ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((Fin Q → Bool) ⊕ (Fin Q → Bool)) where
  toFun ψ := TauCeti.complexToRealEuclidean (Fin Q → Bool) ψ.ofLp
  invFun x := WithLp.toLp 2 ((TauCeti.complexToRealEuclidean (Fin Q → Bool)).symm x)
  left_inv ψ := by
    ext i
    change ((TauCeti.complexToRealEuclidean (Fin Q → Bool)).symm
      (TauCeti.complexToRealEuclidean (Fin Q → Bool) ψ.ofLp)) i = ψ.ofLp i
    simp
  right_inv x := by
    change TauCeti.complexToRealEuclidean (Fin Q → Bool)
      ((TauCeti.complexToRealEuclidean (Fin Q → Bool)).symm x) = x
    simp
  map_add' ψ φ := by
    change TauCeti.complexToRealEuclidean (Fin Q → Bool) (ψ.ofLp + φ.ofLp) = _
    exact map_add _ _ _
  map_smul' r ψ := by
    change TauCeti.complexToRealEuclidean (Fin Q → Bool) (r • ψ.ofLp) = _
    exact map_smul _ _ _
  norm_map' ψ := by
    change ‖TauCeti.complexToRealEuclidean (Fin Q → Bool) ψ.ofLp‖ = ‖ψ‖
    have hnorm : ‖TauCeti.complexToRealEuclidean (Fin Q → Bool) ψ.ofLp‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean,
        dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    nlinarith [norm_nonneg (TauCeti.complexToRealEuclidean (Fin Q → Bool) ψ.ofLp),
      norm_nonneg ψ]

@[simp]
theorem stateToReal_apply (Q : ℕ) (ψ : Qubits Q) (k : (Fin Q → Bool) ⊕ (Fin Q → Bool)) :
    stateToReal Q ψ k = Sum.elim (fun i ↦ (ψ.ofLp i).re) (fun i ↦ (ψ.ofLp i).im) k := by
  exact TauCeti.complexToRealEuclidean_apply (Fin Q → Bool) ψ.ofLp k

/-- The real inner product of `stateToReal Q ψ` and `stateToReal Q φ` is `Re ⟨ψ, φ⟩`. -/
theorem inner_stateToReal (Q : ℕ) (ψ φ : Qubits Q) :
    inner ℝ (stateToReal Q ψ) (stateToReal Q φ) = (inner ℂ ψ φ).re := by
  change inner ℝ (TauCeti.complexToRealEuclidean (Fin Q → Bool) ψ.ofLp)
    (TauCeti.complexToRealEuclidean (Fin Q → Bool) φ.ofLp) = (inner ℂ ψ φ).re
  rw [TauCeti.inner_complexToRealEuclidean, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct]

/-- The real Gram matrix `S_{m,n} = Re ⟨v_m, v_n⟩` of a family of vectors in a complex
inner product space (Section 2, Eq. (1); Section 8, Eq. (31)). -/
noncomputable def deaGramMatrix {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) : Matrix ι ι ℝ :=
  Matrix.of fun m n ↦ (inner ℂ (v m) (v n)).re

@[simp]
theorem deaGramMatrix_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) (m n : ι) :
    deaGramMatrix v m n = (inner ℂ (v m) (v n)).re := by
  rfl

/-- `deaGramMatrix v` coincides with Mathlib's real Gram matrix `Matrix.gram ℝ v` under
`InnerProductSpace.complexToReal`. -/
theorem deaGramMatrix_eq_gram {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) :
    deaGramMatrix v = @Matrix.gram H ι ℝ (Inner.rclikeToReal ℂ H) v := by
  ext m n
  change (inner ℂ (v m) (v n)).re = (Inner.rclikeToReal ℂ H).inner (v m) (v n)
  exact (real_inner_eq_re_inner (𝕜 := ℂ) (v m) (v n)).symm

/-- For `Q`-qubit states, `deaGramMatrix v` equals `Matrix.gram ℝ (stateToReal Q ∘ v)`. -/
theorem deaGramMatrix_eq_gram_stateToReal {ι : Type*} {Q : ℕ} (v : ι → Qubits Q) :
    deaGramMatrix v = Matrix.gram ℝ (fun i ↦ stateToReal Q (v i)) := by
  ext m n
  rw [deaGramMatrix_apply, Matrix.gram_apply, inner_stateToReal]

/-! ### Orthodromic (great-circle) metric on the unit sphere -/

/-- A point on the unit sphere of a real inner product space `E`, equipped with the
orthodromic (great-circle) distance `d(x, y) = InnerProductGeometry.angle x.val y.val`
(Section 4, line 217). -/
@[ext]
structure OrthodromicSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The underlying unit vector in `E`. -/
  val : E
  /-- Unit-norm condition `‖val‖ = 1`. -/
  norm_eq_one : ‖val‖ = 1

namespace OrthodromicSphere

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ne_zero (x : OrthodromicSphere E) : x.val ≠ 0 := by
  intro h
  have h0 := x.norm_eq_one
  rw [h, norm_zero] at h0
  norm_num at h0

noncomputable instance instDist : Dist (OrthodromicSphere E) where
  dist x y := InnerProductGeometry.angle x.val y.val

theorem dist_eq_angle (x y : OrthodromicSphere E) :
    dist x y = InnerProductGeometry.angle x.val y.val :=
  rfl

/-- Orthodromic distance equals `arccos ⟨x, y⟩` on the unit sphere. -/
theorem dist_eq_arccos (x y : OrthodromicSphere E) :
    dist x y = Real.arccos (inner ℝ x.val y.val) := by
  simp [dist_eq_angle, InnerProductGeometry.angle, x.norm_eq_one, y.norm_eq_one]

theorem dist_le_pi (x y : OrthodromicSphere E) : dist x y ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi x.val y.val

/-- Orthogonal unit vectors lie at orthodromic distance `π / 2`. -/
theorem dist_eq_pi_div_two_of_inner_eq_zero {x y : OrthodromicSphere E}
    (h : inner ℝ x.val y.val = 0) : dist x y = Real.pi / 2 := by
  rw [dist_eq_arccos, h, Real.arccos_zero]

noncomputable instance instMetricSpace : MetricSpace (OrthodromicSphere E) where
  dist_self x := InnerProductGeometry.angle_self x.ne_zero
  dist_comm x y := InnerProductGeometry.angle_comm x.val y.val
  dist_triangle x y z := InnerProductGeometry.angle_le_angle_add_angle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    ext
    exact InnerProductGeometry.eq_of_angle_eq_zero_of_norm_eq h
      (x.norm_eq_one.trans y.norm_eq_one.symm)

theorem isBounded_univ : Bornology.IsBounded (Set.univ : Set (OrthodromicSphere E)) := by
  rw [Metric.isBounded_iff]
  refine ⟨Real.pi, fun x _ y _ ↦ dist_le_pi x y⟩

/-- Map from Mathlib's Euclidean `Metric.sphere (0 : E) 1` to `OrthodromicSphere E`. -/
def ofSphere (x : Metric.sphere (0 : E) 1) : OrthodromicSphere E :=
  ⟨x.1, by simp⟩

/-- Map from `OrthodromicSphere E` to `Metric.sphere (0 : E) 1`. -/
def toSphere (x : OrthodromicSphere E) : Metric.sphere (0 : E) 1 :=
  ⟨x.val, by simp [x.norm_eq_one]⟩

@[simp]
theorem ofSphere_val (x : Metric.sphere (0 : E) 1) : (ofSphere x).val = x.1 := by
  rfl

@[simp]
theorem toSphere_val (x : OrthodromicSphere E) : (toSphere x).1 = x.val := by
  rfl

/-- Euclidean chord distance on the unit sphere is bounded above by the orthodromic distance. -/
theorem dist_val_le_dist (x y : OrthodromicSphere E) : ‖x.val - y.val‖ ≤ dist x y := by
  have hcos : inner ℝ x.val y.val = Real.cos (dist x y) := by
    rw [dist_eq_arccos, Real.cos_arccos]
    · have h := abs_real_inner_le_norm x.val y.val
      rw [x.norm_eq_one, y.norm_eq_one, mul_one] at h
      exact (abs_le.mp h).1
    · have h := abs_real_inner_le_norm x.val y.val
      rw [x.norm_eq_one, y.norm_eq_one, mul_one] at h
      exact (abs_le.mp h).2
  have h1 : ‖x.val - y.val‖ ^ 2 = 2 * (1 - Real.cos (dist x y)) := by
    rw [norm_sub_sq_real, x.norm_eq_one, y.norm_eq_one, hcos]
    ring
  have h2 : 1 - Real.cos (dist x y) = 2 * Real.sin (dist x y / 2) ^ 2 := by
    have h := Real.cos_two_mul' (dist x y / 2)
    have hmul : 2 * (dist x y / 2) = dist x y := by ring
    rw [hmul] at h
    have hsq := Real.sin_sq_add_cos_sq (dist x y / 2)
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (dist x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [dist_nonneg (x := x) (y := y)])
      (by linarith [dist_le_pi x y, Real.pi_pos])
  have hsin_le : Real.sin (dist x y / 2) ≤ dist x y / 2 :=
    Real.sin_le (by linarith [dist_nonneg (x := x) (y := y)])
  have hsq_le : Real.sin (dist x y / 2) ^ 2 ≤ (dist x y / 2) ^ 2 := by
    nlinarith
  have hsq : ‖x.val - y.val‖ ^ 2 ≤ (dist x y) ^ 2 := by
    rw [h1, h2]
    nlinarith
  nlinarith [norm_nonneg (x.val - y.val), dist_nonneg (x := x) (y := y)]

theorem continuous_val : Continuous (OrthodromicSphere.val (E := E)) := by
  refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
  simp only [ENNReal.coe_one, one_mul, edist_dist]
  rw [dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (dist_val_le_dist x y)

@[simp]
theorem ofSphere_toSphere (x : OrthodromicSphere E) : ofSphere (toSphere x) = x := by
  rfl

@[simp]
theorem toSphere_ofSphere (x : Metric.sphere (0 : E) 1) : toSphere (ofSphere x) = x := by
  rfl

theorem continuous_ofSphere : Continuous (ofSphere (E := E)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hcont : Continuous (fun y : Metric.sphere (0 : E) 1 ↦
      Real.arccos (inner ℝ (x : E) (y : E))) :=
    Real.continuous_arccos.comp (continuous_const.inner continuous_subtype_val)
  have hval : Real.arccos (inner ℝ (x : E) (x : E)) = 0 := by
    have hx : ‖(x : E)‖ = 1 := by simp
    rw [real_inner_self_eq_norm_sq, hx]
    simp
  have hnhds : {y : Metric.sphere (0 : E) 1 | Real.arccos (inner ℝ (x : E) (y : E)) < ε} ∈
      nhds x :=
    (isOpen_lt hcont continuous_const).mem_nhds (by simpa [hval] using hε)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [dist_comm, dist_eq_arccos]
  exact hsub hy

/-- `OrthodromicSphere E` is compact whenever `E` is finite-dimensional. -/
instance instCompactSpace [FiniteDimensional ℝ E] : CompactSpace (OrthodromicSphere E) := by
  rw [← isCompact_univ_iff]
  have hrange : Set.range (ofSphere (E := E)) = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨toSphere x, rfl⟩⟩
  rw [← hrange]
  have : CompactSpace (Metric.sphere (0 : E) 1) := isCompact_iff_compactSpace.mp
    (isCompact_sphere (0 : E) 1)
  exact isCompact_range continuous_ofSphere

end Metric

end OrthodromicSphere

/-! ### Bloch sphere representation (Section 5, Eqs. (15)–(17)) -/

/-- Bloch vector in `ℝ^3` associated to a single-qubit state `ψ ∈ ℂ^2`, defined by the
Pauli expectation values `(⟨ψ|X|ψ⟩, ⟨ψ|Y|ψ⟩, ⟨ψ|Z|ψ⟩)` (Section 5, Eq. (17)). -/
noncomputable def blochVector (ψ : Qubits 1) : EuclideanSpace ℝ (Fin 3) :=
  let a : ℂ := ψ.ofLp (fun _ ↦ false)
  let b : ℂ := ψ.ofLp (fun _ ↦ true)
  WithLp.toLp 2 ![2 * (conj a * b).re, 2 * (conj a * b).im, ‖a‖ ^ 2 - ‖b‖ ^ 2]

/-- Squared Euclidean norm of the Bloch vector equals `‖ψ‖^4`. -/
theorem norm_blochVector_sq (ψ : Qubits 1) :
    ‖blochVector ψ‖ ^ 2 = ‖ψ‖ ^ 4 := by
  set a : ℂ := ψ.ofLp (fun _ ↦ false)
  set b : ℂ := ψ.ofLp (fun _ ↦ true)
  have hψ : ‖ψ‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h : x 0
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
      intro h; exact Bool.false_ne_true (congr_fun h 0)
    rw [hcard, Finset.sum_pair hne]
  have hbv : ‖blochVector ψ‖ ^ 2 =
      (2 * (conj a * b).re) ^ 2 + (2 * (conj a * b).im) ^ 2 + (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [blochVector, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rfl
  have hab : ((conj a * b).re) ^ 2 + ((conj a * b).im) ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have h := Complex.normSq_apply (conj a * b)
    rw [Complex.normSq_eq_norm_sq, norm_mul, RCLike.norm_conj] at h
    nlinarith
  rw [hbv, show ‖ψ‖ ^ 4 = (‖ψ‖ ^ 2) ^ 2 by ring, hψ]
  nlinarith

/-- Any normalized single-qubit state maps to a unit vector on the Bloch sphere. -/
theorem norm_blochVector {ψ : Qubits 1} (hψ : ‖ψ‖ = 1) : ‖blochVector ψ‖ = 1 := by
  have hsq := norm_blochVector_sq ψ
  rw [hψ] at hsq
  nlinarith [norm_nonneg (blochVector ψ)]

/-- The Bloch vector is invariant under global phase multiplication `e^{iα} • ψ`. -/
theorem blochVector_smul_phase (α : ℝ) (ψ : Qubits 1) :
    blochVector (Complex.exp (Complex.I * (α : ℂ)) • ψ) = blochVector ψ := by
  set z : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hnorm : ‖z‖ = 1 := by
    simp only [z]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hprod : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj', hnorm]
    norm_num
  have hmul_eq : conj (z * ψ.ofLp (fun _ ↦ false)) * (z * ψ.ofLp (fun _ ↦ true)) =
      conj (ψ.ofLp (fun _ ↦ false)) * ψ.ofLp (fun _ ↦ true) := by
    rw [map_mul]
    calc conj z * conj (ψ.ofLp fun _ ↦ false) * (z * ψ.ofLp fun _ ↦ true)
        = (conj z * z) * (conj (ψ.ofLp fun _ ↦ false) * ψ.ofLp fun _ ↦ true) := by ring
      _ = conj (ψ.ofLp fun _ ↦ false) * ψ.ofLp fun _ ↦ true := by rw [hprod, one_mul]
  have hnorm0 : ‖z * ψ.ofLp (fun _ ↦ false)‖ = ‖ψ.ofLp (fun _ ↦ false)‖ := by
    rw [norm_mul, hnorm, one_mul]
  have hnorm1 : ‖z * ψ.ofLp (fun _ ↦ true)‖ = ‖ψ.ofLp (fun _ ↦ true)‖ := by
    rw [norm_mul, hnorm, one_mul]
  unfold blochVector
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [hmul_eq, hnorm0, hnorm1]

/-- Spherical Bloch coordinate map `(Θ, Φ) ↦ (sin Θ cos Φ, sin Θ sin Φ, cos Θ)`
(Section 5, Eq. (17)). -/
noncomputable def blochCoord (Θ Φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin Θ * Real.cos Φ, Real.sin Θ * Real.sin Φ, Real.cos Θ]

@[simp]
theorem blochCoord_ofLp_zero (Θ Φ : ℝ) : (blochCoord Θ Φ).ofLp 0 = Real.sin Θ * Real.cos Φ := by
  rfl

@[simp]
theorem blochCoord_ofLp_one (Θ Φ : ℝ) : (blochCoord Θ Φ).ofLp 1 = Real.sin Θ * Real.sin Φ := by
  rfl

@[simp]
theorem blochCoord_ofLp_two (Θ Φ : ℝ) : (blochCoord Θ Φ).ofLp 2 = Real.cos Θ := by
  rfl

@[simp]
theorem norm_blochCoord (Θ Φ : ℝ) : ‖blochCoord Θ Φ‖ = 1 := by
  have hsq : ‖blochCoord Θ Φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [blochCoord, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 := Real.sin_sq_add_cos_sq Φ
    have h2 := Real.sin_sq_add_cos_sq Θ
    nlinarith
  nlinarith [norm_nonneg (blochCoord Θ Φ)]

/-- Point on `OrthodromicSphere (EuclideanSpace ℝ (Fin 3))` given by Bloch angles `(Θ, Φ)`. -/
noncomputable def blochSpherePoint (Θ Φ : ℝ) :
    OrthodromicSphere (EuclideanSpace ℝ (Fin 3)) :=
  ⟨blochCoord Θ Φ, norm_blochCoord Θ Φ⟩

@[simp]
theorem blochSpherePoint_val (Θ Φ : ℝ) : (blochSpherePoint Θ Φ).val = blochCoord Θ Φ := by
  rfl

/-- Standard spherical single-qubit state `|ψ(Θ, Φ)⟩ = cos(Θ/2)|0⟩ + e^{iΦ} sin(Θ/2)|1⟩`
(Section 5, Eq. (15)). -/
noncomputable def blochKet (Θ Φ : ℝ) : Qubits 1 :=
  (Real.cos (Θ / 2) : ℂ) • ket0 +
    (Complex.exp (Complex.I * (Φ : ℂ)) * (Real.sin (Θ / 2) : ℂ)) • ket1

@[simp]
theorem blochKet_ofLp_false (Θ Φ : ℝ) :
    (blochKet Θ Φ).ofLp (fun _ ↦ false) = (Real.cos (Θ / 2) : ℂ) := by
  simp [blochKet]

@[simp]
theorem blochKet_ofLp_true (Θ Φ : ℝ) :
    (blochKet Θ Φ).ofLp (fun _ ↦ true) =
      Complex.exp (Complex.I * (Φ : ℂ)) * (Real.sin (Θ / 2) : ℂ) := by
  simp [blochKet]

theorem norm_blochKet (Θ Φ : ℝ) : ‖blochKet Θ Φ‖ = 1 := by
  have h0 : (blochKet Θ Φ).ofLp (fun _ ↦ false) = (Real.cos (Θ / 2) : ℂ) := by
    simp [blochKet]
  have h1 : (blochKet Θ Φ).ofLp (fun _ ↦ true) =
      Complex.exp (Complex.I * (Φ : ℂ)) * (Real.sin (Θ / 2) : ℂ) := by
    simp [blochKet]
  have hsq : ‖blochKet Θ Φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h : x 0
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
      intro h; exact Bool.false_ne_true (congr_fun h 0)
    rw [hcard, Finset.sum_pair hne, h0, h1]
    have hexp : ‖Complex.exp (Complex.I * (Φ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq (Θ / 2)
  nlinarith [norm_nonneg (blochKet Θ Φ)]

/-- Section 5, Eq. (17): the Bloch vector of `|ψ(Θ, Φ)⟩` is
`(sin Θ cos Φ, sin Θ sin Φ, cos Θ)`. -/
theorem blochVector_blochKet (Θ Φ : ℝ) :
    blochVector (blochKet Θ Φ) = blochCoord Θ Φ := by
  have h0 : (blochKet Θ Φ).ofLp (fun _ ↦ false) = (Real.cos (Θ / 2) : ℂ) := by
    simp [blochKet]
  have h1 : (blochKet Θ Φ).ofLp (fun _ ↦ true) =
      Complex.exp (Complex.I * (Φ : ℂ)) * (Real.sin (Θ / 2) : ℂ) := by
    simp [blochKet]
  have hsin2 : 2 * Real.cos (Θ / 2) * Real.sin (Θ / 2) = Real.sin Θ := by
    have h := Real.sin_two_mul (Θ / 2)
    have h2 : 2 * (Θ / 2) = Θ := by ring
    rw [h2] at h
    linarith
  have hcos2 : Real.cos (Θ / 2) ^ 2 - Real.sin (Θ / 2) ^ 2 = Real.cos Θ := by
    have h := Real.cos_two_mul' (Θ / 2)
    have h2 : 2 * (Θ / 2) = Θ := by ring
    rw [h2] at h
    linarith
  have hexp_re : (Complex.exp (Complex.I * (Φ : ℂ))).re = Real.cos Φ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hexp_im : (Complex.exp (Complex.I * (Φ : ℂ))).im = Real.sin Φ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have hexp_norm : ‖Complex.exp (Complex.I * (Φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hre : 2 * (conj (Real.cos (Θ / 2) : ℂ) *
      (Complex.exp (Complex.I * (Φ : ℂ)) * (Real.sin (Θ / 2) : ℂ))).re =
      Real.sin Θ * Real.cos Φ := by
    rw [Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hexp_re, hexp_im]
    linarith [congrArg (· * Real.cos Φ) hsin2]
  have him : 2 * (conj (Real.cos (Θ / 2) : ℂ) *
      (Complex.exp (Complex.I * (Φ : ℂ)) * (Real.sin (Θ / 2) : ℂ))).im =
      Real.sin Θ * Real.sin Φ := by
    rw [Complex.conj_ofReal]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, hexp_re, hexp_im]
    linarith [congrArg (· * Real.sin Φ) hsin2]
  have hz : ‖(Real.cos (Θ / 2) : ℂ)‖ ^ 2 -
      ‖Complex.exp (Complex.I * (Φ : ℂ)) * (Real.sin (Θ / 2) : ℂ)‖ ^ 2 = Real.cos Θ := by
    rw [norm_mul, hexp_norm, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact hcos2
  unfold blochVector blochCoord
  dsimp only
  rw [h0, h1, hre, him, hz]

/-! ### Complete elliptic integral of the second kind (Section 12, Eq. (60)) -/

/-- Complete elliptic integral of the second kind
`E(m) = ∫_0^{π/2} √(1 - m sin² θ) dθ` (Section 12, Eq. (60)). -/
noncomputable def completeEllipticE (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - m * Real.sin θ ^ 2)

/-- For `m ≤ 0`, `E(m) ≥ π / 2 > 0`. -/
theorem pi_div_two_le_completeEllipticE {m : ℝ} (hm : m ≤ 0) :
    Real.pi / 2 ≤ completeEllipticE m := by
  unfold completeEllipticE
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ Real.sqrt (1 - m * Real.sin θ ^ 2))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 (fun θ _ ↦ by
    have h1 : (1 : ℝ) ≤ 1 - m * Real.sin θ ^ 2 := by
      have : 0 ≤ -m * Real.sin θ ^ 2 := mul_nonneg (neg_nonneg.mpr hm) (sq_nonneg _)
      linarith
    simpa using Real.sqrt_le_sqrt h1)
  simpa using hmono

/-- For `m ≤ 0`, `0 < E(m)`. -/
theorem completeEllipticE_pos {m : ℝ} (hm : m ≤ 0) : 0 < completeEllipticE m :=
  lt_of_lt_of_le (by positivity) (pi_div_two_le_completeEllipticE hm)

/-- Symmetry of the elliptic integrand over `[0, π]`:
`∫_0^π √(1 + c sin² θ) dθ = 2 E(-c)`. -/
theorem integral_zero_pi_sqrt_one_add_mul_sin_sq (c : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sqrt (1 + c * Real.sin θ ^ 2)) =
      2 * completeEllipticE (-c) := by
  set f : ℝ → ℝ := fun θ ↦ Real.sqrt (1 + c * Real.sin θ ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, f θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) + (∫ θ in (Real.pi / 2)..Real.pi, f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (Real.pi / 2))
      (hf_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hsymm : (∫ θ in (Real.pi / 2)..Real.pi, f θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    have hsub := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2)
    have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have h2 : Real.pi - 0 = Real.pi := by ring
    rw [h1, h2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [f, Real.sin_pi_sub]
  rw [hsplit, hsymm]
  have hE : completeEllipticE (-c) = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    unfold completeEllipticE
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [f, neg_mul, sub_neg_eq_add]
  linarith

/-- Full-period elliptic integral over `[0, 2π]`:
`∫_0^{2π} √(1 + c sin² θ) dθ = 4 E(-c)` (Section 12, Eq. (59)). -/
theorem integral_zero_two_pi_sqrt_one_add_mul_sin_sq (c : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (1 + c * Real.sin θ ^ 2)) =
      4 * completeEllipticE (-c) := by
  set f : ℝ → ℝ := fun θ ↦ Real.sqrt (1 + c * Real.sin θ ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      (∫ θ in (0 : ℝ)..Real.pi, f θ) + (∫ θ in Real.pi..(2 * Real.pi), f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 Real.pi)
      (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hshift : (∫ θ in Real.pi..(2 * Real.pi), f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hsub := intervalIntegral.integral_comp_add_right f Real.pi (a := 0) (b := Real.pi)
    have h1 : (0 : ℝ) + Real.pi = Real.pi := by ring
    have h2 : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [h1, h2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [f, Real.sin_add_pi, neg_sq]
  rw [hsplit, hshift, integral_zero_pi_sqrt_one_add_mul_sin_sq c]
  ring

/-- Strict upper bound `2 E(-c) < π √(1 + c)` for `c > 0` (used to compare spherical arclength
with the parameter-space spiral length in Section 11, Eq. (51)). -/
theorem two_mul_completeEllipticE_lt_pi_mul_sqrt {c : ℝ} (hc : 0 < c) :
    2 * completeEllipticE (-c) < Real.pi * Real.sqrt (1 + c) := by
  rw [← integral_zero_pi_sqrt_one_add_mul_sin_sq c]
  have hconst : Real.pi * Real.sqrt (1 + c) =
      ∫ _ in (0 : ℝ)..Real.pi, Real.sqrt (1 + c) := by
    simp [smul_eq_mul]
  rw [hconst]
  have hcont1 : ContinuousOn (fun θ ↦ Real.sqrt (1 + c * Real.sin θ ^ 2))
      (Set.Icc (0 : ℝ) Real.pi) := (by fun_prop : Continuous _).continuousOn
  have hcont2 : ContinuousOn (fun _ : ℝ ↦ Real.sqrt (1 + c)) (Set.Icc (0 : ℝ) Real.pi) :=
    continuousOn_const
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
      Real.sqrt (1 + c * Real.sin θ ^ 2) ≤ Real.sqrt (1 + c) := by
    intro θ _
    refine Real.sqrt_le_sqrt ?_
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith
  have hlt : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Real.sqrt (1 + c * Real.sin θ ^ 2) < Real.sqrt (1 + c) := by
    refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_pos hcont1 hcont2 hle hlt

end Papers.arxiv_2107_07378
