module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Core Definitions for Spectral Analysis of Product Formulas

This module defines the fundamental objects and basic algebraic/analytic API used throughout our
formalization of Changhao Yi and Elizabeth Crosson, *Spectral Analysis of Product Formulas for
Quantum Simulation* (`arXiv:2102.12655`).

## Main definitions

* `exactEvolution`: exact unitary time evolution $U(t) = e^{-i t H}$.
* `trotterStep`: first-order Lie-Trotter product formula
  $T(\delta t) = \prod_{n=1}^{\Gamma} e^{-i H_n \delta t}$ (Eq. (1)).
* `effectiveHamiltonian`: effective Hamiltonian $\widetilde{H}(\delta t) = i \log(T(\delta t)) /
  \delta t$ (Eq. (3)).
* `comm`, `alphaParam`, `betaParam`, `firstOrderPerturb`, `magnusHParam`: commutator parameters
  $\alpha$, $\beta$, leading perturbation $V = \frac{i}{2}\sum_{l > m}[H_l, H_m]$, and $h$ from
  Lemma 2.
* `stateOverlap`, `fidelityError`, `phaseError`, `euclideanStateError`, `trotterOpError`: error
  metrics $f$, $\theta$, $\mathcal{E}$, $\Delta$ (Section 2.1).
* `IsOrthoProj`, `IsSpectralProj`, `HasSpectralGap`: orthogonal and spectral projectors and
  spectral gap predicates.
* `adiabaticBound`, `adiabaticEvolution`, `linearAdiabaticPath`, `discreteAdiabaticEvolution`,
  `trotterAdiabaticStep`, `trotterAdiabaticEvolution`, `dasEffectiveHamiltonian`: continuous and
  digital adiabatic simulation (DAS) operators (Section 2.4).
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

section Algebraic

variable {ι : Type*}

/-- Sum of Hamiltonian layers `H = ∑_{n=1}^Γ H_n`. -/
def hamiltonianSum {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k, H k

/-- Definitional equation for `hamiltonianSum`. -/
theorem hamiltonianSum_eq {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) :
    hamiltonianSum H = ∑ k, H k := by rfl

/-- Linear adiabatic interpolation path `H(s) = (1 - s) H_i + s H_f` (Section 2.4). -/
noncomputable def linearAdiabaticPath (H_i H_f : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  ((1 - s : ℝ) : ℂ) • H_i + (s : ℂ) • H_f

/-- Characterization of `linearAdiabaticPath`. -/
theorem linearAdiabaticPath_eq (H_i H_f : Matrix ι ι ℂ) (s : ℝ) :
    linearAdiabaticPath H_i H_f s = ((1 - s : ℝ) : ℂ) • H_i + (s : ℂ) • H_f := by rfl

/-- The sum of Hermitian layers is Hermitian. -/
theorem isHermitian_hamiltonianSum {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ k, (H k).IsHermitian) : (hamiltonianSum H).IsHermitian := by
  unfold hamiltonianSum
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => (hH k).eq

/-- Linear adiabatic interpolation between Hermitian matrices is Hermitian. -/
theorem isHermitian_linearAdiabaticPath {H_i H_f : Matrix ι ι ℂ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian) (s : ℝ) :
    (linearAdiabaticPath H_i H_f s).IsHermitian := by
  unfold linearAdiabaticPath
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, hHi.eq, hHf.eq]
  simp

section Mul

variable [Fintype ι]

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def comm (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- Definitional equation for `comm`. -/
theorem comm_eq (A B : Matrix ι ι ℂ) : comm A B = A * B - B * A := by rfl

@[simp]
theorem comm_self (A : Matrix ι ι ℂ) : comm A A = 0 :=
  sub_self _

theorem comm_antisymm (A B : Matrix ι ι ℂ) : comm A B = -comm B A := by
  simp [comm, neg_sub]

theorem comm_add_left (A B C : Matrix ι ι ℂ) : comm (A + B) C = comm A C + comm B C := by
  simp only [comm, add_mul, mul_add]
  abel

theorem comm_add_right (A B C : Matrix ι ι ℂ) : comm A (B + C) = comm A B + comm A C := by
  simp only [comm, add_mul, mul_add]
  abel

theorem comm_sub_left (A B C : Matrix ι ι ℂ) : comm (A - B) C = comm A C - comm B C := by
  simp only [comm, sub_mul, mul_sub]
  abel

theorem comm_sub_right (A B C : Matrix ι ι ℂ) : comm A (B - C) = comm A B - comm A C := by
  simp only [comm, sub_mul, mul_sub]
  abel

theorem comm_smul_left (c : ℂ) (A B : Matrix ι ι ℂ) : comm (c • A) B = c • comm A B := by
  simp [comm, smul_sub]

theorem comm_smul_right (c : ℂ) (A B : Matrix ι ι ℂ) : comm A (c • B) = c • comm A B := by
  simp [comm, smul_sub]

theorem comm_conjTranspose (A B : Matrix ι ι ℂ) : (comm A B)ᴴ = -comm Aᴴ Bᴴ := by
  simp [comm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

/-- If `A` and `B` are Hermitian, then `i [A, B]` is Hermitian. -/
theorem isHermitian_I_smul_comm {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • comm A B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    comm_conjTranspose, hA.eq, hB.eq, neg_smul, smul_neg, neg_neg]

/-- Leading first-order perturbation `V = (i/2) ∑_{l > m} [H_l, H_m]` from Eq. (6) and
Appendix E. -/
noncomputable def firstOrderPerturb {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Complex.I / 2) • ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0

/-- Characterization of `firstOrderPerturb`. -/
theorem firstOrderPerturb_eq {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) :
    firstOrderPerturb H =
      (Complex.I / 2) • ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0 := by rfl

/-- The leading perturbation `V = (i/2) ∑_{l > m} [H_l, H_m]` is Hermitian whenever all `H_k` are
Hermitian. -/
theorem isHermitian_firstOrderPerturb {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ k, (H k).IsHermitian) : (firstOrderPerturb H).IsHermitian := by
  unfold firstOrderPerturb
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hterm : ∀ n : Fin Γ,
      (∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0)ᴴ =
        -(∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0) := by
    intro n
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [comm_conjTranspose, (hH n).eq, (hH m).eq]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, smul_neg, ← neg_smul]
  congr 1
  simp
  ring

/-- Orthogonal projector predicate: `P` is Hermitian and idempotent (`Pᴴ = P` and `P * P = P`). -/
structure IsOrthoProj (P : Matrix ι ι ℂ) : Prop where
  /-- `P` is Hermitian (`Pᴴ = P`). -/
  isHermitian : P.IsHermitian
  /-- `P` is idempotent (`P * P = P`). -/
  mul_self : P * P = P

/-- Spectral projector predicate: `P` is an orthogonal projector commuting with `H`. -/
structure IsSpectralProj (H P : Matrix ι ι ℂ) : Prop extends IsOrthoProj P where
  /-- `H` commutes with `P` (`H * P = P * H`). -/
  comm : H * P = P * H

/-- Pure-state matrix `|ψ⟩⟨ψ|` of a unit vector is an orthogonal projector. -/
theorem isOrthoProj_pureState {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsOrthoProj (Cslib.Quantum.pureState ψ) := by
  refine ⟨(Cslib.Quantum.posSemidef_pureState ψ).isHermitian, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply]
  have hnorm : ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k = (1 : ℂ) := by
    have h1 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [hψ, one_pow, Complex.ofReal_one, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct, mul_comm] using h1.symm
  calc
    ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
        = ψ.ofLp i * (∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hnorm, mul_one]

end Mul

end Algebraic

section Normed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local real normed algebra structure on complex matrices with the `ℓ²` operator norm. -/
private noncomputable local instance instL2OpNormedAlgebraReal : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Local rational normed algebra structure on complex matrices with the `ℓ²` operator norm. -/
private noncomputable local instance instL2OpNormedAlgebraRat : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  TauCeti.normedAlgebraRatOfReal

/-- Matrix multiplication corresponds to composition under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  rw [← Matrix.toEuclideanCLM_apply, map_mul]
  rfl

/-- The identity matrix acts as the identity under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one (v : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin v = v := by
  rw [← Matrix.toEuclideanCLM_apply, map_one]
  rfl

/-- Hermitian symmetry of `inner ℂ x (H.toEuclideanLin y)`. -/
theorem inner_toEuclideanLin_hermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (x y : EuclideanSpace ℂ ι) :
    inner ℂ x (H.toEuclideanLin y) = inner ℂ (H.toEuclideanLin x) y := by
  have ha := Matrix.toEuclideanLin_conjTranspose_eq_adjoint H
  rw [hH.eq] at ha
  have hb := LinearMap.adjoint_inner_right (A := H.toEuclideanLin) x y
  rw [← ha] at hb
  exact hb

/-- Basis-independent spectral gap predicate: `g > 0` separates all eigenvalues of `H` in
`ran P` from all eigenvalues of `H` in `ker P = ran (1 - P)`. -/
structure HasSpectralGap (H P : Matrix ι ι ℂ) (g : ℝ) : Prop where
  /-- The spectral gap lower bound `g` is strictly positive. -/
  pos : 0 < g
  /-- Every eigenvalue `a` in `ran P` and eigenvalue `b` in `ker P` satisfy `g ≤ |a - b|`. -/
  gap_le : ∀ (u v : EuclideanSpace ℂ ι) (a b : ℝ),
    u ≠ 0 → v ≠ 0 →
    P.toEuclideanLin u = u → P.toEuclideanLin v = 0 →
    H.toEuclideanLin u = (a : ℂ) • u → H.toEuclideanLin v = (b : ℂ) • v →
    g ≤ |a - b|

/-- Pure-state projector `|ψ⟩⟨ψ|` acts on vectors as `v ↦ ⟨ψ, v⟩ • ψ`. -/
theorem pureState_toEuclideanLin_apply (ψ v : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState ψ).toEuclideanLin v = inner ℂ ψ v • ψ := by
  ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp only [Cslib.Quantum.pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Pure-state projector of a unit eigenstate `H ψ = E ψ` is a spectral projector of `H`. -/
theorem isSpectralProj_pureState {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {E : ℝ}
    (heig : H.toEuclideanLin ψ = (E : ℂ) • ψ) :
    IsSpectralProj H (Cslib.Quantum.pureState ψ) := by
  refine ⟨isOrthoProj_pureState hψ, ?_⟩
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
  ext1 v
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (H * Cslib.Quantum.pureState ψ)) v =
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState ψ * H)) v
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (H * Cslib.Quantum.pureState ψ) v =
      H.toEuclideanLin ((Cslib.Quantum.pureState ψ).toEuclideanLin v) := by
    rw [map_mul]
    rfl
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState ψ * H) v =
      (Cslib.Quantum.pureState ψ).toEuclideanLin (H.toEuclideanLin v) := by
    rw [map_mul]
    rfl
  rw [h1, h2, pureState_toEuclideanLin_apply, pureState_toEuclideanLin_apply, map_smul, heig]
  have hadj : inner ℂ ψ (H.toEuclideanLin v) = inner ℂ (H.toEuclideanLin ψ) v := by
    have ha := Matrix.toEuclideanLin_conjTranspose_eq_adjoint H
    rw [hH.eq] at ha
    have hb := LinearMap.adjoint_inner_right (A := H.toEuclideanLin) ψ v
    rw [← ha] at hb
    exact hb
  rw [hadj, heig, inner_smul_left, Complex.conj_ofReal, smul_smul, mul_comm]

/-- The operator norm of a commutator is at most `2 * ‖A‖ * ‖B‖`. -/
theorem norm_comm_le (A B : Matrix ι ι ℂ) : ‖comm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc
    ‖comm A B‖ = ‖A * B - B * A‖ := rfl
    _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (Matrix.l2_opNorm_mul A B) (Matrix.l2_opNorm_mul B A)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- Universal commutator bound `‖[H_i, H_f]‖ ≤ 2 * ‖H_i‖ * ‖H_i - H_f‖` using
`[H_i, H_f] = -[H_i, H_i - H_f]`. -/
theorem norm_comm_le_two_mul_norm_mul_sub (A B : Matrix ι ι ℂ) :
    ‖comm A B‖ ≤ 2 * ‖A‖ * ‖A - B‖ := by
  have h : comm A B = -comm A (A - B) := by
    simp [comm, mul_sub, sub_mul]
  rw [h, norm_neg]
  exact norm_comm_le A (A - B)

/-- Left multiplication by a unitary matrix preserves the `ℓ²` operator norm. -/
theorem norm_unitary_mul {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖U * A‖ = ‖A‖ := by
  have hU_le : ‖U‖ ≤ 1 := by
    have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hsq : ‖U‖ * ‖U‖ = ‖(1 : Matrix ι ι ℂ)‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h1]
    have hle : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUstar_le : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hU_le
  refine le_antisymm ?_ ?_
  · calc
      ‖U * A‖ ≤ ‖U‖ * ‖A‖ := Matrix.l2_opNorm_mul U A
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hU_le (norm_nonneg A)
      _ = ‖A‖ := one_mul _
  · have hinv : A = Uᴴ * (U * A) := by
      have h1 : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    calc
      ‖A‖ = ‖Uᴴ * (U * A)‖ := congrArg norm hinv
      _ ≤ ‖Uᴴ‖ * ‖U * A‖ := Matrix.l2_opNorm_mul Uᴴ (U * A)
      _ ≤ 1 * ‖U * A‖ := mul_le_mul_of_nonneg_right hUstar_le (norm_nonneg _)
      _ = ‖U * A‖ := one_mul _

/-- Right multiplication by a unitary matrix preserves the `ℓ²` operator norm. -/
theorem norm_mul_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖A * U‖ = ‖A‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (A * U), Matrix.conjTranspose_mul]
  have hUs : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [norm_unitary_mul hUs Aᴴ, Matrix.l2_opNorm_conjTranspose]

/-- Unitary conjugation preserves the `ℓ²` operator norm. -/
theorem norm_unitary_conj {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖U * A * Uᴴ‖ = ‖A‖ := by
  have hUs : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [norm_mul_unitary hUs, norm_unitary_mul hU]

/-- A unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem norm_unitary_le_one {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  have h := norm_unitary_mul hU (1 : Matrix ι ι ℂ)
  rw [Matrix.mul_one] at h
  exact h.le.trans Matrix.l2_opNorm_one_le

/-- A unitary matrix preserves the Euclidean norm of any vector. -/
theorem norm_toEuclideanLin_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) : ‖U.toEuclideanLin ψ‖ = ‖ψ‖ := by
  have hinner := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hU) ψ ψ
  have hsq : ‖U.toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 : ((‖U.toEuclideanLin ψ‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (U.toEuclideanLin ψ) (U.toEuclideanLin ψ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    have h2 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    have h3 : ((‖U.toEuclideanLin ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, h2]
      simpa [Matrix.toEuclideanCLM_apply] using hinner
    exact_mod_cast h3
  nlinarith [norm_nonneg (U.toEuclideanLin ψ), norm_nonneg ψ]

/-- Unitary power telescoping bound: `‖T ^ L - U ^ L‖ ≤ L * ‖T - U‖`. -/
theorem norm_pow_sub_pow_le_of_unitary {T U : Matrix ι ι ℂ}
    (hT : T ∈ Matrix.unitaryGroup ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (L : ℕ) :
    ‖T ^ L - U ^ L‖ ≤ (L : ℝ) * ‖T - U‖ := by
  have hUpow : ∀ n : ℕ, U ^ n ∈ Matrix.unitaryGroup ι ℂ := by
    intro n
    induction n with
    | zero => simp
    | succ k ihk => rw [pow_succ]; exact (Matrix.unitaryGroup ι ℂ).mul_mem ihk hU
  induction L with
  | zero => simp
  | succ n ih =>
    have hdecomp : T ^ (n + 1) - U ^ (n + 1) = T * (T ^ n - U ^ n) + (T - U) * U ^ n := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]
      abel
    have hUn : U ^ n ∈ Matrix.unitaryGroup ι ℂ := hUpow n
    have htri := norm_add_le (T * (T ^ n - U ^ n)) ((T - U) * U ^ n)
    rw [← hdecomp, norm_unitary_mul hT, norm_mul_unitary hUn] at htri
    have hcast : ((n + 1 : ℕ) : ℝ) * ‖T - U‖ = (n : ℝ) * ‖T - U‖ + ‖T - U‖ := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- Exact time-evolution unitary `U(t) = exp(-i t H)`. -/
noncomputable def exactEvolution (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- Characterization of `exactEvolution`. -/
theorem exactEvolution_eq (H : Matrix ι ι ℂ) (t : ℝ) :
    exactEvolution H t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by rfl

@[simp]
theorem exactEvolution_zero (H : Matrix ι ι ℂ) : exactEvolution H 0 = 1 := by
  simp [exactEvolution]

/-- Group property `U(s + t) = U(s) * U(t)`. -/
theorem exactEvolution_add (H : Matrix ι ι ℂ) (s t : ℝ) :
    exactEvolution H (s + t) = exactEvolution H s * exactEvolution H t := by
  unfold exactEvolution
  have h1 : (-Complex.I * ((s + t : ℝ) : ℂ)) • H =
      (-Complex.I * (s : ℂ)) • H + (-Complex.I * (t : ℂ)) • H := by
    push_cast
    rw [← add_smul]
    congr 1
    ring
  rw [h1]
  exact NormedSpace.exp_add_of_commute (Commute.smul_right (Commute.smul_left (Commute.refl H) _) _)

/-- Power law `U(δt) ^ L = U(L * δt)`. -/
theorem exactEvolution_pow (H : Matrix ι ι ℂ) (δt : ℝ) (L : ℕ) :
    exactEvolution H δt ^ L = exactEvolution H ((L : ℝ) * δt) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← exactEvolution_add]
    congr 1
    push_cast
    ring

/-- Adjoint of `exactEvolution H t` for Hermitian `H` is `exactEvolution H (-t)`. -/
theorem exactEvolution_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (exactEvolution H t)ᴴ = exactEvolution H (-t) := by
  unfold exactEvolution
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 2
  simp

/-- Exact time evolution generated by a Hermitian matrix is unitary. -/
theorem exactEvolution_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    exactEvolution H t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    exactEvolution_conjTranspose hH, ← exactEvolution_add]
  simp

/-- Derivative of `exactEvolution H` at `t`: `d/dt exp(-i t H) = (-i H) * exp(-i t H)`. -/
theorem hasDerivAt_exactEvolution (H : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (exactEvolution H) ((-Complex.I • H) * exactEvolution H t) t := by
  have hfn : exactEvolution H = TauCeti.dysonSeriesLeft (fun _ : ℝ => (-Complex.I • H)) := by
    ext u i j
    have hconst : exactEvolution H u =
        TauCeti.dysonSeriesLeft (fun _ : ℝ => (-Complex.I • H)) u := by
      rw [TauCeti.dysonSeriesLeft_const, exactEvolution]
      congr 1
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      ring
    exact congrFun (congrFun hconst i) j
  rw [hfn]
  exact TauCeti.hasDerivAt_dysonSeriesLeft (p := fun _ : ℝ => (-Complex.I • H)) continuous_const t

/-- Right-factor derivative of `exactEvolution H`: `d/dt exp(-i t H) = exp(-i t H) * (-i H)`. -/
theorem hasDerivAt_exactEvolution_right (H : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (exactEvolution H) (exactEvolution H t * (-Complex.I • H)) t := by
  have hcomm : Commute (-Complex.I • H) (exactEvolution H t) := by
    unfold exactEvolution
    have h1 : Commute (-Complex.I • H) ((-Complex.I * (t : ℂ)) • H) :=
      Commute.smul_right (Commute.smul_left (Commute.refl H) _) _
    exact h1.exp_right
  rw [← hcomm.eq]
  exact hasDerivAt_exactEvolution H t

/-- Continuity of `exactEvolution H`. -/
@[fun_prop]
theorem continuous_exactEvolution (H : Matrix ι ι ℂ) : Continuous (exactEvolution H) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exactEvolution H t).continuousAt

/-- Duhamel difference bound for Hermitian generators:
`‖exp(-i t H₁) - exp(-i t H₂)‖ ≤ |t| * ‖H₁ - H₂‖`. -/
theorem norm_exactEvolution_sub_le {H₁ H₂ : Matrix ι ι ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (t : ℝ) :
    ‖exactEvolution H₁ t - exactEvolution H₂ t‖ ≤ |t| * ‖H₁ - H₂‖ := by
  have h1 : (-Complex.I * (t : ℂ)) • H₁ =
      (-Complex.I * (t : ℂ)) • H₂ + (-Complex.I * (t : ℂ)) • (H₁ - H₂) := by
    rw [smul_sub]
    abel
  have hduhamel : exactEvolution H₁ t - exactEvolution H₂ t =
      ∫ u in (0 : ℝ)..1,
        exactEvolution H₁ ((1 - u) * t) * ((-Complex.I * (t : ℂ)) • (H₁ - H₂)) *
          exactEvolution H₂ (u * t) := by
    unfold exactEvolution
    rw [h1, TauCeti.exp_add_sub_exp_eq_integral]
    congr 1
    ext u
    have ha : (1 - u) • ((-Complex.I * (t : ℂ)) • H₂ + (-Complex.I * (t : ℂ)) • (H₁ - H₂)) =
        (-Complex.I * (((1 - u) * t : ℝ) : ℂ)) • H₁ := by
      rw [← h1, ← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring
    have hb : u • ((-Complex.I * (t : ℂ)) • H₂) = (-Complex.I * ((u * t : ℝ) : ℂ)) • H₂ := by
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [ha, hb]
  rw [hduhamel]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖exactEvolution H₁ ((1 - u) * t) * ((-Complex.I * (t : ℂ)) • (H₁ - H₂)) *
        exactEvolution H₂ (u * t)‖ ≤ |t| * ‖H₁ - H₂‖ := by
    intro u _
    rw [norm_mul_unitary (exactEvolution_mem_unitaryGroup h₂ _),
      norm_unitary_mul (exactEvolution_mem_unitaryGroup h₁ _), norm_smul, norm_mul,
      norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hint

/-- Action of `exactEvolution H t` on an eigenvector `H ψ = E ψ`. -/
theorem exactEvolution_toEuclideanLin_eigen {H : Matrix ι ι ℂ} {ψ : EuclideanSpace ℂ ι} {E : ℝ}
    (hψ : H.toEuclideanLin ψ = (E : ℂ) • ψ) (t : ℝ) :
    (exactEvolution H t).toEuclideanLin ψ = Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) • ψ := by
  let M : ℝ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    fun _ => (Matrix.toEuclideanCLM (𝕜 := ℂ) (-Complex.I • H)).restrictScalars ℝ
  have hM : Continuous M := continuous_const
  let w₁ : ℝ → EuclideanSpace ℂ ι := fun u => (exactEvolution H u).toEuclideanLin ψ
  let w₂ : ℝ → EuclideanSpace ℂ ι := fun u => Complex.exp (-Complex.I * (E : ℂ) * (u : ℂ)) • ψ
  have hw₁ : ∀ u, HasDerivAt w₁ (M u (w₁ u)) u := by
    intro u
    let ev : (Matrix ι ι ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
      { toFun := fun A => A.toEuclideanLin ψ
        map_add' := fun A B => by simp
        map_smul' := fun r A => by
          change (r • A).toEuclideanLin ψ = r • (A.toEuclideanLin ψ)
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A, map_smul, LinearMap.smul_apply,
            RCLike.real_smul_eq_coe_smul (K := ℂ)]
        cont := by
          have h1 := Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℂ)
          have h2 : Continuous (fun f : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι => f ψ) :=
            (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) ψ).continuous
          simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using h2.comp h1 }
    have hcomp : HasDerivAt w₁ (ev ((-Complex.I • H) * exactEvolution H u)) u :=
      ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exactEvolution H u)
    convert hcomp using 1
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (-Complex.I • H))
        ((exactEvolution H u).toEuclideanLin ψ) =
      ((-Complex.I • H) * exactEvolution H u).toEuclideanLin ψ
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, map_mul]
    rfl
  have hw₂ : ∀ u, HasDerivAt w₂ (M u (w₂ u)) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (E : ℂ) * (s : ℂ))
        (-Complex.I * (E : ℂ)) u := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-Complex.I * (E : ℂ))
      simpa [mul_assoc] using h1
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (E : ℂ) * (s : ℂ)))
        (Complex.exp (-Complex.I * (E : ℂ) * (u : ℂ)) * (-Complex.I * (E : ℂ))) u :=
      hlin.cexp
    have hsm : HasDerivAt w₂
        ((Complex.exp (-Complex.I * (E : ℂ) * (u : ℂ)) * (-Complex.I * (E : ℂ))) • ψ) u :=
      hexp.smul_const ψ
    convert hsm using 1
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (-Complex.I • H)) (w₂ u) = _
    rw [Matrix.toEuclideanCLM_apply, map_smul, map_smul, LinearMap.smul_apply, hψ, smul_smul,
      smul_smul]
    congr 1
    ring
  have h1 := TauCeti.eq_dysonSeriesLeft_apply hM hw₁ t
  have h2 := TauCeti.eq_dysonSeriesLeft_apply hM hw₂ t
  have h0 : w₁ 0 = w₂ 0 := by simp [w₁, w₂]
  change w₁ t = w₂ t
  rw [h1, h2, h0]

/-- First-order Lie-Trotter product formula `T(δt) = ∏_{n=1}^Γ exp(-i H_n δt)` (Eq. (1)). -/
noncomputable def trotterStep {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) : Matrix ι ι ℂ :=
  (List.ofFn (fun k => exactEvolution (H k) δt)).prod

/-- Characterization of `trotterStep`. -/
theorem trotterStep_eq {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) :
    trotterStep H δt = (List.ofFn (fun k => exactEvolution (H k) δt)).prod := by rfl

@[simp]
theorem trotterStep_zero {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) : trotterStep H 0 = 1 := by
  unfold trotterStep
  have h : List.ofFn (fun k : Fin Γ => exactEvolution (H k) 0) = List.replicate Γ 1 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [h, List.prod_replicate, one_pow]

/-- The first-order Lie-Trotter product of Hermitian layers is unitary. -/
theorem trotterStep_mem_unitaryGroup {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ k, (H k).IsHermitian) (δt : ℝ) :
    trotterStep H δt ∈ Matrix.unitaryGroup ι ℂ := by
  unfold trotterStep
  have hmem : ∀ U ∈ List.ofFn (fun k => exactEvolution (H k) δt),
      U ∈ Matrix.unitaryGroup ι ℂ := by
    intro U hU
    rw [List.mem_ofFn] at hU
    rcases hU with ⟨k, rfl⟩
    exact exactEvolution_mem_unitaryGroup (hH k) δt
  exact list_prod_mem hmem

/-- Two-layer product formula `T(δt) = exp(-i H₀ δt) * exp(-i H₁ δt)`. -/
theorem trotterStep_two (H : Fin 2 → Matrix ι ι ℂ) (δt : ℝ) :
    trotterStep H δt = exactEvolution (H 0) δt * exactEvolution (H 1) δt := by
  simp [trotterStep, List.ofFn_succ]

/-- Continuity of `trotterStep H`. -/
@[fun_prop]
theorem continuous_trotterStep {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) :
    Continuous (trotterStep H) := by
  unfold trotterStep
  induction Γ with
  | zero =>
    simpa [List.ofFn_zero] using continuous_const
  | succ n ih =>
    have hstep : (fun t : ℝ => (List.ofFn fun k : Fin (n + 1) => exactEvolution (H k) t).prod) =
        fun t : ℝ => exactEvolution (H 0) t *
          (List.ofFn fun k : Fin n => exactEvolution (H k.succ) t).prod := by
      ext t
      rw [List.ofFn_succ, List.prod_cons]
    rw [hstep]
    exact (continuous_exactEvolution (H 0)).mul (ih (fun k => H k.succ))

/-- Commutator parameter `α = ∑_{n > m} ‖[H_n, H_m]‖` from Lemma 2. -/
noncomputable def alphaParam {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) : ℝ :=
  ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then ‖comm (H n) (H m)‖ else 0

/-- Characterization of `alphaParam`. -/
theorem alphaParam_eq {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) :
    alphaParam H = ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then ‖comm (H n) (H m)‖ else 0 := by rfl

/-- Nested commutator parameter `β = ∑_{l ≥ n > m} ‖[H_l, [H_n, H_m]]‖` from Lemma 2. -/
noncomputable def betaParam {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) : ℝ :=
  ∑ l : Fin Γ, ∑ n : Fin Γ, ∑ m : Fin Γ,
    if m < n ∧ n ≤ l then ‖comm (H l) (comm (H n) (H m))‖ else 0

/-- Characterization of `betaParam`. -/
theorem betaParam_eq {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) :
    betaParam H = ∑ l : Fin Γ, ∑ n : Fin Γ, ∑ m : Fin Γ,
      if m < n ∧ n ≤ l then ‖comm (H l) (comm (H n) (H m))‖ else 0 := by rfl

/-- Composite Magnus parameter `h = α / 2 + (4 / 3) (β + 128 α ‖H‖) δt` from Lemma 2. -/
noncomputable def magnusHParam {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) : ℝ :=
  alphaParam H / 2 +
    (4 / 3 : ℝ) * (betaParam H + 128 * alphaParam H * ‖hamiltonianSum H‖) * δt

/-- Characterization of `magnusHParam`. -/
theorem magnusHParam_eq {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) :
    magnusHParam H δt = alphaParam H / 2 +
      (4 / 3 : ℝ) * (betaParam H + 128 * alphaParam H * ‖hamiltonianSum H‖) * δt := by rfl

theorem alphaParam_nonneg {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) : 0 ≤ alphaParam H := by
  refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
  split_ifs <;> positivity

theorem betaParam_nonneg {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) : 0 ≤ betaParam H := by
  refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun n _ =>
    Finset.sum_nonneg fun m _ => ?_
  split_ifs <;> positivity

theorem magnusHParam_nonneg {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) {δt : ℝ} (hδt : 0 ≤ δt) :
    0 ≤ magnusHParam H δt := by
  have hα := alphaParam_nonneg H
  have hβ := betaParam_nonneg H
  unfold magnusHParam
  positivity

/-- Norm bound `‖V‖ ≤ α / 2`. -/
theorem norm_firstOrderPerturb_le {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) :
    ‖firstOrderPerturb H‖ ≤ alphaParam H / 2 := by
  unfold firstOrderPerturb alphaParam
  rw [norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
  calc
    (1 / 2 : ℝ) * ‖∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0‖
        ≤ (1 / 2 : ℝ) * ∑ n : Fin Γ, ∑ m : Fin Γ,
            ‖if m < n then comm (H n) (H m) else 0‖ := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => norm_sum_le _ _)
    _ = (∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then ‖comm (H n) (H m)‖ else 0) / 2 := by
          have hsum : (∑ n : Fin Γ, ∑ m : Fin Γ, ‖if m < n then comm (H n) (H m) else 0‖) =
              ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then ‖comm (H n) (H m)‖ else 0 := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
            split_ifs <;> simp
          rw [hsum]
          ring

/-- Effective Hamiltonian `H̃(δt) = i log(T(δt)) / δt` (with `H̃(0) = H`) from Eq. (3). -/
noncomputable def effectiveHamiltonian {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) :
    Matrix ι ι ℂ :=
  if δt = 0 then hamiltonianSum H else (Complex.I / (δt : ℂ)) • NormedSpace.log (trotterStep H δt)

@[simp]
theorem effectiveHamiltonian_zero {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) :
    effectiveHamiltonian H 0 = hamiltonianSum H := by
  simp [effectiveHamiltonian]

theorem effectiveHamiltonian_of_ne_zero {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) {δt : ℝ}
    (hδt : δt ≠ 0) :
    effectiveHamiltonian H δt = (Complex.I / (δt : ℂ)) • NormedSpace.log (trotterStep H δt) := by
  simp [effectiveHamiltonian, hδt]

/-- Operator-norm Trotter error `Δ = ‖T(δt)^L - U(L δt)‖` (Section 2.1). -/
noncomputable def trotterOpError {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) (L : ℕ) : ℝ :=
  ‖trotterStep H δt ^ L - exactEvolution (hamiltonianSum H) ((L : ℝ) * δt)‖

/-- Characterization of `trotterOpError`. -/
theorem trotterOpError_eq {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) (L : ℕ) :
    trotterOpError H δt L =
      ‖trotterStep H δt ^ L - exactEvolution (hamiltonianSum H) ((L : ℝ) * δt)‖ := by rfl

/-- Single-step Trotter operator error `δ = ‖T(δt) - U(δt)‖`. -/
noncomputable def singleStepOpError {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) : ℝ :=
  ‖trotterStep H δt - exactEvolution (hamiltonianSum H) δt‖

/-- Characterization of `singleStepOpError`. -/
theorem singleStepOpError_eq {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (δt : ℝ) :
    singleStepOpError H δt = ‖trotterStep H δt - exactEvolution (hamiltonianSum H) δt‖ := by rfl

/-- Linear-in-`L` operator error bound `Δ ≤ L * δ` (Section 2.1). -/
theorem trotterOpError_le_mul_singleStep {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ k, (H k).IsHermitian) (δt : ℝ) (L : ℕ) :
    trotterOpError H δt L ≤ (L : ℝ) * singleStepOpError H δt := by
  unfold trotterOpError singleStepOpError
  rw [← exactEvolution_pow]
  exact norm_pow_sub_pow_le_of_unitary
    (trotterStep_mem_unitaryGroup hH δt)
    (exactEvolution_mem_unitaryGroup (isHermitian_hamiltonianSum hH) δt) L

/-- State overlap `⟨ψ | U† V | ψ⟩ = ⟨U ψ, V ψ⟩`. -/
noncomputable def stateOverlap (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℂ :=
  inner ℂ (U.toEuclideanLin ψ) (V.toEuclideanLin ψ)

/-- Characterization of `stateOverlap`. -/
theorem stateOverlap_eq (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    stateOverlap U V ψ = inner ℂ (U.toEuclideanLin ψ) (V.toEuclideanLin ψ) := by rfl

/-- Fidelity error `f = 1 - |⟨ψ | U† V | ψ⟩|²` (Section 2.1). -/
noncomputable def fidelityError (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  1 - ‖stateOverlap U V ψ‖ ^ 2

/-- Characterization of `fidelityError`. -/
theorem fidelityError_eq (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    fidelityError U V ψ = 1 - ‖stateOverlap U V ψ‖ ^ 2 := by rfl

/-- Phase error `θ = Arg(⟨ψ | U† V | ψ⟩)` (Section 2.1). -/
noncomputable def phaseError (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  Complex.arg (stateOverlap U V ψ)

/-- Characterization of `phaseError`. -/
theorem phaseError_eq (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    phaseError U V ψ = Complex.arg (stateOverlap U V ψ) := by rfl

/-- Euclidean distance error `ℰ = ‖(V - U) |ψ⟩‖₂` (Section 2.1). -/
noncomputable def euclideanStateError (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  ‖(V - U).toEuclideanLin ψ‖

/-- Characterization of `euclideanStateError`. -/
theorem euclideanStateError_eq (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    euclideanStateError U V ψ = ‖(V - U).toEuclideanLin ψ‖ := by rfl

/-- Overlap magnitude is at most `1` for unitaries and unit states. -/
theorem norm_stateOverlap_le_one {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖stateOverlap U V ψ‖ ≤ 1 := by
  unfold stateOverlap
  calc
    ‖inner ℂ (U.toEuclideanLin ψ) (V.toEuclideanLin ψ)‖
        ≤ ‖U.toEuclideanLin ψ‖ * ‖V.toEuclideanLin ψ‖ := norm_inner_le_norm _ _
    _ = ‖ψ‖ * ‖ψ‖ := by
        rw [norm_toEuclideanLin_unitary hU, norm_toEuclideanLin_unitary hV]
    _ = 1 := by rw [hψ, one_mul]

/-- The fidelity error lies in `[0, 1]` for unitaries and unit states. -/
theorem fidelityError_nonneg {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    0 ≤ fidelityError U V ψ := by
  unfold fidelityError
  have h := norm_stateOverlap_le_one hU hV hψ
  nlinarith [norm_nonneg (stateOverlap U V ψ)]

theorem fidelityError_le_one (U V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    fidelityError U V ψ ≤ 1 := by
  unfold fidelityError
  linarith [sq_nonneg ‖stateOverlap U V ψ‖]

/-- Euclidean state error is bounded by the operator norm distance `ℰ ≤ ‖V - U‖`. -/
theorem euclideanStateError_le_opNorm (U V : Matrix ι ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : euclideanStateError U V ψ ≤ ‖V - U‖ := by
  unfold euclideanStateError
  have h := Matrix.l2_opNorm_mulVec (V - U) ψ
  have heq : (EuclideanSpace.equiv ι ℂ).symm ((V - U) *ᵥ ψ) = (V - U).toEuclideanLin ψ := rfl
  rw [heq, hψ, mul_one] at h
  exact h

/-- Adiabatic error upper bound functional `𝒢(T, H)` from Lemma 4 (`main.tex:266-268`). -/
noncomputable def adiabaticBound (T : ℝ) (H : ℝ → Matrix ι ι ℂ) (gap : ℝ → ℝ) : ℝ :=
  (‖deriv H 0‖ / gap 0 ^ 2 + ‖deriv H 1‖ / gap 1 ^ 2) / T +
    (∫ s in (0 : ℝ)..1, (‖deriv (deriv H) s‖ / gap s ^ 2 + 7 * ‖deriv H s‖ ^ 2 / gap s ^ 3)) / T

/-- Characterization of `adiabaticBound`. -/
theorem adiabaticBound_eq (T : ℝ) (H : ℝ → Matrix ι ι ℂ) (gap : ℝ → ℝ) :
    adiabaticBound T H gap =
      (‖deriv H 0‖ / gap 0 ^ 2 + ‖deriv H 1‖ / gap 1 ^ 2) / T +
        (∫ s in (0 : ℝ)..1,
          (‖deriv (deriv H) s‖ / gap s ^ 2 + 7 * ‖deriv H s‖ ^ 2 / gap s ^ 3)) / T := by rfl

/-- Continuous adiabatic evolution `A_T(s) = exp_𝒯(-i T ∫_0^s H(u) du)` for `s ∈ [0, 1]`, solving
`d/ds A_T(s) = -i T H(s) A_T(s)`, `A_T(0) = 1`. The argument of `H` is clamped to `[0, 1]` so that
only continuity of `H` on `[0, 1]` is needed. -/
noncomputable def adiabaticEvolution (H : ℝ → Matrix ι ι ℂ) (T s : ℝ) : Matrix ι ι ℂ :=
  TauCeti.dysonSeriesLeft (fun u : ℝ => (-Complex.I * (T : ℂ)) • H (max 0 (min 1 u))) s

/-- Characterization of `adiabaticEvolution`. -/
theorem adiabaticEvolution_eq (H : ℝ → Matrix ι ι ℂ) (T s : ℝ) :
    adiabaticEvolution H T s =
      TauCeti.dysonSeriesLeft (fun u : ℝ => (-Complex.I * (T : ℂ)) • H (max 0 (min 1 u))) s := by
  rfl

/-- Initial condition `A_T(0) = 1` for continuous adiabatic evolution. -/
@[simp]
theorem adiabaticEvolution_zero (H : ℝ → Matrix ι ι ℂ) (T : ℝ) :
    adiabaticEvolution H T 0 = 1 := by
  unfold adiabaticEvolution
  exact TauCeti.dysonSeriesLeft_zero _

/-- The continuous adiabatic evolution satisfies `d/ds A_T(s) = (-i T) H(s) A_T(s)` on `[0, 1]`. -/
theorem hasDerivAt_adiabaticEvolution_of_mem {H : ℝ → Matrix ι ι ℂ}
    (hcont : ContinuousOn H (Set.Icc (0 : ℝ) 1)) (T : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (adiabaticEvolution H T)
      (((-Complex.I * (T : ℂ)) • H s) * adiabaticEvolution H T s) s := by
  unfold adiabaticEvolution
  let c : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hc_cont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hc_maps : Set.MapsTo c Set.univ (Set.Icc (0 : ℝ) 1) := fun u _ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hHc : Continuous (fun u => H (c u)) :=
    hcont.comp_continuous hc_cont (fun u => hc_maps (Set.mem_univ u))
  have hp : Continuous (fun u : ℝ => (-Complex.I * (T : ℂ)) • H (c u)) :=
    hHc.const_smul (-Complex.I * (T : ℂ))
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft hp s
  have hcs : c s = s := by simp [c, min_eq_right hs.2, max_eq_right hs.1]
  simpa [c, hcs] using hd

/-- The continuous adiabatic evolution operator is unitary whenever `H(u)` is continuous and
Hermitian on `[0, 1]`. -/
theorem adiabaticEvolution_mem_unitaryGroup {H : ℝ → Matrix ι ι ℂ}
    (hcont : ContinuousOn H (Set.Icc (0 : ℝ) 1))
    (hH : ∀ u ∈ Set.Icc (0 : ℝ) 1, (H u).IsHermitian) (T s : ℝ) :
    adiabaticEvolution H T s ∈ Matrix.unitaryGroup ι ℂ := by
  unfold adiabaticEvolution
  let c : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hc_cont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hc_mem : ∀ u, c u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set p : ℝ → Matrix ι ι ℂ := fun u => (-Complex.I * (T : ℂ)) • H (c u)
  have hp : Continuous p :=
    (hcont.comp_continuous hc_cont hc_mem).const_smul (-Complex.I * (T : ℂ))
  have hskew : ∀ u, star (p u) = -p u := by
    intro u
    change (p u)ᴴ = -p u
    simp only [p, Matrix.conjTranspose_smul, (hH (c u) (hc_mem u)).eq]
    rw [← neg_smul]
    congr 1
    simp
  have hop : MulOpposite.op (TauCeti.dysonSeriesLeft p s) =
      TauCeti.dysonSeries (fun u => MulOpposite.op (p u)) s :=
    TauCeti.op_dysonSeriesLeft p s
  have hp_op : Continuous (fun u => MulOpposite.op (p u)) :=
    MulOpposite.continuous_op.comp hp
  have hskew_op : ∀ u, star (MulOpposite.op (p u)) = -MulOpposite.op (p u) := by
    intro u
    rw [← MulOpposite.op_star, hskew u, MulOpposite.op_neg]
  have hmem := TauCeti.dysonSeries_mem_unitary hp_op hskew_op s
  rw [← hop, Unitary.mem_iff] at hmem
  rw [Matrix.mem_unitaryGroup_iff']
  have h1 : MulOpposite.op (star (TauCeti.dysonSeriesLeft p s) * TauCeti.dysonSeriesLeft p s) =
      MulOpposite.op 1 := by
    rw [MulOpposite.op_mul, MulOpposite.op_star]
    exact hmem.2
  exact MulOpposite.op_injective h1

/-- Single Trotterized adiabatic step `U^t(s) = exp(-i δt (1 - s) H_i) exp(-i δt s H_f)`
(Eq. (16)). -/
noncomputable def trotterAdiabaticStep (H_i H_f : Matrix ι ι ℂ) (δt s : ℝ) : Matrix ι ι ℂ :=
  exactEvolution H_i ((1 - s) * δt) * exactEvolution H_f (s * δt)

/-- Characterization of `trotterAdiabaticStep`. -/
theorem trotterAdiabaticStep_eq (H_i H_f : Matrix ι ι ℂ) (δt s : ℝ) :
    trotterAdiabaticStep H_i H_f δt s =
      exactEvolution H_i ((1 - s) * δt) * exactEvolution H_f (s * δt) := by rfl

/-- Each Trotterized adiabatic step is unitary when `H_i, H_f` are Hermitian. -/
theorem trotterAdiabaticStep_mem_unitaryGroup {H_i H_f : Matrix ι ι ℂ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian) (δt s : ℝ) :
    trotterAdiabaticStep H_i H_f δt s ∈ Matrix.unitaryGroup ι ℂ := by
  unfold trotterAdiabaticStep
  exact Submonoid.mul_mem _ (exactEvolution_mem_unitaryGroup hHi _)
    (exactEvolution_mem_unitaryGroup hHf _)

/-- Time-ordered discretized adiabatic evolution `A_d = U_M ⋯ U_2 U_1`, where
`U_a = exp(-i H(a/M) (T/M))` (Eq. (15)). -/
noncomputable def discreteAdiabaticEvolution (H_i H_f : Matrix ι ι ℂ) (T : ℝ) (M : ℕ) :
    Matrix ι ι ℂ :=
  (List.ofFn (fun a : Fin M =>
    exactEvolution (linearAdiabaticPath H_i H_f (((a : ℕ) + 1 : ℝ) / (M : ℝ)))
      (T / (M : ℝ)))).reverse.prod

/-- Characterization of `discreteAdiabaticEvolution`. -/
theorem discreteAdiabaticEvolution_eq (H_i H_f : Matrix ι ι ℂ) (T : ℝ) (M : ℕ) :
    discreteAdiabaticEvolution H_i H_f T M =
      (List.ofFn (fun a : Fin M =>
        exactEvolution (linearAdiabaticPath H_i H_f (((a : ℕ) + 1 : ℝ) / (M : ℝ)))
          (T / (M : ℝ)))).reverse.prod := by rfl

/-- Discretized adiabatic evolution is unitary when `H_i, H_f` are Hermitian. -/
theorem discreteAdiabaticEvolution_mem_unitaryGroup {H_i H_f : Matrix ι ι ℂ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian) (T : ℝ) (M : ℕ) :
    discreteAdiabaticEvolution H_i H_f T M ∈ Matrix.unitaryGroup ι ℂ := by
  unfold discreteAdiabaticEvolution
  refine list_prod_mem fun U hU => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hU
  rcases hU with ⟨a, rfl⟩
  exact exactEvolution_mem_unitaryGroup (isHermitian_linearAdiabaticPath hHi hHf _) _

/-- Time-ordered Trotterized digital adiabatic evolution `A_t = U^t_M ⋯ U^t_2 U^t_1`, where
`U^t_a = U^t(a/M)` (Eq. (16)). -/
noncomputable def trotterAdiabaticEvolution (H_i H_f : Matrix ι ι ℂ) (T : ℝ) (M : ℕ) :
    Matrix ι ι ℂ :=
  (List.ofFn (fun a : Fin M =>
    trotterAdiabaticStep H_i H_f (T / (M : ℝ)) (((a : ℕ) + 1 : ℝ) / (M : ℝ)))).reverse.prod

/-- Characterization of `trotterAdiabaticEvolution`. -/
theorem trotterAdiabaticEvolution_eq (H_i H_f : Matrix ι ι ℂ) (T : ℝ) (M : ℕ) :
    trotterAdiabaticEvolution H_i H_f T M =
      (List.ofFn (fun a : Fin M =>
        trotterAdiabaticStep H_i H_f (T / (M : ℝ))
          (((a : ℕ) + 1 : ℝ) / (M : ℝ)))).reverse.prod := by rfl

/-- Trotterized digital adiabatic evolution is unitary when `H_i, H_f` are Hermitian. -/
theorem trotterAdiabaticEvolution_mem_unitaryGroup {H_i H_f : Matrix ι ι ℂ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian) (T : ℝ) (M : ℕ) :
    trotterAdiabaticEvolution H_i H_f T M ∈ Matrix.unitaryGroup ι ℂ := by
  unfold trotterAdiabaticEvolution
  refine list_prod_mem fun U hU => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hU
  rcases hU with ⟨a, rfl⟩
  exact trotterAdiabaticStep_mem_unitaryGroup hHi hHf _ _

/-- Effective Hamiltonian `H̃(s) = i log(U^t(s)) / δt` for digital adiabatic simulation
(Eq. (17)). -/
noncomputable def dasEffectiveHamiltonian (H_i H_f : Matrix ι ι ℂ) (δt s : ℝ) : Matrix ι ι ℂ :=
  if δt = 0 then linearAdiabaticPath H_i H_f s
  else (Complex.I / (δt : ℂ)) • NormedSpace.log (trotterAdiabaticStep H_i H_f δt s)

/-- Characterization of `dasEffectiveHamiltonian` at `δt = 0`. -/
@[simp]
theorem dasEffectiveHamiltonian_zero (H_i H_f : Matrix ι ι ℂ) (s : ℝ) :
    dasEffectiveHamiltonian H_i H_f 0 s = linearAdiabaticPath H_i H_f s := by
  simp [dasEffectiveHamiltonian]

/-- Characterization of `dasEffectiveHamiltonian` for `δt ≠ 0`. -/
theorem dasEffectiveHamiltonian_of_ne_zero (H_i H_f : Matrix ι ι ℂ) {δt : ℝ} (hδt : δt ≠ 0)
    (s : ℝ) :
    dasEffectiveHamiltonian H_i H_f δt s =
      (Complex.I / (δt : ℂ)) • NormedSpace.log (trotterAdiabaticStep H_i H_f δt s) := by
  simp [dasEffectiveHamiltonian, hδt]

end Normed

end Papers.arxiv_2102_12655

end
