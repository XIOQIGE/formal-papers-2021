module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Gavorová, "Topologically-driven
   impossibility of superposing unknown states", arXiv:2111.02391v1,
   https://arxiv.org/abs/2111.02391v1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Normalize
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.Complex.Circle
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Shared Quantum-State, Trace-Norm, and Circuit Definitions for `arXiv:2111.02391v1`

Core definitions and trace-norm inequalities for the formalization of Zuzana Gavorová,
*Topologically-driven impossibility of superposing unknown states* (`arXiv:2111.02391v1`,
compiled source `main.tex`).

## Main definitions

* `Papers.arxiv_2111_02391.pureStates`: the space `D_pure(H)` of pure density matrices
  `|u⟩⟨u|` for unit vectors `u ∈ EuclideanSpace ℂ ι`.
* `Papers.arxiv_2111_02391.nonzeroPosSemidef`: the space `D_+(H)` of nonzero positive
  semidefinite operators (`ρ ≥ 0` with `tr(ρ) > 0`).
* `Papers.arxiv_2111_02391.kronPow`: the `N`-fold tensor power `ρ^{⊗ N}` of a matrix.
* `Papers.arxiv_2111_02391.IsVecMap`: canonical pure-state vector lift (`eq_vec`).
* `Papers.arxiv_2111_02391.superposVec`, `Papers.arxiv_2111_02391.superposState`:
  Definition 1 (`eq_superpos`) for superpositions `α e^{iφ} |u⟩ + β |v⟩`.
* `Papers.arxiv_2111_02391.PostselectionCircuit`: unitary circuit with ancilla and nonzero-trace
  postselection (`eq:prop_superpos`).
* `Papers.arxiv_2111_02391.MultiOutcomeCircuit`: unitary circuit with multi-outcome ancilla
  measurement (`thm_random_possible`, `def_approxrandsup`).

## Main results

* `Papers.arxiv_2111_02391.norm_inner_le_traceNorm`: `|⟨w | X | u⟩| ≤ ‖w‖ ‖u‖ ‖X‖_tr`.
* `Papers.arxiv_2111_02391.traceNorm_pureState_sub`:
  `‖|u⟩⟨u| - |w⟩⟨w|‖_tr = 2 √(1 - |⟨u | w⟩|²)` (`eq:close_to_1`).
* `Papers.arxiv_2111_02391.traceNorm_kronPow_sub_le`:
  `‖ρ^{⊗ N} - σ^{⊗ N}‖_tr ≤ N ‖ρ - σ‖_tr`.
* `Papers.arxiv_2111_02391.traceNorm_of_isDensityMatrix`,
  `Papers.arxiv_2111_02391.traceNorm_pureState_sub_le`, and
  `Papers.arxiv_2111_02391.traceNorm_normalizeDensity_sub_le` (`eq:renormalised_vs_not`).
-/

public section

namespace Papers.arxiv_2111_02391

open Matrix Finset Metric Topology
open scoped Kronecker ComplexOrder MatrixOrder

universe u

/-! ### Pure states and nonzero positive semidefinite operators -/

section PureStates

variable {ι : Type*}

/-- The space `D_pure(H)` of pure density operators `|u⟩⟨u|` for unit vectors `u ∈ ℂ^ι`. -/
noncomputable def pureStates (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  Set.range (fun u : sphere (0 : EuclideanSpace ℂ ι) 1 ↦ Cslib.Quantum.pureState u.1)

/-- The outer-product map `π : S(ℂ^ι) → D_pure(ℂ^ι)` sending a unit vector `u` to `|u⟩⟨u|`. -/
noncomputable def pureStateOfSphere [Fintype ι] (u : sphere (0 : EuclideanSpace ℂ ι) 1) :
    pureStates ι :=
  ⟨Cslib.Quantum.pureState u.1, u, rfl⟩

@[simp]
theorem pureStateOfSphere_val [Fintype ι] (u : sphere (0 : EuclideanSpace ℂ ι) 1) :
    (pureStateOfSphere u).1 = Cslib.Quantum.pureState u.1 := by
  unfold pureStateOfSphere
  rfl

theorem mem_pureStates_iff [Fintype ι] {ρ : Matrix ι ι ℂ} :
    ρ ∈ pureStates ι ↔ ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ Cslib.Quantum.pureState u = ρ := by
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    exact ⟨u, by simpa [mem_sphere_zero_iff_norm] using hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, by simpa [mem_sphere_zero_iff_norm] using hu⟩, rfl⟩

theorem pureState_mem_pureStates [Fintype ι] {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    Cslib.Quantum.pureState u ∈ pureStates ι :=
  mem_pureStates_iff.mpr ⟨u, hu, rfl⟩

theorem pureStateOfSphere_surjective [Fintype ι] :
    Function.Surjective (pureStateOfSphere (ι := ι)) := by
  rintro ⟨ρ, u, rfl⟩
  exact ⟨u, rfl⟩

/-- The pure-state map `u ↦ |u⟩⟨u|` is continuous on `EuclideanSpace ℂ ι`. -/
@[fun_prop]
theorem continuous_pureState : Continuous (Cslib.Quantum.pureState (ι := ι)) := by
  have heq : Cslib.Quantum.pureState (ι := ι) = fun u i j ↦ u.ofLp i * star (u.ofLp j) :=
    funext fun u ↦ by ext i j; exact Cslib.Quantum.pureState_apply u i j
  rw [heq]
  have h : Continuous (fun u : EuclideanSpace ℂ ι ↦ fun i j : ι ↦ u.ofLp i * star (u.ofLp j)) := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    have hi : Continuous (fun u : EuclideanSpace ℂ ι ↦ u.ofLp i) :=
      PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i
    have hj : Continuous (fun u : EuclideanSpace ℂ ι ↦ star (u.ofLp j)) :=
      continuous_star.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) j)
    exact hi.mul hj
  exact h

/-- The outer-product map `S(ℂ^ι) → D_pure(ℂ^ι)` is continuous. -/
@[fun_prop]
theorem continuous_pureStateOfSphere [Fintype ι] : Continuous (pureStateOfSphere (ι := ι)) :=
  (continuous_pureState.comp continuous_subtype_val).subtype_mk _

/-- Every pure state in `D_pure(H)` is a density matrix. -/
theorem isDensityMatrix_of_mem_pureStates [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ pureStates ι) :
    Cslib.Quantum.IsDensityMatrix ρ := by
  obtain ⟨u, hu, rfl⟩ := mem_pureStates_iff.mp hρ
  exact Cslib.Quantum.isDensityMatrix_pureState hu

/-- The space `D_pure(H)` is compact as the continuous image of the finite-dimensional sphere. -/
theorem isCompact_pureStates [Fintype ι] : IsCompact (pureStates ι) := by
  have hcs : IsCompact (sphere (0 : EuclideanSpace ℂ ι) 1) :=
    isCompact_sphere (0 : EuclideanSpace ℂ ι) 1
  have : CompactSpace (sphere (0 : EuclideanSpace ℂ ι) 1) := isCompact_iff_compactSpace.mp hcs
  exact isCompact_range (continuous_pureState.comp continuous_subtype_val)

/-- `D_pure(H)` is nonempty whenever `ι` is nonempty. -/
theorem nonempty_pureStates [Fintype ι] [Nonempty ι] : (pureStates ι).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨Cslib.Quantum.pureState (EuclideanSpace.single i₀ (1 : ℂ)),
    pureState_mem_pureStates (by simp)⟩

/-- Two vectors (the first normalized) determine the same pure state if and only if they differ by
a unit complex phase. -/
theorem pureState_eq_pureState_iff [Fintype ι] {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    Cslib.Quantum.pureState u = Cslib.Quantum.pureState v ↔
      ∃ c : sphere (0 : ℂ) 1, (c : ℂ) • v = u := by
  constructor
  · intro h
    have hu0 : u ≠ 0 := by intro h0; simp [h0] at hu
    have hex : ∃ j : ι, u.ofLp j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu0
      ext j
      exact hall j
    obtain ⟨j, hj⟩ := hex
    have hdiag : u.ofLp j * star (u.ofLp j) = v.ofLp j * star (v.ofLp j) := by
      have := congrFun (congrFun h j) j
      simpa [Cslib.Quantum.pureState_apply] using this
    have hnorm_eq : ‖u.ofLp j‖ = ‖v.ofLp j‖ := by
      have hsq : ‖u.ofLp j‖ ^ 2 = ‖v.ofLp j‖ ^ 2 := by
        have hre := congrArg Complex.re hdiag
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re] at hre
        exact hre
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let c : ℂ := star (v.ofLp j) / star (u.ofLp j)
    have hc_norm : ‖c‖ = 1 := by
      simp only [c, norm_div, norm_star, ← hnorm_eq]
      exact div_self (norm_ne_zero_iff.mpr hj)
    refine ⟨⟨c, by simpa [mem_sphere_zero_iff_norm] using hc_norm⟩, ?_⟩
    ext i
    have hij := congrFun (congrFun h i) j
    simp only [Cslib.Quantum.pureState_apply] at hij
    have hstar : star (u.ofLp j) ≠ 0 := star_ne_zero.mpr hj
    change c * v.ofLp i = u.ofLp i
    dsimp only [c]
    rw [div_mul_eq_mul_div, mul_comm (star (v.ofLp j)), ← hij, mul_div_cancel_right₀ _ hstar]
  · rintro ⟨c, rfl⟩
    exact Cslib.Quantum.pureState_smul_of_norm_eq_one c.1 (by simp) v

/-- The space `D_+(H)` of nonzero positive semidefinite operators (`ρ ≥ 0` and `tr(ρ) > 0`),
modelling outputs of postselection circuits with strictly positive success probability. -/
def nonzeroPosSemidef (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {ρ : Matrix ι ι ℂ | ρ.PosSemidef ∧ 0 < ρ.trace.re}

theorem mem_nonzeroPosSemidef_iff_ne_zero [Fintype ι] {ρ : Matrix ι ι ℂ} :
    ρ ∈ nonzeroPosSemidef ι ↔ ρ.PosSemidef ∧ ρ ≠ 0 := by
  constructor
  · rintro ⟨hpsd, htr⟩
    refine ⟨hpsd, fun h0 ↦ ?_⟩
    simp [h0] at htr
  · rintro ⟨hpsd, hne⟩
    refine ⟨hpsd, ?_⟩
    have hnn := Complex.nonneg_iff.mp hpsd.trace_nonneg
    rcases lt_or_eq_of_le hnn.1 with hlt | heq
    · exact hlt
    · exfalso
      apply hne
      exact hpsd.trace_eq_zero_iff.mp (Complex.ext heq.symm hnn.2.symm)

theorem trace_ne_zero_of_mem_nonzeroPosSemidef [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ ∈ nonzeroPosSemidef ι) : ρ.trace ≠ 0 := by
  intro h
  have : ρ.trace.re = 0 := congrArg Complex.re h
  linarith [hρ.2]

private theorem trace_eq_ofReal_re_of_posSemidef [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : ρ.trace = (ρ.trace.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm

/-- Trace is continuous on `Matrix ι ι ℂ`. -/
@[fun_prop]
theorem continuous_trace [Fintype ι] : Continuous (Matrix.trace (n := ι) (R := ℂ)) := by
  unfold Matrix.trace Matrix.diag
  fun_prop

/-- Normalizing a nonzero positive semidefinite operator by its trace is continuous on `D_+(H)`. -/
@[fun_prop]
theorem continuous_normalizeDensityOn [Fintype ι] :
    Continuous (fun ρ : nonzeroPosSemidef ι ↦ Cslib.Quantum.normalizeDensity ρ.1) := by
  have heq : (fun ρ : nonzeroPosSemidef ι ↦ Cslib.Quantum.normalizeDensity ρ.1) =
      fun ρ : nonzeroPosSemidef ι ↦ (ρ.1.trace.re)⁻¹ • ρ.1 :=
    funext fun ρ ↦ Cslib.Quantum.normalizeDensity_apply ρ.1
  rw [heq]
  have htr : Continuous (fun ρ : nonzeroPosSemidef ι ↦ (ρ.1.trace.re : ℝ)) :=
    Complex.continuous_re.comp (continuous_trace.comp continuous_subtype_val)
  have hinv : Continuous (fun ρ : nonzeroPosSemidef ι ↦ (ρ.1.trace.re)⁻¹) :=
    htr.inv₀ fun ρ ↦ ne_of_gt ρ.2.2
  exact hinv.smul continuous_subtype_val

/-- For `ρ ∈ D_+(H)`, `normalizeDensity ρ` coincides with `(ρ.trace)⁻¹ • ρ`. -/
theorem normalizeDensity_eq_inv_trace_smul [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    Cslib.Quantum.normalizeDensity ρ = (ρ.trace)⁻¹ • ρ := by
  rw [Cslib.Quantum.normalizeDensity_apply, trace_eq_ofReal_re_of_posSemidef hρ]
  ext i j
  simp [Complex.real_smul]

end PureStates

/-! ### Tensor powers of matrices and trace-norm properties -/

section TraceNorm

variable {ι κ : Type*}

/-- The `N`-fold Kronecker tensor power `ρ^{⊗ N}` of a matrix `ρ : Matrix ι ι ℂ`. -/
def kronPow (N : ℕ) (ρ : Matrix ι ι ℂ) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  fun a b ↦ ∏ k : Fin N, ρ (a k) (b k)

@[simp]
theorem kronPow_apply (N : ℕ) (ρ : Matrix ι ι ℂ) (a b : Fin N → ι) :
    kronPow N ρ a b = ∏ k : Fin N, ρ (a k) (b k) := by
  unfold kronPow
  rfl

/-- The `N`-fold tensor power map `ρ ↦ ρ^{⊗ N}` is continuous. -/
@[fun_prop]
theorem continuous_kronPow (N : ℕ) : Continuous (kronPow (ι := ι) N) := by
  have h : Continuous (fun ρ : Matrix ι ι ℂ ↦ fun a b : Fin N → ι ↦ ∏ k : Fin N, ρ (a k) (b k)) :=
    by
      rw [continuous_pi_iff]
      intro a
      rw [continuous_pi_iff]
      intro b
      fun_prop
  exact h

/-- Tensor power of a pure state equals the pure state of the tensor-power vector. -/
theorem kronPow_pureState (N : ℕ) (u : EuclideanSpace ℂ ι) :
    kronPow N (Cslib.Quantum.pureState u) =
      Cslib.Quantum.pureState (WithLp.toLp 2 fun a : Fin N → ι ↦ ∏ k, u.ofLp (a k)) := by
  ext a b
  simp only [kronPow_apply, Cslib.Quantum.pureState_apply, star_prod, Finset.prod_mul_distrib]

/-- Kronecker product of two positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_kronecker [Finite ι] [Finite κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hCD : A ⊗ₖ B = (C ⊗ₖ D)ᴴ * (C ⊗ₖ D) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, ← hC, ← hD]
  rw [hCD]
  exact posSemidef_conjTranspose_mul_self (C ⊗ₖ D)

/-- Reindexing a positive semidefinite matrix by an equivalence preserves positive
semidefiniteness. -/
private theorem posSemidef_reindex {α β : Type*} (e : α ≃ β)
    {A : Matrix α α ℂ} (hA : A.PosSemidef) : (Matrix.reindex e e A).PosSemidef := by
  simpa [Matrix.reindex_apply] using hA.submatrix e.symm

/-- `kronPow` splits off its first factor via `Fin.consEquiv`. -/
theorem kronPow_succ_reindex (N : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix.reindex (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ι))
      (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ι)) (ρ ⊗ₖ kronPow N ρ) = kronPow (N + 1) ρ := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    kronPow_apply, Fin.prod_univ_succ]
  rfl

/-- `kronPow 0 ρ` is the `1 × 1` identity matrix on `Fin 0 → ι`. -/
theorem kronPow_zero (ρ : Matrix ι ι ℂ) :
    kronPow 0 ρ = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
  ext a b
  have hab : a = b := funext fun k ↦ Fin.elim0 k
  subst hab
  simp [kronPow_apply]

/-- Tensor powers preserve positive semidefiniteness. -/
theorem posSemidef_kronPow [Finite ι] (N : ℕ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (kronPow N ρ).PosSemidef := by
  induction N with
  | zero =>
    rw [kronPow_zero]
    exact PosSemidef.one
  | succ N ih =>
    rw [← kronPow_succ_reindex N ρ]
    exact posSemidef_reindex _ (posSemidef_kronecker hρ ih)

/-- Trace of a Kronecker product is the product of traces. -/
theorem trace_kronecker [Fintype ι] [Fintype κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul_sum]

/-- Trace of `kronPow N ρ` equals `ρ.trace ^ N`. -/
theorem trace_kronPow [Fintype ι] (N : ℕ) (ρ : Matrix ι ι ℂ) :
    (kronPow N ρ).trace = ρ.trace ^ N := by
  induction N with
  | zero =>
    rw [kronPow_zero, pow_zero]
    simp [Matrix.trace]
  | succ N ih =>
    rw [← kronPow_succ_reindex N ρ]
    have htr : (Matrix.reindex (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ι))
        (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ι)) (ρ ⊗ₖ kronPow N ρ)).trace =
        (ρ ⊗ₖ kronPow N ρ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ι)).symm.sum_comp
        (fun x ↦ (ρ ⊗ₖ kronPow N ρ) x x)
    rw [htr, trace_kronecker, ih, pow_succ']

/-- Tensor powers preserve density matrices. -/
theorem isDensityMatrix_kronPow [Fintype ι] (N : ℕ) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : Cslib.Quantum.IsDensityMatrix (kronPow N ρ) :=
  ⟨posSemidef_kronPow N hρ.posSemidef, by rw [trace_kronPow, hρ.trace_eq_one, one_pow]⟩

/-- The trace norm of a positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_of_posSemidef [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    H.traceNorm = H.trace.re := by
  unfold Matrix.traceNorm
  have hsqrt : CFC.sqrt (Hᴴ * H) = H := by
    apply CFC.sqrt_unique _ hH.nonneg
    rw [hH.isHermitian.eq]
  rw [hsqrt]

/-- The trace norm of a density matrix is `1`. -/
theorem traceNorm_of_isDensityMatrix [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : ρ.traceNorm = 1 := by
  rw [traceNorm_of_posSemidef hρ.posSemidef, hρ.trace_eq_one, Complex.one_re]

/-- Reindexing a square matrix by an equivalence preserves its trace norm. -/
theorem traceNorm_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) : (Matrix.reindex e e A).traceNorm = A.traceNorm := by
  let U : Matrix β α ℂ := Matrix.of fun b a ↦ if e a = b then 1 else 0
  have hU_apply : ∀ b a, U b a = if e a = b then 1 else 0 := fun _ _ ↦ rfl
  have hU : Uᴴ * U = 1 := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e a₁)]
    · rw [conjTranspose_apply, hU_apply, hU_apply]
      by_cases h : a₁ = a₂
      · subst h; simp
      · have he : e a₂ ≠ e a₁ := fun h' ↦ h (e.injective h').symm
        simp [h, he]
    · intro b _ hb
      rw [conjTranspose_apply, hU_apply, ite_eq_right (Ne.symm hb), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconj : U * A * Uᴴ = Matrix.reindex e e A := by
    ext b₁ b₂
    rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e.symm b₂)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b₁)]
      · rw [conjTranspose_apply, hU_apply, hU_apply]
        simp
      · intro a₁ _ ha₁
        rw [hU_apply, ite_eq_right (fun h ↦ ha₁ (e.eq_symm_apply.mpr h)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₂ _ ha₂
      rw [conjTranspose_apply, hU_apply, ite_eq_right (fun h ↦ ha₂ (e.eq_symm_apply.mpr h)),
        star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hconj]
  exact Matrix.traceNorm_isometry_conj hU A

/-- Trace norm is multiplicative under Kronecker products. -/
theorem traceNorm_kronecker [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  let HA := CFC.sqrt (Aᴴ * A)
  let HB := CFC.sqrt (Bᴴ * B)
  have hHA : HA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hHB : HB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = HA ⊗ₖ HB := by
    apply CFC.sqrt_unique _ (posSemidef_kronecker hHA hHB).nonneg
    rw [← mul_kronecker_mul, conjTranspose_kronecker, ← mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg]
  unfold Matrix.traceNorm
  rw [hsqrt, trace_kronecker, Complex.mul_re,
    (Complex.nonneg_iff.mp hHA.trace_nonneg).2.symm,
    (Complex.nonneg_iff.mp hHB.trace_nonneg).2.symm, mul_zero, sub_zero]

/-- Subadditivity of trace norm on `N`-fold tensor powers of density matrices:
`‖ρ^{⊗ N} - σ^{⊗ N}‖_tr ≤ N ‖ρ - σ‖_tr`. -/
theorem traceNorm_kronPow_sub_le [Fintype ι] [DecidableEq ι] (N : ℕ) {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    (kronPow N ρ - kronPow N σ).traceNorm ≤ (N : ℝ) * (ρ - σ).traceNorm := by
  induction N with
  | zero =>
    rw [kronPow_zero, kronPow_zero, sub_self, Matrix.traceNorm_zero]
    simp
  | succ N ih =>
    have hsplit : kronPow (N + 1) ρ - kronPow (N + 1) σ =
        Matrix.reindex (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ι))
          (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ι))
          ((ρ - σ) ⊗ₖ kronPow N ρ + σ ⊗ₖ (kronPow N ρ - kronPow N σ)) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, kronPow_apply, Fin.prod_univ_succ]
      change ρ (a 0) (b 0) * (∏ i : Fin N, ρ (a i.succ) (b i.succ)) -
          σ (a 0) (b 0) * (∏ i : Fin N, σ (a i.succ) (b i.succ)) =
        (ρ (a 0) (b 0) - σ (a 0) (b 0)) * (∏ i : Fin N, ρ (a i.succ) (b i.succ)) +
          σ (a 0) (b 0) * ((∏ i : Fin N, ρ (a i.succ) (b i.succ)) -
            ∏ i : Fin N, σ (a i.succ) (b i.succ))
      ring
    rw [hsplit, traceNorm_reindex]
    calc
      ((ρ - σ) ⊗ₖ kronPow N ρ + σ ⊗ₖ (kronPow N ρ - kronPow N σ)).traceNorm
          ≤ ((ρ - σ) ⊗ₖ kronPow N ρ).traceNorm +
              (σ ⊗ₖ (kronPow N ρ - kronPow N σ)).traceNorm := Matrix.traceNorm_add_le _ _
      _ = (ρ - σ).traceNorm * (kronPow N ρ).traceNorm +
            σ.traceNorm * (kronPow N ρ - kronPow N σ).traceNorm := by
        rw [traceNorm_kronecker, traceNorm_kronecker]
      _ = (ρ - σ).traceNorm + (kronPow N ρ - kronPow N σ).traceNorm := by
        rw [traceNorm_of_isDensityMatrix (isDensityMatrix_kronPow N hρ),
          traceNorm_of_isDensityMatrix hσ, mul_one, one_mul]
      _ ≤ (ρ - σ).traceNorm + (N : ℝ) * (ρ - σ).traceNorm := add_le_add_right ih _
      _ = ((N + 1 : ℕ) : ℝ) * (ρ - σ).traceNorm := by push_cast; ring

/-- Trace norm of a rank-one outer product `|p⟩⟨q|` equals `‖p‖ * ‖q‖`. -/
theorem traceNorm_vecMulVec [Fintype ι] [DecidableEq ι] (p q : EuclideanSpace ℂ ι) :
    (Matrix.vecMulVec p.ofLp (star q.ofLp)).traceNorm = ‖p‖ * ‖q‖ := by
  by_cases hq : q = 0
  · subst hq
    have h0 : Matrix.vecMulVec p.ofLp (star (0 : EuclideanSpace ℂ ι).ofLp) = 0 := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [h0, Matrix.traceNorm_zero, norm_zero, mul_zero]
  · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let qhat : EuclideanSpace ℂ ι := (‖q‖⁻¹ : ℝ) • q
    have hqhat_norm : ‖qhat‖ = 1 := by
      simp [qhat, norm_smul, inv_mul_cancel₀ hqn.ne']
    let A := Matrix.vecMulVec p.ofLp (star q.ofLp)
    have hAA : Aᴴ * A = ((‖p‖ * ‖q‖) ^ 2 : ℝ) • Cslib.Quantum.pureState qhat := by
      ext i j
      have hdot : star p.ofLp ⬝ᵥ p.ofLp = (‖p‖ : ℂ) ^ 2 :=
        EuclideanSpace.star_dotProduct_self_eq_norm_sq p
      have hsum : (∑ k : ι, q.ofLp i * star (p.ofLp k) * (p.ofLp k * star (q.ofLp j))) =
          (star p.ofLp ⬝ᵥ p.ofLp) * (q.ofLp i * star (q.ofLp j)) := by
        rw [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.star_apply]
        ring
      have hlhs : (Aᴴ * A) i j = (star p.ofLp ⬝ᵥ p.ofLp) * (q.ofLp i * star (q.ofLp j)) := by
        rw [← hsum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [A, conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul,
          star_star]
      rw [hlhs, hdot]
      simp only [Matrix.smul_apply, Cslib.Quantum.pureState_apply, qhat, WithLp.ofLp_smul,
        Pi.smul_apply, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hqne : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqn.ne'
      push_cast
      field_simp [hqne]
    have hH_psd : ((‖p‖ * ‖q‖) • Cslib.Quantum.pureState qhat).PosSemidef :=
      (Cslib.Quantum.posSemidef_pureState qhat).smul (mul_nonneg (norm_nonneg p) (norm_nonneg q))
    have hsqrt : CFC.sqrt (Aᴴ * A) = (‖p‖ * ‖q‖) • Cslib.Quantum.pureState qhat := by
      rw [hAA]
      apply CFC.sqrt_unique _ hH_psd.nonneg
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
        Cslib.Quantum.pureState_mul_self_of_norm_eq_one qhat hqhat_norm]
    unfold Matrix.traceNorm
    change (CFC.sqrt (Aᴴ * A)).trace.re = ‖p‖ * ‖q‖
    rw [hsqrt, Matrix.trace_smul, Cslib.Quantum.trace_pureState, hqhat_norm]
    simp

/-- For a positive semidefinite matrix `M` and unit vector `v`, `Re ⟨v | M | v⟩ ≤ Re tr(M)`. -/
theorem re_inner_le_trace_of_posSemidef [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    (inner ℂ v (M.toEuclideanLin v)).re ≤ M.trace.re := by
  let P := Cslib.Quantum.pureState v
  have h1P : (1 - P).PosSemidef := by
    have hPh : Pᴴ = P := (Cslib.Quantum.posSemidef_pureState v).isHermitian.eq
    have hP2 : P * P = P := Cslib.Quantum.pureState_mul_self_of_norm_eq_one v hv
    have heq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hPh, sub_mul, mul_sub, mul_sub,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
      abel
    rw [← heq]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  have htr_nonneg : 0 ≤ ((1 - P) * M).trace.re :=
    (Complex.nonneg_iff.mp (h1P.trace_mul_nonneg hM)).1
  have hPM : (P * M).trace = inner ℂ v (M.toEuclideanLin v) := by
    have hP_eq : P = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
      ext i j; exact Cslib.Quantum.pureState_apply v i j
    rw [trace_mul_comm, hP_eq, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hPM] at htr_nonneg
  linarith

/-- Matrix-element bound by trace norm: `|⟨w | X | u⟩| ≤ ‖w‖ * ‖u‖ * ‖X‖_tr`. -/
theorem norm_inner_le_traceNorm [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (w u : EuclideanSpace ℂ ι) :
    ‖inner ℂ w (X.toEuclideanLin u)‖ ≤ ‖w‖ * ‖u‖ * X.traceNorm := by
  by_cases hw : w = 0
  · subst hw; simp
  by_cases hu : u = 0
  · subst hu; simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  suffices hunit : ∀ w' u' : EuclideanSpace ℂ ι, ‖w'‖ = 1 → ‖u'‖ = 1 →
      ‖inner ℂ w' (X.toEuclideanLin u')‖ ≤ X.traceNorm by
    let w' : EuclideanSpace ℂ ι := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    let u' : EuclideanSpace ℂ ι := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hw' : ‖w'‖ = 1 := by
      simp [w', norm_smul, inv_mul_cancel₀ hwn.ne']
    have hu' : ‖u'‖ = 1 := by
      simp [u', norm_smul, inv_mul_cancel₀ hun.ne']
    have h1 := hunit w' u' hw' hu'
    have hscale : ‖inner ℂ w' (X.toEuclideanLin u')‖ =
        ‖w‖⁻¹ * ‖u‖⁻¹ * ‖inner ℂ w (X.toEuclideanLin u)‖ := by
      simp only [w', u', map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn),
        abs_of_pos (inv_pos.mpr hun)]
      ring
    rw [hscale] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hwn.le hun.le)
    have hcancel : ‖w‖ * ‖u‖ * (‖w‖⁻¹ * ‖u‖⁻¹ * ‖inner ℂ w (X.toEuclideanLin u)‖) =
        ‖inner ℂ w (X.toEuclideanLin u)‖ := by
      field_simp [hwn.ne', hun.ne']
    linarith
  intro w' u' hw' hu'
  obtain ⟨U, hU, hUX⟩ := X.exists_unitary_polar
  let H := CFC.sqrt (Xᴴ * X)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let Q := CFC.sqrt H
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
  have hQ2 : Q * Q = H := CFC.sqrt_mul_sqrt_self H hH_psd.nonneg
  have hXeq : X = (U * Q) * Q := by
    rw [Matrix.mul_assoc, hQ2]
    exact hUX.symm
  have hinner_eq : inner ℂ w' (X.toEuclideanLin u') =
      inner ℂ ((U * Q)ᴴ.toEuclideanLin w') (Q.toEuclideanLin u') := by
    rw [hXeq]
    change inner ℂ w' ((Matrix.toLpLin 2 2 ((U * Q) * Q)) u') = _
    rw [Matrix.toLpLin_mul_same]
    change inner ℂ w' ((U * Q).toEuclideanLin (Q.toEuclideanLin u')) = _
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hQu_sq : ‖Q.toEuclideanLin u'‖ ^ 2 ≤ X.traceNorm := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h1 : inner ℂ (Q.toEuclideanLin u') (Q.toEuclideanLin u') =
        inner ℂ u' (H.toEuclideanLin u') := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hQ_herm]
      change inner ℂ u' (((Matrix.toLpLin 2 2 Q).comp (Matrix.toLpLin 2 2 Q)) u') = _
      rw [← Matrix.toLpLin_mul_same, hQ2]
    rw [h1]
    exact re_inner_le_trace_of_posSemidef hH_psd hu'
  have hUQw_sq : ‖(U * Q)ᴴ.toEuclideanLin w'‖ ^ 2 ≤ X.traceNorm := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h1 : inner ℂ ((U * Q)ᴴ.toEuclideanLin w') ((U * Q)ᴴ.toEuclideanLin w') =
        inner ℂ w' ((U * H * Uᴴ).toEuclideanLin w') := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        conjTranspose_conjTranspose]
      change inner ℂ w' (((Matrix.toLpLin 2 2 (U * Q)).comp (Matrix.toLpLin 2 2 (U * Q)ᴴ)) w') = _
      rw [← Matrix.toLpLin_mul_same, conjTranspose_mul, hQ_herm, Matrix.mul_assoc U Q,
        ← Matrix.mul_assoc Q Q Uᴴ, hQ2, ← Matrix.mul_assoc]
    rw [h1]
    have hUHU_psd : (U * H * Uᴴ).PosSemidef := hH_psd.mul_mul_conjTranspose_same U
    have hUHU_tr : (U * H * Uᴴ).trace = H.trace := by
      have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
      rw [trace_mul_cycle, hUU, Matrix.one_mul]
    have hle := re_inner_le_trace_of_posSemidef hUHU_psd hw'
    rw [hUHU_tr] at hle
    exact hle
  rw [hinner_eq]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ((U * Q)ᴴ.toEuclideanLin w') (Q.toEuclideanLin u')
  have h1 : ‖(U * Q)ᴴ.toEuclideanLin w'‖ ≤ Real.sqrt X.traceNorm :=
    Real.le_sqrt_of_sq_le hUQw_sq
  have h2 : ‖Q.toEuclideanLin u'‖ ≤ Real.sqrt X.traceNorm :=
    Real.le_sqrt_of_sq_le hQu_sq
  calc
    ‖inner ℂ ((U * Q)ᴴ.toEuclideanLin w') (Q.toEuclideanLin u')‖
        ≤ ‖(U * Q)ᴴ.toEuclideanLin w'‖ * ‖Q.toEuclideanLin u'‖ := hcs
    _ ≤ Real.sqrt X.traceNorm * Real.sqrt X.traceNorm :=
      mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = X.traceNorm := Real.mul_self_sqrt (Matrix.traceNorm_nonneg X)

/-- Every matrix entry is bounded in modulus by the trace norm. -/
theorem norm_apply_le_traceNorm [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (i j : ι) :
    ‖X i j‖ ≤ X.traceNorm := by
  have h := norm_inner_le_traceNorm X (EuclideanSpace.single i (1 : ℂ))
    (EuclideanSpace.single j (1 : ℂ))
  have hi : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by simp
  have hj : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  have hval : inner ℂ (EuclideanSpace.single i (1 : ℂ))
      (X.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))) = X i j := by
    rw [EuclideanSpace.inner_single_left]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hi, hj, hval, one_mul, one_mul] at h
  exact h

/-- Operator action on vectors is bounded by the trace norm: `‖X u‖ ≤ ‖u‖ * ‖X‖_tr`. -/
theorem norm_toEuclideanLin_le_traceNorm [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (u : EuclideanSpace ℂ ι) :
    ‖X.toEuclideanLin u‖ ≤ ‖u‖ * X.traceNorm := by
  by_cases h0 : X.toEuclideanLin u = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (norm_nonneg u) (Matrix.traceNorm_nonneg X)
  · have hpos : 0 < ‖X.toEuclideanLin u‖ := norm_pos_iff.mpr h0
    have h := norm_inner_le_traceNorm X (X.toEuclideanLin u) u
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_pos hpos, sq] at h
    exact le_of_mul_le_mul_left (by linarith) hpos

/-- Finite-sum triangle inequality for `Matrix.traceNorm`. -/
theorem traceNorm_finset_sum_le [Fintype ι] [DecidableEq ι] {α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) :
    (∑ x ∈ s, f x).traceNorm ≤ ∑ x ∈ s, (f x).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- The trace norm of a single-entry matrix `E_{i,j}` with entry `1` is `1`. -/
private theorem traceNorm_single_one [Fintype ι] [DecidableEq ι] (i j : ι) :
    (Matrix.single i j (1 : ℂ)).traceNorm = 1 := by
  let ei : EuclideanSpace ℂ ι := WithLp.toLp 2 fun k ↦ if k = i then (1 : ℂ) else 0
  let ej : EuclideanSpace ℂ ι := WithLp.toLp 2 fun k ↦ if k = j then (1 : ℂ) else 0
  have hei : ‖ei‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ k : ι, ‖ei.ofLp k‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro k _ hk; simp [ei, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  have hej : ‖ej‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ k : ι, ‖ej.ofLp k‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hk; simp [ej, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  have hmat : Matrix.single i j (1 : ℂ) = Matrix.vecMulVec ei.ofLp (star ej.ofLp) := by
    ext r s
    simp only [Matrix.single, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, ei, ej]
    by_cases hr : i = r <;> by_cases hs : j = s
    · subst hr; subst hs; simp
    · subst hr; simp [hs, Ne.symm hs]
    · subst hs; simp [hr, Ne.symm hr]
    · simp [hr, hs, Ne.symm hr, Ne.symm hs]
  rw [hmat, traceNorm_vecMulVec, hei, hej, mul_one]

/-- The trace norm is bounded above by the sum of entry moduli. -/
theorem traceNorm_le_sum_norm [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    X.traceNorm ≤ ∑ i : ι, ∑ j : ι, ‖X i j‖ := by
  have hdecomp : X = ∑ i : ι, ∑ j : ι, X i j • Matrix.single i j (1 : ℂ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hdecomp]
  refine (traceNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (traceNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Matrix.traceNorm_smul, traceNorm_single_one, mul_one]

/-- Pure-state trace-norm identity (`eq:close_to_1`):
`‖|u⟩⟨u| - |w⟩⟨w|‖_tr = 2 √(1 - |⟨u | w⟩|²)` for unit vectors `u, w`. -/
theorem traceNorm_pureState_sub [Fintype ι] [DecidableEq ι] {u w : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    (Cslib.Quantum.pureState u - Cslib.Quantum.pureState w).traceNorm =
      2 * Real.sqrt (1 - ‖inner ℂ u w‖ ^ 2) := by
  let c : ℂ := inner ℂ u w
  have hc_le : ‖c‖ ≤ 1 := by
    calc
      ‖c‖ ≤ ‖u‖ * ‖w‖ := norm_inner_le_norm u w
      _ = 1 := by rw [hu, hw, mul_one]
  have hs_nn : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  let s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hs2 : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt hs_nn
  have hsub_sq : ‖w - c • u‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hwu : inner ℂ w u = starRingEnd ℂ c := by simp [c]
    have h1 : inner ℂ (w - c • u) (w - c • u) =
        (‖w‖ : ℂ) ^ 2 - c * starRingEnd ℂ c - starRingEnd ℂ c * c +
          (starRingEnd ℂ c * c) * (‖u‖ : ℂ) ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hwu]
      change (‖w‖ : ℂ) ^ 2 - c * starRingEnd ℂ c -
          (starRingEnd ℂ c * c - c * (starRingEnd ℂ c * (‖u‖ : ℂ) ^ 2)) = _
      ring
    rw [h1, hu, hw]
    have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hcc' : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hcc]
    rw [hcc, hcc']
    have hsimp : (1 : ℂ) ^ 2 - ((‖c‖ ^ 2 : ℝ) : ℂ) - ((‖c‖ ^ 2 : ℝ) : ℂ) +
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (1 : ℂ) ^ 2 = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [Complex.ofReal_one]
    rw [hsimp]
    exact Complex.ofReal_re (1 - ‖c‖ ^ 2)
  by_cases hs0 : s = 0
  · have hc1 : ‖c‖ = 1 := by
      have : ‖c‖ ^ 2 = 1 ^ 2 := by nlinarith [hs2, hs0]
      exact (sq_eq_sq₀ (norm_nonneg c) zero_le_one).mp this
    have hdiff : ‖w - c • u‖ ^ 2 = 0 := by rw [hsub_sq, hc1]; ring
    have hw_eq : w = c • u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    rw [hw_eq, Cslib.Quantum.pureState_smul_of_norm_eq_one c hc1 u, sub_self,
      Matrix.traceNorm_zero, show Real.sqrt (1 - ‖inner ℂ u (c • u)‖ ^ 2) = 0 by
        simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hu, hc1], mul_zero]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    let e₂ : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • (w - c • u)
    have hsub_norm : ‖w - c • u‖ = s :=
      (sq_eq_sq₀ (norm_nonneg _) hs_pos.le).mp (hsub_sq.trans hs2.symm)
    have he₂_norm : ‖e₂‖ = 1 := by
      simp [e₂, norm_smul, hsub_norm, abs_of_pos hs_pos, inv_mul_cancel₀ hs_pos.ne']
    have horth : inner ℂ u e₂ = 0 := by
      dsimp only [e₂]
      rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
      simp [c]
    have hw_decomp : w = c • u + (s : ℂ) • e₂ := by
      have hsc : (s : ℂ) • e₂ = w - c • u := by
        dsimp only [e₂]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one,
          one_smul]
      rw [hsc, add_sub_cancel]
    let Q : Matrix ι ι ℂ := Cslib.Quantum.pureState u + Cslib.Quantum.pureState e₂
    have hQ_psd : Q.PosSemidef :=
      (Cslib.Quantum.posSemidef_pureState u).add (Cslib.Quantum.posSemidef_pureState e₂)
    have hP_orth1 : Cslib.Quantum.pureState u * Cslib.Quantum.pureState e₂ = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.zero_apply]
      have hsum : (∑ k : ι, u.ofLp i * star (u.ofLp k) * (e₂.ofLp k * star (e₂.ofLp j))) =
          u.ofLp i * inner ℂ u e₂ * star (e₂.ofLp j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.star_apply]
        ring
      rw [hsum, horth, mul_zero, zero_mul]
    have hP_orth2 : Cslib.Quantum.pureState e₂ * Cslib.Quantum.pureState u = 0 := by
      have := congrArg Matrix.conjTranspose hP_orth1
      rwa [conjTranspose_mul, (Cslib.Quantum.posSemidef_pureState u).isHermitian.eq,
        (Cslib.Quantum.posSemidef_pureState e₂).isHermitian.eq, conjTranspose_zero] at this
    have hQ2 : Q * Q = Q := by
      simp only [Q, add_mul, mul_add, hP_orth1, hP_orth2,
        Cslib.Quantum.pureState_mul_self_of_norm_eq_one u hu,
        Cslib.Quantum.pureState_mul_self_of_norm_eq_one e₂ he₂_norm, add_zero, zero_add]
    let Δ := Cslib.Quantum.pureState u - Cslib.Quantum.pureState w
    have hΔ_herm : Δᴴ = Δ :=
      ((Cslib.Quantum.posSemidef_pureState u).isHermitian.sub
        (Cslib.Quantum.posSemidef_pureState w).isHermitian).eq
    have hΔ2 : Δᴴ * Δ = (s ^ 2 : ℝ) • Q := by
      rw [hΔ_herm]
      have hPuw : Cslib.Quantum.pureState u * Cslib.Quantum.pureState w =
          c • Matrix.vecMulVec u.ofLp (star w.ofLp) := by
        ext i j
        simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
        have hsum : (∑ k : ι, u.ofLp i * star (u.ofLp k) * (w.ofLp k * star (w.ofLp j))) =
            c * (u.ofLp i * star (w.ofLp j)) := by
          rw [show c = inner ℂ u w from rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Pi.star_apply]
          ring
        exact hsum
      have hPwu : Cslib.Quantum.pureState w * Cslib.Quantum.pureState u =
          star c • Matrix.vecMulVec w.ofLp (star u.ofLp) := by
        have := congrArg Matrix.conjTranspose hPuw
        rw [conjTranspose_mul, (Cslib.Quantum.posSemidef_pureState u).isHermitian.eq,
          (Cslib.Quantum.posSemidef_pureState w).isHermitian.eq] at this
        rw [this]
        ext i j
        simp [Matrix.vecMulVec_apply, mul_comm]
      have hΔ_sq : Δ * Δ = Cslib.Quantum.pureState u + Cslib.Quantum.pureState w -
          c • Matrix.vecMulVec u.ofLp (star w.ofLp) -
          star c • Matrix.vecMulVec w.ofLp (star u.ofLp) := by
        simp only [Δ, sub_mul, mul_sub,
          Cslib.Quantum.pureState_mul_self_of_norm_eq_one u hu,
          Cslib.Quantum.pureState_mul_self_of_norm_eq_one w hw, hPuw, hPwu]
        abel
      rw [hΔ_sq]
      ext i j
      have hcs' : c * starRingEnd ℂ c = 1 - (s : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have : (‖c‖ ^ 2 : ℝ) = 1 - s ^ 2 := by linarith [hs2]
        rw [this]
        push_cast
        rfl
      simp only [Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
        Complex.real_smul, hw_decomp, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_pow]
      linear_combination -(u.ofLp i * starRingEnd ℂ (u.ofLp j)) * hcs'
    have hsqrt : CFC.sqrt (Δᴴ * Δ) = s • Q := by
      rw [hΔ2]
      apply CFC.sqrt_unique _ (hQ_psd.smul hs_pos.le).nonneg
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hQ2]
    unfold Matrix.traceNorm
    change (CFC.sqrt (Δᴴ * Δ)).trace.re = 2 * s
    rw [hsqrt, Matrix.trace_smul, Matrix.trace_add, Cslib.Quantum.trace_pureState,
      Cslib.Quantum.trace_pureState, hu, he₂_norm]
    simp only [one_pow, Complex.ofReal_one, Complex.smul_re, smul_eq_mul,
      Complex.add_re, Complex.one_re]
    ring

/-- Trace-norm Lipschitz bound for rank-one outer products:
`‖|a⟩⟨a| - |b⟩⟨b|‖_tr ≤ (‖a‖ + ‖b‖) * ‖a - b‖`. -/
theorem traceNorm_pureState_sub_le [Fintype ι] [DecidableEq ι] (a b : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState a - Cslib.Quantum.pureState b).traceNorm ≤
      (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have hdecomp : Cslib.Quantum.pureState a - Cslib.Quantum.pureState b =
      Matrix.vecMulVec (a - b).ofLp (star a.ofLp) +
        Matrix.vecMulVec b.ofLp (star (a - b).ofLp) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Cslib.Quantum.pureState_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, WithLp.ofLp_sub, Pi.sub_apply, star_sub]
    ring
  rw [hdecomp]
  calc
    (Matrix.vecMulVec (a - b).ofLp (star a.ofLp) +
        Matrix.vecMulVec b.ofLp (star (a - b).ofLp)).traceNorm
        ≤ (Matrix.vecMulVec (a - b).ofLp (star a.ofLp)).traceNorm +
          (Matrix.vecMulVec b.ofLp (star (a - b).ofLp)).traceNorm := Matrix.traceNorm_add_le _ _
    _ = ‖a - b‖ * ‖a‖ + ‖b‖ * ‖a - b‖ := by
      rw [traceNorm_vecMulVec, traceNorm_vecMulVec]
    _ = (‖a‖ + ‖b‖) * ‖a - b‖ := by ring

/-- Normalization perturbation inequality (`eq:renormalised_vs_not`) in any real normed space:
`‖a / ‖a‖ - b / ‖b‖‖ ≤ (2 / ‖a‖) ‖a - b‖`. -/
theorem norm_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(‖a‖⁻¹ : ℝ) • a - (‖b‖⁻¹ : ℝ) • b‖ ≤ (2 / ‖a‖) * ‖a - b‖ := by
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsplit : (‖a‖⁻¹ : ℝ) • a - (‖b‖⁻¹ : ℝ) • b =
      (‖a‖⁻¹ : ℝ) • (a - b) + ((‖a‖⁻¹ - ‖b‖⁻¹ : ℝ) • b) := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  calc
    ‖(‖a‖⁻¹ : ℝ) • (a - b) + ((‖a‖⁻¹ - ‖b‖⁻¹ : ℝ) • b)‖
        ≤ ‖(‖a‖⁻¹ : ℝ) • (a - b)‖ + ‖((‖a‖⁻¹ - ‖b‖⁻¹ : ℝ) • b)‖ := norm_add_le _ _
    _ = ‖a‖⁻¹ * ‖a - b‖ + |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr han), Real.norm_eq_abs]
    _ = ‖a‖⁻¹ * ‖a - b‖ + ‖a‖⁻¹ * |‖b‖ - ‖a‖| := by
      congr 1
      have hdiff : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
        field_simp [han.ne', hbn.ne']
      rw [hdiff, abs_div, abs_of_pos (mul_pos han hbn)]
      field_simp [han.ne', hbn.ne']
    _ ≤ ‖a‖⁻¹ * ‖a - b‖ + ‖a‖⁻¹ * ‖a - b‖ := by
      gcongr
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le a b
    _ = (2 / ‖a‖) * ‖a - b‖ := by ring

/-- Trace-norm normalization perturbation inequality (`eq:renormalised_vs_not` for PSD matrices):
`‖A / tr(A) - B / tr(B)‖_tr ≤ (2 / tr(A)) ‖A - B‖_tr`. -/
theorem traceNorm_normalizeDensity_sub_le [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A ∈ nonzeroPosSemidef ι) (hB : B ∈ nonzeroPosSemidef ι) :
    (Cslib.Quantum.normalizeDensity A - Cslib.Quantum.normalizeDensity B).traceNorm ≤
      (2 / A.trace.re) * (A - B).traceNorm := by
  have hAt : 0 < A.trace.re := hA.2
  have hBt : 0 < B.trace.re := hB.2
  have hsplit : Cslib.Quantum.normalizeDensity A - Cslib.Quantum.normalizeDensity B =
      ((A.trace.re⁻¹ : ℝ) : ℂ) • (A - B) +
        (((A.trace.re⁻¹ - B.trace.re⁻¹ : ℝ) : ℂ) • B) := by
    rw [Cslib.Quantum.normalizeDensity_apply, Cslib.Quantum.normalizeDensity_apply]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_inv]
    ring
  rw [hsplit]
  have hBnorm : B.traceNorm = B.trace.re := traceNorm_of_posSemidef hB.1
  have habs_tr : |B.trace.re - A.trace.re| ≤ (A - B).traceNorm := by
    have htr1 := Matrix.re_trace_conjTranspose_mul_le_traceNorm (A - B) 1 (one_mem _)
    have htr2 := Matrix.re_trace_conjTranspose_mul_le_traceNorm (A - B) (-1)
      (by
        rw [Matrix.mem_unitaryGroup_iff]
        simp)
    rw [conjTranspose_one, Matrix.one_mul, trace_sub, Complex.sub_re] at htr1
    rw [conjTranspose_neg, conjTranspose_one, Matrix.neg_mul, Matrix.one_mul, trace_neg,
      trace_sub, Complex.neg_re, Complex.sub_re] at htr2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    (((A.trace.re⁻¹ : ℝ) : ℂ) • (A - B) +
        (((A.trace.re⁻¹ - B.trace.re⁻¹ : ℝ) : ℂ) • B)).traceNorm
        ≤ (((A.trace.re⁻¹ : ℝ) : ℂ) • (A - B)).traceNorm +
          ((((A.trace.re⁻¹ - B.trace.re⁻¹ : ℝ) : ℂ) • B)).traceNorm :=
      Matrix.traceNorm_add_le _ _
    _ = A.trace.re⁻¹ * (A - B).traceNorm + |A.trace.re⁻¹ - B.trace.re⁻¹| * B.trace.re := by
      rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, hBnorm, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hAt)]
    _ = A.trace.re⁻¹ * (A - B).traceNorm + A.trace.re⁻¹ * |B.trace.re - A.trace.re| := by
      congr 1
      have hdiff : A.trace.re⁻¹ - B.trace.re⁻¹ =
          (B.trace.re - A.trace.re) / (A.trace.re * B.trace.re) := by
        field_simp [hAt.ne', hBt.ne']
      rw [hdiff, abs_div, abs_of_pos (mul_pos hAt hBt)]
      field_simp [hAt.ne', hBt.ne']
    _ ≤ A.trace.re⁻¹ * (A - B).traceNorm + A.trace.re⁻¹ * (A - B).traceNorm := by
      gcongr
    _ = (2 / A.trace.re) * (A - B).traceNorm := by ring

/-- `Matrix.traceNorm` is continuous on `Matrix ι ι ℂ`. -/
@[fun_prop]
theorem continuous_traceNorm [Fintype ι] [DecidableEq ι] :
    Continuous (Matrix.traceNorm (m := ι) (n := ι)) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let d2 : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1
  have hd2_pos : 0 < d2 := by positivity
  let δ : ℝ := ε / d2
  have hδ_pos : 0 < δ := div_pos hε hd2_pos
  have hopen : IsOpen {B : Matrix ι ι ℂ | ∀ i j : ι, ‖B i j - A i j‖ < δ} := by
    have hset : {B : Matrix ι ι ℂ | ∀ i j : ι, ‖B i j - A i j‖ < δ} =
        ⋂ p : ι × ι, (fun B : Matrix ι ι ℂ ↦ B p.1 p.2) ⁻¹' Metric.ball (A p.1 p.2) δ := by
      ext B
      simp [Metric.mem_ball, dist_eq_norm]
    rw [hset]
    refine isOpen_iInter_of_finite fun p ↦ Metric.isOpen_ball.preimage ?_
    exact (continuous_apply p.2).comp (continuous_apply p.1)
  have hmem : {B : Matrix ι ι ℂ | ∀ i j : ι, ‖B i j - A i j‖ < δ} ∈ 𝓝 A :=
    hopen.mem_nhds fun i j ↦ by simpa [sub_self] using hδ_pos
  refine Filter.mem_of_superset hmem fun B hB ↦ ?_
  have h1 : |B.traceNorm - A.traceNorm| ≤ (B - A).traceNorm := by
    have hle1 : B.traceNorm ≤ (B - A).traceNorm + A.traceNorm := by
      simpa [sub_add_cancel] using Matrix.traceNorm_add_le (B - A) A
    have hle2 : A.traceNorm ≤ (A - B).traceNorm + B.traceNorm := by
      simpa [sub_add_cancel] using Matrix.traceNorm_add_le (A - B) B
    have hneg : (A - B).traceNorm = (B - A).traceNorm := by
      rw [← Matrix.traceNorm_neg, neg_sub]
    rw [hneg] at hle2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : (B - A).traceNorm ≤ (Fintype.card ι : ℝ) ^ 2 * δ := by
    calc
      (B - A).traceNorm ≤ ∑ i : ι, ∑ j : ι, ‖(B - A) i j‖ := traceNorm_le_sum_norm (B - A)
      _ ≤ ∑ _i : ι, ∑ _j : ι, δ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hB i j).le
      _ = (Fintype.card ι : ℝ) ^ 2 * δ := by simp [sq, mul_assoc]
  change dist B.traceNorm A.traceNorm < ε
  rw [Real.dist_eq]
  have hlt : (Fintype.card ι : ℝ) ^ 2 * δ < ε := by
    have : (Fintype.card ι : ℝ) ^ 2 < d2 := by dsimp [d2]; linarith
    calc
      (Fintype.card ι : ℝ) ^ 2 * δ < d2 * δ := mul_lt_mul_of_pos_right this hδ_pos
      _ = ε := mul_div_cancel₀ _ hd2_pos.ne'
  exact h1.trans_lt (h2.trans_lt hlt)

end TraceNorm

/-! ### Canonical vector lifts (`eq_vec`), superpositions (`eq_superpos`), and quantum circuits -/

section PaperDefinitions

variable {ι : Type*} [Fintype ι]

/-- A function `vec : D_pure(H) → H` satisfies `eq_vec` (`main.tex:114`) if
`vec(ρ) vec(ρ)† = ρ` for every pure density matrix `ρ`. -/
@[expose] def IsVecMap (vec : pureStates ι → EuclideanSpace ℂ ι) : Prop :=
  ∀ ρ : pureStates ι, Cslib.Quantum.pureState (vec ρ) = ρ.1

/-- `vec` satisfies `IsVecMap` implies every output vector is normalized. -/
theorem IsVecMap.norm_eq_one {vec : pureStates ι → EuclideanSpace ℂ ι} (h : IsVecMap vec)
    (ρ : pureStates ι) : ‖vec ρ‖ = 1 := by
  have htr := congrArg Matrix.trace (h ρ)
  rw [Cslib.Quantum.trace_pureState, (isDensityMatrix_of_mem_pureStates ρ.2).trace_eq_one] at htr
  have hre : ‖vec ρ‖ ^ 2 = 1 ^ 2 := by
    have := congrArg Complex.re htr
    simpa [← Complex.ofReal_pow] using this
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hre

/-- Characterization of `IsVecMap` via phase functions (`eq_vec`, `main.tex:114`):
`vec(|u⟩⟨u|) = e^{iγ(|u⟩)} |u⟩` for some real function `γ`. -/
theorem isVecMap_iff_exists_phase (vec : pureStates ι → EuclideanSpace ℂ ι) :
    IsVecMap vec ↔
      ∃ γ : sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ,
        ∀ u : sphere (0 : EuclideanSpace ℂ ι) 1,
          vec (pureStateOfSphere u) = Complex.exp (Complex.I * (γ u : ℂ)) • u.1 := by
  constructor
  · intro hvec
    have hex : ∀ u : sphere (0 : EuclideanSpace ℂ ι) 1,
        ∃ θ : ℝ, vec (pureStateOfSphere u) = Complex.exp (Complex.I * (θ : ℂ)) • u.1 := by
      intro u
      have hnorm : ‖vec (pureStateOfSphere u)‖ = 1 := hvec.norm_eq_one (pureStateOfSphere u)
      obtain ⟨c, hc⟩ := (pureState_eq_pureState_iff hnorm).mp (hvec (pureStateOfSphere u))
      have hc1 : ‖c.1‖ = 1 := by simp
      refine ⟨Complex.arg c.1, ?_⟩
      rw [← hc]
      congr 1
      have hpolar := Complex.norm_mul_exp_arg_mul_I c.1
      rw [hc1, Complex.ofReal_one, one_mul, mul_comm (Complex.arg c.1 : ℂ) Complex.I] at hpolar
      exact hpolar.symm
    exact Classical.axiomOfChoice hex
  · rintro ⟨γ, hγ⟩ ρ
    obtain ⟨u, rfl⟩ := pureStateOfSphere_surjective ρ
    rw [hγ u, pureStateOfSphere_val]
    have hexp : ‖Complex.exp (Complex.I * (γ u : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I (γ u)
    exact Cslib.Quantum.pureState_smul_of_norm_eq_one _ hexp u.1

/-- The unnormalized superposition vector `α e^{iφ} |u⟩ + β |v⟩` (Definition 1, `eq_superpos`,
`main.tex:118-124`). -/
noncomputable def superposVec (α β : ℂ) (φ : ℝ) (u v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  (α * Complex.exp (Complex.I * (φ : ℂ))) • u + β • v

/-- The normalized superposition density matrix
`|α e^{iφ} u + β v⟩⟨α e^{iφ} u + β v| / ‖α e^{iφ} u + β v‖²` (Definition 1, `eq_superpos`). -/
noncomputable def superposState (α β : ℂ) (φ : ℝ) (u v : EuclideanSpace ℂ ι) :
    Matrix ι ι ℂ :=
  Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState (superposVec α β φ u v))

/-- Squared norm of `superposVec` for orthogonal unit vectors `u` and `v`. -/
theorem norm_sq_superposVec_of_orth (α β : ℂ) (φ : ℝ) {u v : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : inner ℂ u v = 0) :
    ‖superposVec α β φ u v‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  have h1 : inner ℂ ((α * Complex.exp (Complex.I * (φ : ℂ))) • u) (β • v) = 0 := by
    simp [inner_smul_left, inner_smul_right, horth]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
  have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I φ
  change ‖(α * Complex.exp (Complex.I * (φ : ℂ))) • u + β • v‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2
  rw [sq, sq, sq, hpyth, norm_smul, norm_smul, norm_mul, hexp, mul_one, hu, hv, mul_one, mul_one]

/-- Trace of the unnormalized superposition operator on orthogonal unit vectors equals
`|α|² + |β|²`. -/
theorem trace_pureState_superposVec_of_orth (α β : ℂ) (φ : ℝ) {u v : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : inner ℂ u v = 0) :
    (Cslib.Quantum.pureState (superposVec α β φ u v)).trace =
      ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) := by
  rw [Cslib.Quantum.trace_pureState, norm_sq_superposVec_of_orth α β φ hu hv horth]

/-- Inner product `⟨α e^{iφ} u + β v | u⟩ = (α e^{iφ})*` for orthogonal unit vectors `u, v`. -/
theorem inner_superposVec_left_of_orth (α β : ℂ) (φ : ℝ) {u v : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (horth : inner ℂ v u = 0) :
    inner ℂ (superposVec α β φ u v) u = star (α * Complex.exp (Complex.I * (φ : ℂ))) := by
  unfold superposVec
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hu, horth]
  simp

/-- Inner product `⟨α e^{iφ} u + β v | v⟩ = β*` for orthogonal unit vectors `u, v`. -/
theorem inner_superposVec_right_of_orth (α β : ℂ) (φ : ℝ) {u v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) (horth : inner ℂ u v = 0) :
    inner ℂ (superposVec α β φ u v) v = star β := by
  unfold superposVec
  rw [inner_add_left, inner_smul_left, inner_smul_left, horth, inner_self_eq_norm_sq_to_K, hv]
  simp

/-- Inner product `⟨u | α e^{iφ} u + β v⟩ = α e^{iφ}` for orthogonal unit vectors `u, v`. -/
theorem inner_left_superposVec_of_orth (α β : ℂ) (φ : ℝ) {u v : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (horth : inner ℂ u v = 0) :
    inner ℂ u (superposVec α β φ u v) = α * Complex.exp (Complex.I * (φ : ℂ)) := by
  unfold superposVec
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, horth]
  simp

/-- Inner product `⟨v | α e^{iφ} u + β v⟩ = β` for orthogonal unit vectors `u, v`. -/
theorem inner_right_superposVec_of_orth (α β : ℂ) (φ : ℝ) {u v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) (horth : inner ℂ v u = 0) :
    inner ℂ v (superposVec α β φ u v) = β := by
  unfold superposVec
  rw [inner_add_right, inner_smul_right, inner_smul_right, horth, inner_self_eq_norm_sq_to_K, hv]
  simp

/-- On orthogonal unit vectors, `superposState` scales `pureState (superposVec ...)` by
`(|α|² + |β|²)⁻¹`. -/
theorem superposState_eq_smul_pureState_of_orth (α β : ℂ) (φ : ℝ) {u v : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : inner ℂ u v = 0) :
    superposState α β φ u v =
      ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ)⁻¹ : ℂ) • Cslib.Quantum.pureState (superposVec α β φ u v) := by
  unfold superposState
  rw [Cslib.Quantum.normalizeDensity_apply,
    trace_pureState_superposVec_of_orth α β φ hu hv horth, Complex.ofReal_re]
  ext i j
  simp [Complex.real_smul]

/-- Explicit expansion of `superposState` as `normalizeDensity (pureState (superposVec ...))`. -/
theorem superposState_eq_normalizeDensity (α β : ℂ) (φ : ℝ) (u v : EuclideanSpace ℂ ι) :
    superposState α β φ u v =
      Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState (superposVec α β φ u v)) := by
  unfold superposState
  rfl

omit [Fintype ι] in
/-- Explicit expansion of `superposVec` as `(α * exp (I * φ)) • u + β • v`. -/
theorem superposVec_eq (α β : ℂ) (φ : ℝ) (u v : EuclideanSpace ℂ ι) :
    superposVec α β φ u v = (α * Complex.exp (Complex.I * (φ : ℂ))) • u + β • v := by
  unfold superposVec
  rfl

end PaperDefinitions

section Circuits

/-- Raw output of a postselection circuit before restricting to `D_pure` (`eq:prop_superpos`,
`main.tex:242`). -/
noncomputable def postselectionRawOutput {ι : Type u} [Fintype ι] {N M : ℕ}
    {Anc Trash : Type u} [Fintype Anc] [Fintype Trash]
    (ancState : EuclideanSpace ℂ Anc)
    (V : Matrix (ι × Trash) (((Fin N → ι) × (Fin M → ι)) × Anc) ℂ)
    (P : Matrix (ι × Trash) (ι × Trash) ℂ)
    (ρ σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Cslib.Quantum.partialTraceRight
    (P * (V * ((kronPow N ρ ⊗ₖ kronPow M σ) ⊗ₖ Cslib.Quantum.pureState ancState) * Vᴴ) * P)

/-- Explicit formula for `postselectionRawOutput`. -/
theorem postselectionRawOutput_eq {ι : Type u} [Fintype ι] {N M : ℕ}
    {Anc Trash : Type u} [Fintype Anc] [Fintype Trash]
    (ancState : EuclideanSpace ℂ Anc)
    (V : Matrix (ι × Trash) (((Fin N → ι) × (Fin M → ι)) × Anc) ℂ)
    (P : Matrix (ι × Trash) (ι × Trash) ℂ)
    (ρ σ : Matrix ι ι ℂ) :
    postselectionRawOutput ancState V P ρ σ =
      Cslib.Quantum.partialTraceRight
        (P * (V * ((kronPow N ρ ⊗ₖ kronPow M σ) ⊗ₖ
          Cslib.Quantum.pureState ancState) * Vᴴ) * P) := by
  unfold postselectionRawOutput
  rfl

/-- A **postselection circuit** (`main.tex:128, 215, 242`) acting on `N` copies of `|u⟩⟨u|`,
`M` copies of `|v⟩⟨v|`, and a fixed ancilla state `|0⟩`, applying a unitary `V` and an orthogonal
projection `Π_succ` followed by tracing out `K`, with strictly positive success probability on all
pure inputs. -/
structure PostselectionCircuit (ι : Type u) [Fintype ι] [DecidableEq ι] where
  /-- Number of copies `N` of the first input state. -/
  copiesU : ℕ
  /-- Number of copies `M` of the second input state. -/
  copiesV : ℕ
  /-- Index type of the input ancilla register. -/
  Anc : Type u
  /-- Finiteness of the input ancilla register. -/
  fintypeAnc : Fintype Anc
  /-- Decidable equality on the input ancilla register. -/
  decEqAnc : DecidableEq Anc
  /-- Initialized pure ancilla state `|0⟩`. -/
  ancState : EuclideanSpace ℂ Anc
  /-- The ancilla state is normalized. -/
  norm_ancState : ‖ancState‖ = 1
  /-- Index type of the traced-out output register `K`. -/
  Trash : Type u
  /-- Finiteness of the traced-out register `K`. -/
  fintypeTrash : Fintype Trash
  /-- Decidable equality on the traced-out register `K`. -/
  decEqTrash : DecidableEq Trash
  /-- Unitary matrix `V` mapping input registers to output register `H ⊗ K`. -/
  unitary : Matrix (ι × Trash) (((Fin copiesU → ι) × (Fin copiesV → ι)) × Anc) ℂ
  /-- Left unitarity `Vᴴ V = 1`. -/
  unitary_left :
    let := fintypeTrash
    let := decEqAnc
    unitaryᴴ * unitary = 1
  /-- Right unitarity `V Vᴴ = 1`. -/
  unitary_right :
    let := fintypeAnc
    let := decEqTrash
    unitary * unitaryᴴ = 1
  /-- Success measurement projector `Π_succ` on `H ⊗ K`. -/
  projSucc : Matrix (ι × Trash) (ι × Trash) ℂ
  /-- `Π_succ` is Hermitian. -/
  projSucc_herm : projSucc.IsHermitian
  /-- `Π_succ` is idempotent. -/
  projSucc_idem :
    let := fintypeTrash
    projSucc * projSucc = projSucc
  /-- Worst-case nonzero success probability on all pure input pairs. -/
  pos_trace :
    let := fintypeAnc
    let := fintypeTrash
    ∀ ρ σ : pureStates ι,
      0 < (postselectionRawOutput ancState unitary projSucc ρ.1 σ.1).trace.re

/-- Output matrix `A(ρ, σ)` of a `PostselectionCircuit` on arbitrary matrix inputs. -/
noncomputable def PostselectionCircuit.outputMatrix {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : PostselectionCircuit ι) (ρ σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let := C.fintypeAnc
  let := C.fintypeTrash
  postselectionRawOutput C.ancState C.unitary C.projSucc ρ σ

/-- Explicit formula for `PostselectionCircuit.outputMatrix`. -/
theorem PostselectionCircuit.outputMatrix_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : PostselectionCircuit ι) (ρ σ : Matrix ι ι ℂ) :
    C.outputMatrix ρ σ =
      let := C.fintypeAnc
      let := C.fintypeTrash
      postselectionRawOutput C.ancState C.unitary C.projSucc ρ σ := by
  unfold PostselectionCircuit.outputMatrix
  rfl

/-- The output of a `PostselectionCircuit` on pure states is positive semidefinite. -/
theorem PostselectionCircuit.outputMatrix_posSemidef {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : PostselectionCircuit ι) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ ∈ pureStates ι) (hσ : σ ∈ pureStates ι) :
    (C.outputMatrix ρ σ).PosSemidef := by
  let := C.fintypeAnc
  let := C.fintypeTrash
  have h1 : (kronPow C.copiesU ρ).PosSemidef :=
    posSemidef_kronPow C.copiesU (isDensityMatrix_of_mem_pureStates hρ).posSemidef
  have h2 : (kronPow C.copiesV σ).PosSemidef :=
    posSemidef_kronPow C.copiesV (isDensityMatrix_of_mem_pureStates hσ).posSemidef
  have h3 : (Cslib.Quantum.pureState C.ancState).PosSemidef :=
    Cslib.Quantum.posSemidef_pureState C.ancState
  have hin : ((kronPow C.copiesU ρ ⊗ₖ kronPow C.copiesV σ) ⊗ₖ
      Cslib.Quantum.pureState C.ancState).PosSemidef :=
    posSemidef_kronecker (posSemidef_kronecker h1 h2) h3
  have hV : (C.unitary * ((kronPow C.copiesU ρ ⊗ₖ kronPow C.copiesV σ) ⊗ₖ
      Cslib.Quantum.pureState C.ancState) * C.unitaryᴴ).PosSemidef :=
    hin.mul_mul_conjTranspose_same C.unitary
  have hP : (C.projSucc * (C.unitary * ((kronPow C.copiesU ρ ⊗ₖ kronPow C.copiesV σ) ⊗ₖ
      Cslib.Quantum.pureState C.ancState) * C.unitaryᴴ) * C.projSucc).PosSemidef := by
    simpa [C.projSucc_herm.eq] using hV.mul_mul_conjTranspose_same C.projSucc
  exact Cslib.Quantum.posSemidef_partialTraceRight hP

/-- The output map `A : D_pure(H) × D_pure(H) → D_+(H)` of a `PostselectionCircuit`. -/
noncomputable def PostselectionCircuit.output {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : PostselectionCircuit ι) (p : pureStates ι × pureStates ι) : nonzeroPosSemidef ι :=
  ⟨C.outputMatrix p.1.1 p.2.1,
    C.outputMatrix_posSemidef p.1.2 p.2.2,
    C.pos_trace p.1 p.2⟩

@[simp]
theorem PostselectionCircuit.output_val {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : PostselectionCircuit ι) (p : pureStates ι × pureStates ι) :
    (C.output p).1 = C.outputMatrix p.1.1 p.2.1 := by
  unfold PostselectionCircuit.output
  exact (rfl : C.outputMatrix p.1.1 p.2.1 = _)

/-- A **multi-outcome quantum circuit** (`thm_random_possible`, `def_approxrandsup`,
`main.tex:841, 1014`) on `N` copies of `|u⟩⟨u|`, `M` copies of `|v⟩⟨v|`, and an ancilla `|0⟩`,
followed by a projective measurement `{Π_0, ..., Π_{m-1}, Π_fail}` on the ancilla register `K`. -/
structure MultiOutcomeCircuit (ι : Type u) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  /-- Number of copies `N` of the first input state. -/
  copiesU : ℕ
  /-- Number of copies `M` of the second input state. -/
  copiesV : ℕ
  /-- Index type of the input ancilla register. -/
  Anc : Type u
  /-- Finiteness of the input ancilla register. -/
  fintypeAnc : Fintype Anc
  /-- Decidable equality on the input ancilla register. -/
  decEqAnc : DecidableEq Anc
  /-- Initialized pure ancilla state `|0⟩`. -/
  ancState : EuclideanSpace ℂ Anc
  /-- The ancilla state is normalized. -/
  norm_ancState : ‖ancState‖ = 1
  /-- Index type of the measured ancilla output register `K`. -/
  Trash : Type u
  /-- Finiteness of `K`. -/
  fintypeTrash : Fintype Trash
  /-- Decidable equality on `K`. -/
  decEqTrash : DecidableEq Trash
  /-- Unitary matrix `V` mapping input registers to `H ⊗ K`. -/
  unitary : Matrix (ι × Trash) (((Fin copiesU → ι) × (Fin copiesV → ι)) × Anc) ℂ
  /-- Left unitarity `Vᴴ V = 1`. -/
  unitary_left :
    let := fintypeTrash
    let := decEqAnc
    unitaryᴴ * unitary = 1
  /-- Right unitarity `V Vᴴ = 1`. -/
  unitary_right :
    let := fintypeAnc
    let := decEqTrash
    unitary * unitaryᴴ = 1
  /-- Success projectors `Π_0, ..., Π_{m-1}` on the ancilla output `K`. -/
  projAnc : Fin m → Matrix Trash Trash ℂ
  /-- Failure projector `Π_fail` on the ancilla output `K`. -/
  projFail : Matrix Trash Trash ℂ
  /-- Each `Π_r` is Hermitian. -/
  projAnc_herm : ∀ r, (projAnc r).IsHermitian
  /-- Each `Π_r` is idempotent. -/
  projAnc_idem :
    let := fintypeTrash
    ∀ r, projAnc r * projAnc r = projAnc r
  /-- `Π_fail` is Hermitian. -/
  projFail_herm : projFail.IsHermitian
  /-- `Π_fail` is idempotent. -/
  projFail_idem :
    let := fintypeTrash
    projFail * projFail = projFail
  /-- Distinct success projectors are orthogonal. -/
  projAnc_orth :
    let := fintypeTrash
    ∀ r r', r ≠ r' → projAnc r * projAnc r' = 0
  /-- Each success projector is orthogonal to `Π_fail`. -/
  projAnc_fail_orth :
    let := fintypeTrash
    ∀ r, projAnc r * projFail = 0
  /-- Completeness `∑ r, Π_r + Π_fail = I`. -/
  sum_proj :
    let := decEqTrash
    (∑ r : Fin m, projAnc r) + projFail = 1

/-- The unnormalized output `A_r(ρ, σ)` conditioned on ancilla outcome `r : Fin m`. -/
noncomputable def MultiOutcomeCircuit.branchOutput {ι : Type u} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (C : MultiOutcomeCircuit ι m) (r : Fin m) (ρ σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let := C.fintypeAnc
  let := C.fintypeTrash
  postselectionRawOutput C.ancState C.unitary ((1 : Matrix ι ι ℂ) ⊗ₖ C.projAnc r) ρ σ

/-- Explicit formula for `MultiOutcomeCircuit.branchOutput`. -/
theorem MultiOutcomeCircuit.branchOutput_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (C : MultiOutcomeCircuit ι m) (r : Fin m) (ρ σ : Matrix ι ι ℂ) :
    C.branchOutput r ρ σ =
      let := C.fintypeAnc
      let := C.fintypeTrash
      postselectionRawOutput C.ancState C.unitary ((1 : Matrix ι ι ℂ) ⊗ₖ C.projAnc r) ρ σ := by
  unfold MultiOutcomeCircuit.branchOutput
  rfl

/-- Each branch output `A_r(ρ, σ)` of a `MultiOutcomeCircuit` on pure states is positive
semidefinite. -/
theorem MultiOutcomeCircuit.branchOutput_posSemidef {ι : Type u} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (C : MultiOutcomeCircuit ι m) (r : Fin m) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ ∈ pureStates ι) (hσ : σ ∈ pureStates ι) :
    (C.branchOutput r ρ σ).PosSemidef := by
  let := C.fintypeAnc
  let := C.fintypeTrash
  have h1 : (kronPow C.copiesU ρ).PosSemidef :=
    posSemidef_kronPow C.copiesU (isDensityMatrix_of_mem_pureStates hρ).posSemidef
  have h2 : (kronPow C.copiesV σ).PosSemidef :=
    posSemidef_kronPow C.copiesV (isDensityMatrix_of_mem_pureStates hσ).posSemidef
  have h3 : (Cslib.Quantum.pureState C.ancState).PosSemidef :=
    Cslib.Quantum.posSemidef_pureState C.ancState
  have hin : ((kronPow C.copiesU ρ ⊗ₖ kronPow C.copiesV σ) ⊗ₖ
      Cslib.Quantum.pureState C.ancState).PosSemidef :=
    posSemidef_kronecker (posSemidef_kronecker h1 h2) h3
  have hV : (C.unitary * ((kronPow C.copiesU ρ ⊗ₖ kronPow C.copiesV σ) ⊗ₖ
      Cslib.Quantum.pureState C.ancState) * C.unitaryᴴ).PosSemidef :=
    hin.mul_mul_conjTranspose_same C.unitary
  have hPherm : ((1 : Matrix ι ι ℂ) ⊗ₖ C.projAnc r)ᴴ = (1 : Matrix ι ι ℂ) ⊗ₖ C.projAnc r := by
    rw [conjTranspose_kronecker, conjTranspose_one, (C.projAnc_herm r).eq]
  have hP := hV.mul_mul_conjTranspose_same ((1 : Matrix ι ι ℂ) ⊗ₖ C.projAnc r)
  rw [hPherm] at hP
  exact Cslib.Quantum.posSemidef_partialTraceRight hP

/-- Success probability `p_succ = ∑_{r < k} tr(A_r(ρ, σ))` over the first `min m k` outcomes. -/
noncomputable def MultiOutcomeCircuit.succProb {ι : Type u} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (C : MultiOutcomeCircuit ι m) (k : ℕ) (ρ σ : Matrix ι ι ℂ) : ℝ :=
  ∑ r : Fin (min m k), (C.branchOutput (Fin.castLE (min_le_left m k) r) ρ σ).trace.re

/-- Explicit expansion of `MultiOutcomeCircuit.succProb`. -/
theorem MultiOutcomeCircuit.succProb_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (C : MultiOutcomeCircuit ι m) (k : ℕ) (ρ σ : Matrix ι ι ℂ) :
    C.succProb k ρ σ =
      ∑ r : Fin (min m k), (C.branchOutput (Fin.castLE (min_le_left m k) r) ρ σ).trace.re := by
  unfold MultiOutcomeCircuit.succProb
  exact (rfl : (∑ r : Fin (min m k),
    (C.branchOutput (Fin.castLE (min_le_left m k) r) ρ σ).trace.re) = _)

end Circuits

end Papers.arxiv_2111_02391
