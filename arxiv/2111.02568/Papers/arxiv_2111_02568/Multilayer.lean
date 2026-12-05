module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Jacqueline Doan, Federico W. Pasini, Jan Minac, Lyle E. Muller, "Equilibria in Kuramoto
   oscillator networks: An algebraic approach", arXiv:2111.02568,
   https://arxiv.org/abs/2111.02568, DOI: https://doi.org/10.1137/21m1457321. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Papers.arxiv_2111_02568.CirculantComplete

/-!
# Equilibrium Points for Multilayer Circulant-Join Kuramoto Networks

This module formalizes Section 6 of `arXiv:2111.02568`
(`main_arXiv.tex`), constructing wave ("twisted") equilibria on
non-circulant multilayer networks formed by joining circulant layers under standard Lean axioms:

1. **Two-layer block-circulant join networks**: `circulantJoinMatrix c d α β`, padded twisted-state
   eigenvectors `w_j = v_{j,k₁} * 0` and `z_j = 0 * v_{j,k₂}`, a compiling disproof of the
   `c₀`-for-`d₀` constant-term typo in the second layer's eigenvalue formula, the repaired
   second-layer eigenvalue theorem via `Matrix.circulantEigenvalue`, and two-layer twisted states
   `multilayerTwistedState k j ϕ` on symmetric circulant layers.
2. **$d$-layer joins of identical circulant networks**: `dLayerCirculantMatrix c B` and
   `dLayerTwistedState k j ψ`, establishing eigenvector, analytical-equilibrium, and classical
   Kuramoto equilibrium theorems for arbitrary inter-layer coupling matrices `B` and layer phase
   shifts `ψ : Fin d → ℝ`.
3. **Kuramoto order parameter and non-circulant benchmark**: vanishing complex mean field and
   order parameter `R = 0` on nontrivial single-layer and multilayer twisted states, and the
   asymmetric `10`-node two-layer `5`-ring network (`α = 1 / 4`, `β = 3 / 4`) that is neither
   symmetric nor circulant yet admits `multilayerTwistedState 5 1 (π / 3)` as both an analytical
   and a classical Kuramoto equilibrium.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2111_02568`:

- `circulantJoinMatrix`, `circulantJoinMatrix_mulVec_append_zero_right`,
  `hasEigenvector_circulantJoinMatrix_append_zero_right`,
  `circulantJoinMatrix_mulVec_append_zero_left`,
  `hasEigenvector_circulantJoinMatrix_append_zero_left`,
  `erratum_circulantJoinMatrix_c0_typo_counterexample`: two-layer block-circulant
  join matrices, padded twisted-state eigenvectors, and second-layer constant-term counterexample.
- `multilayerTwistedState`, `phaseVec_multilayerTwistedState`,
  `circulantJoinMatrix_mulVec_phaseVec_multilayerTwistedState`,
  `hasEigenvector_circulantJoinMatrix_phaseVec_multilayerTwistedState`,
  `isAnalyticalEquilibrium_circulantJoinMatrix_multilayerTwistedState`,
  `isEquilibriumPoint_kuramotoField_circulantJoinMatrix_multilayerTwistedState`: two-layer
  twisted-state eigenvectors and analytical/classical Kuramoto equilibria.
- `dLayerCirculantMatrix`, `dLayerTwistedState`,
  `dLayerCirculantMatrix_mulVec_phaseVec_dLayerTwistedState`,
  `hasEigenvector_dLayerCirculantMatrix_phaseVec_dLayerTwistedState`,
  `isAnalyticalEquilibrium_dLayerCirculantMatrix_dLayerTwistedState`,
  `isEquilibriumPoint_kuramotoField_dLayerCirculantMatrix_dLayerTwistedState`: $d$-layer joins of
  identical circulant networks.
- `kuramotoMeanField_eq_inv_mul_sum_phaseVec`, `kuramotoMeanField_twistedState_eq_zero`,
  `kuramotoOrderParam_twistedState_eq_zero`, `kuramotoMeanField_multilayerTwistedState_eq_zero`,
  `kuramotoOrderParam_multilayerTwistedState_eq_zero`, `multilayer_noncirculant_kuramoto_witness`:
  Kuramoto order parameter identities (`R = 0`) and asymmetric `10`-node ring-join witness.

## Source correspondence

Corresponds to Section 6 (`\label{sec:eq_points_non_circulant}`, lines 647--743) of
`arXiv:2111.02568` (`main_arXiv.tex`):
- Vector concatenation `\conc` (lines 649--652) and `\label{prop:block_circulant}` (lines
  656--693): `Fin.append`, `circulantJoinMatrix`, `circulantJoinMatrix_mulVec_append_zero_right`,
  `hasEigenvector_circulantJoinMatrix_append_zero_right`,
  `erratum_circulantJoinMatrix_c0_typo_counterexample`,
  `circulantJoinMatrix_mulVec_append_zero_left`,
  `hasEigenvector_circulantJoinMatrix_append_zero_left`.
- `\label{prop:example_non_circulant}` (lines 695--727), $d$-layer Remark (lines 729--731), and
  `k = 5` ring-join example (lines 733--742): `multilayerTwistedState`,
  `phaseVec_multilayerTwistedState`, `circulantJoinMatrix_mulVec_phaseVec_multilayerTwistedState`,
  `hasEigenvector_circulantJoinMatrix_phaseVec_multilayerTwistedState`,
  `isAnalyticalEquilibrium_circulantJoinMatrix_multilayerTwistedState`,
  `isEquilibriumPoint_kuramotoField_circulantJoinMatrix_multilayerTwistedState`,
  `dLayerCirculantMatrix`, `dLayerTwistedState`,
  `dLayerCirculantMatrix_mulVec_phaseVec_dLayerTwistedState`,
  `hasEigenvector_dLayerCirculantMatrix_phaseVec_dLayerTwistedState`,
  `isAnalyticalEquilibrium_dLayerCirculantMatrix_dLayerTwistedState`,
  `isEquilibriumPoint_kuramotoField_dLayerCirculantMatrix_dLayerTwistedState`,
  `multilayer_noncirculant_kuramoto_witness`.

## Formalization Notes

1. **Constant-term typo `c₀` for `d₀` in `\label{prop:block_circulant}` part 2 (`main_arXiv.tex`,
   line 680)**: line 680 writes $c_0 + d_{k_2-1}\omega_{k_2}^j + \dots + d_1\omega_{k_2}^{(k_2-1)j}$
   with $c_0$ instead of $d_0$; refuted by
   `erratum_circulantJoinMatrix_c0_typo_counterexample` and repaired via
   `Matrix.circulantEigenvalue (fun r ↦ (d r : ℂ)) (omegaRoot k₂) j` in
   `circulantJoinMatrix_mulVec_append_zero_left`.
-/

public section

namespace Papers.arxiv_2111_02568

open Dynamics
open PaperLib
open scoped BigOperators Matrix

/-! ### 1. Two-Layer Block-Circulant Join Networks -/

section TwoLayerCirculantJoin

/-- The `(k₁ + k₂) × (k₁ + k₂)` two-layer block-circulant join matrix with diagonal blocks
`Matrix.circulant c` and `Matrix.circulant d` and constant off-diagonal blocks `α` and `β`. -/
def circulantJoinMatrix {k₁ k₂ : ℕ} (c : Fin k₁ → ℝ) (d : Fin k₂ → ℝ) (α β : ℝ) :
    Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.circulant c) (Matrix.of fun _ _ ↦ α)
      (Matrix.of fun _ _ ↦ β) (Matrix.circulant d))

theorem circulantJoinMatrix_def {k₁ k₂ : ℕ} (c : Fin k₁ → ℝ) (d : Fin k₂ → ℝ) (α β : ℝ) :
    circulantJoinMatrix c d α β =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (Matrix.circulant c) (Matrix.of fun _ _ ↦ α)
          (Matrix.of fun _ _ ↦ β) (Matrix.circulant d)) := by rfl

@[simp, grind =]
theorem circulantJoinMatrix_castAdd_castAdd {k₁ k₂ : ℕ} (c : Fin k₁ → ℝ) (d : Fin k₂ → ℝ)
    (α β : ℝ) (i m : Fin k₁) :
    circulantJoinMatrix c d α β (Fin.castAdd k₂ i) (Fin.castAdd k₂ m) =
      Matrix.circulant c i m := by simp [circulantJoinMatrix_def]

@[simp, grind =]
theorem circulantJoinMatrix_castAdd_natAdd {k₁ k₂ : ℕ} (c : Fin k₁ → ℝ) (d : Fin k₂ → ℝ)
    (α β : ℝ) (i : Fin k₁) (m : Fin k₂) :
    circulantJoinMatrix c d α β (Fin.castAdd k₂ i) (Fin.natAdd k₁ m) = α := by
  simp [circulantJoinMatrix_def]

@[simp, grind =]
theorem circulantJoinMatrix_natAdd_castAdd {k₁ k₂ : ℕ} (c : Fin k₁ → ℝ) (d : Fin k₂ → ℝ)
    (α β : ℝ) (i : Fin k₂) (m : Fin k₁) :
    circulantJoinMatrix c d α β (Fin.natAdd k₁ i) (Fin.castAdd k₂ m) = β := by
  simp [circulantJoinMatrix_def]

@[simp, grind =]
theorem circulantJoinMatrix_natAdd_natAdd {k₁ k₂ : ℕ} (c : Fin k₁ → ℝ) (d : Fin k₂ → ℝ)
    (α β : ℝ) (i m : Fin k₂) :
    circulantJoinMatrix c d α β (Fin.natAdd k₁ i) (Fin.natAdd k₁ m) =
      Matrix.circulant d i m := by simp [circulantJoinMatrix_def]

/-- For nonzero `j : Fin k₁`, appending `k₂` zeros on the right of `phaseVec (twistedState k₁ j)`
gives a right eigenvector of `circulantJoinMatrix c d α β` at
`Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k₁) j`. -/
theorem circulantJoinMatrix_mulVec_append_zero_right {k₁ k₂ : ℕ} [NeZero k₁] (c : Fin k₁ → ℝ)
    (d : Fin k₂ → ℝ) (α β : ℝ) {j : Fin k₁} (hj : j ≠ 0) :
    (circulantJoinMatrix c d α β).map Complex.ofReal *ᵥ
        Fin.append (phaseVec (twistedState k₁ j)) 0 =
      Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k₁) j •
        Fin.append (phaseVec (twistedState k₁ j)) 0 := by
  ext x; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) x
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply,
      circulantJoinMatrix_castAdd_castAdd, circulantJoinMatrix_castAdd_natAdd, Fin.append_left,
      Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply]
    exact congrFun (circulant_mulVec_phaseVec_twistedState c j) i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply,
      circulantJoinMatrix_natAdd_castAdd, circulantJoinMatrix_natAdd_natAdd, Fin.append_left,
      Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply,
      smul_zero, ← Finset.mul_sum, sum_phaseVec_twistedState_eq_zero hj]

/-- For `j ≠ 0` in `Fin k₁`, `Fin.append (phaseVec (twistedState k₁ j)) 0` satisfies
`Module.End.HasEigenvector` for `((circulantJoinMatrix c d α β).map Complex.ofReal).mulVecLin`. -/
theorem hasEigenvector_circulantJoinMatrix_append_zero_right {k₁ k₂ : ℕ} [NeZero k₁]
    (c : Fin k₁ → ℝ) (d : Fin k₂ → ℝ) (α β : ℝ) {j : Fin k₁} (hj : j ≠ 0) :
    Module.End.HasEigenvector ((circulantJoinMatrix c d α β).map Complex.ofReal).mulVecLin
      (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k₁) j)
      (Fin.append (phaseVec (twistedState k₁ j)) 0) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨by simpa only [Matrix.mulVecLin_apply] using
    circulantJoinMatrix_mulVec_append_zero_right c d α β hj, fun hzero ↦ ?_⟩
  have hj_zero := congrFun hzero (Fin.castAdd k₂ j)
  rw [Fin.append_left, Pi.zero_apply] at hj_zero
  exact phaseVec_ne_zero (twistedState k₁ j) j hj_zero

/-- For nonzero `j : Fin k₂`, prepending `k₁` zeros on the left of `phaseVec (twistedState k₂ j)`
gives a right eigenvector of `circulantJoinMatrix c d α β` at
`Matrix.circulantEigenvalue (fun r ↦ (d r : ℂ)) (omegaRoot k₂) j`. -/
theorem circulantJoinMatrix_mulVec_append_zero_left {k₁ k₂ : ℕ} [NeZero k₂] (c : Fin k₁ → ℝ)
    (d : Fin k₂ → ℝ) (α β : ℝ) {j : Fin k₂} (hj : j ≠ 0) :
    (circulantJoinMatrix c d α β).map Complex.ofReal *ᵥ
        Fin.append (0 : Fin k₁ → ℂ) (phaseVec (twistedState k₂ j)) =
      Matrix.circulantEigenvalue (fun r ↦ (d r : ℂ)) (omegaRoot k₂) j •
        Fin.append (0 : Fin k₁ → ℂ) (phaseVec (twistedState k₂ j)) := by
  ext x; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) x
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply,
      circulantJoinMatrix_castAdd_castAdd, circulantJoinMatrix_castAdd_natAdd, Fin.append_left,
      Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply,
      smul_zero, ← Finset.mul_sum, sum_phaseVec_twistedState_eq_zero hj]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply,
      circulantJoinMatrix_natAdd_castAdd, circulantJoinMatrix_natAdd_natAdd, Fin.append_left,
      Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply]
    exact congrFun (circulant_mulVec_phaseVec_twistedState d j) i

/-- For `j ≠ 0` in `Fin k₂`, `Fin.append 0 (phaseVec (twistedState k₂ j))` satisfies
`Module.End.HasEigenvector` for `((circulantJoinMatrix c d α β).map Complex.ofReal).mulVecLin`. -/
theorem hasEigenvector_circulantJoinMatrix_append_zero_left {k₁ k₂ : ℕ} [NeZero k₂]
    (c : Fin k₁ → ℝ) (d : Fin k₂ → ℝ) (α β : ℝ) {j : Fin k₂} (hj : j ≠ 0) :
    Module.End.HasEigenvector ((circulantJoinMatrix c d α β).map Complex.ofReal).mulVecLin
      (Matrix.circulantEigenvalue (fun r ↦ (d r : ℂ)) (omegaRoot k₂) j)
      (Fin.append (0 : Fin k₁ → ℂ) (phaseVec (twistedState k₂ j))) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨by simpa only [Matrix.mulVecLin_apply] using
    circulantJoinMatrix_mulVec_append_zero_left c d α β hj, fun hzero ↦ ?_⟩
  have hj_zero := congrFun hzero (Fin.natAdd k₁ j)
  rw [Fin.append_right, Pi.zero_apply] at hj_zero
  exact phaseVec_ne_zero (twistedState k₂ j) j hj_zero

/-- Disproof of the constant term `c 0` in place of `d 0` for the second-layer eigenvalue: at
`k₁ = k₂ = 2`, `c = ![1, 0]`, `d = ![0, 0]`, `α = β = 0`, and `j = 1 ≠ 0`,
`(c 0 : ℂ) + (d 1 : ℂ) * omegaRoot 2 ^ 1 = 1` whereas multiplying `circulantJoinMatrix c d 0 0` by
`Fin.append 0 (phaseVec (twistedState 2 1))` does not equal `1 • Fin.append 0 (phaseVec ...)`. -/
theorem erratum_circulantJoinMatrix_c0_typo_counterexample :
    let c : Fin 2 → ℝ := ![1, 0]
    let d : Fin 2 → ℝ := ![0, 0]
    (1 : Fin 2) ≠ 0 ∧
      (c 0 : ℂ) + (d 1 : ℂ) * omegaRoot 2 ^ (1 : ℕ) = 1 ∧
      (circulantJoinMatrix c d 0 0).map Complex.ofReal *ᵥ
          Fin.append (0 : Fin 2 → ℂ) (phaseVec (twistedState 2 1)) ≠
        (1 : ℂ) • Fin.append (0 : Fin 2 → ℂ) (phaseVec (twistedState 2 1)) := by
  intro c d
  refine ⟨by decide, by simp [c, d], fun h ↦ ?_⟩
  have h_eig := circulantJoinMatrix_mulVec_append_zero_left c d 0 0 (j := 1) (by decide)
  have hd0 : Matrix.circulantEigenvalue (fun r ↦ (d r : ℂ)) (omegaRoot 2) 1 = 0 := by
    rw [Matrix.circulantEigenvalue_def, Fin.sum_univ_two]; simp [d]
  rw [h, hd0, zero_smul, one_smul] at h_eig
  have h_eval := congrFun h_eig (Fin.natAdd 2 (0 : Fin 2))
  rw [Fin.append_right, Pi.zero_apply] at h_eval
  exact phaseVec_ne_zero (twistedState 2 1) 0 h_eval

/-- The two-layer twisted state on `k + k` oscillators concatenating `twistedState k j` on the
first layer with `m ↦ twistedState k j m + ϕ` on the second layer. -/
noncomputable def multilayerTwistedState (k : ℕ) (j : Fin k) (ϕ : ℝ) : Fin (k + k) → ℝ :=
  Fin.append (twistedState k j) (fun m ↦ twistedState k j m + ϕ)

theorem multilayerTwistedState_def (k : ℕ) (j : Fin k) (ϕ : ℝ) :
    multilayerTwistedState k j ϕ =
      Fin.append (twistedState k j) (fun m ↦ twistedState k j m + ϕ) := by rfl

@[simp, grind =]
theorem multilayerTwistedState_castAdd (k : ℕ) (j : Fin k) (ϕ : ℝ) (m : Fin k) :
    multilayerTwistedState k j ϕ (Fin.castAdd k m) = twistedState k j m := by
  rw [multilayerTwistedState_def, Fin.append_left]

@[grind =]
theorem multilayerTwistedState_natAdd (k : ℕ) (j : Fin k) (ϕ : ℝ) (m : Fin k) :
    multilayerTwistedState k j ϕ (Fin.natAdd k m) = twistedState k j m + ϕ := by
  rw [multilayerTwistedState_def, Fin.append_right]

@[simp, grind =]
theorem multilayerTwistedState_addNat (k : ℕ) (j : Fin k) (ϕ : ℝ) (m : Fin k) :
    multilayerTwistedState k j ϕ (m.addNat k) = twistedState k j m + ϕ := by
  rw [← Fin.natAdd_eq_addNat, multilayerTwistedState_natAdd]

/-- `phaseVec (multilayerTwistedState k j ϕ)` decomposes as `w_j + exp (I * ϕ) • z_j`. -/
theorem phaseVec_multilayerTwistedState (k : ℕ) (j : Fin k) (ϕ : ℝ) :
    phaseVec (multilayerTwistedState k j ϕ) = Fin.append (phaseVec (twistedState k j)) 0 +
      Complex.exp (Complex.I * (ϕ : ℂ)) • Fin.append 0 (phaseVec (twistedState k j)) := by
  ext x; refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) x
  · rw [phaseVec_apply, multilayerTwistedState_castAdd, ← phaseVec_apply, Pi.add_apply,
      Pi.smul_apply, Fin.append_left, Fin.append_left, Pi.zero_apply, smul_zero, add_zero]
  · rw [phaseVec_apply, multilayerTwistedState_natAdd,
      ← phaseVec_apply (fun r ↦ twistedState k j r + ϕ), phaseVec_add_const, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Fin.append_right, Fin.append_right, Pi.zero_apply, zero_add]

/-- When both layers share `Matrix.circulant c`, for `j ≠ 0` and `α β ϕ : ℝ`,
`phaseVec (multilayerTwistedState k j ϕ)` is an eigenvector of `circulantJoinMatrix c c α β`. -/
theorem circulantJoinMatrix_mulVec_phaseVec_multilayerTwistedState {k : ℕ} [NeZero k]
    (c : Fin k → ℝ) (α β : ℝ) {j : Fin k} (hj : j ≠ 0) (ϕ : ℝ) :
    (circulantJoinMatrix c c α β).map Complex.ofReal *ᵥ
        phaseVec (multilayerTwistedState k j ϕ) =
      Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j •
        phaseVec (multilayerTwistedState k j ϕ) := by
  rw [phaseVec_multilayerTwistedState, Matrix.mulVec_add, Matrix.mulVec_smul,
    circulantJoinMatrix_mulVec_append_zero_right c c α β hj,
    circulantJoinMatrix_mulVec_append_zero_left c c α β hj, smul_add,
    smul_comm (Complex.exp (Complex.I * (ϕ : ℂ)))
      (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j)]

/-- For `j ≠ 0`, `phaseVec (multilayerTwistedState k j ϕ)` satisfies `Module.End.HasEigenvector`
for `((circulantJoinMatrix c c α β).map Complex.ofReal).mulVecLin`. -/
theorem hasEigenvector_circulantJoinMatrix_phaseVec_multilayerTwistedState {k : ℕ} [NeZero k]
    (c : Fin k → ℝ) (α β : ℝ) {j : Fin k} (hj : j ≠ 0) (ϕ : ℝ) :
    Module.End.HasEigenvector ((circulantJoinMatrix c c α β).map Complex.ofReal).mulVecLin
      (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j)
      (phaseVec (multilayerTwistedState k j ϕ)) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨by simpa only [Matrix.mulVecLin_apply] using
    circulantJoinMatrix_mulVec_phaseVec_multilayerTwistedState c α β hj ϕ, fun hzero ↦ ?_⟩
  exact phaseVec_ne_zero (multilayerTwistedState k j ϕ) (Fin.castAdd k j)
    (congrFun hzero (Fin.castAdd k j))

/-- If `Matrix.circulant c` is symmetric, then for `j ≠ 0` and any `α β ϕ ε : ℝ`,
`multilayerTwistedState k j ϕ` is an analytical equilibrium of `circulantJoinMatrix c c α β`. -/
theorem isAnalyticalEquilibrium_circulantJoinMatrix_multilayerTwistedState {k : ℕ} [NeZero k]
    {c : Fin k → ℝ} (hc : (Matrix.circulant c).IsSymm) (α β : ℝ) {j : Fin k} (hj : j ≠ 0)
    (ϕ ε : ℝ) :
    IsAnalyticalEquilibrium (circulantJoinMatrix c c α β) ε (multilayerTwistedState k j ϕ) := by
  refine isAnalyticalEquilibrium_of_mulVec_phaseVec
    (μ := (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j).re) ?_ ε
  rw [circulantJoinMatrix_mulVec_phaseVec_multilayerTwistedState c α β hj ϕ,
    ← circulantEigenvalue_eq_ofReal_re_of_isSymm hc j]

/-- If `Matrix.circulant c` is symmetric, then for `j ≠ 0` and any `α β ϕ ε : ℝ`,
`multilayerTwistedState k j ϕ` is an equilibrium point of
`kuramotoField (circulantJoinMatrix c c α β) ε`. -/
theorem isEquilibriumPoint_kuramotoField_circulantJoinMatrix_multilayerTwistedState {k : ℕ}
    [NeZero k] {c : Fin k → ℝ} (hc : (Matrix.circulant c).IsSymm) (α β : ℝ) {j : Fin k}
    (hj : j ≠ 0) (ϕ ε : ℝ) :
    IsEquilibriumPoint (kuramotoField (circulantJoinMatrix c c α β) ε)
      (multilayerTwistedState k j ϕ) := by
  refine isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec
    (μ := (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j).re) ?_ ε
  rw [circulantJoinMatrix_mulVec_phaseVec_multilayerTwistedState c α β hj ϕ,
    ← circulantEigenvalue_eq_ofReal_re_of_isSymm hc j]

end TwoLayerCirculantJoin

/-! ### 2. $d$-Layer Joins of Identical Circulant Networks -/

section DLayerCirculantJoin

/-- The `(d × k) × (d × k)` matrix joining `d` copies of `Matrix.circulant c` across distinct
layers `a ≠ b` via uniform block weights `B a b`. -/
def dLayerCirculantMatrix {d k : ℕ} (c : Fin k → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d × Fin k) (Fin d × Fin k) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Matrix.circulant c p.2 q.2 else B p.1 q.1

theorem dLayerCirculantMatrix_def {d k : ℕ} (c : Fin k → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    dLayerCirculantMatrix c B =
      Matrix.of fun p q ↦ if p.1 = q.1 then Matrix.circulant c p.2 q.2 else B p.1 q.1 := by rfl

@[simp, grind =]
theorem dLayerCirculantMatrix_apply {d k : ℕ} (c : Fin k → ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (p q : Fin d × Fin k) :
    dLayerCirculantMatrix c B p q =
      if p.1 = q.1 then Matrix.circulant c p.2 q.2 else B p.1 q.1 := by rfl

/-- The $d$-layer twisted state assigning phase `twistedState k j p.2 + ψ p.1` to node `p`. -/
noncomputable def dLayerTwistedState {d : ℕ} (k : ℕ) (j : Fin k) (ψ : Fin d → ℝ) :
    Fin d × Fin k → ℝ := fun p ↦ twistedState k j p.2 + ψ p.1

theorem dLayerTwistedState_def {d : ℕ} (k : ℕ) (j : Fin k) (ψ : Fin d → ℝ) :
    dLayerTwistedState k j ψ = fun p ↦ twistedState k j p.2 + ψ p.1 := by rfl

@[simp, grind =]
theorem dLayerTwistedState_apply {d : ℕ} (k : ℕ) (j : Fin k) (ψ : Fin d → ℝ) (p : Fin d × Fin k) :
    dLayerTwistedState k j ψ p = twistedState k j p.2 + ψ p.1 := by rfl

/-- For `j ≠ 0` in `Fin k`, inter-layer matrix `B`, and layer shifts `ψ : Fin d → ℝ`,
`phaseVec (dLayerTwistedState k j ψ)` is a right eigenvector of `dLayerCirculantMatrix c B` at
`Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j`. -/
theorem dLayerCirculantMatrix_mulVec_phaseVec_dLayerTwistedState {d k : ℕ} [NeZero k]
    (c : Fin k → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) {j : Fin k} (hj : j ≠ 0) (ψ : Fin d → ℝ) :
    (dLayerCirculantMatrix c B).map Complex.ofReal *ᵥ phaseVec (dLayerTwistedState k j ψ) =
      Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j •
        phaseVec (dLayerTwistedState k j ψ) := by
  ext ⟨a, m⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply,
    dLayerCirculantMatrix_apply, Pi.smul_apply, smul_eq_mul]
  have hphase (b : Fin d) (r : Fin k) :
      phaseVec (dLayerTwistedState k j ψ) (b, r) =
        Complex.exp (Complex.I * (ψ b : ℂ)) * phaseVec (twistedState k j) r := by
    simpa [Pi.smul_apply, smul_eq_mul] using
      congrFun (phaseVec_add_const (twistedState k j) (ψ b)) r
  have hinner (b : Fin d) :
      (∑ r : Fin k, ((if a = b then Matrix.circulant c m r else B a b : ℝ) : ℂ) *
          phaseVec (dLayerTwistedState k j ψ) (b, r)) =
        if b = a then
          Complex.exp (Complex.I * (ψ a : ℂ)) *
            (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j *
              phaseVec (twistedState k j) m)
        else 0 := by
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte]
      have hfactor :
          ∑ r : Fin k, ((Matrix.circulant c m r : ℝ) : ℂ) *
              phaseVec (dLayerTwistedState k j ψ) (b, r) =
            Complex.exp (Complex.I * (ψ b : ℂ)) *
              ∑ r : Fin k, ((Matrix.circulant c m r : ℝ) : ℂ) * phaseVec (twistedState k j) r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hphase b r]; ring
      rw [hfactor]; congr 1
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun (circulant_mulVec_phaseVec_twistedState c j) m
    · simp only [Ne.symm hba, hba, ↓reduceIte]
      have hfactor :
          ∑ r : Fin k, (B a b : ℂ) * phaseVec (dLayerTwistedState k j ψ) (b, r) =
            ((B a b : ℂ) * Complex.exp (Complex.I * (ψ b : ℂ))) *
              ∑ r : Fin k, phaseVec (twistedState k j) r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hphase b r, mul_assoc]
      rw [hfactor, sum_phaseVec_twistedState_eq_zero hj, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp only [Finset.mem_univ, ↓reduceIte, hphase a m]; ring

/-- When `[NeZero d]` and `j ≠ 0` in `Fin k`, `phaseVec (dLayerTwistedState k j ψ)` satisfies
`Module.End.HasEigenvector` for `((dLayerCirculantMatrix c B).map Complex.ofReal).mulVecLin`. -/
theorem hasEigenvector_dLayerCirculantMatrix_phaseVec_dLayerTwistedState {d k : ℕ} [NeZero d]
    [NeZero k] (c : Fin k → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) {j : Fin k} (hj : j ≠ 0)
    (ψ : Fin d → ℝ) :
    Module.End.HasEigenvector ((dLayerCirculantMatrix c B).map Complex.ofReal).mulVecLin
      (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j)
      (phaseVec (dLayerTwistedState k j ψ)) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨by simpa only [Matrix.mulVecLin_apply] using
    dLayerCirculantMatrix_mulVec_phaseVec_dLayerTwistedState c B hj ψ, fun hzero ↦ ?_⟩
  exact phaseVec_ne_zero (dLayerTwistedState k j ψ) (0, j) (congrFun hzero (0, j))

/-- If `Matrix.circulant c` is symmetric, then for any `B`, `j ≠ 0`, `ψ`, and `ε : ℝ`,
`dLayerTwistedState k j ψ` is an analytical equilibrium of `dLayerCirculantMatrix c B`. -/
theorem isAnalyticalEquilibrium_dLayerCirculantMatrix_dLayerTwistedState {d k : ℕ} [NeZero k]
    {c : Fin k → ℝ} (hc : (Matrix.circulant c).IsSymm) (B : Matrix (Fin d) (Fin d) ℝ)
    {j : Fin k} (hj : j ≠ 0) (ψ : Fin d → ℝ) (ε : ℝ) :
    IsAnalyticalEquilibrium (dLayerCirculantMatrix c B) ε (dLayerTwistedState k j ψ) := by
  refine isAnalyticalEquilibrium_of_mulVec_phaseVec
    (μ := (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j).re) ?_ ε
  rw [dLayerCirculantMatrix_mulVec_phaseVec_dLayerTwistedState c B hj ψ,
    ← circulantEigenvalue_eq_ofReal_re_of_isSymm hc j]

/-- If `Matrix.circulant c` is symmetric, then for any `B`, `j ≠ 0`, `ψ`, and `ε : ℝ`,
`dLayerTwistedState k j ψ` is a Kuramoto equilibrium of `dLayerCirculantMatrix c B`. -/
theorem isEquilibriumPoint_kuramotoField_dLayerCirculantMatrix_dLayerTwistedState {d k : ℕ}
    [NeZero k] {c : Fin k → ℝ} (hc : (Matrix.circulant c).IsSymm) (B : Matrix (Fin d) (Fin d) ℝ)
    {j : Fin k} (hj : j ≠ 0) (ψ : Fin d → ℝ) (ε : ℝ) :
    IsEquilibriumPoint (kuramotoField (dLayerCirculantMatrix c B) ε)
      (dLayerTwistedState k j ψ) := by
  refine isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec
    (μ := (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot k) j).re) ?_ ε
  rw [dLayerCirculantMatrix_mulVec_phaseVec_dLayerTwistedState c B hj ψ,
    ← circulantEigenvalue_eq_ofReal_re_of_isSymm hc j]

end DLayerCirculantJoin

/-! ### 3. Kuramoto Order Parameter and Non-Circulant Benchmark -/

section KuramotoOrderParameter

/-- The complex Kuramoto mean field `Dynamics.kuramotoMeanField n θ` equals
`n⁻¹ * ∑ k, phaseVec θ k`. -/
theorem kuramotoMeanField_eq_inv_mul_sum_phaseVec (n : ℕ) (θ : Fin n → ℝ) :
    kuramotoMeanField n θ = ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin n, phaseVec θ k := by
  simp [kuramotoMeanField_def, phaseVec_apply]

/-- Every nontrivial twisted state (`j ≠ 0`) has vanishing complex Kuramoto mean field. -/
theorem kuramotoMeanField_twistedState_eq_zero {n : ℕ} [NeZero n] {j : Fin n} (hj : j ≠ 0) :
    kuramotoMeanField n (twistedState n j) = 0 := by
  rw [kuramotoMeanField_eq_inv_mul_sum_phaseVec, sum_phaseVec_twistedState_eq_zero hj, mul_zero]

/-- Every nontrivial twisted state (`j ≠ 0`) has Kuramoto order parameter `R = 0`, contrasting with
synchronized states (`Dynamics.kuramotoOrderParam_const` giving `R = 1`). -/
theorem kuramotoOrderParam_twistedState_eq_zero {n : ℕ} [NeZero n] {j : Fin n} (hj : j ≠ 0) :
    kuramotoOrderParam n (twistedState n j) = 0 := by
  rw [kuramotoOrderParam_def, kuramotoMeanField_twistedState_eq_zero hj, norm_zero]

/-- Every nontrivial two-layer twisted state (`j ≠ 0`) has vanishing complex Kuramoto mean field. -/
theorem kuramotoMeanField_multilayerTwistedState_eq_zero {k : ℕ} [NeZero k] {j : Fin k}
    (hj : j ≠ 0) (ϕ : ℝ) :
    kuramotoMeanField (k + k) (multilayerTwistedState k j ϕ) = 0 := by
  rw [kuramotoMeanField_eq_inv_mul_sum_phaseVec]
  simp_rw [congrFun (phaseVec_multilayerTwistedState k j ϕ), Pi.add_apply]
  rw [Finset.sum_add_distrib, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, Pi.zero_apply,
    Finset.sum_const_zero, add_zero, smul_eq_mul, ← Finset.mul_sum,
    sum_phaseVec_twistedState_eq_zero hj, mul_zero]

/-- Every nontrivial two-layer twisted state (`j ≠ 0`) has Kuramoto order parameter `R = 0`. -/
theorem kuramotoOrderParam_multilayerTwistedState_eq_zero {k : ℕ} [NeZero k] {j : Fin k}
    (hj : j ≠ 0) (ϕ : ℝ) :
    kuramotoOrderParam (k + k) (multilayerTwistedState k j ϕ) = 0 := by
  rw [kuramotoOrderParam_def, kuramotoMeanField_multilayerTwistedState_eq_zero hj ϕ, norm_zero]

/-- Joint non-vacuity benchmark on the `5`-node undirected ring `c5 = ![0, 1, 0, 0, 1]` with
`α = 1 / 4` (`0.25`), `β = 3 / 4` (`0.75`), `j = 1`, `ϕ = π / 3`, and `ε = 1`: `Matrix.circulant c5`
is symmetric, the `10 × 10` join matrix `A` is neither symmetric nor circulant, and
`multilayerTwistedState 5 1 (π / 3)` has `R = 0` and is both an analytical and a classical Kuramoto
equilibrium of `A`. -/
theorem multilayer_noncirculant_kuramoto_witness :
    let c5 : Fin 5 → ℝ := ![0, 1, 0, 0, 1]
    let A : Matrix (Fin (5 + 5)) (Fin (5 + 5)) ℝ := circulantJoinMatrix c5 c5 (1 / 4) (3 / 4)
    let θ₀ : Fin (5 + 5) → ℝ := multilayerTwistedState 5 1 (Real.pi / 3)
    (Matrix.circulant c5).IsSymm ∧ ¬ A.IsSymm ∧ (¬ ∃ g : Fin (5 + 5) → ℝ, A = Matrix.circulant g) ∧
      kuramotoOrderParam (5 + 5) θ₀ = 0 ∧ IsAnalyticalEquilibrium A 1 θ₀ ∧
      IsEquilibriumPoint (kuramotoField A 1) θ₀ := by
  intro c5 A θ₀
  have hc5 : (Matrix.circulant c5).IsSymm := by
    rw [Matrix.Fin.circulant_isSymm_iff]; intro i; fin_cases i <;> rfl
  refine ⟨hc5, ?_, ?_, kuramotoOrderParam_multilayerTwistedState_eq_zero (by decide) (Real.pi / 3),
    isAnalyticalEquilibrium_circulantJoinMatrix_multilayerTwistedState hc5 (1 / 4) (3 / 4)
      (by decide) (Real.pi / 3) 1,
    isEquilibriumPoint_kuramotoField_circulantJoinMatrix_multilayerTwistedState hc5 (1 / 4) (3 / 4)
      (by decide) (Real.pi / 3) 1⟩
  · intro hsymm
    have h05 := hsymm.apply (Fin.castAdd 5 (0 : Fin 5)) (Fin.natAdd 5 (0 : Fin 5))
    dsimp only [A] at h05
    rw [circulantJoinMatrix_natAdd_castAdd, circulantJoinMatrix_castAdd_natAdd] at h05
    norm_num at h05
  · rintro ⟨g, hg⟩
    have h1 := congrArg (fun M ↦ M (Fin.castAdd 5 (0 : Fin 5)) (Fin.natAdd 5 (0 : Fin 5))) hg
    have h2 := congrArg (fun M ↦ M (Fin.natAdd 5 (0 : Fin 5)) (Fin.castAdd 5 (0 : Fin 5))) hg
    simp only [A, circulantJoinMatrix_castAdd_natAdd, circulantJoinMatrix_natAdd_castAdd,
      Matrix.circulant_apply] at h1 h2
    have hidx : Fin.castAdd 5 (0 : Fin 5) - Fin.natAdd 5 (0 : Fin 5) =
        Fin.natAdd 5 (0 : Fin 5) - Fin.castAdd 5 (0 : Fin 5) := by decide
    rw [hidx, ← h2] at h1; norm_num at h1

end KuramotoOrderParameter

end Papers.arxiv_2111_02568
