module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2111_00908.LowEnergyHubbard
public import Papers.arxiv_2111_00908.Propagators

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Iterative Spin-Flip Interaction: Two-Point Kernels, Dyson Derivative, and Ansatz

Foundational definitions and calculus for Section III.B and Figure 1 of Sjöstrand and Aryasetiawan
(`arXiv:2111.00908v1`): the two-point spin-pair kernel carrier, first-iteration two-point and
four-point collective vertices `\label{inter1}`, two-point electron-hole polarization `\label{dP}`,
Dyson screened-interaction Fréchet derivative `\label{dW}` via `hasFDerivAt_ringInverse`, the
crossing-symmetrized correlation ansatz `\label{naajs}`, the second-iteration spin-flip kernel
`secondIterSpinFlipVertex`, and spin-sector / transpose symmetries of the Dyson inverse. All
results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».TwoPointSpinKernel`, `firstIterTwoPoint`, `firstIterFourPoint`,
  `firstIterTwoPoint_mul_inv`: two-point spin-pair kernel carrier, first-iteration two-point and
  four-point collective vertices `\label{inter1}`, Pauli-exclusion vanishing of equal-spin
  components, and explicit matrix inverse.
* `Papers.«arxiv-2111.00908».twoPointPolarization`, `fderiv_twoPointPolarization_entry_eq`,
  `fderiv_twoPointPolarization_apply`, `fderiv_twoPointScreenedInteraction`: two-point
  electron-hole polarization, Fréchet derivative `\label{dP}`, and Dyson inverse derivative
  `\label{dW}`.
* `Papers.«arxiv-2111.00908».crossingCorrAnsatz`, `isCrossingSymmetric_crossingCorrAnsatz`,
  `secondIterSpinFlipVertex`: crossing-symmetrized two-point correlation ansatz `\label{naajs}` and
  second-iteration spin-flip vertex `\label{najsest0}`.
* `Papers.«arxiv-2111.00908».IsSpinConservingTwoPoint`, `isSpinConservingTwoPoint_dysonInverse`,
  `twoPointScreened_flip_symm`: spin-sector conservation and spin-pair transpose symmetry of the
  Dyson matrix inverse $\mathcal{W}^\bullet$.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. III.B & Fig. 1 (`\label{secit}`, `\label{fig:fig1}`): first iteration
  `\label{inter1}`, crossing-symmetrized two-point correlation ansatz `\label{naajs}`, Dyson
  functional derivatives `\label{dW}` and `\label{dP}`, and second-iteration spin-flip kernel
  `\label{najsest0}`.
-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex
open scoped Matrix.Norms.Operator

/-! ### 1. First Iteration and Two-Point Spin-Pair Kernels -/

/-- Two-point spin-pair kernel carrier $K^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(x_1, x_3)$
indexed by `(X × Spin × Spin)` (`\label{secit}`). -/
abbrev TwoPointSpinKernel (X : Type*) : Type _ :=
  Matrix (X × Spin × Spin) (X × Spin × Spin) ℂ

/-- First-iteration two-point collective vertex
${\mathcal{V}^\bullet}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(x_1, x_3)
= 2 \delta_{13} \mathcal{U}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(x_1)$ (`\label{inter1}`). -/
noncomputable def firstIterTwoPoint {X : Type*} [DecidableEq X] (U : X → ℂ) :
    TwoPointSpinKernel X :=
  Matrix.of fun ⟨x₁, σ₁, σ₂⟩ ⟨x₃, σ₃, σ₄⟩ ↦
    if x₁ = x₃ then (2 : ℂ) * hubbardSpinVertex U x₁ σ₁ σ₂ σ₃ σ₄ else 0

theorem firstIterTwoPoint_def {X : Type*} [DecidableEq X] (U : X → ℂ) :
    firstIterTwoPoint U =
      Matrix.of fun ⟨x₁, σ₁, σ₂⟩ ⟨x₃, σ₃, σ₄⟩ ↦
        if x₁ = x₃ then (2 : ℂ) * hubbardSpinVertex U x₁ σ₁ σ₂ σ₃ σ₄ else 0 :=
  (rfl)

@[simp]
theorem firstIterTwoPoint_apply {X : Type*} [DecidableEq X] (U : X → ℂ)
    (x₁ x₃ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    firstIterTwoPoint U (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) =
      if x₁ = x₃ then (2 : ℂ) * hubbardSpinVertex U x₁ σ₁ σ₂ σ₃ σ₄ else 0 :=
  (rfl)

/-- Spin-flip component ${\mathcal{V}^\bullet}^{\downarrow\uparrow}_{\downarrow\uparrow}(1, 3)
= -\delta_{13} \mathcal{U}(1)$ of the first-iteration two-point vertex (`\label{inter1}`). -/
theorem firstIterTwoPoint_down_up {X : Type*} [DecidableEq X] (U : X → ℂ) (x₁ x₃ : X) :
    firstIterTwoPoint U (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) =
      if x₁ = x₃ then -U x₁ else 0 := by
  rw [firstIterTwoPoint_apply, hubbardSpinVertex_down_up_down_up]
  split_ifs <;> ring

/-- Longitudinal spin-pair exchange component
${\mathcal{V}^\bullet}^{\downarrow\downarrow}_{\uparrow\uparrow}(1, 3) =
\delta_{13} \mathcal{U}(1)$. -/
theorem firstIterTwoPoint_down_down_up_up {X : Type*} [DecidableEq X] (U : X → ℂ) (x₁ x₃ : X) :
    firstIterTwoPoint U (x₁, spinDown, spinDown) (x₃, spinUp, spinUp) =
      if x₁ = x₃ then U x₁ else 0 := by
  rw [firstIterTwoPoint_apply, hubbardSpinVertex_down_down_up_up]
  split_ifs <;> ring

/-- Opposite longitudinal spin-pair component
${\mathcal{V}^\bullet}^{\uparrow\uparrow}_{\downarrow\downarrow}(1, 3) =
\delta_{13} \mathcal{U}(1)$. -/
theorem firstIterTwoPoint_up_up_down_down {X : Type*} [DecidableEq X] (U : X → ℂ) (x₁ x₃ : X) :
    firstIterTwoPoint U (x₁, spinUp, spinUp) (x₃, spinDown, spinDown) =
      if x₁ = x₃ then U x₁ else 0 := by
  rw [firstIterTwoPoint_apply, hubbardSpinVertex_up_up_down_down]
  split_ifs <;> ring

/-- Equal-spin diagonal components ${\mathcal{V}^\bullet}^{\sigma\sigma}_{\sigma\sigma}(1, 3) = 0$
vanish by Pauli exclusion, accounting for the two cancelled terms in `\label{najsest0}`. -/
theorem firstIterTwoPoint_self_eq_zero {X : Type*} [DecidableEq X]
    (U : X → ℂ) (x₁ x₃ : X) (σ : Spin) :
    firstIterTwoPoint U (x₁, σ, σ) (x₃, σ, σ) = 0 := by
  simp [firstIterTwoPoint_apply]

/-- First-iteration four-point collective vertex
${\mathcal{V}^\bullet}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(12, 34)
= 2 \delta_{12} \delta_{23} \delta_{34} \mathcal{U}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(1)$
obtained by dropping $\mathcal{W}$ on the right-hand side of `\label{inter}` (`\label{inter1}`). -/
noncomputable def firstIterFourPoint {X : Type*} [DecidableEq X] (U : X → ℂ) : FourPointKernel X :=
  (2 : ℂ) • hubbardLocalKernel U

theorem firstIterFourPoint_def {X : Type*} [DecidableEq X] (U : X → ℂ) :
    firstIterFourPoint U = (2 : ℂ) • hubbardLocalKernel U :=
  (rfl)

@[simp]
theorem firstIterFourPoint_apply {X : Type*} [DecidableEq X] (U : X → ℂ)
    (x₁ x₂ x₃ x₄ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    firstIterFourPoint U ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) =
      if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then
        (2 : ℂ) * hubbardSpinVertex U x₁ σ₁ σ₂ σ₃ σ₄
      else 0 := by
  rw [firstIterFourPoint_def, Matrix.smul_apply, smul_eq_mul, hubbardLocalKernel_apply]
  split_ifs <;> ring

/-- `firstIterFourPoint U` inherits full crossing symmetry from `hubbardLocalKernel U`. -/
theorem isCrossingSymmetric_firstIterFourPoint {X : Type*} [DecidableEq X] (U : X → ℂ) :
    IsCrossingSymmetric (firstIterFourPoint U) :=
  (isCrossingSymmetric_hubbardLocalKernel U).smul 2

/-- Both equalities of `\label{inter1}`:
${\mathcal{V}^\bullet}^{\downarrow\uparrow}_{\downarrow\uparrow}(12, 34)
= \delta_{12} \delta_{34} {\mathcal{V}^\bullet}^{\downarrow\uparrow}_{\downarrow\uparrow}(13)
= -\delta_{12} \delta_{23} \delta_{34} \mathcal{U}(1)$. -/
theorem firstIterFourPoint_down_up {X : Type*} [DecidableEq X]
    (U : X → ℂ) (x₁ x₂ x₃ x₄ : X) :
    firstIterFourPoint U ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₄, spinUp)) =
      (if x₁ = x₂ ∧ x₃ = x₄ then
        firstIterTwoPoint U (x₁, spinDown, spinUp) (x₃, spinDown, spinUp)
      else 0) ∧
    firstIterFourPoint U ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₄, spinUp)) =
      if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then -U x₁ else 0 := by
  rw [firstIterFourPoint_apply, firstIterTwoPoint_down_up, hubbardSpinVertex_down_up_down_up]
  refine ⟨?_, by split_ifs <;> ring⟩
  by_cases h12 : x₁ = x₂
  · subst h12
    by_cases h34 : x₃ = x₄
    · subst h34
      by_cases h13 : x₁ = x₃
      · subst h13; simp; ring
      · simp [h13]
    · simp [h34]
  · simp [h12]

/-- Whenever $\mathcal{U}(x) \neq 0$ at every spacetime point, `firstIterTwoPoint U` has explicit
two-sided matrix inverse `firstIterTwoPoint (fun x ↦ (U x)⁻¹)` on `TwoPointSpinKernel X`. -/
theorem firstIterTwoPoint_mul_inv {X : Type*} [Fintype X] [DecidableEq X]
    {U : X → ℂ} (hU : ∀ x, U x ≠ 0) :
    firstIterTwoPoint U * firstIterTwoPoint (fun x ↦ (U x)⁻¹) = 1 ∧
      firstIterTwoPoint (fun x ↦ (U x)⁻¹) * firstIterTwoPoint U = 1 := by
  have hmul : ∀ (f g : X → ℂ), (∀ x, f x * g x = 1) →
      firstIterTwoPoint f * firstIterTwoPoint g = 1 := by
    intro f g hfg
    ext ⟨x₁, σ₁, σ₂⟩ ⟨x₃, σ₃, σ₄⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
    · by_cases hx : x₁ = x₃
      · subst hx
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, firstIterTwoPoint_apply, ↓reduceIte, Matrix.one_apply,
          Prod.mk.injEq, true_and]
        fin_cases σ₁ <;> fin_cases σ₂ <;> fin_cases σ₃ <;> fin_cases σ₄ <;>
          simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
            hubbardSpinVertex_def, Fin.reduceFinMk, sub_self, sub_zero, zero_sub, mul_zero,
            zero_mul, add_zero, zero_add] <;>
          linear_combination hfg x₁
      · rw [Fintype.sum_prod_type]
        simp only [firstIterTwoPoint_apply, hx, ↓reduceIte, mul_zero, Finset.sum_const_zero,
          Matrix.one_apply, Prod.mk.injEq, false_and]
    · intro y _ hy
      simp [Fintype.sum_prod_type, firstIterTwoPoint_apply, hy.symm]
    · simp
  exact ⟨hmul U (fun x ↦ (U x)⁻¹) fun x ↦ mul_inv_cancel₀ (hU x),
    hmul (fun x ↦ (U x)⁻¹) U fun x ↦ inv_mul_cancel₀ (hU x)⟩

/-! ### 2. Two-Point Polarization, Dyson Derivative, and Correlation Ansatz -/

/-- Two-point electron-hole polarization kernel
$\mathcal{P}^{\sigma_7 \sigma_8}_{\sigma_9 \sigma_{10}}(x_7, x_9)
= \mathcal{G}_{\sigma_7 \sigma_9}(x_7, x_9) \mathcal{G}_{\sigma_{10} \sigma_8}(x_9, x_7)$
(`\label{dW}`, `\label{dP}`). -/
def twoPointPolarization {X : Type*} (G : TwoPointField X) : TwoPointSpinKernel X :=
  Matrix.of fun ⟨x₇, σ₇, σ₈⟩ ⟨x₉, σ₉, σ₁₀⟩ ↦ G (x₇, σ₇) (x₉, σ₉) * G (x₉, σ₁₀) (x₇, σ₈)

theorem twoPointPolarization_def {X : Type*} (G : TwoPointField X) :
    twoPointPolarization G =
      Matrix.of fun ⟨x₇, σ₇, σ₈⟩ ⟨x₉, σ₉, σ₁₀⟩ ↦
        G (x₇, σ₇) (x₉, σ₉) * G (x₉, σ₁₀) (x₇, σ₈) :=
  (rfl)

@[simp]
theorem twoPointPolarization_apply {X : Type*} (G : TwoPointField X)
    (x₇ x₉ : X) (σ₇ σ₈ σ₉ σ₁₀ : Spin) :
    twoPointPolarization G (x₇, σ₇, σ₈) (x₉, σ₉, σ₁₀) =
      G (x₇, σ₇) (x₉, σ₉) * G (x₉, σ₁₀) (x₇, σ₈) :=
  (rfl)

private noncomputable def matrixSingleCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) : ℂ →L[ℂ] Matrix m n ℂ :=
  LinearMap.mkContinuous (Matrix.singleLinearMap ℂ i j) 1 fun c ↦ by
    rw [one_mul, Matrix.linfty_opNorm_def]
    change (((Finset.univ : Finset m).sup fun r ↦
      ∑ s : n, ‖Matrix.single i j c r s‖₊ : NNReal) : ℝ) ≤ ‖c‖
    have hsup : ((Finset.univ : Finset m).sup fun r ↦ ∑ s : n, ‖Matrix.single i j c r s‖₊) ≤
        ‖c‖₊ := by
      refine Finset.sup_le fun r _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · by_cases hr : i = r
        · subst hr; simp [Matrix.single_apply_same]
        · simp [hr]
      · intro s _ hs; simp [hs.symm]
      · simp
    exact_mod_cast hsup

@[simp]
private lemma matrixSingleCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) (c : ℂ) :
    matrixSingleCLM i j c = Matrix.single i j c :=
  rfl

private noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) : Matrix m n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M i j)

@[simp]
private lemma matrixEntryCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) (M : Matrix m n ℂ) :
    matrixEntryCLM i j M = M i j :=
  rfl

private lemma hasFDerivAt_matrixEntry {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) (M : Matrix m n ℂ) :
    HasFDerivAt (fun M' : Matrix m n ℂ ↦ M' i j) (matrixEntryCLM i j) M :=
  (matrixEntryCLM i j).hasFDerivAt

private lemma hasFDerivAt_twoPointPolarization_entry {X : Type*} [Fintype X]
    (G : TwoPointField X) (p q : X × Spin × Spin) :
    HasFDerivAt (fun G' : TwoPointField X ↦ twoPointPolarization G' p q)
      (G (q.1, q.2.2) (p.1, p.2.2) • matrixEntryCLM (p.1, p.2.1) (q.1, q.2.1) +
        G (p.1, p.2.1) (q.1, q.2.1) • matrixEntryCLM (q.1, q.2.2) (p.1, p.2.2)) G := by
  rcases p with ⟨x₇, σ₇, σ₈⟩
  rcases q with ⟨x₉, σ₉, σ₁₀⟩
  exact ((hasFDerivAt_matrixEntry (x₇, σ₇) (x₉, σ₉) G).fun_mul
    (hasFDerivAt_matrixEntry (x₉, σ₁₀) (x₇, σ₈) G)).congr_fderiv (add_comm _ _)

private lemma hasFDerivAt_twoPointPolarization {X : Type*} [Fintype X] [DecidableEq X]
    (G : TwoPointField X) :
    HasFDerivAt (twoPointPolarization (X := X))
      (∑ p : X × Spin × Spin, ∑ q : X × Spin × Spin,
        (matrixSingleCLM p q).comp
          (G (q.1, q.2.2) (p.1, p.2.2) • matrixEntryCLM (p.1, p.2.1) (q.1, q.2.1) +
            G (p.1, p.2.1) (q.1, q.2.1) • matrixEntryCLM (q.1, q.2.2) (p.1, p.2.2))) G := by
  have hsum :
      HasFDerivAt
        (fun G' : TwoPointField X ↦
          ∑ p : X × Spin × Spin, ∑ q : X × Spin × Spin,
            matrixSingleCLM p q (twoPointPolarization G' p q))
        (∑ p : X × Spin × Spin, ∑ q : X × Spin × Spin,
          (matrixSingleCLM p q).comp
            (G (q.1, q.2.2) (p.1, p.2.2) • matrixEntryCLM (p.1, p.2.1) (q.1, q.2.1) +
              G (p.1, p.2.1) (q.1, q.2.1) • matrixEntryCLM (q.1, q.2.2) (p.1, p.2.2))) G := by
    refine HasFDerivAt.fun_sum fun p _ ↦ HasFDerivAt.fun_sum fun q _ ↦ ?_
    exact (matrixSingleCLM p q).hasFDerivAt.comp G (hasFDerivAt_twoPointPolarization_entry G p q)
  have hfun :
      (fun G' : TwoPointField X ↦
        ∑ p : X × Spin × Spin, ∑ q : X × Spin × Spin,
          matrixSingleCLM p q (twoPointPolarization G' p q)) =
      twoPointPolarization := by
    ext G' p₀ q₀
    simp only [Matrix.sum_apply, matrixSingleCLM_apply]
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single q₀]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [hp]
    · simp
  rwa [hfun] at hsum

/-- `twoPointPolarization` is $\mathbb{C}$-Fréchet differentiable everywhere on
`TwoPointField X`. -/
theorem differentiableAt_twoPointPolarization {X : Type*} [Finite X]
    (G : TwoPointField X) :
    DifferentiableAt ℂ (twoPointPolarization (X := X)) G := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  exact (hasFDerivAt_twoPointPolarization G).differentiableAt

/-- Entrywise evaluation commutes with the Fréchet derivative of `twoPointPolarization`. -/
theorem fderiv_twoPointPolarization_entry_eq {X : Type*} [Finite X]
    (G δG : TwoPointField X) (p q : X × Spin × Spin) :
    (fderiv ℂ (twoPointPolarization (X := X)) G δG) p q =
      fderiv ℂ (fun G' ↦ twoPointPolarization G' p q) G δG := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hcomp := (hasFDerivAt_matrixEntry p q (twoPointPolarization G)).comp G
    (hasFDerivAt_twoPointPolarization G)
  rw [(hasFDerivAt_twoPointPolarization G).fderiv]
  exact (DFunLike.congr_fun hcomp.fderiv δG).symm

/-- Exact Fréchet derivative of the two-point polarization
$\delta \mathcal{P}^{\sigma_7 \sigma_8}_{\sigma_9 \sigma_{10}}(7, 9) /
\delta \mathcal{G}_{\sigma_5 \sigma_6}(5, 6)$ (`\label{dP}`). -/
theorem fderiv_twoPointPolarization_apply {X : Type*} [Finite X] [DecidableEq X]
    (G : TwoPointField X) (x₅ x₆ x₇ x₉ : X) (σ₅ σ₆ σ₇ σ₈ σ₉ σ₁₀ : Spin) :
    fderiv ℂ (fun G' ↦ twoPointPolarization G' (x₇, σ₇, σ₈) (x₉, σ₉, σ₁₀)) G
        (Matrix.single (x₅, σ₅) (x₆, σ₆) 1) =
      (if σ₇ = σ₅ ∧ σ₉ = σ₆ ∧ x₇ = x₅ ∧ x₉ = x₆ then G (x₉, σ₁₀) (x₇, σ₈) else 0) +
      (if σ₁₀ = σ₅ ∧ σ₈ = σ₆ ∧ x₉ = x₅ ∧ x₇ = x₆ then G (x₇, σ₇) (x₉, σ₉) else 0) := by
  let _ : Fintype X := Fintype.ofFinite X
  have h := hasFDerivAt_twoPointPolarization_entry G (x₇, σ₇, σ₈) (x₉, σ₉, σ₁₀)
  refine (DFunLike.congr_fun h.fderiv (Matrix.single (x₅, σ₅) (x₆, σ₆) 1)).trans ?_
  simp only [add_apply, smul_apply, matrixEntryCLM_apply, smul_eq_mul, Matrix.single_apply,
    Prod.mk.injEq]
  have hc1 : ((x₅ = x₇ ∧ σ₅ = σ₇) ∧ x₆ = x₉ ∧ σ₆ = σ₉) ↔
      (σ₇ = σ₅ ∧ σ₉ = σ₆ ∧ x₇ = x₅ ∧ x₉ = x₆) := by tauto
  have hc2 : ((x₅ = x₉ ∧ σ₅ = σ₁₀) ∧ x₆ = x₇ ∧ σ₆ = σ₈) ↔
      (σ₁₀ = σ₅ ∧ σ₈ = σ₆ ∧ x₉ = x₅ ∧ x₇ = x₆) := by tauto
  simp only [hc1, hc2]
  split_ifs <;> ring

/-- Dyson inverse chain rule for the two-point screened collective interaction
$\mathcal{W}^\bullet(\mathcal{G}') = (\mathcal{V}^{\bullet -1} - \mathcal{P}(\mathcal{G}'))^{-1}$:
$\delta \mathcal{W}^\bullet = \mathcal{W}^\bullet (\delta \mathcal{P}) \mathcal{W}^\bullet$
proved via `hasFDerivAt_ringInverse` (`\label{dW}`). -/
theorem fderiv_twoPointScreenedInteraction {X : Type*} [Fintype X] [DecidableEq X]
    (Vinv : TwoPointSpinKernel X) {G : TwoPointField X}
    (hUnit : IsUnit (Vinv - twoPointPolarization G)) (δG : TwoPointField X) :
    DifferentiableAt ℂ (fun G' : TwoPointField X ↦ (Vinv - twoPointPolarization G')⁻¹) G ∧
      fderiv ℂ (fun G' : TwoPointField X ↦ (Vinv - twoPointPolarization G')⁻¹) G δG =
        (Vinv - twoPointPolarization G)⁻¹ *
          fderiv ℂ (twoPointPolarization (X := X)) G δG *
          (Vinv - twoPointPolarization G)⁻¹ := by
  let u : (TwoPointSpinKernel X)ˣ := hUnit.unit
  have hu_val : (u : TwoPointSpinKernel X) = Vinv - twoPointPolarization G := IsUnit.unit_spec hUnit
  have hu_inv : (↑u⁻¹ : TwoPointSpinKernel X) = (Vinv - twoPointPolarization G)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu_val, Ring.inverse_unit]
  have hinner : HasFDerivAt (fun G' : TwoPointField X ↦ Vinv - twoPointPolarization G')
      (-fderiv ℂ (twoPointPolarization (X := X)) G) G := by
    rw [← zero_sub (fderiv ℂ (twoPointPolarization (X := X)) G)]
    exact (hasFDerivAt_const Vinv G).fun_sub (differentiableAt_twoPointPolarization G).hasFDerivAt
  have hinv_eq : (fun M : TwoPointSpinKernel X ↦ M⁻¹) = Ring.inverse :=
    funext fun M ↦ Matrix.nonsing_inv_eq_ringInverse M
  have houter : HasFDerivAt (fun M : TwoPointSpinKernel X ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℂ (TwoPointSpinKernel X) (↑u⁻¹) (↑u⁻¹))
      (Vinv - twoPointPolarization G) := by
    rw [hinv_eq, ← hu_val]
    exact hasFDerivAt_ringInverse u
  have hcomp := houter.comp G hinner
  refine ⟨hcomp.differentiableAt, ?_⟩
  refine (DFunLike.congr_fun hcomp.fderiv δG).trans ?_
  change -(↑u⁻¹ * -fderiv ℂ (twoPointPolarization (X := X)) G δG * ↑u⁻¹) = _
  rw [hu_inv]
  simp

/-- Crossing-symmetrized four-point correlation ansatz built from a two-point correlation kernel
$\mathcal{W}_c^\bullet$ (`\label{naajs}`):
$${\mathcal{W}_c^\bullet}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(12, 34)
= \delta_{12} \delta_{34} {\mathcal{W}_c^\bullet}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(13)
- \delta_{13} \delta_{24} {\mathcal{W}_c^\bullet}^{\sigma_1 \sigma_3}_{\sigma_2 \sigma_4}(12).$$ -/
def crossingCorrAnsatz {X : Type*} [DecidableEq X] (Wc : TwoPointSpinKernel X) :
    FourPointKernel X :=
  Matrix.of fun ⟨⟨x₁, σ₁⟩, ⟨x₂, σ₂⟩⟩ ⟨⟨x₃, σ₃⟩, ⟨x₄, σ₄⟩⟩ ↦
    (if x₁ = x₂ ∧ x₃ = x₄ then Wc (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) else 0) -
      (if x₁ = x₃ ∧ x₂ = x₄ then Wc (x₁, σ₁, σ₃) (x₂, σ₂, σ₄) else 0)

theorem crossingCorrAnsatz_def {X : Type*} [DecidableEq X] (Wc : TwoPointSpinKernel X) :
    crossingCorrAnsatz Wc =
      Matrix.of fun ⟨⟨x₁, σ₁⟩, ⟨x₂, σ₂⟩⟩ ⟨⟨x₃, σ₃⟩, ⟨x₄, σ₄⟩⟩ ↦
        (if x₁ = x₂ ∧ x₃ = x₄ then Wc (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) else 0) -
          (if x₁ = x₃ ∧ x₂ = x₄ then Wc (x₁, σ₁, σ₃) (x₂, σ₂, σ₄) else 0) :=
  (rfl)

@[simp]
theorem crossingCorrAnsatz_apply {X : Type*} [DecidableEq X] (Wc : TwoPointSpinKernel X)
    (x₁ x₂ x₃ x₄ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    crossingCorrAnsatz Wc ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) =
      (if x₁ = x₂ ∧ x₃ = x₄ then Wc (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) else 0) -
        (if x₁ = x₃ ∧ x₂ = x₄ then Wc (x₁, σ₁, σ₃) (x₂, σ₂, σ₄) else 0) :=
  (rfl)

/-- Middle-index crossing antisymmetry holds unconditionally for `crossingCorrAnsatz Wc`
(`\label{naajs}`). -/
theorem crossingCorrAnsatz_swap_middle {X : Type*} [DecidableEq X]
    (Wc : TwoPointSpinKernel X) (p₁ p₂ p₃ p₄ : X × Spin) :
    crossingCorrAnsatz Wc (p₁, p₂) (p₃, p₄) = -crossingCorrAnsatz Wc (p₁, p₃) (p₂, p₄) := by
  rcases p₁ with ⟨x₁, σ₁⟩
  rcases p₂ with ⟨x₂, σ₂⟩
  rcases p₃ with ⟨x₃, σ₃⟩
  rcases p₄ with ⟨x₄, σ₄⟩
  simp only [crossingCorrAnsatz_apply]
  ring

/-- Full middle and outer crossing symmetry of `crossingCorrAnsatz Wc` holds whenever `Wc`
satisfies the spin-pair transpose symmetry
$W_c(x_1, \sigma_1, \sigma_2; x_3, \sigma_3, \sigma_4)
= W_c(x_3, \sigma_4, \sigma_3; x_1, \sigma_2, \sigma_1)$ (`\label{naajs}`). -/
theorem isCrossingSymmetric_crossingCorrAnsatz {X : Type*} [DecidableEq X]
    {Wc : TwoPointSpinKernel X}
    (hWc : ∀ x₁ x₃ σ₁ σ₂ σ₃ σ₄, Wc (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) = Wc (x₃, σ₄, σ₃) (x₁, σ₂, σ₁)) :
    IsCrossingSymmetric (crossingCorrAnsatz Wc) := by
  refine (isCrossingSymmetric_def _).mpr ⟨crossingCorrAnsatz_swap_middle Wc, ?_⟩
  rintro ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ⟨x₃, σ₃⟩ ⟨x₄, σ₄⟩
  simp only [crossingCorrAnsatz_apply]
  rw [hWc x₄ x₃ σ₄ σ₂ σ₃ σ₁, hWc x₄ x₂ σ₄ σ₃ σ₂ σ₁]
  by_cases h12 : x₁ = x₂ <;> by_cases h34 : x₃ = x₄ <;>
    by_cases h13 : x₁ = x₃ <;> by_cases h24 : x₂ = x₄ <;>
    subst_vars <;>
    simp_all [eq_comm]

/-! ### 3. Second-Iteration Spin-Flip Kernel and Two-Point Symmetries -/

/-- Second-iteration spin-flip interaction
${\mathcal{V}^{\bullet\bullet}}^{\downarrow\uparrow}_{\downarrow\uparrow}(12, 34)$ combining the
screened T-matrix term (Row 1) with the four simultaneous spin-charge fluctuation diagrams of
Fig. 1 (`\label{fig:fig1}`, `\label{najsest0}`). -/
def secondIterSpinFlipVertex {X : Type*} [DecidableEq X]
    (G : TwoPointField X) (Vdot Wdot : TwoPointSpinKernel X) (x₁ x₂ x₃ x₄ : X) : ℂ :=
  -(if x₁ = x₃ ∧ x₂ = x₄ then Wdot (x₁, spinDown, spinDown) (x₂, spinUp, spinUp) else 0) -
  freePairPropagator G ((x₁, spinDown), (x₃, spinDown)) ((x₂, spinDown), (x₄, spinDown)) *
    (Wdot (x₁, spinDown, spinDown) (x₃, spinDown, spinDown) *
        Wdot (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) -
      Vdot (x₁, spinDown, spinDown) (x₃, spinDown, spinDown) *
        Vdot (x₂, spinDown, spinUp) (x₄, spinDown, spinUp)) -
  freePairPropagator G ((x₁, spinUp), (x₃, spinUp)) ((x₂, spinUp), (x₄, spinUp)) *
    (Wdot (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) *
        Wdot (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) -
      Vdot (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) *
        Vdot (x₂, spinUp, spinUp) (x₄, spinUp, spinUp)) -
  freePairPropagator G ((x₁, spinDown), (x₃, spinUp)) ((x₂, spinDown), (x₄, spinUp)) *
    (Wdot (x₁, spinDown, spinDown) (x₄, spinUp, spinUp) *
        Wdot (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) -
      Vdot (x₁, spinDown, spinDown) (x₄, spinUp, spinUp) *
        Vdot (x₂, spinDown, spinUp) (x₃, spinDown, spinUp)) -
  freePairPropagator G ((x₁, spinUp), (x₃, spinDown)) ((x₂, spinUp), (x₄, spinDown)) *
    (Wdot (x₁, spinDown, spinUp) (x₄, spinDown, spinUp) *
        Wdot (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) -
      Vdot (x₁, spinDown, spinUp) (x₄, spinDown, spinUp) *
        Vdot (x₂, spinUp, spinUp) (x₃, spinDown, spinDown))

theorem secondIterSpinFlipVertex_def {X : Type*} [DecidableEq X]
    (G : TwoPointField X) (Vdot Wdot : TwoPointSpinKernel X) (x₁ x₂ x₃ x₄ : X) :
    secondIterSpinFlipVertex G Vdot Wdot x₁ x₂ x₃ x₄ =
      -(if x₁ = x₃ ∧ x₂ = x₄ then Wdot (x₁, spinDown, spinDown) (x₂, spinUp, spinUp) else 0) -
      freePairPropagator G ((x₁, spinDown), (x₃, spinDown)) ((x₂, spinDown), (x₄, spinDown)) *
        (Wdot (x₁, spinDown, spinDown) (x₃, spinDown, spinDown) *
            Wdot (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) -
          Vdot (x₁, spinDown, spinDown) (x₃, spinDown, spinDown) *
            Vdot (x₂, spinDown, spinUp) (x₄, spinDown, spinUp)) -
      freePairPropagator G ((x₁, spinUp), (x₃, spinUp)) ((x₂, spinUp), (x₄, spinUp)) *
        (Wdot (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) *
            Wdot (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) -
          Vdot (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) *
            Vdot (x₂, spinUp, spinUp) (x₄, spinUp, spinUp)) -
      freePairPropagator G ((x₁, spinDown), (x₃, spinUp)) ((x₂, spinDown), (x₄, spinUp)) *
        (Wdot (x₁, spinDown, spinDown) (x₄, spinUp, spinUp) *
            Wdot (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) -
          Vdot (x₁, spinDown, spinDown) (x₄, spinUp, spinUp) *
            Vdot (x₂, spinDown, spinUp) (x₃, spinDown, spinUp)) -
      freePairPropagator G ((x₁, spinUp), (x₃, spinDown)) ((x₂, spinUp), (x₄, spinDown)) *
        (Wdot (x₁, spinDown, spinUp) (x₄, spinDown, spinUp) *
            Wdot (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) -
          Vdot (x₁, spinDown, spinUp) (x₄, spinDown, spinUp) *
            Vdot (x₂, spinUp, spinUp) (x₃, spinDown, spinDown)) :=
  (rfl)

/-- Spin-sector conservation predicate on `TwoPointSpinKernel X`: matrix elements vanish between
distinct total spin-flip sectors $\{(\uparrow, \uparrow), (\downarrow, \downarrow)\}$,
$\{(\uparrow, \downarrow)\}$, and $\{(\downarrow, \uparrow)\}$. -/
def IsSpinConservingTwoPoint {X : Type*} (M : TwoPointSpinKernel X) : Prop :=
  (∀ a b : X, ∀ σ : Spin,
    M (a, spinDown, spinUp) (b, σ, σ) = 0 ∧
    M (a, spinDown, spinUp) (b, spinUp, spinDown) = 0 ∧
    M (a, spinUp, spinDown) (b, σ, σ) = 0 ∧
    M (a, spinUp, spinDown) (b, spinDown, spinUp) = 0 ∧
    M (a, σ, σ) (b, spinDown, spinUp) = 0 ∧
    M (a, σ, σ) (b, spinUp, spinDown) = 0)

theorem isSpinConservingTwoPoint_def {X : Type*} (M : TwoPointSpinKernel X) :
    IsSpinConservingTwoPoint M ↔
      (∀ a b : X, ∀ σ : Spin,
        M (a, spinDown, spinUp) (b, σ, σ) = 0 ∧
        M (a, spinDown, spinUp) (b, spinUp, spinDown) = 0 ∧
        M (a, spinUp, spinDown) (b, σ, σ) = 0 ∧
        M (a, spinUp, spinDown) (b, spinDown, spinUp) = 0 ∧
        M (a, σ, σ) (b, spinDown, spinUp) = 0 ∧
        M (a, σ, σ) (b, spinUp, spinDown) = 0) :=
  Iff.rfl

private def spinSectorWeight : Spin → Spin → ℂ
  | 0, 0 => 1
  | 1, 1 => 1
  | 0, 1 => 2
  | 1, 0 => 3

private lemma spin_eq_up_or_down (σ : Spin) : σ = spinUp ∨ σ = spinDown := by
  fin_cases σ
  · exact Or.inl spinUp_def.symm
  · exact Or.inr spinDown_def.symm

private lemma isSpinConservingTwoPoint_iff_comm_diag {X : Type*} [Fintype X] [DecidableEq X]
    (M : TwoPointSpinKernel X) :
    IsSpinConservingTwoPoint M ↔
      Matrix.diagonal (fun p : X × Spin × Spin ↦ spinSectorWeight p.2.1 p.2.2) * M =
        M * Matrix.diagonal (fun p : X × Spin × Spin ↦ spinSectorWeight p.2.1 p.2.2) := by
  constructor
  · intro hM
    ext ⟨a, σ₁, σ₂⟩ ⟨b, σ₃, σ₄⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h00_01 : M (a, spinUp, spinUp) (b, spinUp, spinDown) = 0 := (hM a b spinUp).2.2.2.2.2
    have h00_10 : M (a, spinUp, spinUp) (b, spinDown, spinUp) = 0 := (hM a b spinUp).2.2.2.2.1
    have h01_00 : M (a, spinUp, spinDown) (b, spinUp, spinUp) = 0 := (hM a b spinUp).2.2.1
    have h01_10 : M (a, spinUp, spinDown) (b, spinDown, spinUp) = 0 := (hM a b spinUp).2.2.2.1
    have h01_11 : M (a, spinUp, spinDown) (b, spinDown, spinDown) = 0 :=
      (hM a b spinDown).2.2.1
    have h10_00 : M (a, spinDown, spinUp) (b, spinUp, spinUp) = 0 := (hM a b spinUp).1
    have h10_01 : M (a, spinDown, spinUp) (b, spinUp, spinDown) = 0 := (hM a b spinUp).2.1
    have h10_11 : M (a, spinDown, spinUp) (b, spinDown, spinDown) = 0 := (hM a b spinDown).1
    have h11_01 : M (a, spinDown, spinDown) (b, spinUp, spinDown) = 0 :=
      (hM a b spinDown).2.2.2.2.2
    have h11_10 : M (a, spinDown, spinDown) (b, spinDown, spinUp) = 0 :=
      (hM a b spinDown).2.2.2.2.1
    by_cases hw : spinSectorWeight σ₁ σ₂ = spinSectorWeight σ₃ σ₄
    · rw [hw, mul_comm]
    · have h0 : M (a, σ₁, σ₂) (b, σ₃, σ₄) = 0 := by
        rcases spin_eq_up_or_down σ₁ with rfl | rfl <;>
          rcases spin_eq_up_or_down σ₂ with rfl | rfl <;>
          rcases spin_eq_up_or_down σ₃ with rfl | rfl <;>
          rcases spin_eq_up_or_down σ₄ with rfl | rfl <;>
          first
            | (exfalso; apply hw; norm_num [spinSectorWeight, spinUp_def, spinDown_def]; done)
            | exact h00_01
            | exact h00_10
            | exact h01_00
            | exact h01_10
            | exact h01_11
            | exact h10_00
            | exact h10_01
            | exact h10_11
            | exact h11_01
            | exact h11_10
      rw [h0, mul_zero, zero_mul]
  · intro hcomm a b σ
    have hev : ∀ σ₁ σ₂ σ₃ σ₄ : Spin,
        spinSectorWeight σ₁ σ₂ * M (a, σ₁, σ₂) (b, σ₃, σ₄) =
          M (a, σ₁, σ₂) (b, σ₃, σ₄) * spinSectorWeight σ₃ σ₄ := by
      intro σ₁ σ₂ σ₃ σ₄
      have h0 := congrFun (congrFun hcomm (a, σ₁, σ₂)) (b, σ₃, σ₄)
      simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using h0
    have hzero : ∀ {σ₁ σ₂ σ₃ σ₄ : Spin},
        spinSectorWeight σ₁ σ₂ ≠ spinSectorWeight σ₃ σ₄ →
          M (a, σ₁, σ₂) (b, σ₃, σ₄) = 0 := by
      intro σ₁ σ₂ σ₃ σ₄ hne
      have h0 := hev σ₁ σ₂ σ₃ σ₄
      have hfac : (spinSectorWeight σ₁ σ₂ - spinSectorWeight σ₃ σ₄) *
          M (a, σ₁, σ₂) (b, σ₃, σ₄) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    rcases spin_eq_up_or_down σ with rfl | rfl
    · refine ⟨hzero ?_, hzero ?_, hzero ?_, hzero ?_, hzero ?_, hzero ?_⟩ <;>
        norm_num [spinUp_def, spinDown_def, spinSectorWeight]
    · refine ⟨hzero ?_, hzero ?_, hzero ?_, hzero ?_, hzero ?_, hzero ?_⟩ <;>
        norm_num [spinUp_def, spinDown_def, spinSectorWeight]

/-- For a spin-diagonal Green's function $\mathcal{G}$ and an invertible Dyson matrix
$\mathcal{V}^{\bullet -1} - \mathcal{P}(\mathcal{G})$, the two-point screened collective
interaction $\mathcal{W}^\bullet = (\mathcal{V}^{\bullet -1} - \mathcal{P}(\mathcal{G}))^{-1}$
conserves the total spin sector (`\label{fig:fig1}`). -/
theorem isSpinConservingTwoPoint_dysonInverse {X : Type*} [Fintype X] [DecidableEq X]
    (Uinv : X → ℂ) {G : TwoPointField X} (hG : IsSpinDiagonal G)
    (hUnit : IsUnit (firstIterTwoPoint Uinv - twoPointPolarization G)) :
    IsSpinConservingTwoPoint (firstIterTwoPoint Uinv - twoPointPolarization G)⁻¹ := by
  let A : TwoPointSpinKernel X := firstIterTwoPoint Uinv - twoPointPolarization G
  let u : (TwoPointSpinKernel X)ˣ := hUnit.unit
  have hu_val : (u : TwoPointSpinKernel X) = A := IsUnit.unit_spec hUnit
  have hu_inv : A⁻¹ = (↑u⁻¹ : TwoPointSpinKernel X) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu_val, Ring.inverse_unit]
  rw [isSpinConservingTwoPoint_iff_comm_diag]
  let D : TwoPointSpinKernel X :=
    Matrix.diagonal fun p : X × Spin × Spin ↦ spinSectorWeight p.2.1 p.2.2
  have hDA : D * A = A * D := by
    have hDV : IsSpinConservingTwoPoint (firstIterTwoPoint Uinv) := by
      rw [isSpinConservingTwoPoint_def]
      intro a b σ
      fin_cases σ <;>
        simp [firstIterTwoPoint_apply, hubbardSpinVertex_def, spinUp_def, spinDown_def]
    have hG' := (isSpinDiagonal_def G).mp hG
    have hDP : IsSpinConservingTwoPoint (twoPointPolarization G) := by
      rw [isSpinConservingTwoPoint_def]
      intro a b σ
      have hdu : G (a, spinDown) (b, spinUp) = 0 := hG' a b spinDown spinUp spinDown_ne_spinUp
      have hud : G (a, spinUp) (b, spinDown) = 0 := hG' a b spinUp spinDown spinUp_ne_spinDown
      have hdu' : G (b, spinDown) (a, spinUp) = 0 := hG' b a spinDown spinUp spinDown_ne_spinUp
      have hud' : G (b, spinUp) (a, spinDown) = 0 := hG' b a spinUp spinDown spinUp_ne_spinDown
      simp only [spinUp_def, spinDown_def] at hdu hud hdu' hud'
      fin_cases σ <;>
        simp [twoPointPolarization_apply, spinUp_def, spinDown_def, hdu, hud, hdu', hud']
    have cV := (isSpinConservingTwoPoint_iff_comm_diag (firstIterTwoPoint Uinv)).mp hDV
    have cP := (isSpinConservingTwoPoint_iff_comm_diag (twoPointPolarization G)).mp hDP
    calc
      D * A = D * firstIterTwoPoint Uinv - D * twoPointPolarization G := mul_sub D _ _
      _ = firstIterTwoPoint Uinv * D - twoPointPolarization G * D := by rw [cV, cP]
      _ = A * D := (sub_mul _ _ D).symm
  change D * A⁻¹ = A⁻¹ * D
  rw [hu_inv]
  rw [← hu_val] at hDA
  calc
    D * (↑u⁻¹ : TwoPointSpinKernel X)
      = (↑u⁻¹ : TwoPointSpinKernel X) * (u : TwoPointSpinKernel X) * D *
          (↑u⁻¹ : TwoPointSpinKernel X) := by
        rw [Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : TwoPointSpinKernel X) * ((u : TwoPointSpinKernel X) * D) *
          (↑u⁻¹ : TwoPointSpinKernel X) := by
        simp only [Matrix.mul_assoc]
    _ = (↑u⁻¹ : TwoPointSpinKernel X) * (D * (u : TwoPointSpinKernel X)) *
          (↑u⁻¹ : TwoPointSpinKernel X) := by
        rw [hDA]
    _ = (↑u⁻¹ : TwoPointSpinKernel X) * D *
          ((u : TwoPointSpinKernel X) * (↑u⁻¹ : TwoPointSpinKernel X)) := by
        simp only [Matrix.mul_assoc]
    _ = (↑u⁻¹ : TwoPointSpinKernel X) * D := by
        rw [Units.mul_inv, mul_one]

private noncomputable def twoPointFlipRingEquiv (X : Type*) [Fintype X] :
    TwoPointSpinKernel X ≃+* (TwoPointSpinKernel X)ᵐᵒᵖ :=
  let τ : X × Spin × Spin ≃ X × Spin × Spin :=
    { toFun := fun ⟨x, σ₁, σ₂⟩ ↦ (x, σ₂, σ₁)
      invFun := fun ⟨x, σ₁, σ₂⟩ ↦ (x, σ₂, σ₁)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  { toFun := fun M ↦ MulOpposite.op (Matrix.of fun p q ↦ M (τ q) (τ p))
    invFun := fun M ↦ Matrix.of fun p q ↦ (MulOpposite.unop M) (τ q) (τ p)
    left_inv := fun M ↦ by ext ⟨_, _, _⟩ ⟨_, _, _⟩; rfl
    right_inv := fun M ↦ by
      induction M using MulOpposite.rec' with | h M =>
        apply congrArg MulOpposite.op
        ext ⟨_, _, _⟩ ⟨_, _, _⟩; rfl
    map_mul' := fun A B ↦ by
      apply congrArg MulOpposite.op
      ext p q
      simp only [Matrix.of_apply, MulOpposite.unop_op, Matrix.mul_apply]
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    map_add' := fun A B ↦ by
      apply congrArg MulOpposite.op
      ext p q; rfl }

private lemma twoPointFlipRingEquiv_apply {X : Type*} [Fintype X]
    (M : TwoPointSpinKernel X) (x y : X) (τ₁ τ₂ τ₃ τ₄ : Spin) :
    MulOpposite.unop (twoPointFlipRingEquiv X M) (x, τ₁, τ₂) (y, τ₃, τ₄) =
      M (y, τ₄, τ₃) (x, τ₂, τ₁) :=
  rfl

/-- The Dyson matrix inverse $(V_{\mathrm{inv}} - \mathcal{P}(G'))^{-1}$ satisfies the spin-pair
transpose symmetry required by `isCrossingSymmetric_crossingCorrAnsatz`. -/
theorem twoPointScreened_flip_symm {X : Type*} [Fintype X] [DecidableEq X]
    (Uinv : X → ℂ) (G' : TwoPointField X) (a b : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    (firstIterTwoPoint Uinv - twoPointPolarization G')⁻¹ (a, σ₁, σ₂) (b, σ₃, σ₄) =
      (firstIterTwoPoint Uinv - twoPointPolarization G')⁻¹ (b, σ₄, σ₃) (a, σ₂, σ₁) := by
  let hFlipEquiv := twoPointFlipRingEquiv X
  let A : TwoPointSpinKernel X := firstIterTwoPoint Uinv - twoPointPolarization G'
  have hA_fix : MulOpposite.unop (hFlipEquiv A) = A := by
    ext ⟨x, τ₁, τ₂⟩ ⟨y, τ₃, τ₄⟩
    rw [show hFlipEquiv = twoPointFlipRingEquiv X from rfl, twoPointFlipRingEquiv_apply]
    simp only [A, Matrix.sub_apply, twoPointPolarization_apply, firstIterTwoPoint_apply]
    congr 1
    · by_cases hxy : x = y
      · subst hxy
        fin_cases τ₁ <;> fin_cases τ₂ <;> fin_cases τ₃ <;> fin_cases τ₄ <;>
          simp [hubbardSpinVertex_def]
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]
    · ring
  have hInv_fix : MulOpposite.unop (hFlipEquiv (Ring.inverse A)) = Ring.inverse A := by
    by_cases huA : IsUnit A
    · rcases huA with ⟨uA, huAeq⟩
      rw [← huAeq, Ring.inverse_unit]
      rw [← huAeq] at hA_fix
      have hmap : hFlipEquiv (↑uA⁻¹ : TwoPointSpinKernel X) =
          ↑(Units.map hFlipEquiv.toMonoidHom uA)⁻¹ := by
        simp
      have hmul1 : (uA : TwoPointSpinKernel X) * MulOpposite.unop (hFlipEquiv ↑uA⁻¹) = 1 := by
        have h1 := Units.inv_mul (Units.map hFlipEquiv.toMonoidHom uA)
        have h2 : (↑(Units.map hFlipEquiv.toMonoidHom uA)⁻¹ : (TwoPointSpinKernel X)ᵐᵒᵖ) *
            hFlipEquiv uA = 1 := h1
        rw [← hmap] at h2
        have h3 := congrArg MulOpposite.unop h2
        simpa only [MulOpposite.unop_mul, MulOpposite.unop_one, hA_fix] using h3
      exact (Units.inv_eq_of_mul_eq_one_right hmul1).symm
    · have huA' : ¬IsUnit (hFlipEquiv A) := fun h ↦ huA (by
        have h' := h.map hFlipEquiv.symm.toMonoidHom
        simpa using h')
      rw [Ring.inverse_non_unit A huA, map_zero, MulOpposite.unop_zero]
  have hW_eq : A⁻¹ = Ring.inverse A := Matrix.nonsing_inv_eq_ringInverse A
  change A⁻¹ (a, σ₁, σ₂) (b, σ₃, σ₄) = A⁻¹ (b, σ₄, σ₃) (a, σ₂, σ₁)
  rw [hW_eq]
  have hext := congrFun (congrFun hInv_fix (a, σ₁, σ₂)) (b, σ₃, σ₄)
  have hflip_ev : MulOpposite.unop (hFlipEquiv (Ring.inverse A)) (a, σ₁, σ₂) (b, σ₃, σ₄) =
      Ring.inverse A (b, σ₄, σ₃) (a, σ₂, σ₁) :=
    twoPointFlipRingEquiv_apply (Ring.inverse A) a b σ₁ σ₂ σ₃ σ₄
  exact hext.symm.trans hflip_ev

end Papers.arxiv_2111_00908
