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

public import Papers.arxiv_2111_00908.IterativeSpinFlipBasic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Iterative Spin-Flip Interaction: Fréchet Derivative Derivation of $\mathcal{V}^{\bullet\bullet}$

Exact Fréchet-derivative derivation of the second-iteration spin-flip collective vertex
`\label{najsest0}` (Section III.B and Figure 1 of Sjöstrand and Aryasetiawan,
`arXiv:2111.00908v1`), building on `Papers.«arxiv-2111.00908».IterativeSpinFlipBasic`. Proves the
Dyson contraction identities, the Dyson Fréchet derivative evaluation
$\delta {\mathcal{W}^\bullet}^{\downarrow\uparrow}_{\uparrow\uparrow} /
\delta \mathcal{G}_{\downarrow\uparrow}$, the exact derivation of `\label{najsest0}` together with
its particle-particle remainder, and its concrete instantiation on the Dyson matrix inverse. All
results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».fderiv_secondIterSpinFlipVertex_full`: exact Fréchet derivative
  derivation of `\label{najsest0}` including the explicit particle-particle remainder term on the
  contraction locus $x_1 = x_4 \wedge x_2 = x_3$.
* `Papers.«arxiv-2111.00908».fderiv_secondIterSpinFlipVertex`: specialization away from the
  particle-particle contraction locus matching `\label{najsest0}` identically.
* `Papers.«arxiv-2111.00908».fderiv_secondIterSpinFlipVertex_of_dysonInverse`: concrete
  instantiation of the full `\label{najsest0}` derivation on the genuine Dyson matrix inverse
  $\mathcal{W}^\bullet(\mathcal{G}) = (\mathcal{V}^{\bullet -1} - \mathcal{P}(\mathcal{G}))^{-1}$.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. III.B & Fig. 1 (`\label{secit}`, `\label{fig:fig1}`): Fréchet
  derivative derivation of the second-iteration spin-flip interaction `\label{najsest0}`.
-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex
open scoped Matrix.Norms.Operator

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

private lemma dyson_contract_down_down {X : Type*} [Fintype X] [DecidableEq X]
    (U : X → ℂ) {G : TwoPointField X} (hG : IsSpinDiagonal G)
    {Wdot : TwoPointSpinKernel X}
    (hDyson : Wdot - firstIterTwoPoint U = firstIterTwoPoint U * twoPointPolarization G * Wdot)
    (x₁ z : X) (σ₃ σ₄ : Spin) :
    U x₁ * (∑ y : X, G (x₁, spinUp) (y, spinUp) * G (y, spinUp) (x₁, spinUp) *
        Wdot (y, spinUp, spinUp) (z, σ₃, σ₄)) =
      (Wdot - firstIterTwoPoint U) (x₁, spinDown, spinDown) (z, σ₃, σ₄) := by
  have heq : (Wdot - firstIterTwoPoint U) (x₁, spinDown, spinDown) (z, σ₃, σ₄) =
      (firstIterTwoPoint U * twoPointPolarization G * Wdot) (x₁, spinDown, spinDown) (z, σ₃, σ₄) :=
    congrFun (congrFun hDyson (x₁, spinDown, spinDown)) (z, σ₃, σ₄)
  have hG' := (isSpinDiagonal_def G).mp hG
  have hinner :
      (twoPointPolarization G * Wdot) (x₁, spinUp, spinUp) (z, σ₃, σ₄) =
        ∑ y : X, G (x₁, spinUp) (y, spinUp) * G (y, spinUp) (x₁, spinUp) *
          Wdot (y, spinUp, spinUp) (z, σ₃, σ₄) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hG01 : G (x₁, spinUp) (y, spinDown) = 0 := hG' x₁ y spinUp spinDown spinUp_ne_spinDown
    have hG10 : G (y, spinDown) (x₁, spinUp) = 0 := hG' y x₁ spinDown spinUp spinDown_ne_spinUp
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ← spinUp_def, ← spinDown_def, twoPointPolarization_apply, hG01,
      hG10, mul_zero, zero_mul, add_zero]
  rw [heq, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  change _ = ∑ x : X,
    (∑ y : Spin × Spin, firstIterTwoPoint U (x₁, spinDown, spinDown) (x, y) *
      (twoPointPolarization G * Wdot) (x, y) (z, σ₃, σ₄))
  conv_rhs =>
    rw [Finset.sum_eq_single x₁ (fun w _ hw ↦ by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun τ₁ _ ↦ Finset.sum_eq_zero fun τ₂ _ ↦ ?_
      rw [firstIterTwoPoint_apply, ite_eq_right_iff.mpr fun h ↦ (hw h.symm).elim, zero_mul])
      (by simp)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ← spinUp_def, ← spinDown_def, firstIterTwoPoint_apply, ↓reduceIte,
    hubbardSpinVertex_def, spinUp_ne_spinDown, spinDown_ne_spinUp, and_self, and_false, false_and,
    sub_self, mul_zero, zero_mul, add_zero]
  rw [hinner]
  ring

private lemma dyson_contract_down_up {X : Type*} [Fintype X] [DecidableEq X]
    (U : X → ℂ) {G : TwoPointField X} (hG : IsSpinDiagonal G)
    {Wdot : TwoPointSpinKernel X}
    (hDyson : Wdot - firstIterTwoPoint U = firstIterTwoPoint U * twoPointPolarization G * Wdot)
    (x₁ z : X) (σ₃ σ₄ : Spin) :
    U x₁ * (∑ y : X, G (x₁, spinDown) (y, spinDown) * G (y, spinUp) (x₁, spinUp) *
        Wdot (y, spinDown, spinUp) (z, σ₃, σ₄)) =
      -(Wdot - firstIterTwoPoint U) (x₁, spinDown, spinUp) (z, σ₃, σ₄) := by
  have heq : (Wdot - firstIterTwoPoint U) (x₁, spinDown, spinUp) (z, σ₃, σ₄) =
      (firstIterTwoPoint U * twoPointPolarization G * Wdot) (x₁, spinDown, spinUp) (z, σ₃, σ₄) :=
    congrFun (congrFun hDyson (x₁, spinDown, spinUp)) (z, σ₃, σ₄)
  have hG' := (isSpinDiagonal_def G).mp hG
  have hinner :
      (twoPointPolarization G * Wdot) (x₁, spinDown, spinUp) (z, σ₃, σ₄) =
        ∑ y : X, G (x₁, spinDown) (y, spinDown) * G (y, spinUp) (x₁, spinUp) *
          Wdot (y, spinDown, spinUp) (z, σ₃, σ₄) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hG10 : G (x₁, spinDown) (y, spinUp) = 0 := hG' x₁ y spinDown spinUp spinDown_ne_spinUp
    have hG10' : G (y, spinDown) (x₁, spinUp) = 0 := hG' y x₁ spinDown spinUp spinDown_ne_spinUp
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ← spinUp_def, ← spinDown_def, twoPointPolarization_apply, hG10,
      hG10', mul_zero, zero_mul, add_zero, zero_add]
  rw [heq, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  change _ = -(∑ x : X,
    (∑ y : Spin × Spin, firstIterTwoPoint U (x₁, spinDown, spinUp) (x, y) *
      (twoPointPolarization G * Wdot) (x, y) (z, σ₃, σ₄)))
  conv_rhs =>
    rw [Finset.sum_eq_single x₁ (fun w _ hw ↦ by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun τ₁ _ ↦ Finset.sum_eq_zero fun τ₂ _ ↦ ?_
      rw [firstIterTwoPoint_apply, ite_eq_right_iff.mpr fun h ↦ (hw h.symm).elim, zero_mul])
      (by simp)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ← spinUp_def, ← spinDown_def, firstIterTwoPoint_apply, ↓reduceIte,
    hubbardSpinVertex_def, spinUp_ne_spinDown, spinDown_ne_spinUp, and_self, and_false, false_and,
    sub_self, mul_zero, zero_mul, add_zero, zero_add]
  rw [hinner]
  ring

/-- Exact evaluation of the Dyson derivative
$\delta {\mathcal{W}^\bullet}^{\downarrow\uparrow}_{\uparrow\uparrow}(a, b) /
\delta \mathcal{G}_{\downarrow\uparrow}(x_3, x_4)$ at spin-diagonal $\mathcal{G}$ and
spin-conserving $\mathcal{W}^\bullet(\mathcal{G})$ (`\label{dW}`, `\label{dP}`). -/
private lemma dWdot_down_up_up_up_eval {X : Type*} [Fintype X] [DecidableEq X]
    {G : TwoPointField X} (hG : IsSpinDiagonal G)
    {Wdot0 : TwoPointSpinKernel X} (hSpin : IsSpinConservingTwoPoint Wdot0)
    (a b x₃ x₄ : X) :
    (Wdot0 * fderiv ℂ (twoPointPolarization (X := X)) G
        (Matrix.single (x₃, spinDown) (x₄, spinUp) 1) * Wdot0)
        (a, spinDown, spinUp) (b, spinUp, spinUp) =
      Wdot0 (a, spinDown, spinUp) (x₃, spinDown, spinUp) * G (x₄, spinUp) (x₃, spinUp) *
          Wdot0 (x₄, spinUp, spinUp) (b, spinUp, spinUp) +
        Wdot0 (a, spinDown, spinUp) (x₄, spinDown, spinUp) * G (x₄, spinDown) (x₃, spinDown) *
          Wdot0 (x₃, spinDown, spinDown) (b, spinUp, spinUp) := by
  let δG : TwoPointField X := Matrix.single (x₃, spinDown) (x₄, spinUp) 1
  let dP : TwoPointSpinKernel X := fderiv ℂ (twoPointPolarization (X := X)) G δG
  have hdP : ∀ p q : X × Spin × Spin, dP p q =
      (if p.2.1 = spinDown ∧ q.2.1 = spinUp ∧ p.1 = x₃ ∧ q.1 = x₄ then
        G (q.1, q.2.2) (p.1, p.2.2) else 0) +
      (if q.2.2 = spinDown ∧ p.2.2 = spinUp ∧ q.1 = x₃ ∧ p.1 = x₄ then
        G (p.1, p.2.1) (q.1, q.2.1) else 0) := by
    rintro ⟨x₇, σ₇, σ₈⟩ ⟨x₉, σ₉, σ₁₀⟩
    exact (fderiv_twoPointPolarization_entry_eq G δG (x₇, σ₇, σ₈) (x₉, σ₉, σ₁₀)).trans
      (fderiv_twoPointPolarization_apply G x₃ x₄ x₇ x₉ spinDown spinUp σ₇ σ₈ σ₉ σ₁₀)
  change (Wdot0 * dP * Wdot0) (a, spinDown, spinUp) (b, spinUp, spinUp) = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.mul_sum, hdP]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  have hG' := (isSpinDiagonal_def G).mp hG
  have hSpin' := (isSpinConservingTwoPoint_def Wdot0).mp hSpin
  have hpart1 :
      (∑ p : X × Spin × Spin, ∑ q : X × Spin × Spin,
        Wdot0 (a, spinDown, spinUp) p *
          ((if p.2.1 = spinDown ∧ q.2.1 = spinUp ∧ p.1 = x₃ ∧ q.1 = x₄ then
              G (q.1, q.2.2) (p.1, p.2.2) else 0) *
            Wdot0 q (b, spinUp, spinUp))) =
        Wdot0 (a, spinDown, spinUp) (x₃, spinDown, spinUp) * G (x₄, spinUp) (x₃, spinUp) *
          Wdot0 (x₄, spinUp, spinUp) (b, spinUp, spinUp) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₃]
    · simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single spinDown]
      · rw [Finset.sum_eq_single spinUp]
        · rw [Finset.sum_eq_single x₄]
          · rw [Finset.sum_eq_single spinUp]
            · rw [Finset.sum_eq_single spinUp]
              · simp only [and_self, ↓reduceIte]; ring
              · intro τ₁₀ _ hne
                have hzero : G (x₄, τ₁₀) (x₃, spinUp) = 0 := hG' x₄ x₃ τ₁₀ spinUp hne
                simp [hzero]
              · simp
            · intro τ₉ _ hne; simp [hne]
            · simp
          · intro y _ hy; simp [hy]
          · simp
        · intro τ₈ _ hne
          have hdown : τ₈ = spinDown := by
            fin_cases τ₈ <;> simp_all [spinUp_def, spinDown_def]
          subst hdown
          simp [(hSpin' a x₃ spinDown).1]
        · simp
      · intro τ₇ _ hne; simp [hne]
      · simp
    · intro x _ hx; simp [hx]
    · simp
  have hpart2 :
      (∑ p : X × Spin × Spin, ∑ q : X × Spin × Spin,
        Wdot0 (a, spinDown, spinUp) p *
          ((if q.2.2 = spinDown ∧ p.2.2 = spinUp ∧ q.1 = x₃ ∧ p.1 = x₄ then
              G (p.1, p.2.1) (q.1, q.2.1) else 0) *
            Wdot0 q (b, spinUp, spinUp))) =
        Wdot0 (a, spinDown, spinUp) (x₄, spinDown, spinUp) * G (x₄, spinDown) (x₃, spinDown) *
          Wdot0 (x₃, spinDown, spinDown) (b, spinUp, spinUp) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₄]
    · simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single spinDown]
      · rw [Finset.sum_eq_single spinUp]
        · rw [Finset.sum_eq_single x₃]
          · rw [Finset.sum_eq_single spinDown]
            · rw [Finset.sum_eq_single spinDown]
              · simp only [and_self, ↓reduceIte]; ring
              · intro τ₁₀ _ hne; simp [hne]
              · simp
            · intro τ₉ _ hne
              have hzero : G (x₄, spinDown) (x₃, τ₉) = 0 := hG' x₄ x₃ spinDown τ₉ hne.symm
              simp [hzero]
            · simp
          · intro y _ hy; simp [hy]
          · simp
        · intro τ₈ _ hne; simp [hne]
        · simp
      · intro τ₇ _ hne
        have hup : τ₇ = spinUp := by
          fin_cases τ₇ <;> simp_all [spinUp_def, spinDown_def]
        subst hup
        refine Finset.sum_eq_zero fun τ₈ _ ↦ ?_
        by_cases hτ₈ : τ₈ = spinUp
        · subst hτ₈; simp [(hSpin' a x₄ spinUp).1]
        · simp [hτ₈]
      · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hpart1, hpart2]

/-- Exact Fréchet-derivative derivation of the second-iteration spin-flip interaction
`\label{najsest0}`, explicitly exhibiting the particle-particle remainder
$\delta_{14} \delta_{23} \mathcal{U}(1) \mathcal{U}(2) \mathcal{G}_\downarrow(1, 2)
\mathcal{G}_\uparrow(1, 2)$ noted on line 490 of `arXiv:2111.00908v1`. -/
theorem fderiv_secondIterSpinFlipVertex_full {X : Type*} [Fintype X] [DecidableEq X]
    (U : X → ℂ) {G : TwoPointField X} (hG : IsSpinDiagonal G)
    {Wdot : TwoPointField X → TwoPointSpinKernel X}
    (hDiff : DifferentiableAt ℂ Wdot G)
    (hSym : ∀ G' x₁ x₃ σ₁ σ₂ σ₃ σ₄,
      Wdot G' (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) = Wdot G' (x₃, σ₄, σ₃) (x₁, σ₂, σ₁))
    (hChain : ∀ δG, fderiv ℂ Wdot G δG =
      Wdot G * fderiv ℂ (twoPointPolarization (X := X)) G δG * Wdot G)
    (hDyson : Wdot G - firstIterTwoPoint U =
      firstIterTwoPoint U * twoPointPolarization G * Wdot G)
    (hSpin : IsSpinConservingTwoPoint (Wdot G))
    (x₁ x₂ x₃ x₄ : X) :
    fderiv ℂ (fun G' ↦
        correlatedInducedField (hubbardLocalKernel U)
          (firstIterFourPoint U + crossingCorrAnsatz (Wdot G' - firstIterTwoPoint U)) G'
          (x₁, spinDown) (x₂, spinUp))
        G (Matrix.single (x₃, spinDown) (x₄, spinUp) 1) =
      secondIterSpinFlipVertex G (firstIterTwoPoint U) (Wdot G) x₁ x₂ x₃ x₄ +
        (if x₁ = x₄ ∧ x₂ = x₃ then
          U x₁ * U x₂ * G (x₁, spinDown) (x₂, spinDown) * G (x₁, spinUp) (x₂, spinUp)
        else 0) := by
  let Vdot : TwoPointSpinKernel X := firstIterTwoPoint U
  let W : TwoPointField X → FourPointKernel X := fun G' ↦
    firstIterFourPoint U + crossingCorrAnsatz (Wdot G' - Vdot)
  let δG : TwoPointField X := Matrix.single (x₃, spinDown) (x₄, spinUp) 1
  have hVsym : ∀ a b σ₁ σ₂ σ₃ σ₄, Vdot (a, σ₁, σ₂) (b, σ₃, σ₄) = Vdot (b, σ₄, σ₃) (a, σ₂, σ₁) := by
    intro a b σ₁ σ₂ σ₃ σ₄
    by_cases hab : a = b
    · subst hab
      fin_cases σ₁ <;> fin_cases σ₂ <;> fin_cases σ₃ <;> fin_cases σ₄ <;>
        simp [Vdot, firstIterTwoPoint_apply, hubbardSpinVertex_def]
    · have hba : b ≠ a := Ne.symm hab
      simp [Vdot, firstIterTwoPoint_apply, hab, hba]
  have hW_cross : ∀ G', IsCrossingSymmetric (W G') := fun G' ↦ by
    refine (isCrossingSymmetric_firstIterFourPoint U).add
      (isCrossingSymmetric_crossingCorrAnsatz fun a b σ₁ σ₂ σ₃ σ₄ ↦ ?_)
    simp only [Matrix.sub_apply, hSym G' a b σ₁ σ₂ σ₃ σ₄, hVsym a b σ₁ σ₂ σ₃ σ₄]
  have hAnsCLM : ∃ L : TwoPointSpinKernel X →L[ℂ] FourPointKernel X,
      ∀ M, L M = crossingCorrAnsatz M := by
    refine ⟨∑ p : (X × Spin) × (X × Spin), ∑ q : (X × Spin) × (X × Spin),
      (matrixSingleCLM p q).comp
        ((if p.1.1 = p.2.1 ∧ q.1.1 = q.2.1 then
            matrixEntryCLM (p.1.1, p.1.2, p.2.2) (q.1.1, q.1.2, q.2.2) else 0) -
          (if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then
            matrixEntryCLM (p.1.1, p.1.2, q.1.2) (p.2.1, p.2.2, q.2.2) else 0)), ?_⟩
    intro M
    ext ⟨⟨a, σ₁⟩, ⟨b, σ₂⟩⟩ ⟨⟨c, σ₃⟩, ⟨d, σ₄⟩⟩
    simp only [sum_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single ((a, σ₁), (b, σ₂))]
    · rw [Finset.sum_eq_single ((c, σ₃), (d, σ₄))]
      · simp only [ContinuousLinearMap.comp_apply, matrixSingleCLM_apply,
          Matrix.single_apply_same, sub_apply, crossingCorrAnsatz_apply]
        split_ifs <;> simp
      · intro q _ hq
        change ((matrixSingleCLM ((a, σ₁), (b, σ₂)) q) _) ((a, σ₁), (b, σ₂)) ((c, σ₃), (d, σ₄)) = 0
        rw [matrixSingleCLM_apply, Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ (hq h.2).elim
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      change ((matrixSingleCLM p q) _) ((a, σ₁), (b, σ₂)) ((c, σ₃), (d, σ₄)) = 0
      rw [matrixSingleCLM_apply, Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ (hp h.1).elim
    · simp
  rcases hAnsCLM with ⟨L, hL⟩
  have hW_has : HasFDerivAt W (L.comp (fderiv ℂ Wdot G)) G := by
    have h1 : HasFDerivAt (fun G' ↦ Wdot G' - Vdot) (fderiv ℂ Wdot G) G :=
      hDiff.hasFDerivAt.sub_const Vdot
    have h2 : HasFDerivAt (fun G' ↦ L (Wdot G' - Vdot)) (L.comp (fderiv ℂ Wdot G)) G :=
      L.hasFDerivAt.comp G h1
    have h3 : HasFDerivAt (fun G' ↦ firstIterFourPoint U + L (Wdot G' - Vdot))
        (L.comp (fderiv ℂ Wdot G)) G :=
      h2.const_add (firstIterFourPoint U)
    have hfunW : (fun G' ↦ firstIterFourPoint U + L (Wdot G' - Vdot)) = W := by
      ext G' p q; simp [W, hL]
    rwa [hfunW] at h3
  rw [fderiv_correlatedInducedField_hubbardLocalKernel_down_up U hW_has.differentiableAt hW_cross
    hG x₁ x₂ x₃ x₄]
  have hdW_entry : ∀ x₆ x₇ x₈ : X,
      fderiv ℂ (fun G' ↦ W G' ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)))
          G δG =
        (if x₆ = x₂ ∧ x₇ = x₈ then
          (Wdot G * fderiv ℂ (twoPointPolarization (X := X)) G δG * Wdot G)
            (x₂, spinDown, spinUp) (x₇, spinUp, spinUp)
        else 0) -
        (if x₆ = x₇ ∧ x₂ = x₈ then
          (Wdot G * fderiv ℂ (twoPointPolarization (X := X)) G δG * Wdot G)
            (x₇, spinDown, spinUp) (x₂, spinUp, spinUp)
        else 0) := by
    intro x₆ x₇ x₈
    have hcomp := (hasFDerivAt_matrixEntry ((x₆, spinDown), (x₂, spinUp))
      ((x₇, spinUp), (x₈, spinUp)) (W G)).comp G hW_has
    have heq := (DFunLike.congr_fun hcomp.fderiv δG)
    change fderiv ℂ (fun G' ↦ W G' ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)))
        G δG = _ at heq
    refine heq.trans ?_
    change L (fderiv ℂ Wdot G δG) ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)) = _
    rw [hL, hChain δG, crossingCorrAnsatz_apply]
    congr 1
    · by_cases h1 : x₆ = x₂ ∧ x₇ = x₈
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), h1.1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
    · by_cases h2 : x₆ = x₇ ∧ x₂ = x₈
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), h2.1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
  have hdW_eval : ∀ x₆ x₇ x₈ : X,
      G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
          G (x₁, spinUp) (x₈, spinUp) *
          fderiv ℂ (fun G' ↦ W G' ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)))
            G δG =
        G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
          G (x₁, spinUp) (x₈, spinUp) *
          ((if x₆ = x₂ ∧ x₇ = x₈ then
              Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) *
                  G (x₄, spinUp) (x₃, spinUp) * Wdot G (x₄, spinUp, spinUp) (x₇, spinUp, spinUp) +
                Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) *
                  G (x₄, spinDown) (x₃, spinDown) *
                  Wdot G (x₃, spinDown, spinDown) (x₇, spinUp, spinUp)
            else 0) -
            (if x₆ = x₇ ∧ x₂ = x₈ then
              Wdot G (x₇, spinDown, spinUp) (x₃, spinDown, spinUp) *
                  G (x₄, spinUp) (x₃, spinUp) * Wdot G (x₄, spinUp, spinUp) (x₂, spinUp, spinUp) +
                Wdot G (x₇, spinDown, spinUp) (x₄, spinDown, spinUp) *
                  G (x₄, spinDown) (x₃, spinDown) *
                  Wdot G (x₃, spinDown, spinDown) (x₂, spinUp, spinUp)
            else 0)) := by
    intro x₆ x₇ x₈
    congr 1
    exact (hdW_entry x₆ x₇ x₈).trans (by
      rw [dWdot_down_up_up_up_eval hG hSpin x₂ x₇ x₃ x₄,
        dWdot_down_up_up_up_eval hG hSpin x₇ x₂ x₃ x₄])
  have hsum4 :
      (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
        G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
          G (x₁, spinUp) (x₈, spinUp) *
          fderiv ℂ (fun G' ↦ W G' ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)))
            G δG) =
        ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
          G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
            G (x₁, spinUp) (x₈, spinUp) *
            ((if x₆ = x₂ ∧ x₇ = x₈ then
                Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) *
                    G (x₄, spinUp) (x₃, spinUp) * Wdot G (x₄, spinUp, spinUp) (x₇, spinUp, spinUp) +
                  Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) *
                    G (x₄, spinDown) (x₃, spinDown) *
                    Wdot G (x₃, spinDown, spinDown) (x₇, spinUp, spinUp)
              else 0) -
              (if x₆ = x₇ ∧ x₂ = x₈ then
                Wdot G (x₇, spinDown, spinUp) (x₃, spinDown, spinUp) *
                    G (x₄, spinUp) (x₃, spinUp) * Wdot G (x₄, spinUp, spinUp) (x₂, spinUp, spinUp) +
                  Wdot G (x₇, spinDown, spinUp) (x₄, spinDown, spinUp) *
                    G (x₄, spinDown) (x₃, spinDown) *
                    Wdot G (x₃, spinDown, spinDown) (x₂, spinUp, spinUp)
              else 0)) :=
    Finset.sum_congr rfl fun x₆ _ ↦ Finset.sum_congr rfl fun x₇ _ ↦
      Finset.sum_congr rfl fun x₈ _ ↦ hdW_eval x₆ x₇ x₈
  change _ - _ + _ - (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
      ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
        G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
          G (x₁, spinUp) (x₈, spinUp) *
          fderiv ℂ (fun G' ↦ W G' ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)))
            G δG = _
  rw [hsum4]
  have ht2 :
      (if x₁ = x₃ then
        (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
          ∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinUp) (x₅, spinUp) * G (x₆, spinUp) (x₁, spinUp) *
              W G ((x₄, spinUp), (x₂, spinUp)) ((x₆, spinUp), (x₅, spinUp))
      else 0) =
        (if x₁ = x₃ ∧ x₂ = x₄ then
          (Wdot G - Vdot) (x₁, spinDown, spinDown) (x₂, spinUp, spinUp)
        else 0) +
        freePairPropagator G ((x₁, spinUp), (x₃, spinUp)) ((x₂, spinUp), (x₄, spinUp)) *
          Vdot (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) *
          Wdot G (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) := by
    by_cases hx13 : x₁ = x₃
    · subst hx13
      have hW_uu : ∀ x₅ x₆ : X,
          W G ((x₄, spinUp), (x₂, spinUp)) ((x₆, spinUp), (x₅, spinUp)) =
            (if x₄ = x₂ ∧ x₆ = x₅ then
              Wdot G (x₅, spinUp, spinUp) (x₂, spinUp, spinUp) else 0) -
              (if x₄ = x₆ ∧ x₂ = x₅ then
                Wdot G (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) else 0) := by
        intro x₅ x₆
        simp only [W, Matrix.add_apply, firstIterFourPoint_apply, hubbardSpinVertex_self, mul_zero,
          ite_self, zero_add, crossingCorrAnsatz_apply, Matrix.sub_apply, Vdot,
          firstIterTwoPoint_self_eq_zero, sub_zero]
        rw [hSym G x₄ x₆ spinUp spinUp spinUp spinUp, hSym G x₄ x₂ spinUp spinUp spinUp spinUp]
        by_cases h42 : x₄ = x₂ <;> by_cases h65 : x₆ = x₅
        · simp [h42, h65]
        · simp [h42, h65]
        · simp [h42, h65]
        · simp [h42, h65]
      simp_rw [hW_uu, mul_sub, Finset.sum_sub_distrib]
      have hs1 :
          (∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinUp) (x₅, spinUp) * G (x₆, spinUp) (x₁, spinUp) *
              if x₄ = x₂ ∧ x₆ = x₅ then Wdot G (x₅, spinUp, spinUp) (x₂, spinUp, spinUp) else 0) =
            if x₂ = x₄ then
              ∑ y : X, G (x₁, spinUp) (y, spinUp) * G (y, spinUp) (x₁, spinUp) *
                Wdot G (y, spinUp, spinUp) (x₂, spinUp, spinUp)
            else 0 := by
        by_cases h24 : x₂ = x₄
        · subst h24
          simp only [true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single y]
          · simp
          · intro x₆ _ hx₆; simp [hx₆]
          · simp
        · have h42 : x₄ ≠ x₂ := Ne.symm h24
          simp [h24, h42]
      have hs2 :
          (∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinUp) (x₅, spinUp) * G (x₆, spinUp) (x₁, spinUp) *
              if x₄ = x₆ ∧ x₂ = x₅ then Wdot G (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) else 0) =
            G (x₁, spinUp) (x₂, spinUp) * G (x₄, spinUp) (x₁, spinUp) *
              Wdot G (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) := by
        rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single x₄]
          · simp
          · intro x₆ _ hx₆; simp [Ne.symm hx₆]
          · simp
        · intro x₅ _ hx₅; simp [Ne.symm hx₅]
        · simp
      rw [hs1, hs2]
      simp only [↓reduceIte, hubbardSpinVertex_down_down_up_up, freePairPropagator_apply, Vdot,
        firstIterTwoPoint_down_up]
      have hU2 : (2 : ℂ) * (U x₁ / 2) = U x₁ := by ring
      rw [hU2]
      by_cases h24 : x₂ = x₄
      · simp only [h24, true_and, ↓reduceIte]
        have hd := dyson_contract_down_down U hG hDyson x₁ x₄ spinUp spinUp
        rw [← h24] at hd ⊢
        linear_combination hd
      · simp only [h24, true_and, ↓reduceIte]; ring
    · simp [hx13, Vdot, firstIterTwoPoint_apply]
  have ht3 :
      (if x₁ = x₄ then
        (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp *
          ∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinDown) (x₅, spinDown) * G (x₁, spinUp) (x₆, spinUp) *
              W G ((x₅, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₆, spinUp))
      else 0) =
        (if x₁ = x₄ ∧ x₂ = x₃ then
          U x₁ * U x₂ * G (x₁, spinDown) (x₂, spinDown) * G (x₁, spinUp) (x₂, spinUp)
        else 0) -
        freePairPropagator G ((x₁, spinDown), (x₃, spinUp)) ((x₂, spinDown), (x₄, spinUp)) *
          Vdot (x₁, spinDown, spinDown) (x₄, spinUp, spinUp) *
          (Wdot G - Vdot) (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) -
        freePairPropagator G ((x₁, spinUp), (x₃, spinDown)) ((x₂, spinUp), (x₄, spinDown)) *
          Vdot (x₁, spinDown, spinUp) (x₄, spinDown, spinUp) *
          (Wdot G - Vdot) (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) := by
    by_cases hx14 : x₁ = x₄
    · subst hx14
      have hW_du : ∀ x₅ x₆ : X,
          W G ((x₅, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₆, spinUp)) =
            (if x₅ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₆ then -U x₂ else 0) +
              (if x₅ = x₂ ∧ x₃ = x₆ then
                (Wdot G - Vdot) (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) else 0) -
              (if x₅ = x₃ ∧ x₂ = x₆ then
                (Wdot G - Vdot) (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) else 0) := by
        intro x₅ x₆
        simp only [W, Matrix.add_apply, firstIterFourPoint_apply,
          hubbardSpinVertex_down_up_down_up, crossingCorrAnsatz_apply]
        have hWsym : ∀ a b : X, (Wdot G - Vdot) (a, spinDown, spinDown) (b, spinUp, spinUp) =
            (Wdot G - Vdot) (b, spinUp, spinUp) (a, spinDown, spinDown) := fun a b ↦ by
          simp only [Matrix.sub_apply, hSym G a b spinDown spinDown spinUp spinUp,
            hVsym a b spinDown spinDown spinUp spinUp]
        rw [add_sub_assoc]
        refine congrArg₂ (fun a b : ℂ ↦ a + b) ?_ (congrArg₂ (fun a b : ℂ ↦ a - b) ?_ ?_)
        · by_cases h : x₅ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₆
          · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim),
              ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim), h.1]; ring
          · rw [ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim),
              ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]
        · by_cases h : x₅ = x₂ ∧ x₃ = x₆
          · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim),
              ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim), h.1]
          · rw [ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim),
              ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]
        · by_cases h : x₅ = x₃ ∧ x₂ = x₆
          · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim),
              ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim), h.1, hWsym]
          · rw [ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim),
              ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]
      simp_rw [hW_du, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs0 :
          (∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinDown) (x₅, spinDown) * G (x₁, spinUp) (x₆, spinUp) *
              if x₅ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₆ then -U x₂ else 0) =
            if x₂ = x₃ then
              G (x₁, spinDown) (x₂, spinDown) * G (x₁, spinUp) (x₂, spinUp) * (-U x₂)
            else 0 := by
        by_cases h23 : x₂ = x₃
        · subst h23
          rw [Finset.sum_eq_single x₂]
          · rw [Finset.sum_eq_single x₂]
            · simp
            · intro x₆ _ hx₆; simp [Ne.symm hx₆]
            · simp
          · intro x₅ _ hx₅; simp [hx₅]
          · simp
        · simp [h23]
      have hs1 :
          (∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinDown) (x₅, spinDown) * G (x₁, spinUp) (x₆, spinUp) *
              if x₅ = x₂ ∧ x₃ = x₆ then
                (Wdot G - Vdot) (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) else 0) =
            G (x₁, spinDown) (x₂, spinDown) * G (x₁, spinUp) (x₃, spinUp) *
              (Wdot G - Vdot) (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) := by
        rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single x₃]
          · simp
          · intro x₆ _ hx₆; simp [Ne.symm hx₆]
          · simp
        · intro x₅ _ hx₅; simp [hx₅]
        · simp
      have hs2 :
          (∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinDown) (x₅, spinDown) * G (x₁, spinUp) (x₆, spinUp) *
              if x₅ = x₃ ∧ x₂ = x₆ then
                (Wdot G - Vdot) (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) else 0) =
            G (x₁, spinDown) (x₃, spinDown) * G (x₁, spinUp) (x₂, spinUp) *
              (Wdot G - Vdot) (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) := by
        rw [Finset.sum_eq_single x₃]
        · rw [Finset.sum_eq_single x₂]
          · simp
          · intro x₆ _ hx₆; simp [Ne.symm hx₆]
          · simp
        · intro x₅ _ hx₅; simp [hx₅]
        · simp
      rw [hs0, hs1, hs2]
      simp only [↓reduceIte, hubbardSpinVertex_down_up_down_up, freePairPropagator_apply, Vdot,
        firstIterTwoPoint_down_down_up_up, firstIterTwoPoint_down_up, true_and]
      by_cases h23 : x₂ = x₃
      · subst h23; simp; ring
      · simp [h23]; ring
    · simp [hx14, Vdot, firstIterTwoPoint_apply]
  have ht4 :
      (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
        (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
          G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
            G (x₁, spinUp) (x₈, spinUp) *
            ((if x₆ = x₂ ∧ x₇ = x₈ then
                Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) *
                    G (x₄, spinUp) (x₃, spinUp) * Wdot G (x₄, spinUp, spinUp) (x₇, spinUp, spinUp) +
                  Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) *
                    G (x₄, spinDown) (x₃, spinDown) *
                    Wdot G (x₃, spinDown, spinDown) (x₇, spinUp, spinUp)
              else 0) -
              (if x₆ = x₇ ∧ x₂ = x₈ then
                Wdot G (x₇, spinDown, spinUp) (x₃, spinDown, spinUp) *
                    G (x₄, spinUp) (x₃, spinUp) * Wdot G (x₄, spinUp, spinUp) (x₂, spinUp, spinUp) +
                  Wdot G (x₇, spinDown, spinUp) (x₄, spinDown, spinUp) *
                    G (x₄, spinDown) (x₃, spinDown) *
                    Wdot G (x₃, spinDown, spinDown) (x₂, spinUp, spinUp)
              else 0))) =
        freePairPropagator G ((x₁, spinDown), (x₃, spinUp)) ((x₂, spinDown), (x₄, spinUp)) *
          (Wdot G - Vdot) (x₁, spinDown, spinDown) (x₄, spinUp, spinUp) *
          Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) +
        freePairPropagator G ((x₁, spinDown), (x₃, spinDown)) ((x₂, spinDown), (x₄, spinDown)) *
          (Wdot G - Vdot) (x₁, spinDown, spinDown) (x₃, spinDown, spinDown) *
          Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) +
        freePairPropagator G ((x₁, spinUp), (x₃, spinUp)) ((x₂, spinUp), (x₄, spinUp)) *
          (Wdot G - Vdot) (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) *
          Wdot G (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) +
        freePairPropagator G ((x₁, spinUp), (x₃, spinDown)) ((x₂, spinUp), (x₄, spinDown)) *
          (Wdot G - Vdot) (x₁, spinDown, spinUp) (x₄, spinDown, spinUp) *
          Wdot G (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h4A :
        (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
          G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
            G (x₁, spinUp) (x₈, spinUp) *
            if x₆ = x₂ ∧ x₇ = x₈ then
              Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) *
                  G (x₄, spinUp) (x₃, spinUp) * Wdot G (x₄, spinUp, spinUp) (x₇, spinUp, spinUp) +
                Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) *
                  G (x₄, spinDown) (x₃, spinDown) *
                  Wdot G (x₃, spinDown, spinDown) (x₇, spinUp, spinUp)
            else 0) =
          G (x₁, spinDown) (x₂, spinDown) * G (x₄, spinUp) (x₃, spinUp) *
            Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) *
            (∑ y : X, G (x₁, spinUp) (y, spinUp) * G (y, spinUp) (x₁, spinUp) *
              Wdot G (y, spinUp, spinUp) (x₄, spinUp, spinUp)) +
          G (x₁, spinDown) (x₂, spinDown) * G (x₄, spinDown) (x₃, spinDown) *
            Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) *
            (∑ y : X, G (x₁, spinUp) (y, spinUp) * G (y, spinUp) (x₁, spinUp) *
              Wdot G (y, spinUp, spinUp) (x₃, spinDown, spinDown)) := by
      rw [Finset.sum_eq_single x₂]
      · have hcol :
            (∑ y : X, ∑ x₈ : X,
              G (x₁, spinDown) (x₂, spinDown) * G (y, spinUp) (x₁, spinUp) *
                G (x₁, spinUp) (x₈, spinUp) *
                if x₂ = x₂ ∧ y = x₈ then
                  Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) *
                      G (x₄, spinUp) (x₃, spinUp) *
                      Wdot G (x₄, spinUp, spinUp) (y, spinUp, spinUp) +
                    Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) *
                      G (x₄, spinDown) (x₃, spinDown) *
                      Wdot G (x₃, spinDown, spinDown) (y, spinUp, spinUp)
                else 0) =
              ∑ y : X,
                (G (x₁, spinDown) (x₂, spinDown) * G (x₄, spinUp) (x₃, spinUp) *
                    Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) *
                    (G (x₁, spinUp) (y, spinUp) * G (y, spinUp) (x₁, spinUp) *
                      Wdot G (y, spinUp, spinUp) (x₄, spinUp, spinUp)) +
                  G (x₁, spinDown) (x₂, spinDown) * G (x₄, spinDown) (x₃, spinDown) *
                    Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) *
                    (G (x₁, spinUp) (y, spinUp) * G (y, spinUp) (x₁, spinUp) *
                      Wdot G (y, spinUp, spinUp) (x₃, spinDown, spinDown))) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single y]
          · simp only [and_self, ↓reduceIte, hSym G x₄ y spinUp spinUp spinUp spinUp,
              hSym G x₃ y spinDown spinDown spinUp spinUp]
            ring
          · intro x₈ _ hx₈; simp [Ne.symm hx₈]
          · simp
        rw [hcol, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      · intro x₆ _ hx₆; simp [hx₆]
      · simp
    have h4B :
        (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
          G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
            G (x₁, spinUp) (x₈, spinUp) *
            if x₆ = x₇ ∧ x₂ = x₈ then
              Wdot G (x₇, spinDown, spinUp) (x₃, spinDown, spinUp) *
                  G (x₄, spinUp) (x₃, spinUp) * Wdot G (x₄, spinUp, spinUp) (x₂, spinUp, spinUp) +
                Wdot G (x₇, spinDown, spinUp) (x₄, spinDown, spinUp) *
                  G (x₄, spinDown) (x₃, spinDown) *
                  Wdot G (x₃, spinDown, spinDown) (x₂, spinUp, spinUp)
            else 0) =
          G (x₁, spinUp) (x₂, spinUp) * G (x₄, spinUp) (x₃, spinUp) *
            Wdot G (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) *
            (∑ y : X, G (x₁, spinDown) (y, spinDown) * G (y, spinUp) (x₁, spinUp) *
              Wdot G (y, spinDown, spinUp) (x₃, spinDown, spinUp)) +
          G (x₁, spinUp) (x₂, spinUp) * G (x₄, spinDown) (x₃, spinDown) *
            Wdot G (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) *
            (∑ y : X, G (x₁, spinDown) (y, spinDown) * G (y, spinUp) (x₁, spinUp) *
              Wdot G (y, spinDown, spinUp) (x₄, spinDown, spinUp)) := by
      have hcol :
          (∑ y : X, ∑ x₇ : X, ∑ x₈ : X,
            G (x₁, spinDown) (y, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
              G (x₁, spinUp) (x₈, spinUp) *
              if y = x₇ ∧ x₂ = x₈ then
                Wdot G (x₇, spinDown, spinUp) (x₃, spinDown, spinUp) *
                    G (x₄, spinUp) (x₃, spinUp) *
                    Wdot G (x₄, spinUp, spinUp) (x₂, spinUp, spinUp) +
                  Wdot G (x₇, spinDown, spinUp) (x₄, spinDown, spinUp) *
                    G (x₄, spinDown) (x₃, spinDown) *
                    Wdot G (x₃, spinDown, spinDown) (x₂, spinUp, spinUp)
              else 0) =
            ∑ y : X,
              (G (x₁, spinUp) (x₂, spinUp) * G (x₄, spinUp) (x₃, spinUp) *
                  Wdot G (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) *
                  (G (x₁, spinDown) (y, spinDown) * G (y, spinUp) (x₁, spinUp) *
                    Wdot G (y, spinDown, spinUp) (x₃, spinDown, spinUp)) +
                G (x₁, spinUp) (x₂, spinUp) * G (x₄, spinDown) (x₃, spinDown) *
                  Wdot G (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) *
                  (G (x₁, spinDown) (y, spinDown) * G (y, spinUp) (x₁, spinUp) *
                    Wdot G (y, spinDown, spinUp) (x₄, spinDown, spinUp))) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single x₂]
          · simp only [and_self, ↓reduceIte, hSym G x₄ x₂ spinUp spinUp spinUp spinUp,
              hSym G x₃ x₂ spinDown spinDown spinUp spinUp]
            ring
          · intro x₈ _ hx₈; simp [Ne.symm hx₈]
          · simp
        · intro x₇ _ hx₇; simp [Ne.symm hx₇]
        · simp
      rw [hcol, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h4A, h4B, hubbardSpinVertex_down_down_up_up]
    have hU2 : (2 : ℂ) * (U x₁ / 2) = U x₁ := by ring
    rw [hU2]
    have hd1 := dyson_contract_down_down U hG hDyson x₁ x₄ spinUp spinUp
    have hd2 := dyson_contract_down_down U hG hDyson x₁ x₃ spinDown spinDown
    have hd3 := dyson_contract_down_up U hG hDyson x₁ x₃ spinDown spinUp
    have hd4 := dyson_contract_down_up U hG hDyson x₁ x₄ spinDown spinUp
    simp only [freePairPropagator_apply, Vdot] at hd1 hd2 hd3 hd4 ⊢
    linear_combination
      G (x₁, spinDown) (x₂, spinDown) * G (x₄, spinUp) (x₃, spinUp) *
        Wdot G (x₂, spinDown, spinUp) (x₃, spinDown, spinUp) * hd1 +
      G (x₁, spinDown) (x₂, spinDown) * G (x₄, spinDown) (x₃, spinDown) *
        Wdot G (x₂, spinDown, spinUp) (x₄, spinDown, spinUp) * hd2 -
      G (x₁, spinUp) (x₂, spinUp) * G (x₄, spinUp) (x₃, spinUp) *
        Wdot G (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) * hd3 -
      G (x₁, spinUp) (x₂, spinUp) * G (x₄, spinDown) (x₃, spinDown) *
        Wdot G (x₂, spinUp, spinUp) (x₃, spinDown, spinDown) * hd4
  rw [ht2, ht3, ht4, secondIterSpinFlipVertex_def]
  have ht1 :
      (if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then
        (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp
      else 0) =
        -(if x₁ = x₃ ∧ x₂ = x₄ then
          Vdot (x₁, spinDown, spinDown) (x₂, spinUp, spinUp) else 0) := by
    simp only [hubbardSpinVertex_down_up_down_up, Vdot, firstIterTwoPoint_down_down_up_up]
    by_cases h12 : x₁ = x₂
    · subst h12
      by_cases h13 : x₁ = x₃ <;> by_cases h14 : x₁ = x₄
      · subst h13 h14; simp; ring
      · have h34 : x₃ ≠ x₄ := fun h ↦ h14 (h13.trans h)
        simp only [h13, h34, and_false, ↓reduceIte, neg_zero]
      · simp only [h13, false_and, and_false, ↓reduceIte, neg_zero]
      · simp only [h13, false_and, and_false, ↓reduceIte, neg_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h12 h.1).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h12 h).elim)]
      simp only [ite_self, neg_zero]
  rw [ht1]
  have hVdd : Vdot (x₁, spinDown, spinDown) (x₃, spinDown, spinDown) = 0 :=
    firstIterTwoPoint_self_eq_zero U x₁ x₃ spinDown
  have hVuu : Vdot (x₂, spinUp, spinUp) (x₄, spinUp, spinUp) = 0 :=
    firstIterTwoPoint_self_eq_zero U x₂ x₄ spinUp
  simp only [Matrix.sub_apply, Vdot] at hVdd hVuu ⊢
  rw [hVdd, hVuu]
  simp only [zero_mul, sub_zero]
  by_cases h1324 : x₁ = x₃ ∧ x₂ = x₄
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1324).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h1324).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h1324).elim)]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h1324 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1324 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1324 h).elim)]
    ring

/-- Away from the particle-particle contraction locus $x_1 = x_4 \wedge x_2 = x_3$ (line 490),
the Fréchet derivative in `\label{inter}` under the first-iteration screened interaction equals
`secondIterSpinFlipVertex` identically (`\label{najsest0}`). -/
theorem fderiv_secondIterSpinFlipVertex {X : Type*} [Fintype X] [DecidableEq X]
    (U : X → ℂ) {G : TwoPointField X} (hG : IsSpinDiagonal G)
    {Wdot : TwoPointField X → TwoPointSpinKernel X}
    (hDiff : DifferentiableAt ℂ Wdot G)
    (hSym : ∀ G' x₁ x₃ σ₁ σ₂ σ₃ σ₄,
      Wdot G' (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) = Wdot G' (x₃, σ₄, σ₃) (x₁, σ₂, σ₁))
    (hChain : ∀ δG, fderiv ℂ Wdot G δG =
      Wdot G * fderiv ℂ (twoPointPolarization (X := X)) G δG * Wdot G)
    (hDyson : Wdot G - firstIterTwoPoint U =
      firstIterTwoPoint U * twoPointPolarization G * Wdot G)
    (hSpin : IsSpinConservingTwoPoint (Wdot G))
    {x₁ x₂ x₃ x₄ : X} (hpp : ¬(x₁ = x₄ ∧ x₂ = x₃)) :
    fderiv ℂ (fun G' ↦
        correlatedInducedField (hubbardLocalKernel U)
          (firstIterFourPoint U + crossingCorrAnsatz (Wdot G' - firstIterTwoPoint U)) G'
          (x₁, spinDown) (x₂, spinUp))
        G (Matrix.single (x₃, spinDown) (x₄, spinUp) 1) =
      secondIterSpinFlipVertex G (firstIterTwoPoint U) (Wdot G) x₁ x₂ x₃ x₄ := by
  rw [fderiv_secondIterSpinFlipVertex_full U hG hDiff hSym hChain hDyson hSpin x₁ x₂ x₃ x₄,
    ite_eq_right_iff.mpr fun h ↦ (hpp h).elim, add_zero]

/-- Concrete instantiation of `\label{najsest0}` on the genuine matrix-inverse Dyson solution
$\mathcal{W}^\bullet(\mathcal{G}') = ({\mathcal{V}^\bullet}^{-1} - \mathcal{P}(\mathcal{G}'))^{-1}$
when $\mathcal{U}(x) \neq 0$ everywhere and ${\mathcal{V}^\bullet}^{-1} - \mathcal{P}(\mathcal{G})$
is invertible. -/
theorem fderiv_secondIterSpinFlipVertex_of_dysonInverse {X : Type*} [Fintype X] [DecidableEq X]
    {U : X → ℂ} (hU : ∀ x, U x ≠ 0) {G : TwoPointField X} (hG : IsSpinDiagonal G)
    (hUnit : IsUnit (firstIterTwoPoint (fun x ↦ (U x)⁻¹) - twoPointPolarization G))
    (x₁ x₂ x₃ x₄ : X) :
    let Vinv := firstIterTwoPoint (fun x ↦ (U x)⁻¹)
    let Wdot := fun G' : TwoPointField X ↦ (Vinv - twoPointPolarization G')⁻¹
    fderiv ℂ (fun G' ↦
        correlatedInducedField (hubbardLocalKernel U)
          (firstIterFourPoint U + crossingCorrAnsatz (Wdot G' - firstIterTwoPoint U)) G'
          (x₁, spinDown) (x₂, spinUp))
        G (Matrix.single (x₃, spinDown) (x₄, spinUp) 1) =
      secondIterSpinFlipVertex G (firstIterTwoPoint U) (Wdot G) x₁ x₂ x₃ x₄ +
        (if x₁ = x₄ ∧ x₂ = x₃ then
          U x₁ * U x₂ * G (x₁, spinDown) (x₂, spinDown) * G (x₁, spinUp) (x₂, spinUp)
        else 0) := by
  intro Vinv Wdot
  have hVV := firstIterTwoPoint_mul_inv hU
  have hDiff : DifferentiableAt ℂ Wdot G :=
    (fderiv_twoPointScreenedInteraction Vinv hUnit 0).1
  have hChain : ∀ δG, fderiv ℂ Wdot G δG =
      Wdot G * fderiv ℂ (twoPointPolarization (X := X)) G δG * Wdot G :=
    fun δG ↦ (fderiv_twoPointScreenedInteraction Vinv hUnit δG).2
  have hSym : ∀ G' a b σ₁ σ₂ σ₃ σ₄,
      Wdot G' (a, σ₁, σ₂) (b, σ₃, σ₄) = Wdot G' (b, σ₄, σ₃) (a, σ₂, σ₁) :=
    fun G' a b σ₁ σ₂ σ₃ σ₄ ↦
      twoPointScreened_flip_symm (fun x ↦ (U x)⁻¹) G' a b σ₁ σ₂ σ₃ σ₄
  let u : (TwoPointSpinKernel X)ˣ := hUnit.unit
  have hu_val : (u : TwoPointSpinKernel X) = Vinv - twoPointPolarization G :=
    IsUnit.unit_spec hUnit
  have hu_inv : Wdot G = (↑u⁻¹ : TwoPointSpinKernel X) := by
    change (Vinv - twoPointPolarization G)⁻¹ = _
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu_val, Ring.inverse_unit]
  have hDyson : Wdot G - firstIterTwoPoint U =
      firstIterTwoPoint U * twoPointPolarization G * Wdot G := by
    have hmul : (Vinv - twoPointPolarization G) * Wdot G = 1 := by
      rw [← hu_val, hu_inv, Units.mul_inv]
    calc
      Wdot G - firstIterTwoPoint U
        = firstIterTwoPoint U * Vinv * Wdot G -
            firstIterTwoPoint U * ((Vinv - twoPointPolarization G) * Wdot G) := by
          rw [hVV.1, one_mul, hmul, mul_one]
      _ = firstIterTwoPoint U * twoPointPolarization G * Wdot G := by
          noncomm_ring
  have hSpin : IsSpinConservingTwoPoint (Wdot G) :=
    isSpinConservingTwoPoint_dysonInverse (fun x ↦ (U x)⁻¹) hG hUnit
  exact fderiv_secondIterSpinFlipVertex_full U hG hDiff hSym hChain hDyson hSpin x₁ x₂ x₃ x₄

end Papers.arxiv_2111_00908
