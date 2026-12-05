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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2111_00908.Propagators
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Low-Energy Crossing-Symmetric Hubbard Interaction and Spin-Flip Collective Vertex

Formalization of Section III.A of Sjöstrand and Aryasetiawan (`arXiv:2111.00908v1`): the
instantaneous orbital-local crossing-symmetric Hubbard interaction, its spin-flip induced
potential, the equivalence between spin-density and Green's-function functional variations, and
the exact Fréchet derivative formula for the spin-flip collective four-point interaction at
spin-diagonal $\mathcal{G}$. All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».hubbardLocalKernel_eq_bareCrossingKernel`,
  `isCrossingSymmetric_hubbardLocalKernel`: agreement of the local Hubbard four-point kernel with
  `bareCrossingKernel` on the completely local interaction and full middle/outer crossing symmetry.
* `Papers.«arxiv-2111.00908».correlatedInducedField_hubbardLocalKernel_down_up`: spin-flip
  component $\varphi^{\mathrm{ind}}_{\downarrow\uparrow}(1, 2)$ under the local Hubbard kernel.
* `Papers.«arxiv-2111.00908».fderiv_correlatedInducedField_comp_spinDensity`,
  `fderiv_correlatedInducedField_hubbardLocalKernel_down_up`: equivalence of the $\varrho$- and
  $\mathcal{G}$-variations of `correlatedInducedField`, and the exact Fréchet derivative formula
  for $\mathcal{V}^{\downarrow\uparrow}_{\downarrow\uparrow}(12, 34)$ at spin-diagonal
  $\mathcal{G}$.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. III.A: low-energy Hubbard replacement `\label{eqv199}` and
  `\label{eqU20}`, spin-flip induced potential `\label{lax}`, and spin-flip collective vertex
  `\label{inter}`.
-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex
open scoped Matrix.Norms.Operator

/-- The instantaneous orbital-local Hubbard four-point kernel `\label{eqv199}` coincides with
`bareCrossingKernel` applied to the completely local bare interaction
$\delta_{12} \delta_{23} \delta_{34} \mathcal{U}(1)$ (`\label{eqU20}`). -/
theorem hubbardLocalKernel_eq_bareCrossingKernel {X : Type*} [DecidableEq X] (U : X → ℂ) :
    hubbardLocalKernel U =
      bareCrossingKernel (fun x₁ x₂ x₃ x₄ ↦ if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then U x₁ else 0) := by
  ext ⟨⟨x₁, σ₁⟩, ⟨x₂, σ₂⟩⟩ ⟨⟨x₃, σ₃⟩, ⟨x₄, σ₄⟩⟩
  rw [hubbardLocalKernel_apply, bareCrossingKernel_apply, crossingInteraction_eq,
    hubbardSpinVertex_def]
  have hperm : (x₁ = x₃ ∧ x₃ = x₂ ∧ x₂ = x₄) ↔ (x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄) := by
    constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> simp
  simp only [hperm]
  by_cases hx : x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄
  · simp only [hx]
    split_ifs <;> ring
  · simp [hx]

/-- The local Hubbard four-point kernel satisfies full middle and outer crossing symmetry
(`\label{eqv199}`, `\label{eqU20}`). -/
theorem isCrossingSymmetric_hubbardLocalKernel {X : Type*} [DecidableEq X] (U : X → ℂ) :
    IsCrossingSymmetric (hubbardLocalKernel U) := by
  rw [hubbardLocalKernel_eq_bareCrossingKernel]
  refine isCrossingSymmetric_bareCrossingKernel fun a b c d ↦ ?_
  by_cases h : a = b ∧ b = c ∧ c = d
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp
  · have h' : ¬(d = c ∧ c = b ∧ b = a) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact h ⟨rfl, rfl, rfl⟩
    simp [h, h']

/-- Spin-flip component $\varphi^{\mathrm{ind}}_{\downarrow\uparrow}(1, 2)$ of the correlated
induced potential when the bare interaction is replaced by `hubbardLocalKernel U`
(`\label{lax}`). -/
theorem correlatedInducedField_hubbardLocalKernel_down_up {X : Type*} [Fintype X] [DecidableEq X]
    (U : X → ℂ) (W : FourPointKernel X) (G : TwoPointField X) (x₁ x₂ : X) :
    correlatedInducedField (hubbardLocalKernel U) W G (x₁, spinDown) (x₂, spinUp) =
      (if x₁ = x₂ then
        (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp *
          G (x₂, spinDown) (x₂, spinUp)
      else 0) -
      ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
        ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
          hubbardSpinVertex U x₁ spinDown σ₃ σ₄ σ₅ *
            G (x₁, σ₃) (x₆, σ₆) * G (x₇, σ₇) (x₁, σ₅) * G (x₁, σ₄) (x₈, σ₈) *
            W ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈)) := by
  rw [correlatedInducedField_apply]
  congr 1
  · by_cases hx : x₁ = x₂
    · subst hx
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₁]
        · simp only [hubbardLocalKernel_apply, and_self, ↓reduceIte, Fin.sum_univ_two,
            Fin.isValue, hubbardSpinVertex_def, spinDown_def, spinUp_def, one_ne_zero, zero_ne_one,
            false_and, and_false]
          ring
        · intro x₄ _ hx₄; simp [hx₄.symm]
        · simp
      · intro x₃ _ hx₃; simp [hx₃.symm]
      · simp
    · simp [hx]
  · rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₁]
        · simp only [hubbardLocalKernel_apply, and_self, ↓reduceIte]
        · intro x₅ _ hx₅; simp [hx₅.symm]
        · simp
      · intro x₄ _ hx₄; simp [hx₄.symm]
      · simp
    · intro x₃ _ hx₃; simp [hx₃.symm]
    · simp

private lemma sum3_swap_outer {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → α → α → M) :
    (∑ a : α, ∑ b : α, ∑ c : α, f a b c) = ∑ a : α, ∑ b : α, ∑ c : α, f c b a := by
  rw [Finset.sum_comm]
  have h : (∑ b : α, ∑ a : α, ∑ c : α, f a b c) = ∑ b : α, ∑ c : α, ∑ a : α, f a b c :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h, Finset.sum_comm]

/-- Under outer crossing symmetry of `W`, the nine-fold correlation sum in `\label{lax}` collapses
for every `G` to twice the $(\sigma_3, \sigma_4, \sigma_5) = (\downarrow, \uparrow, \uparrow)$
sector. -/
private lemma hubbard_corr_sum_eq_two_mul {X : Type*} [Fintype X]
    (U : X → ℂ) {W : FourPointKernel X} (hW : IsCrossingSymmetric W)
    (G : TwoPointField X) (x₁ x₂ : X) :
    (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
        hubbardSpinVertex U x₁ spinDown σ₃ σ₄ σ₅ *
          G (x₁, σ₃) (x₆, σ₆) * G (x₇, σ₇) (x₁, σ₅) * G (x₁, σ₄) (x₈, σ₈) *
          W ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))) =
      (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
        ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
          G (x₁, spinDown) (x₆, σ₆) * G (x₇, σ₇) (x₁, spinUp) * G (x₁, spinUp) (x₈, σ₈) *
            W ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈)) := by
  let A : X → X → X → Spin → Spin → Spin → ℂ := fun x₆ x₇ x₈ σ₆ σ₇ σ₈ ↦
    G (x₁, spinDown) (x₆, σ₆) * G (x₇, σ₇) (x₁, spinUp) * G (x₁, spinUp) (x₈, σ₈) *
      W ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))
  let B : X → X → X → Spin → Spin → Spin → ℂ := fun x₆ x₇ x₈ σ₆ σ₇ σ₈ ↦
    G (x₁, spinUp) (x₆, σ₆) * G (x₇, σ₇) (x₁, spinUp) * G (x₁, spinDown) (x₈, σ₈) *
      W ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))
  have hspin : ∀ x₆ x₇ x₈ : X,
      (∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
        hubbardSpinVertex U x₁ spinDown σ₃ σ₄ σ₅ *
          G (x₁, σ₃) (x₆, σ₆) * G (x₇, σ₇) (x₁, σ₅) * G (x₁, σ₄) (x₈, σ₈) *
          W ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))) =
        hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
          (∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin, A x₆ x₇ x₈ σ₆ σ₇ σ₈) +
        hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp *
          (∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin, B x₆ x₇ x₈ σ₆ σ₇ σ₈) := by
    intro x₆ x₇ x₈
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.isValue, hubbardSpinVertex_def, spinDown_def, spinUp_def,
      one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte, sub_self, sub_zero,
      zero_sub, mul_zero, zero_mul, add_zero, A, B]
    ring
  have hsplit :
      (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
        ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
          hubbardSpinVertex U x₁ spinDown σ₃ σ₄ σ₅ *
            G (x₁, σ₃) (x₆, σ₆) * G (x₇, σ₇) (x₁, σ₅) * G (x₁, σ₄) (x₈, σ₈) *
            W ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))) =
        hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
          (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
            A x₆ x₇ x₈ σ₆ σ₇ σ₈) +
        hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp *
          (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
            B x₆ x₇ x₈ σ₆ σ₇ σ₈) := by
    calc
      _ = ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
            (hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
              (∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin, A x₆ x₇ x₈ σ₆ σ₇ σ₈) +
            hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp *
              (∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin, B x₆ x₇ x₈ σ₆ σ₇ σ₈)) :=
          Finset.sum_congr rfl fun x₆ _ ↦ Finset.sum_congr rfl fun x₇ _ ↦
            Finset.sum_congr rfl fun x₈ _ ↦ hspin x₆ x₇ x₈
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hBA :
      (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
        B x₆ x₇ x₈ σ₆ σ₇ σ₈) =
      -(∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
        A x₆ x₇ x₈ σ₆ σ₇ σ₈) := by
    calc
      (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
          B x₆ x₇ x₈ σ₆ σ₇ σ₈)
        = ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
            B x₈ x₇ x₆ σ₈ σ₇ σ₆ := by
          rw [sum3_swap_outer]
          refine Finset.sum_congr rfl fun x₆ _ ↦ Finset.sum_congr rfl fun x₇ _ ↦
            Finset.sum_congr rfl fun x₈ _ ↦ sum3_swap_outer _
      _ = ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
            (-A x₆ x₇ x₈ σ₆ σ₇ σ₈) := by
          refine Finset.sum_congr rfl fun x₆ _ ↦ Finset.sum_congr rfl fun x₇ _ ↦
            Finset.sum_congr rfl fun x₈ _ ↦ Finset.sum_congr rfl fun σ₆ _ ↦
            Finset.sum_congr rfl fun σ₇ _ ↦ Finset.sum_congr rfl fun σ₈ _ ↦ ?_
          simp only [A, B]
          rw [hW.swap_outer (x₈, σ₈) (x₂, spinUp) (x₇, σ₇) (x₆, σ₆)]
          ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hU : hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp =
      -hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp := by
    simp
  rw [hsplit, hBA, hU]
  ring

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

private lemma hasFDerivAt_mul4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f₁ f₂ f₃ f₄ : E → ℂ} {df₁ df₂ df₃ df₄ : E →L[ℂ] ℂ} {x : E}
    (h₁ : HasFDerivAt f₁ df₁ x) (h₂ : HasFDerivAt f₂ df₂ x)
    (h₃ : HasFDerivAt f₃ df₃ x) (h₄ : HasFDerivAt f₄ df₄ x) :
    HasFDerivAt (fun y ↦ f₁ y * f₂ y * f₃ y * f₄ y)
      ((f₂ x * f₃ x * f₄ x) • df₁ + (f₁ x * f₃ x * f₄ x) • df₂ +
        (f₁ x * f₂ x * f₄ x) • df₃ + (f₁ x * f₂ x * f₃ x) • df₄) x := by
  convert (((h₁.fun_mul h₂).fun_mul h₃).fun_mul h₄) using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private noncomputable def spinDensityTransposeCLM (X : Type*) [Fintype X] :
    TwoPointField X →L[ℂ] TwoPointField X :=
  LinearMap.mkContinuous spinDensityTransposeEquiv.toLinearMap (Fintype.card (X × Spin)) fun M ↦ by
    rw [Matrix.linfty_opNorm_def]
    simp only [LinearEquiv.coe_coe, spinDensityTransposeEquiv_apply, spinDensityOfGreen_apply]
    have hsup : ((Finset.univ : Finset (X × Spin)).sup fun i ↦ ∑ j : X × Spin, ‖M j i‖₊) ≤
        (Fintype.card (X × Spin) : NNReal) * ‖M‖₊ := by
      refine Finset.sup_le fun i _ ↦ ?_
      calc
        ∑ j : X × Spin, ‖M j i‖₊ ≤ ∑ _j : X × Spin, ‖M‖₊ :=
          Finset.sum_le_sum fun j _ ↦ Matrix.norm_apply_le_linfty_opNorm M j i
        _ = (Fintype.card (X × Spin) : NNReal) * ‖M‖₊ := by simp
    exact_mod_cast hsup

private lemma spinDensityTransposeCLM_apply {X : Type*} [Fintype X] (M : TwoPointField X) :
    spinDensityTransposeCLM X M = spinDensityOfGreen M :=
  spinDensityTransposeEquiv_apply M

/-- Functional variation of the induced potential $\varphi^{\mathrm{ind}}_{\sigma_1\sigma_2}(1, 2)$
with respect to the spin-density entry $\varrho_{\sigma_4 \sigma_3}(x_4, x_3) =
\mathcal{G}_{\sigma_3 \sigma_4}(x_3, x_4)$ equals its Fréchet derivative with respect to
$\mathcal{G}_{\sigma_3 \sigma_4}(x_3, x_4)$ (`\label{n}`, `\label{int}`). -/
theorem fderiv_correlatedInducedField_comp_spinDensity {X : Type*} [Fintype X] [DecidableEq X]
    (v : FourPointKernel X) {W : TwoPointField X → FourPointKernel X} {G : TwoPointField X}
    (hW : DifferentiableAt ℂ W G) (x₁ x₂ x₃ x₄ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    fderiv ℂ (fun ϱ ↦
        correlatedInducedField v (W (spinDensityTransposeEquiv ϱ)) (spinDensityTransposeEquiv ϱ)
          (x₁, σ₁) (x₂, σ₂))
        (spinDensityOfGreen G) (Matrix.single (x₄, σ₄) (x₃, σ₃) 1) =
      fderiv ℂ (fun G' ↦ correlatedInducedField v (W G') G' (x₁, σ₁) (x₂, σ₂)) G
        (Matrix.single (x₃, σ₃) (x₄, σ₄) 1) := by
  let F : TwoPointField X → ℂ := fun G' ↦ correlatedInducedField v (W G') G' (x₁, σ₁) (x₂, σ₂)
  have hF : DifferentiableAt ℂ F G := by
    have hHF : DifferentiableAt ℂ
        (fun G' : TwoPointField X ↦
          (2 : ℂ) * ∑ a : X, ∑ b : X, ∑ τ₃ : Spin, ∑ τ₄ : Spin,
            v ((x₁, σ₁), (x₂, σ₂)) ((a, τ₃), (b, τ₄)) * G' (a, τ₃) (b, τ₄)) G := by
      refine DifferentiableAt.const_mul ?_ _
      refine DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        DifferentiableAt.fun_sum fun τ₃ _ ↦ DifferentiableAt.fun_sum fun τ₄ _ ↦ ?_
      exact (hasFDerivAt_matrixEntry (a, τ₃) (b, τ₄) G).differentiableAt.const_mul _
    have hCorr : DifferentiableAt ℂ
        (fun G' : TwoPointField X ↦
          ∑ a : X, ∑ b : X, ∑ c : X, ∑ d : X, ∑ e : X, ∑ f : X,
            ∑ τ₃ : Spin, ∑ τ₄ : Spin, ∑ τ₅ : Spin, ∑ τ₆ : Spin, ∑ τ₇ : Spin, ∑ τ₈ : Spin,
              v ((x₁, σ₁), (a, τ₃)) ((b, τ₄), (c, τ₅)) *
                G' (a, τ₃) (d, τ₆) * G' (e, τ₇) (c, τ₅) * G' (b, τ₄) (f, τ₈) *
                W G' ((d, τ₆), (x₂, σ₂)) ((e, τ₇), (f, τ₈))) G := by
      refine DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        DifferentiableAt.fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun d _ ↦
        DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦
        DifferentiableAt.fun_sum fun τ₃ _ ↦ DifferentiableAt.fun_sum fun τ₄ _ ↦
        DifferentiableAt.fun_sum fun τ₅ _ ↦ DifferentiableAt.fun_sum fun τ₆ _ ↦
        DifferentiableAt.fun_sum fun τ₇ _ ↦ DifferentiableAt.fun_sum fun τ₈ _ ↦ ?_
      have hg₁ := (hasFDerivAt_matrixEntry (a, τ₃) (d, τ₆) G).differentiableAt
      have hg₂ := (hasFDerivAt_matrixEntry (e, τ₇) (c, τ₅) G).differentiableAt
      have hg₃ := (hasFDerivAt_matrixEntry (b, τ₄) (f, τ₈) G).differentiableAt
      have hw := ((hasFDerivAt_matrixEntry ((d, τ₆), (x₂, σ₂)) ((e, τ₇), (f, τ₈))
        (W G)).comp G hW.hasFDerivAt).differentiableAt
      exact (((hg₁.const_mul _).mul hg₂).mul hg₃).mul hw
    have hFeq : F = fun G' : TwoPointField X ↦
        (2 : ℂ) * (∑ a : X, ∑ b : X, ∑ τ₃ : Spin, ∑ τ₄ : Spin,
          v ((x₁, σ₁), (x₂, σ₂)) ((a, τ₃), (b, τ₄)) * G' (a, τ₃) (b, τ₄)) -
        (∑ a : X, ∑ b : X, ∑ c : X, ∑ d : X, ∑ e : X, ∑ f : X,
          ∑ τ₃ : Spin, ∑ τ₄ : Spin, ∑ τ₅ : Spin, ∑ τ₆ : Spin, ∑ τ₇ : Spin, ∑ τ₈ : Spin,
            v ((x₁, σ₁), (a, τ₃)) ((b, τ₄), (c, τ₅)) *
              G' (a, τ₃) (d, τ₆) * G' (e, τ₇) (c, τ₅) * G' (b, τ₄) (f, τ₈) *
              W G' ((d, τ₆), (x₂, σ₂)) ((e, τ₇), (f, τ₈))) :=
      funext fun G' ↦ correlatedInducedField_apply v (W G') G' x₁ x₂ σ₁ σ₂
    rw [hFeq]
    exact hHF.sub hCorr
  have hpt : spinDensityTransposeCLM X (spinDensityOfGreen G) = G :=
    (spinDensityTransposeCLM_apply (spinDensityOfGreen G)).trans
      (spinDensityOfGreen_spinDensityOfGreen G)
  have hfun' : (fun ϱ ↦ F (spinDensityTransposeEquiv ϱ)) =
      fun ϱ ↦ F (spinDensityTransposeCLM X ϱ) :=
    rfl
  have hcomp :
      HasFDerivAt (fun ϱ ↦ F (spinDensityTransposeEquiv ϱ))
        ((fderiv ℂ F G).comp (spinDensityTransposeCLM X)) (spinDensityOfGreen G) := by
    rw [hfun']
    have hF' : HasFDerivAt F (fderiv ℂ F G) (spinDensityTransposeCLM X (spinDensityOfGreen G)) := by
      rw [hpt]; exact hF.hasFDerivAt
    exact hF'.comp (spinDensityOfGreen G) (spinDensityTransposeCLM X).hasFDerivAt
  have hev := DFunLike.congr_fun hcomp.fderiv (Matrix.single (x₄, σ₄) (x₃, σ₃) 1)
  refine hev.trans ?_
  rw [ContinuousLinearMap.comp_apply, spinDensityTransposeCLM_apply]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [spinDensityOfGreen_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases hi : (x₃, σ₃) = i ∧ (x₄, σ₄) = j
  · rcases hi with ⟨rfl, rfl⟩; simp
  · have hi' : ¬((x₄, σ₄) = j ∧ (x₃, σ₃) = i) := fun h ↦ hi ⟨h.2, h.1⟩
    simp [hi, hi']

/-- Exact Fréchet derivative formula for the spin-flip collective interaction
$\mathcal{V}^{\downarrow\uparrow}_{\downarrow\uparrow}(12, 34) =
\delta \varphi^{\mathrm{ind}}_{\downarrow\uparrow}(1, 2) /
\delta \mathcal{G}_{\downarrow\uparrow}(3, 4)$ under the low-energy Hubbard interaction at
spin-diagonal $\mathcal{G}$ (`\label{inter}`). -/
theorem fderiv_correlatedInducedField_hubbardLocalKernel_down_up
    {X : Type*} [Fintype X] [DecidableEq X] (U : X → ℂ)
    {W : TwoPointField X → FourPointKernel X} {G : TwoPointField X}
    (hW_diff : DifferentiableAt ℂ W G) (hW_cross : ∀ G', IsCrossingSymmetric (W G'))
    (hG : IsSpinDiagonal G) (x₁ x₂ x₃ x₄ : X) :
    fderiv ℂ (fun G' ↦
        correlatedInducedField (hubbardLocalKernel U) (W G') G' (x₁, spinDown) (x₂, spinUp))
        G (Matrix.single (x₃, spinDown) (x₄, spinUp) 1) =
      (if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then
        (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp
      else 0) -
      (if x₁ = x₃ then
        (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
          ∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinUp) (x₅, spinUp) * G (x₆, spinUp) (x₁, spinUp) *
              W G ((x₄, spinUp), (x₂, spinUp)) ((x₆, spinUp), (x₅, spinUp))
      else 0) +
      (if x₁ = x₄ then
        (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp *
          ∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinDown) (x₅, spinDown) * G (x₁, spinUp) (x₆, spinUp) *
              W G ((x₅, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₆, spinUp))
      else 0) -
      (2 : ℂ) * hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp *
        ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
          G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
            G (x₁, spinUp) (x₈, spinUp) *
            fderiv ℂ (fun G' ↦
              W G' ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)))
              G (Matrix.single (x₃, spinDown) (x₄, spinUp) 1) := by
  let δG : TwoPointField X := Matrix.single (x₃, spinDown) (x₄, spinUp) 1
  let U₀ : ℂ := hubbardSpinVertex U x₁ spinDown spinDown spinUp spinUp
  let U₁ : ℂ := hubbardSpinVertex U x₁ spinDown spinUp spinDown spinUp
  have hfun :
      (fun G' : TwoPointField X ↦
        correlatedInducedField (hubbardLocalKernel U) (W G') G' (x₁, spinDown) (x₂, spinUp)) =
      fun G' : TwoPointField X ↦
        (if x₁ = x₂ then (2 : ℂ) * U₁ * G' (x₂, spinDown) (x₂, spinUp) else 0) -
          (2 : ℂ) * U₀ *
            ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
              G' (x₁, spinDown) (x₆, σ₆) * G' (x₇, σ₇) (x₁, spinUp) * G' (x₁, spinUp) (x₈, σ₈) *
                W G' ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈)) := by
    ext G'
    rw [correlatedInducedField_hubbardLocalKernel_down_up,
      hubbard_corr_sum_eq_two_mul U (hW_cross G') G' x₁ x₂]
  have hHF :
      HasFDerivAt
        (fun G' : TwoPointField X ↦
          if x₁ = x₂ then (2 : ℂ) * U₁ * G' (x₂, spinDown) (x₂, spinUp) else 0)
        (if x₁ = x₂ then ((2 : ℂ) * U₁) • matrixEntryCLM (x₂, spinDown) (x₂, spinUp) else 0) G := by
    by_cases hx : x₁ = x₂
    · simp only [hx, ↓reduceIte]
      exact (hasFDerivAt_matrixEntry (x₂, spinDown) (x₂, spinUp) G).const_mul ((2 : ℂ) * U₁)
    · simp only [hx, ↓reduceIte]
      exact hasFDerivAt_const 0 G
  let termDeriv : X → X → X → Spin → Spin → Spin → (TwoPointField X →L[ℂ] ℂ) :=
    fun x₆ x₇ x₈ σ₆ σ₇ σ₈ ↦
      let p : FourPointKernel X →L[ℂ] ℂ :=
        matrixEntryCLM ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))
      (G (x₇, σ₇) (x₁, spinUp) * G (x₁, spinUp) (x₈, σ₈) *
          W G ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))) •
        matrixEntryCLM (x₁, spinDown) (x₆, σ₆) +
      (G (x₁, spinDown) (x₆, σ₆) * G (x₁, spinUp) (x₈, σ₈) *
          W G ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))) •
        matrixEntryCLM (x₇, σ₇) (x₁, spinUp) +
      (G (x₁, spinDown) (x₆, σ₆) * G (x₇, σ₇) (x₁, spinUp) *
          W G ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈))) •
        matrixEntryCLM (x₁, spinUp) (x₈, σ₈) +
      (G (x₁, spinDown) (x₆, σ₆) * G (x₇, σ₇) (x₁, spinUp) * G (x₁, spinUp) (x₈, σ₈)) •
        p.comp (fderiv ℂ W G)
  have hterm : ∀ x₆ x₇ x₈ : X, ∀ σ₆ σ₇ σ₈ : Spin,
      HasFDerivAt
        (fun G' : TwoPointField X ↦
          G' (x₁, spinDown) (x₆, σ₆) * G' (x₇, σ₇) (x₁, spinUp) * G' (x₁, spinUp) (x₈, σ₈) *
            W G' ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈)))
        (termDeriv x₆ x₇ x₈ σ₆ σ₇ σ₈) G := by
    intro x₆ x₇ x₈ σ₆ σ₇ σ₈
    exact hasFDerivAt_mul4
      (hasFDerivAt_matrixEntry (x₁, spinDown) (x₆, σ₆) G)
      (hasFDerivAt_matrixEntry (x₇, σ₇) (x₁, spinUp) G)
      (hasFDerivAt_matrixEntry (x₁, spinUp) (x₈, σ₈) G)
      ((hasFDerivAt_matrixEntry ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈)) (W G)).comp G
        hW_diff.hasFDerivAt)
  have hsum :
      HasFDerivAt
        (fun G' : TwoPointField X ↦
          ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
            G' (x₁, spinDown) (x₆, σ₆) * G' (x₇, σ₇) (x₁, spinUp) * G' (x₁, spinUp) (x₈, σ₈) *
              W G' ((x₆, σ₆), (x₂, spinUp)) ((x₇, σ₇), (x₈, σ₈)))
        (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
          termDeriv x₆ x₇ x₈ σ₆ σ₇ σ₈) G := by
    refine HasFDerivAt.fun_sum fun x₆ _ ↦ HasFDerivAt.fun_sum fun x₇ _ ↦
      HasFDerivAt.fun_sum fun x₈ _ ↦ HasFDerivAt.fun_sum fun σ₆ _ ↦
      HasFDerivAt.fun_sum fun σ₇ _ ↦ HasFDerivAt.fun_sum fun σ₈ _ ↦ ?_
    exact hterm x₆ x₇ x₈ σ₆ σ₇ σ₈
  have htot : HasFDerivAt
      (fun G' : TwoPointField X ↦
        correlatedInducedField (hubbardLocalKernel U) (W G') G' (x₁, spinDown) (x₂, spinUp))
      ((if x₁ = x₂ then ((2 : ℂ) * U₁) • matrixEntryCLM (x₂, spinDown) (x₂, spinUp) else 0) -
        ((2 : ℂ) * U₀) • ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
          termDeriv x₆ x₇ x₈ σ₆ σ₇ σ₈) G := by
    rw [hfun]
    exact hHF.fun_sub (hsum.const_mul ((2 : ℂ) * U₀))
  refine (DFunLike.congr_fun htot.fderiv δG).trans ?_
  simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul]
  have h1 :
      (if x₁ = x₂ then ((2 : ℂ) * U₁) • matrixEntryCLM (x₂, spinDown) (x₂, spinUp) else 0) δG =
        if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then (2 : ℂ) * U₁ else 0 := by
    by_cases hx12 : x₁ = x₂
    · subst hx12
      simp only [↓reduceIte, smul_apply, matrixEntryCLM_apply, smul_eq_mul, δG, Matrix.single_apply]
      by_cases hx13 : x₁ = x₃
      · subst hx13
        by_cases hx34 : x₁ = x₄
        · subst hx34; simp
        · simp [hx34, Ne.symm hx34]
      · simp [hx13, Ne.symm hx13]
    · simp [hx12]
  have hw_fderiv : ∀ x₆ x₇ x₈ : X,
      (matrixEntryCLM ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp))).comp
          (fderiv ℂ W G) δG =
        fderiv ℂ (fun G' ↦
          W G' ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp))) G δG := by
    intro x₆ x₇ x₈
    have hcomp :=
      (hasFDerivAt_matrixEntry ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp))
        (W G)).comp G hW_diff.hasFDerivAt
    exact (DFunLike.congr_fun hcomp.fderiv δG).symm
  have hd3 : ∀ x₈ : X, ∀ σ₈ : Spin, δG (x₁, spinUp) (x₈, σ₈) = 0 := fun x₈ σ₈ ↦ by
    simp only [δG, Matrix.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ (spinDown_ne_spinUp (Prod.mk.inj h.1).2).elim
  have hG' := (isSpinDiagonal_def G).mp hG
  have hG_du : ∀ a b : X, G (a, spinDown) (b, spinUp) = 0 :=
    fun a b ↦ hG' a b spinDown spinUp spinDown_ne_spinUp
  have hG_ud : ∀ a b : X, G (a, spinUp) (b, spinDown) = 0 :=
    fun a b ↦ hG' a b spinUp spinDown spinUp_ne_spinDown
  have hspin_eval : ∀ x₆ x₇ x₈ : X,
      (∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin, termDeriv x₆ x₇ x₈ σ₆ σ₇ σ₈ δG) =
        G (x₇, spinUp) (x₁, spinUp) * G (x₁, spinUp) (x₈, spinUp) *
            W G ((x₆, spinUp), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)) *
            δG (x₁, spinDown) (x₆, spinUp) +
          G (x₁, spinDown) (x₆, spinDown) * G (x₁, spinUp) (x₈, spinUp) *
            W G ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinDown), (x₈, spinUp)) *
            δG (x₇, spinDown) (x₁, spinUp) +
          G (x₁, spinDown) (x₆, spinDown) * G (x₇, spinUp) (x₁, spinUp) *
            G (x₁, spinUp) (x₈, spinUp) *
            fderiv ℂ (fun G' ↦
              W G' ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp))) G δG := by
    intro x₆ x₇ x₈
    have hd1_down : δG (x₁, spinDown) (x₆, spinDown) = 0 := by
      simp only [δG, Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ (spinUp_ne_spinDown (Prod.mk.inj h.2).2).elim
    have hd2_up : δG (x₇, spinUp) (x₁, spinUp) = 0 := by
      simp only [δG, Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ (spinDown_ne_spinUp (Prod.mk.inj h.1).2).elim
    simp only [Fin.sum_univ_two, termDeriv, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, matrixEntryCLM_apply, smul_eq_mul, ← spinUp_def,
      ← spinDown_def, hd3, hd1_down, hd2_up, hG_du, hG_ud, mul_zero, zero_mul, add_zero, zero_add]
    rw [← hw_fderiv x₆ x₇ x₈]
    simp only [ContinuousLinearMap.comp_apply, matrixEntryCLM_apply]
    ring
  simp_rw [hspin_eval]
  simp only [Finset.sum_add_distrib]
  have hsum1 :
      (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
        G (x₇, spinUp) (x₁, spinUp) * G (x₁, spinUp) (x₈, spinUp) *
          W G ((x₆, spinUp), (x₂, spinUp)) ((x₇, spinUp), (x₈, spinUp)) *
          δG (x₁, spinDown) (x₆, spinUp)) =
        if x₁ = x₃ then
          ∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinUp) (x₅, spinUp) * G (x₆, spinUp) (x₁, spinUp) *
              W G ((x₄, spinUp), (x₂, spinUp)) ((x₆, spinUp), (x₅, spinUp))
        else 0 := by
    by_cases hx13 : x₁ = x₃
    · subst hx13
      rw [Finset.sum_eq_single x₄]
      · simp only [↓reduceIte, δG, Matrix.single_apply_same, mul_one]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₅ _ ↦ Finset.sum_congr rfl fun x₆ _ ↦ ?_
        ring
      · intro x₆ _ hx₆
        simp [δG, Ne.symm hx₆]
      · simp
    · simp only [hx13, ↓reduceIte]
      refine Finset.sum_eq_zero fun x₆ _ ↦ Finset.sum_eq_zero fun x₇ _ ↦
        Finset.sum_eq_zero fun x₈ _ ↦ ?_
      simp [δG, Ne.symm hx13]
  have hsum2 :
      (∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
        G (x₁, spinDown) (x₆, spinDown) * G (x₁, spinUp) (x₈, spinUp) *
          W G ((x₆, spinDown), (x₂, spinUp)) ((x₇, spinDown), (x₈, spinUp)) *
          δG (x₇, spinDown) (x₁, spinUp)) =
        if x₁ = x₄ then
          ∑ x₅ : X, ∑ x₆ : X,
            G (x₁, spinDown) (x₅, spinDown) * G (x₁, spinUp) (x₆, spinUp) *
              W G ((x₅, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₆, spinUp))
        else 0 := by
    by_cases hx14 : x₁ = x₄
    · subst hx14
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun x₅ _ ↦ ?_
      rw [Finset.sum_eq_single x₃]
      · simp only [δG, Matrix.single_apply_same, mul_one]
      · intro x₇ _ hx₇
        simp [δG, Ne.symm hx₇]
      · simp
    · simp only [hx14, ↓reduceIte]
      refine Finset.sum_eq_zero fun x₆ _ ↦ Finset.sum_eq_zero fun x₇ _ ↦
        Finset.sum_eq_zero fun x₈ _ ↦ ?_
      simp [δG, Ne.symm hx14]
  rw [h1, hsum1, hsum2]
  simp only [U₁, U₀, δG, hubbardSpinVertex_down_up_down_up, hubbardSpinVertex_down_down_up_up]
  split_ifs <;> ring

end Papers.arxiv_2111_00908
