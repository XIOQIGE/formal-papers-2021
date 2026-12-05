module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaining Zhang, Min-Hsiu Hsieh, Liu Liu,
   Dacheng Tao, "Toward Trainability of Deep Quantum Neural Networks", arXiv:2112.15002,
   https://arxiv.org/abs/2112.15002. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15002.ControlledLayer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradient Norm Lower Bound and Theorem 2 (`arXiv:2112.15002`)

Formalization of **Theorem 2** (`tqnn_appendix_theorem`, `main.tex:219-225`, proved in Appendix C
`main.tex:675-777`), including the intermediate partial-derivative lower bound
(`main.tex`, Eq. `tqnn_appendix_lemma_partial_derivative_equation`), the Euclidean gradient
squared-norm decomposition for smooth CL-QNN cost functions, and non-degenerate intended-domain
joint-hypothesis witnesses modeled on Section 4.1 (`tqnn_toy_eq`).

## Main definitions

* `Papers.arxiv_2112_15002.costOnEuclidean`: CL-QNN cost function viewed on `EuclideanSpace ℝ`.
* `Papers.arxiv_2112_15002.suffixUnitary`: suffix product of CL blocks `V_{k₁ + d - 1} ⋯ V_{k₁}`.

## Main results

* `Papers.arxiv_2112_15002.contDiff_cost`: `C^1` smoothness of `cost` for entrywise `C^1` tail
  unitaries.
* `Papers.arxiv_2112_15002.norm_sq_gradient_eq_sum_deriv_sq`: Euclidean squared gradient norm
  equals the sum of squared coordinate partial derivatives.
* `Papers.arxiv_2112_15002.deriv_cost_inl`: parameter-shift rule for every CL-QNN single-qubit
  rotation parameter `θ_{ℓ, n}^{(j)}`.
* `Papers.arxiv_2112_15002.partial_derivative_sq_lower_bound`: Eq.
  `tqnn_appendix_lemma_partial_derivative_equation` (`main.tex:690`),
  `𝔼_θ [(∂f / ∂θ_{ℓ, n}^{(j)})²] ≥ 4 (Tr[σ_{3|i} ρ_in])² / 8^{L S}` for `ℓ + 1 < L`.
* `Papers.arxiv_2112_15002.theorem_grad_norm_sq_lower_bound` (and `_of_isHermitian`):
  **Theorem 2** (`tqnn_appendix_theorem`, `main.tex:219-225`),
  `𝔼_θ [‖∇_θ f(θ)‖²] ≥ 12 (L - 1) S (Tr[σ_{3|i} ρ_in])² / 8^{L S}`.
-/

public section

namespace Papers.arxiv_2112_15002

open Matrix Finset MeasureTheory ProbabilityTheory Cslib.Quantum
open scoped ComplexOrder RealInnerProductSpace

/-! ### Private utility lemmas -/

private theorem contDiff_matrix_mul_entry {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [Fintype ι] {n : WithTop ℕ∞} {A B : α → Matrix ι ι ℂ}
    (hA : ∀ y x, ContDiff ℝ n (fun θ ↦ A θ y x))
    (hB : ∀ y x, ContDiff ℝ n (fun θ ↦ B θ y x)) (y x : ι) :
    ContDiff ℝ n (fun θ ↦ (A θ * B θ) y x) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun z _ ↦ (hA y z).mul (hB z x)

private theorem contDiff_matrix_conjTranspose_entry {α ι : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {n : WithTop ℕ∞} {A : α → Matrix ι ι ℂ}
    (hA : ∀ y x, ContDiff ℝ n (fun θ ↦ A θ y x)) (y x : ι) :
    ContDiff ℝ n (fun θ ↦ (A θ)ᴴ y x) := by
  simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  exact (Complex.conjCLE.contDiff.of_le le_top).comp (hA x y)

private theorem measurable_update_add_const {P : Type*} [DecidableEq P] (p₀ : P) (c : ℝ) :
    Measurable (fun θ : P → ℝ ↦ Function.update θ p₀ (θ p₀ + c)) := by
  refine measurable_pi_iff.mpr fun q ↦ ?_
  by_cases hq : q = p₀
  · subst hq
    have hfun : (fun θ : P → ℝ ↦ Function.update θ q (θ q + c) q) = fun θ ↦ θ q + c := by
      ext θ; simp
    rw [hfun]
    exact (measurable_id.add_const c).comp (measurable_pi_apply q)
  · have hfun : (fun θ : P → ℝ ↦ Function.update θ p₀ (θ p₀ + c) q) = fun θ ↦ θ q := by
      ext θ; simp [Function.update_of_ne hq]
    rw [hfun]
    exact measurable_pi_apply q

private theorem measurable_update_sub_const {P : Type*} [DecidableEq P] (p₀ : P) (c : ℝ) :
    Measurable (fun θ : P → ℝ ↦ Function.update θ p₀ (θ p₀ - c)) := by
  have heq : (fun θ : P → ℝ ↦ Function.update θ p₀ (θ p₀ - c)) =
      fun θ ↦ Function.update θ p₀ (θ p₀ + (-c)) := by
    ext θ q; simp [sub_eq_add_neg]
  rw [heq]
  exact measurable_update_add_const p₀ (-c)

private theorem continuous_update_add_const {P : Type*} [DecidableEq P] (p₀ : P) (c : ℝ) :
    Continuous (fun θ : P → ℝ ↦ Function.update θ p₀ (θ p₀ + c)) := by
  refine continuous_pi fun q ↦ ?_
  by_cases hq : q = p₀
  · subst hq
    have hfun : (fun θ : P → ℝ ↦ Function.update θ q (θ q + c) q) = fun θ ↦ θ q + c := by
      ext θ; simp
    rw [hfun]
    exact (continuous_apply q).add continuous_const
  · have hfun : (fun θ : P → ℝ ↦ Function.update θ p₀ (θ p₀ + c) q) = fun θ ↦ θ q := by
      ext θ; simp [Function.update_of_ne hq]
    rw [hfun]
    exact continuous_apply q

private theorem continuous_update_sub_const {P : Type*} [DecidableEq P] (p₀ : P) (c : ℝ) :
    Continuous (fun θ : P → ℝ ↦ Function.update θ p₀ (θ p₀ - c)) := by
  have heq : (fun θ : P → ℝ ↦ Function.update θ p₀ (θ p₀ - c)) =
      fun θ ↦ Function.update θ p₀ (θ p₀ + (-c)) := by
    ext θ q; simp [sub_eq_add_neg]
  rw [heq]
  exact continuous_update_add_const p₀ (-c)

private theorem norm_entry_le_sum_norm {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) (a b : ι) :
    ‖ρ a b‖ ≤ ∑ y : ι, ∑ x : ι, ‖ρ y x‖ :=
  (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ a))

private theorem norm_conj_sub_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U₁ U₂ Δ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hΔ : ∀ y x, ‖Δ y x‖ ≤ M) (y x : ι) :
    ‖(U₁ * Δ * U₁ᴴ - U₂ * Δ * U₂ᴴ) y x‖ ≤ 2 * ((Fintype.card ι : ℝ) ^ 2 * M) := by
  rw [Matrix.sub_apply]
  calc
    ‖(U₁ * Δ * U₁ᴴ) y x - (U₂ * Δ * U₂ᴴ) y x‖
        ≤ ‖(U₁ * Δ * U₁ᴴ) y x‖ + ‖(U₂ * Δ * U₂ᴴ) y x‖ := norm_sub_le _ _
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * M + (Fintype.card ι : ℝ) ^ 2 * M :=
      add_le_add (norm_conj_entry_le hU₁ hM hΔ y x) (norm_conj_entry_le hU₂ hM hΔ y x)
    _ = 2 * ((Fintype.card ι : ℝ) ^ 2 * M) := by ring

private theorem trace_tailBlock_cancel' {N S : ℕ} (hSN : S ≤ N) {idx : Fin N → Fin 4}
    (hidx : IsSLocalPauliIdx S idx) (U : Cslib.Quantum.Gate (N - S))
    (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix.trace (pauliTensor idx *
      ((tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * X *
        (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ)) =
      Matrix.trace (pauliTensor idx * X) := by
  let W := (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
  calc
    Matrix.trace (pauliTensor idx * (W * X * Wᴴ))
        = Matrix.trace ((pauliTensor idx * (W * X)) * Wᴴ) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (Wᴴ * (pauliTensor idx * (W * X))) := by rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((Wᴴ * pauliTensor idx * W) * X) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (pauliTensor idx * X) := by rw [tailBlock_conj_pauliTensor hSN hidx]

private theorem trace_czLayer_cancel' {N S : ℕ} (pairs : List (Fin 2 ↪ Fin N))
    (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix.trace (pauliTensor (zLocalIdx N S) *
      ((czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * X *
        (czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ)) =
      Matrix.trace (pauliTensor (zLocalIdx N S) * X) := by
  let CZ := (czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
  calc
    Matrix.trace (pauliTensor (zLocalIdx N S) * (CZ * X * CZᴴ))
        = Matrix.trace ((pauliTensor (zLocalIdx N S) * (CZ * X)) * CZᴴ) := by
          simp [Matrix.mul_assoc]
    _ = Matrix.trace (CZᴴ * (pauliTensor (zLocalIdx N S) * (CZ * X))) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((CZᴴ * pauliTensor (zLocalIdx N S) * CZ) * X) := by
          simp [Matrix.mul_assoc]
    _ = Matrix.trace (pauliTensor (zLocalIdx N S) * X) := by rw [czLayer_conj_zLocal]

/-! ### Smoothness (`C^1`) and Euclidean gradient decomposition -/

/-- The CL-QNN cost function viewed on `EuclideanSpace ℝ (ParamIdx L S extraDim)` so that its
Euclidean gradient `∇ f(θ)` is given canonically by Mathlib's `gradient`. -/
noncomputable def costOnEuclidean {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (idx : Fin N → Fin 4) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    EuclideanSpace ℝ (ParamIdx L S extraDim) → ℝ :=
  fun x ↦ cost C hSN idx ρ x.ofLp

/-- Entrywise `ContDiff ℝ 1` of `blockUnitary` when `C.tailUnitary ℓ` is entrywise `C^1`. -/
theorem contDiff_blockUnitary_entry {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (ℓ : Fin L)
    (hW : ∀ y x, ContDiff ℝ (1 : ℕ∞) (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    (y x : Fin N → Bool) :
    ContDiff ℝ (1 : ℕ∞) (fun θ : ParamIdx L S extraDim → ℝ ↦ blockUnitary C hSN ℓ θ y x) := by
  have heq : (fun θ : ParamIdx L S extraDim → ℝ ↦ blockUnitary C hSN ℓ θ y x) = fun θ ↦
      ((tailBlock hSN (C.tailUnitary ℓ (tailAngles θ ℓ)) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        layerX (N := N) (rotAngles θ ℓ 2) *
        layerY (N := N) (rotAngles θ ℓ 1) *
        layerX (N := N) (rotAngles θ ℓ 0) *
        (czLayer (C.czPairs ℓ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x := by
    ext θ; rw [blockUnitary_eq_five_layers]
  rw [heq]
  have htail_cd : ∀ a b, ContDiff ℝ (1 : ℕ∞) (fun θ : ParamIdx L S extraDim → ℝ ↦
      (tailBlock hSN (C.tailUnitary ℓ (tailAngles θ ℓ)) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) a b) := fun a b ↦ by
    have hproj : ContDiff ℝ (1 : ℕ∞) (fun θ : ParamIdx L S extraDim → ℝ ↦ tailAngles θ ℓ) :=
      contDiff_pi.mpr fun r ↦ by
        simp_rw [tailAngles_apply]
        exact contDiff_apply ℝ (fun _ : ParamIdx L S extraDim ↦ ℝ)
          (Sum.inr (⟨ℓ, r⟩ : Σ ℓ' : Fin L, Fin (extraDim ℓ')))
    exact (contDiff_tailBlock_entry hSN (C.tailUnitary ℓ) hW a b).comp hproj
  have hrot_proj : ∀ j : Fin 3,
      ContDiff ℝ (1 : ℕ∞) (fun θ : ParamIdx L S extraDim → ℝ ↦ rotAngles θ ℓ j) := fun j ↦
    contDiff_pi.mpr fun n ↦ by
      simp_rw [rotAngles_apply]
      exact contDiff_apply ℝ (fun _ : ParamIdx L S extraDim ↦ ℝ) (Sum.inl (ℓ, n, j))
  have hx_cd : ∀ j : Fin 3, ∀ a b, ContDiff ℝ (1 : ℕ∞) (fun θ : ParamIdx L S extraDim → ℝ ↦
      layerX (N := N) (rotAngles θ ℓ j) a b) := fun j a b ↦
    ((contDiff_layerX_entry a b).of_le (WithTop.coe_le_coe.mpr le_top)).comp (hrot_proj j)
  have hy_cd : ∀ j : Fin 3, ∀ a b, ContDiff ℝ (1 : ℕ∞) (fun θ : ParamIdx L S extraDim → ℝ ↦
      layerY (N := N) (rotAngles θ ℓ j) a b) := fun j a b ↦
    ((contDiff_layerY_entry a b).of_le (WithTop.coe_le_coe.mpr le_top)).comp (hrot_proj j)
  have hcz_cd : ∀ a b, ContDiff ℝ (1 : ℕ∞) (fun _ : ParamIdx L S extraDim → ℝ ↦
      (czLayer (C.czPairs ℓ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) a b) :=
    fun _ _ ↦ contDiff_const
  exact contDiff_matrix_mul_entry
    (contDiff_matrix_mul_entry
      (contDiff_matrix_mul_entry
        (contDiff_matrix_mul_entry htail_cd (hx_cd 2))
        (hy_cd 1))
      (hx_cd 0))
    hcz_cd y x

/-- Entrywise `ContDiff ℝ 1` of `prefixUnitary C hSN k` (`k ≤ L`) when each `C.tailUnitary ℓ` is
entrywise `C^1`. -/
theorem contDiff_prefixUnitary_entry {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, ContDiff ℝ (1 : ℕ∞) (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {k : ℕ} (hk : k ≤ L) (y x : Fin N → Bool) :
    ContDiff ℝ (1 : ℕ∞) (fun θ : ParamIdx L S extraDim → ℝ ↦ prefixUnitary C hSN k θ y x) := by
  induction k generalizing y x with
  | zero =>
    have h0 : (fun θ : ParamIdx L S extraDim → ℝ ↦ prefixUnitary C hSN 0 θ y x) =
        fun _ ↦ (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x := by
      ext θ; rw [prefixUnitary_zero]
    rw [h0]
    exact contDiff_const
  | succ m ih =>
    have hm : m < L := by omega
    have h1 : (fun θ : ParamIdx L S extraDim → ℝ ↦ prefixUnitary C hSN (m + 1) θ y x) =
        fun θ ↦ (blockUnitary C hSN ⟨m, hm⟩ θ * prefixUnitary C hSN m θ) y x := by
      ext θ; rw [prefixUnitary_succ_of_lt C hSN hm]
    rw [h1]
    exact contDiff_matrix_mul_entry
      (contDiff_blockUnitary_entry C hSN ⟨m, hm⟩ (hW ⟨m, hm⟩)) (ih (by omega)) y x

/-- The CL-QNN cost function `cost C hSN idx ρ` is `C^1` when each tail unitary `W'_ℓ` is
entrywise `C^1`. -/
theorem contDiff_cost {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, ContDiff ℝ (1 : ℕ∞) (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    (idx : Fin N → Fin 4) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ContDiff ℝ (1 : ℕ∞) (cost C hSN idx ρ) := by
  have hU : ∀ y x, ContDiff ℝ (1 : ℕ∞)
      (fun θ : ParamIdx L S extraDim → ℝ ↦ circuitUnitary C hSN θ y x) := fun y x ↦ by
    have heq : (fun θ ↦ circuitUnitary C hSN θ y x) = fun θ ↦ prefixUnitary C hSN L θ y x := by
      ext θ; rw [circuitUnitary_eq_prefixUnitary]
    rw [heq]
    exact contDiff_prefixUnitary_entry C hSN hW le_rfl y x
  have hmat : ∀ y x, ContDiff ℝ (1 : ℕ∞) (fun θ : ParamIdx L S extraDim → ℝ ↦
      (pauliTensor idx * circuitUnitary C hSN θ * ρ * (circuitUnitary C hSN θ)ᴴ) y x) :=
    contDiff_matrix_mul_entry
      (contDiff_matrix_mul_entry
        (contDiff_matrix_mul_entry (fun _ _ ↦ contDiff_const) hU)
        (fun _ _ ↦ contDiff_const))
      (contDiff_matrix_conjTranspose_entry hU)
  have hcost : cost C hSN idx ρ = fun θ ↦
      Complex.reCLM (∑ i : Fin N → Bool,
        (pauliTensor idx * circuitUnitary C hSN θ * ρ * (circuitUnitary C hSN θ)ᴴ) i i) := by
    ext θ
    rw [cost_eq_trace]
    simp [Matrix.trace, Matrix.diag]
  rw [hcost]
  exact (Complex.reCLM.contDiff.of_le le_top).comp (ContDiff.sum fun i _ ↦ hmat i i)

/-- `costOnEuclidean C hSN idx ρ` is `C^1` on `EuclideanSpace ℝ (ParamIdx L S extraDim)`. -/
theorem contDiff_costOnEuclidean {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, ContDiff ℝ (1 : ℕ∞) (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    (idx : Fin N → Fin 4) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ContDiff ℝ (1 : ℕ∞) (costOnEuclidean C hSN idx ρ) := by
  have heq : costOnEuclidean C hSN idx ρ =
      (cost C hSN idx ρ) ∘ (EuclideanSpace.equiv (ParamIdx L S extraDim) ℝ) := rfl
  rw [heq]
  exact (contDiff_cost C hSN hW idx ρ).comp
    ((EuclideanSpace.equiv (ParamIdx L S extraDim) ℝ).toContinuousLinearMap.contDiff.of_le le_top)

/-- For any `C^1` function `g : EuclideanSpace ℝ P → ℝ`, `θ ↦ ‖gradient g (WithLp.toLp 2 θ)‖²`
is continuous, hence integrable against `uniformAnglePi P`. -/
theorem continuous_norm_sq_gradient_of_contDiff {P : Type*} [Fintype P]
    {g : EuclideanSpace ℝ P → ℝ} (hg : ContDiff ℝ (1 : ℕ∞) g) :
    Continuous (fun θ : P → ℝ ↦ ‖gradient g (WithLp.toLp 2 θ)‖ ^ 2) := by
  have hgrad_cont : Continuous (gradient g) := by
    have heq : gradient g =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ P)).symm ∘ (fderiv ℝ g) := by
      ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ P)).symm.continuous.comp
      (hg.continuous_fderiv (by decide))
  have htoLp : Continuous (fun θ : P → ℝ ↦ WithLp.toLp 2 θ) :=
    (EuclideanSpace.equiv P ℝ).symm.continuous
  exact ((hgrad_cont.comp htoLp).norm).pow 2

/-- For any differentiable function `f : (P → ℝ) → ℝ` (viewed on `EuclideanSpace ℝ P`), the
squared Euclidean norm of its gradient equals the sum of squared coordinate partial derivatives. -/
theorem norm_sq_gradient_eq_sum_deriv_sq {P : Type*} [Fintype P] [DecidableEq P]
    {f : (P → ℝ) → ℝ} {θ : P → ℝ}
    (hdiff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ P ↦ f x.ofLp) (WithLp.toLp 2 θ)) :
    ‖gradient (fun x : EuclideanSpace ℝ P ↦ f x.ofLp) (WithLp.toLp 2 θ)‖ ^ 2 =
      ∑ p : P, (deriv (fun t : ℝ ↦ f (Function.update θ p t)) (θ p)) ^ 2 := by
  let g : EuclideanSpace ℝ P → ℝ := fun x ↦ f x.ofLp
  let x₀ : EuclideanSpace ℝ P := WithLp.toLp 2 θ
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  have hcoord : deriv (fun t : ℝ ↦ f (Function.update θ p t)) (θ p) = (gradient g x₀) p := by
    let γ : ℝ → EuclideanSpace ℝ P :=
      fun t ↦ x₀ + (t - θ p) • EuclideanSpace.single p (1 : ℝ)
    have hγ_at : γ (θ p) = x₀ := by simp [γ]
    have hγ_ofLp : ∀ t : ℝ, (γ t).ofLp = Function.update θ p t := by
      intro t
      have hvec : (γ t).ofLp = θ + (t - θ p) • Pi.single p (1 : ℝ) := by
        simp [γ, x₀, EuclideanSpace.single, PiLp.ofLp_single]
      rw [hvec]
      ext q
      by_cases hqp : q = p
      · subst hqp; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hqp, Function.update_of_ne hqp]
    have hγ_deriv : HasDerivAt γ (EuclideanSpace.single p (1 : ℝ)) (θ p) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - θ p) 1 (θ p) :=
        (hasDerivAt_id (θ p)).sub_const (θ p)
      have h2 := h1.smul_const (EuclideanSpace.single p (1 : ℝ))
      simpa [γ] using h2.const_add x₀
    have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g x₀ (EuclideanSpace.single p (1 : ℝ))) (θ p) := by
      have hf : HasFDerivAt g (fderiv ℝ g x₀) (γ (θ p)) := by
        rw [hγ_at]; exact hdiff.hasFDerivAt
      exact hf.comp_hasDerivAt (θ p) hγ_deriv
    have hfun : g ∘ γ = fun t : ℝ ↦ f (Function.update θ p t) := by
      ext t; simp [g, hγ_ofLp]
    rw [hfun] at hcomp
    rw [hcomp.deriv, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [hcoord]

/-! ### Suffix block decomposition and parameter-shift rule on CL-QNNs -/

/-- Suffix product of `d` consecutive CL blocks starting at block `k₁`:
`V_{k₁ + d - 1} ⋯ V_{k₁}`. -/
noncomputable def suffixUnitary {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (k₁ : ℕ) :
    ℕ → (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  | 0, _ => 1
  | d + 1, θ =>
      if hd : k₁ + d < L then
        blockUnitary C hSN ⟨k₁ + d, hd⟩ θ * suffixUnitary C hSN k₁ d θ
      else suffixUnitary C hSN k₁ d θ

/-- Splitting a prefix unitary at an intermediate block index `k₁` (`k₁ + d ≤ L`). -/
theorem prefixUnitary_add {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) {k₁ d : ℕ} (hk : k₁ + d ≤ L)
    (θ : ParamIdx L S extraDim → ℝ) :
    prefixUnitary C hSN (k₁ + d) θ =
      suffixUnitary C hSN k₁ d θ * prefixUnitary C hSN k₁ θ := by
  induction d with
  | zero => simp [suffixUnitary]
  | succ d ih =>
    have hd : k₁ + d < L := by omega
    have heq : k₁ + (d + 1) = (k₁ + d) + 1 := by omega
    rw [heq, prefixUnitary_succ_of_lt C hSN hd, ih (by omega)]
    simp [suffixUnitary, hd, Matrix.mul_assoc]

/-- `suffixUnitary C hSN k₁ d` does not depend on any single-qubit angle in block `ℓ < k₁`. -/
theorem suffixUnitary_update_inl_of_lt {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) {k₁ : ℕ} {ℓ : Fin L}
    (hℓ : ℓ.1 < k₁) (d : ℕ) (n : Fin S) (j : Fin 3) (θ : ParamIdx L S extraDim → ℝ) (t : ℝ) :
    suffixUnitary C hSN k₁ d (Function.update θ (Sum.inl (ℓ, n, j)) t) =
      suffixUnitary C hSN k₁ d θ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold suffixUnitary
    split_ifs with hd
    · have hne : (⟨k₁ + d, hd⟩ : Fin L) ≠ ℓ := fun h ↦ by
        have hval : k₁ + d = ℓ.1 := congrArg Fin.val h
        omega
      rw [blockUnitary_update_inl_ne C hSN hne, ih]
    · exact ih

/-- **CL-QNN parameter-shift rule**: for every block `ℓ₀`, qubit `n₀ < S`, and sublayer
`j₀ : Fin 3`, the partial derivative of `cost` with respect to `θ_{ℓ₀, n₀}^{(j₀)}` equals the
`±π/4` shift difference (`main.tex`, Eq. `tqnn_appendix_lemma_partial_derivative_bound_1_3`). -/
theorem deriv_cost_inl {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (idx : Fin N → Fin 4) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (ℓ₀ : Fin L) (n₀ : Fin S) (j₀ : Fin 3) (θ : ParamIdx L S extraDim → ℝ) :
    deriv (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ (Sum.inl (ℓ₀, n₀, j₀)) t))
      (θ (Sum.inl (ℓ₀, n₀, j₀))) =
      cost C hSN idx ρ
        (Function.update θ (Sum.inl (ℓ₀, n₀, j₀)) (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) -
      cost C hSN idx ρ
        (Function.update θ (Sum.inl (ℓ₀, n₀, j₀)) (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) := by
  let p₀ : ParamIdx L S extraDim := Sum.inl (ℓ₀, n₀, j₀)
  let q₀ : Fin N := ⟨n₀.1, by omega⟩
  let A_gate : Matrix Bool Bool ℂ := if j₀ = 1 then Cslib.Quantum.pauliY else Cslib.Quantum.pauliX
  have hA_herm : A_gate.IsHermitian := by
    dsimp [A_gate]; split_ifs
    · exact pauliY_isHermitian
    · exact pauliX_isHermitian
  have hA_sq : A_gate * A_gate = 1 := by
    dsimp [A_gate]; split_ifs
    · exact pauliY_mul_self
    · exact pauliX_mul_self
  let G : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := singleQubitOp q₀ A_gate
  have hG_herm : G.IsHermitian := isHermitian_singleQubitOp q₀ hA_herm
  have hG_sq : G * G = 1 := by simp [G, singleQubitOp_mul_same, hA_sq]
  let U_suf : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    suffixUnitary C hSN (ℓ₀.1 + 1) (L - (ℓ₀.1 + 1)) θ
  let U_pre : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := prefixUnitary C hSN ℓ₀.1 θ
  let W_tail : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    tailBlock hSN (C.tailUnitary ℓ₀ (tailAngles θ ℓ₀))
  let CZ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := czLayer (C.czPairs ℓ₀)
  let X2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := layerX (N := N) (rotAngles θ ℓ₀ 2)
  let Y1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := layerY (N := N) (rotAngles θ ℓ₀ 1)
  let X0 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := layerX (N := N) (rotAngles θ ℓ₀ 0)
  have hcircuit_split : ∀ t : ℝ,
      circuitUnitary C hSN (Function.update θ p₀ t) =
        U_suf * blockUnitary C hSN ℓ₀ (Function.update θ p₀ t) * U_pre := by
    intro t
    rw [circuitUnitary_eq_prefixUnitary]
    have hL_eq : L = (ℓ₀.1 + 1) + (L - (ℓ₀.1 + 1)) := by omega
    rw [congrArg (fun k ↦ prefixUnitary C hSN k (Function.update θ p₀ t)) hL_eq,
      prefixUnitary_add C hSN (by omega), suffixUnitary_update_inl_of_lt C hSN (by omega),
      prefixUnitary_succ_of_lt C hSN ℓ₀.2, prefixUnitary_update_of_ge C hSN le_rfl]
    simp only [U_suf, U_pre, Matrix.mul_assoc]
  have hfactor : ∃ U_L U_R : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      ∀ t : ℝ, circuitUnitary C hSN (Function.update θ p₀ t) = U_L * rotGate G t * U_R := by
    have hj₀ : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by fin_cases j₀ <;> simp
    rcases hj₀ with hj₀ | hj₀ | hj₀
    · refine ⟨U_suf * W_tail * X2 * Y1 *
          subLayerRot (N := N) Cslib.Quantum.pauliX (Finset.univ.erase n₀) (rotAngles θ ℓ₀ 0),
        CZ * U_pre, fun t ↦ ?_⟩
      rw [hcircuit_split t, blockUnitary_eq_five_layers]
      dsimp only [p₀]
      rw [hj₀]
      have hne2 : (2 : Fin 3) ≠ 0 := by decide
      have hne1 : (1 : Fin 3) ≠ 0 := by decide
      rw [tailAngles_update_inl, rotAngles_update_inl_ne_sublayer _ _ _ hne2,
        rotAngles_update_inl_ne_sublayer _ _ _ hne1, rotAngles_update_inl_same,
        layerX_factor_right hSN n₀ (Function.update (rotAngles θ ℓ₀ 0) n₀ t)]
      have hsub : subLayerRot (N := N) Cslib.Quantum.pauliX (Finset.univ.erase n₀)
          (Function.update (rotAngles θ ℓ₀ 0) n₀ t) =
          subLayerRot (N := N) Cslib.Quantum.pauliX (Finset.univ.erase n₀) (rotAngles θ ℓ₀ 0) :=
        subLayerRot_congr _ _ fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
      rw [hsub, Function.update_self]
      have hA_eq : A_gate = Cslib.Quantum.pauliX := by simp [A_gate, hj₀]
      simp only [G, hA_eq, q₀, W_tail, X2, Y1, CZ, Matrix.mul_assoc]
    · refine ⟨U_suf * W_tail * X2 *
          subLayerRot (N := N) Cslib.Quantum.pauliY (Finset.univ.erase n₀) (rotAngles θ ℓ₀ 1),
        X0 * CZ * U_pre, fun t ↦ ?_⟩
      rw [hcircuit_split t, blockUnitary_eq_five_layers]
      dsimp only [p₀]
      rw [hj₀]
      have hne2 : (2 : Fin 3) ≠ 1 := by decide
      have hne0 : (0 : Fin 3) ≠ 1 := by decide
      rw [tailAngles_update_inl, rotAngles_update_inl_ne_sublayer _ _ _ hne2,
        rotAngles_update_inl_ne_sublayer _ _ _ hne0, rotAngles_update_inl_same,
        layerY_factor_right hSN n₀]
      have hsub : subLayerRot (N := N) Cslib.Quantum.pauliY (Finset.univ.erase n₀)
          (Function.update (rotAngles θ ℓ₀ 1) n₀ t) =
          subLayerRot (N := N) Cslib.Quantum.pauliY (Finset.univ.erase n₀) (rotAngles θ ℓ₀ 1) :=
        subLayerRot_congr _ _ fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
      rw [hsub, Function.update_self]
      have hA_eq : A_gate = Cslib.Quantum.pauliY := by simp [A_gate, hj₀]
      simp only [G, hA_eq, q₀, W_tail, X2, X0, CZ, Matrix.mul_assoc]
    · refine ⟨U_suf * W_tail *
          subLayerRot (N := N) Cslib.Quantum.pauliX (Finset.univ.erase n₀) (rotAngles θ ℓ₀ 2),
        Y1 * X0 * CZ * U_pre, fun t ↦ ?_⟩
      rw [hcircuit_split t, blockUnitary_eq_five_layers]
      dsimp only [p₀]
      rw [hj₀]
      have hne1 : (1 : Fin 3) ≠ 2 := by decide
      have hne0 : (0 : Fin 3) ≠ 2 := by decide
      rw [tailAngles_update_inl, rotAngles_update_inl_ne_sublayer _ _ _ hne1,
        rotAngles_update_inl_ne_sublayer _ _ _ hne0, rotAngles_update_inl_same,
        layerX_factor_right hSN n₀ (Function.update (rotAngles θ ℓ₀ 2) n₀ t)]
      have hsub : subLayerRot (N := N) Cslib.Quantum.pauliX (Finset.univ.erase n₀)
          (Function.update (rotAngles θ ℓ₀ 2) n₀ t) =
          subLayerRot (N := N) Cslib.Quantum.pauliX (Finset.univ.erase n₀) (rotAngles θ ℓ₀ 2) :=
        subLayerRot_congr _ _ fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
      rw [hsub, Function.update_self]
      have hA_eq : A_gate = Cslib.Quantum.pauliX := by simp [A_gate, hj₀]
      simp only [G, hA_eq, q₀, W_tail, Y1, X0, CZ, Matrix.mul_assoc]
  obtain ⟨U_L, U_R, hfac⟩ := hfactor
  have hfun : (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ p₀ t)) =
      fun t ↦ (Matrix.trace (pauliTensor idx * (U_L * rotGate G t * U_R) * ρ *
        (U_L * rotGate G t * U_R)ᴴ)).re := by
    ext t
    rw [cost_eq_trace, hfac t]
  rw [hfun]
  have hd := hasDerivAt_trace_sandwich_rotGate_re hG_herm hG_sq U_L U_R (pauliTensor idx) ρ (θ p₀)
  rw [hd.deriv, cost_eq_trace, cost_eq_trace, hfac (θ p₀ + Real.pi / 4),
    hfac (θ p₀ - Real.pi / 4)]

/-! ### Shifted layer collapse and partial-derivative bound (`main.tex:690-775`) -/

/-- **Shifted rotation layer collapse** (`main.tex:768-770`, combining Lemmas 2 and 3):
integrating a single-qubit rotation layer `layerRot A` (where `A ∈ {σ_1, σ_2}` anticommutes with
`σ_3`) evaluated at `±π/4` shifts of coordinate `(ℓ₀, n₀, j₀)` yields a factor `4 / 2^S` and
collapses the shifted state difference back to `ρ_pre`. -/
theorem expectation_shifted_layerRot_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (hSN : S ≤ N) {A : Matrix Bool Bool ℂ}
    (hA_herm : A.IsHermitian) (hA_sq : A * A = 1)
    (hA_anti : pauliMatrix 3 * A = -(A * pauliMatrix 3))
    (ℓ₀ : Fin L) (n₀ : Fin S) (j₀ : Fin 3)
    {ρ_pre : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hρ_herm : ∀ θ, (ρ_pre θ).IsHermitian)
    (hρ_meas : ∀ y x, Measurable (fun θ ↦ ρ_pre θ y x))
    {M : ℝ} (hM : 0 ≤ M) (hρ_bd : ∀ θ y x, ‖ρ_pre θ y x‖ ≤ M)
    (hρ_indep : ∀ n : Fin S, ∀ θ t,
      ρ_pre (Function.update θ (Sum.inl (ℓ₀, n, j₀)) t) = ρ_pre θ) :
    4 * (1 / 2 : ℝ) ^ S *
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ_pre θ)).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (layerRot (N := N) A
            (rotAngles (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) ℓ₀ j₀) *
          ρ_pre θ *
          (layerRot (N := N) A
            (rotAngles (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) ℓ₀ j₀))ᴴ -
         layerRot (N := N) A
            (rotAngles (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) ℓ₀ j₀) *
          ρ_pre θ *
          (layerRot (N := N) A
            (rotAngles (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) ℓ₀ j₀))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  let p₀ : ParamIdx L S extraDim := Sum.inl (ℓ₀, n₀, j₀)
  let q₀ : Fin N := ⟨n₀.1, by omega⟩
  let G : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := singleQubitOp q₀ A
  have hG_herm : G.IsHermitian := isHermitian_singleQubitOp q₀ hA_herm
  have hG_sq : G * G = 1 := by simp [G, singleQubitOp_mul_same, hA_sq]
  let s : Finset (Fin S) := Finset.univ.erase n₀
  let coord : Fin S ↪ ParamIdx L S extraDim :=
    ⟨fun n ↦ Sum.inl (ℓ₀, n, j₀), fun _ _ h ↦ by
      injection h with h'
      exact (Prod.mk.inj (Prod.mk.inj h').2).1⟩
  let Wp : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    fun θ ↦ rotGate G (θ p₀ + Real.pi / 4)
  let Wm : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    fun θ ↦ rotGate G (θ p₀ - Real.pi / 4)
  let Δ_shift : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    fun θ ↦ Wp θ * ρ_pre θ * (Wp θ)ᴴ - Wm θ * ρ_pre θ * (Wm θ)ᴴ
  have hfactor_eq : ∀ θ,
      layerRot (N := N) A (rotAngles (Function.update θ p₀ (θ p₀ + Real.pi / 4)) ℓ₀ j₀) *
        ρ_pre θ *
        (layerRot (N := N) A (rotAngles (Function.update θ p₀ (θ p₀ + Real.pi / 4)) ℓ₀ j₀))ᴴ -
      layerRot (N := N) A (rotAngles (Function.update θ p₀ (θ p₀ - Real.pi / 4)) ℓ₀ j₀) *
        ρ_pre θ *
        (layerRot (N := N) A (rotAngles (Function.update θ p₀ (θ p₀ - Real.pi / 4)) ℓ₀ j₀))ᴴ =
      subLayerRot (N := N) A s (fun n ↦ θ (coord n)) * Δ_shift θ *
        (subLayerRot (N := N) A s (fun n ↦ θ (coord n)))ᴴ := by
    intro θ
    have hsub_eq : ∀ t : ℝ,
        subLayerRot (N := N) A s (rotAngles (Function.update θ p₀ t) ℓ₀ j₀) =
          subLayerRot (N := N) A s (fun n ↦ θ (coord n)) := fun t ↦ by
      refine subLayerRot_congr A s fun m hm ↦ ?_
      rw [rotAngles_update_inl_same, Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      exact rotAngles_apply θ ℓ₀ j₀ m
    have hL_p : layerRot (N := N) A
        (rotAngles (Function.update θ p₀ (θ p₀ + Real.pi / 4)) ℓ₀ j₀) =
        subLayerRot (N := N) A s (fun n ↦ θ (coord n)) * Wp θ := by
      rw [layerRot_factor_right hSN hA_sq n₀, hsub_eq, rotAngles_update_inl_same,
        Function.update_self]
    have hL_m : layerRot (N := N) A
        (rotAngles (Function.update θ p₀ (θ p₀ - Real.pi / 4)) ℓ₀ j₀) =
        subLayerRot (N := N) A s (fun n ↦ θ (coord n)) * Wm θ := by
      rw [layerRot_factor_right hSN hA_sq n₀, hsub_eq, rotAngles_update_inl_same,
        Function.update_self]
    rw [hL_p, hL_m]
    simp only [Δ_shift, Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hrew : ∀ θ,
      (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (layerRot (N := N) A
            (rotAngles (Function.update θ p₀ (θ p₀ + Real.pi / 4)) ℓ₀ j₀) *
          ρ_pre θ *
          (layerRot (N := N) A
            (rotAngles (Function.update θ p₀ (θ p₀ + Real.pi / 4)) ℓ₀ j₀))ᴴ -
         layerRot (N := N) A
            (rotAngles (Function.update θ p₀ (θ p₀ - Real.pi / 4)) ℓ₀ j₀) *
          ρ_pre θ *
          (layerRot (N := N) A
            (rotAngles (Function.update θ p₀ (θ p₀ - Real.pi / 4)) ℓ₀ j₀))ᴴ))).re ^ 2 =
      (Matrix.trace (pauliTensor (zLocalIdx N S) *
        subLayerRot (N := N) A s (fun n ↦ θ (coord n)) * Δ_shift θ *
        (subLayerRot (N := N) A s (fun n ↦ θ (coord n)))ᴴ)).re ^ 2 := by
    intro θ
    rw [hfactor_eq θ]
    simp only [Matrix.mul_assoc]
  dsimp only [p₀] at hrew
  simp_rw [hrew]
  have hΔ_herm : ∀ θ, (Δ_shift θ).IsHermitian := fun θ ↦
    (isHermitian_mul_mul_conjTranspose (hρ_herm θ) _).sub
      (isHermitian_mul_mul_conjTranspose (hρ_herm θ) _)
  have hWp_meas : ∀ y x, Measurable (fun θ ↦ Wp θ y x) := fun y x ↦
    (contDiff_rotGate_entry hG_sq y x).continuous.measurable.comp
      ((measurable_id.add_const (Real.pi / 4)).comp (measurable_pi_apply p₀))
  have hWm_meas : ∀ y x, Measurable (fun θ ↦ Wm θ y x) := fun y x ↦
    (contDiff_rotGate_entry hG_sq y x).continuous.measurable.comp
      ((measurable_id.sub_const (Real.pi / 4)).comp (measurable_pi_apply p₀))
  have hΔ_meas : ∀ y x, Measurable (fun θ ↦ Δ_shift θ y x) := fun y x ↦
    (measurable_matrix_conj_entry (U := Wp) (Δ := ρ_pre) hWp_meas hρ_meas y x).sub
      (measurable_matrix_conj_entry (U := Wm) (Δ := ρ_pre) hWm_meas hρ_meas y x)
  let K : ℝ := (Fintype.card (Fin N → Bool) : ℝ) ^ 2
  have hΔ_bd : ∀ θ y x, ‖Δ_shift θ y x‖ ≤ 2 * (K * M) := fun θ y x ↦
    norm_conj_sub_entry_le (rotGate_mem_unitaryGroup hG_herm hG_sq _)
      (rotGate_mem_unitaryGroup hG_herm hG_sq _) hM (hρ_bd θ) y x
  have hΔ_indep : ∀ n ∈ s, ∀ θ t, Δ_shift (Function.update θ (coord n) t) = Δ_shift θ := by
    intro n hn θ t
    have hne : p₀ ≠ coord n := by
      intro heq
      apply Finset.ne_of_mem_erase hn
      injection heq with h'
      exact (Prod.mk.inj (Prod.mk.inj h').2).1.symm
    have hp : Function.update θ (coord n) t p₀ = θ p₀ := Function.update_of_ne hne _ _
    dsimp only [Δ_shift, Wp, Wm]
    have hc : coord n = Sum.inl (ℓ₀, n, j₀) := rfl
    rw [hp, hc, hρ_indep n θ t]
  have hvalid : ∀ n ∈ s, ValidPauliStep A id (zLocalIdx N S ⟨n.1, by omega⟩) := by
    intro n _
    have hz : zLocalIdx N S ⟨n.1, by omega⟩ = 3 := by simp [zLocalIdx_apply, n.2]
    rw [hz]
    exact validPauliStep_id_of_anticomm hA_anti
  have hsub_ge := expectation_subLayerRot_sq_ge hSN hA_herm hA_sq id coord s
    (zLocalIdx N S) hvalid hΔ_herm hΔ_meas (by positivity) hΔ_bd hΔ_indep
  rw [updatePauliIdx_id] at hsub_ge
  have hanti_G : pauliTensor (zLocalIdx N S) * G = -(G * pauliTensor (zLocalIdx N S)) := by
    refine pauliTensor_mul_singleQubitOp_of_anticomm (zLocalIdx N S) q₀ ?_
    have hz : zLocalIdx N S q₀ = 3 := by simp [zLocalIdx_apply, q₀, n₀.2]
    rw [hz]
    exact hA_anti
  have hshift_ge :
      2 * ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ_pre θ)).re ^ 2
          ∂uniformAnglePi (ParamIdx L S extraDim) ≤
        ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * Δ_shift θ)).re ^ 2
          ∂uniformAnglePi (ParamIdx L S extraDim) := by
    rw [← integral_const_mul]
    have hg_int : Integrable
        (fun θ ↦ (Matrix.trace (pauliTensor (zLocalIdx N S) * Δ_shift θ)).re ^ 2)
        (uniformAnglePi (ParamIdx L S extraDim)) :=
      integrable_trace_sq_of_bounded (pauliTensor (zLocalIdx N S)) hΔ_meas hΔ_bd
    have hh_int : Integrable
        (fun θ ↦ 2 * (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ_pre θ)).re ^ 2)
        (uniformAnglePi (ParamIdx L S extraDim)) :=
      (integrable_trace_sq_of_bounded (pauliTensor (zLocalIdx N S)) hρ_meas hρ_bd).const_mul 2
    refine integral_uniformAnglePi_ge_of_coord_integral_ge p₀ hg_int hh_int
      (fun θ t ↦ by rw [hρ_indep n₀ θ t]) fun θ ↦ ?_
    have hfun : (fun t : ℝ ↦
        (Matrix.trace (pauliTensor (zLocalIdx N S) *
          Δ_shift (Function.update θ p₀ t))).re ^ 2) =
        fun t ↦
          ((Matrix.trace (pauliTensor (zLocalIdx N S) * rotGate G (t + Real.pi / 4) *
              ρ_pre θ * (rotGate G (t + Real.pi / 4))ᴴ)).re -
           (Matrix.trace (pauliTensor (zLocalIdx N S) * rotGate G (t - Real.pi / 4) *
              ρ_pre θ * (rotGate G (t - Real.pi / 4))ᴴ)).re) ^ 2 := by
      ext t
      dsimp only [Δ_shift, Wp, Wm, p₀]
      rw [Function.update_self, hρ_indep n₀ θ t]
      simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_assoc]
    rw [hfun]
    exact expectation_trace_shift_sub_sq_ge_of_anticommute hG_herm hG_sq
      (pauliTensor_isHermitian _) (hρ_herm θ) hanti_G
  have hcard : s.card = S - 1 := by
    simp [s, Finset.card_erase_of_mem (Finset.mem_univ n₀)]
  rw [hcard] at hsub_ge
  have hconst : 4 * (1 / 2 : ℝ) ^ S = (1 / 2 : ℝ) ^ (S - 1) * 2 := by
    have hn₀_lt : n₀.1 < S := n₀.2
    have hS : S = (S - 1) + 1 := by omega
    conv_lhs => rw [hS, pow_succ]
    ring
  rw [hconst, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hshift_ge (by positivity)).trans hsub_ge

/-- Single shifted block collapse (`main.tex:760-770`): for any block `ℓ₀`, qubit `n₀ < S`, and
sublayer `j₀ : Fin 3`, integrating block `ℓ₀` over the shifted state difference against `σ_{3|i}`
collapses the difference back to the unshifted `ℓ₀`-block prefix with factor `4 / 8^S`. -/
private theorem expectation_shifted_block_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian)
    (ℓ₀ : Fin L) (n₀ : Fin S) (j₀ : Fin 3) :
    4 * (1 / (8 : ℝ) ^ S) *
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (prefixUnitary C hSN ℓ₀.1 θ * ρ * (prefixUnitary C hSN ℓ₀.1 θ)ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (prefixUnitary C hSN (ℓ₀.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) * ρ *
          (prefixUnitary C hSN (ℓ₀.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)))ᴴ -
         prefixUnitary C hSN (ℓ₀.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) * ρ *
          (prefixUnitary C hSN (ℓ₀.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  let p₀ : ParamIdx L S extraDim := Sum.inl (ℓ₀, n₀, j₀)
  let θp : (ParamIdx L S extraDim → ℝ) → (ParamIdx L S extraDim → ℝ) :=
    fun θ ↦ Function.update θ p₀ (θ p₀ + Real.pi / 4)
  let θm : (ParamIdx L S extraDim → ℝ) → (ParamIdx L S extraDim → ℝ) :=
    fun θ ↦ Function.update θ p₀ (θ p₀ - Real.pi / 4)
  have hθp_meas : Measurable θp := measurable_update_add_const p₀ (Real.pi / 4)
  have hθm_meas : Measurable θm := measurable_update_sub_const p₀ (Real.pi / 4)
  let K : ℝ := (Fintype.card (Fin N → Bool) : ℝ) ^ 2
  let Cρ : ℝ := ∑ a : Fin N → Bool, ∑ b : Fin N → Bool, ‖ρ a b‖
  have hCρ : 0 ≤ Cρ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hρ_bd : ∀ a b, ‖ρ a b‖ ≤ Cρ := norm_entry_le_sum_norm ρ
  let ρ_base : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    fun θ ↦ prefixUnitary C hSN ℓ₀.1 θ * ρ * (prefixUnitary C hSN ℓ₀.1 θ)ᴴ
  have hbase_herm : ∀ θ, (ρ_base θ).IsHermitian := fun θ ↦
    isHermitian_mul_mul_conjTranspose hρ _
  have hbase_meas : ∀ y x, Measurable (fun θ ↦ ρ_base θ y x) :=
    measurable_matrix_conj_entry (U := fun θ ↦ prefixUnitary C hSN ℓ₀.1 θ) (Δ := fun _ ↦ ρ)
      (measurable_prefixUnitary_entry C hSN hW ℓ₀.1) (fun _ _ ↦ measurable_const)
  have hbase_bd : ∀ θ y x, ‖ρ_base θ y x‖ ≤ K * Cρ := fun θ y x ↦
    norm_conj_entry_le (prefixUnitary_mem_unitaryGroup C hSN ℓ₀.1 θ) hCρ hρ_bd y x
  have hbase_indep : ∀ (n : Fin S) (j : Fin 3) θ t,
      ρ_base (Function.update θ (Sum.inl (ℓ₀, n, j)) t) = ρ_base θ := fun n j θ t ↦ by
    simp only [ρ_base, prefixUnitary_update_of_ge C hSN le_rfl n j θ t]
  let CZ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := czLayer (C.czPairs ℓ₀)
  let ρ_cz : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    fun θ ↦ CZ * ρ_base θ * CZᴴ
  have hcz_herm : ∀ θ, (ρ_cz θ).IsHermitian := fun θ ↦
    isHermitian_mul_mul_conjTranspose (hbase_herm θ) _
  have hcz_meas : ∀ y x, Measurable (fun θ ↦ ρ_cz θ y x) :=
    measurable_matrix_conj_entry (U := fun _ ↦ CZ) (Δ := ρ_base)
      (fun _ _ ↦ measurable_const) hbase_meas
  have hcz_bd : ∀ θ y x, ‖ρ_cz θ y x‖ ≤ K * (K * Cρ) := fun θ y x ↦
    norm_conj_entry_le (czLayer (C.czPairs ℓ₀)).2 (by positivity) (hbase_bd θ) y x
  have hcz_indep : ∀ (n : Fin S) (j : Fin 3) θ t,
      ρ_cz (Function.update θ (Sum.inl (ℓ₀, n, j)) t) = ρ_cz θ := fun n j θ t ↦ by
    simp only [ρ_cz, hbase_indep n j θ t]
  have hcz_tr : ∀ θ,
      Matrix.trace (pauliTensor (zLocalIdx N S) * ρ_cz θ) =
      Matrix.trace (pauliTensor (zLocalIdx N S) * ρ_base θ) :=
    fun θ ↦ trace_czLayer_cancel' (C.czPairs ℓ₀) (ρ_base θ)
  have hrot_meas : ∀ j : Fin 3, Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦
      rotAngles θ ℓ₀ j) := fun j ↦
    measurable_pi_iff.mpr fun n ↦ by
      simp_rw [rotAngles_apply]
      exact measurable_pi_apply (Sum.inl (ℓ₀, n, j))
  have hx_meas : ∀ j : Fin 3, ∀ y x, Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦
      layerX (N := N) (rotAngles θ ℓ₀ j) y x) := fun j y x ↦
    (contDiff_layerX_entry y x).continuous.measurable.comp (hrot_meas j)
  have hy_meas : ∀ j : Fin 3, ∀ y x, Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦
      layerY (N := N) (rotAngles θ ℓ₀ j) y x) := fun j y x ↦
    (contDiff_layerY_entry y x).continuous.measurable.comp (hrot_meas j)
  have hX_anti : pauliMatrix 3 * Cslib.Quantum.pauliX =
      -(Cslib.Quantum.pauliX * pauliMatrix 3) := by
    rw [pauliMatrix_three]; exact Cslib.Quantum.pauliZ_mul_pauliX
  have hY_anti : pauliMatrix 3 * Cslib.Quantum.pauliY =
      -(Cslib.Quantum.pauliY * pauliMatrix 3) := by
    rw [pauliMatrix_three]; exact Cslib.Quantum.pauliZ_mul_pauliY
  have htail_cancel : ∀ θ,
      Matrix.trace (pauliTensor (zLocalIdx N S) *
        (prefixUnitary C hSN (ℓ₀.1 + 1) (θp θ) * ρ * (prefixUnitary C hSN (ℓ₀.1 + 1) (θp θ))ᴴ -
         prefixUnitary C hSN (ℓ₀.1 + 1) (θm θ) * ρ * (prefixUnitary C hSN (ℓ₀.1 + 1) (θm θ))ᴴ)) =
      Matrix.trace (pauliTensor (zLocalIdx N S) *
        (layerX (N := N) (rotAngles (θp θ) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (θp θ) ℓ₀ 2))ᴴ -
         layerX (N := N) (rotAngles (θm θ) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (θm θ) ℓ₀ 2))ᴴ)) := by
    intro θ
    have hsplit : ∀ t : ℝ,
        prefixUnitary C hSN (ℓ₀.1 + 1) (Function.update θ p₀ t) * ρ *
          (prefixUnitary C hSN (ℓ₀.1 + 1) (Function.update θ p₀ t))ᴴ =
        (tailBlock hSN (C.tailUnitary ℓ₀ (tailAngles θ ℓ₀)) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        (layerX (N := N) (rotAngles (Function.update θ p₀ t) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (Function.update θ p₀ t) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (Function.update θ p₀ t) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (Function.update θ p₀ t) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (Function.update θ p₀ t) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (Function.update θ p₀ t) ℓ₀ 2))ᴴ) *
        (tailBlock hSN (C.tailUnitary ℓ₀ (tailAngles θ ℓ₀)) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ := fun t ↦ by
      rw [prefixUnitary_succ_of_lt C hSN ℓ₀.2, prefixUnitary_update_of_ge C hSN le_rfl,
        blockUnitary_eq_five_layers, tailAngles_update_inl]
      simp only [ρ_cz, ρ_base, CZ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hsplit (θ p₀ + Real.pi / 4), hsplit (θ p₀ - Real.pi / 4), ← Matrix.sub_mul,
      ← Matrix.mul_sub, trace_tailBlock_cancel' hSN (isSLocalPauliIdx_zLocalIdx N S)]
  have hcomb : 4 * (1 / (8 : ℝ) ^ S) =
      (1 / 2 : ℝ) ^ S * ((1 / 2 : ℝ) ^ S * (4 * (1 / 2 : ℝ) ^ S)) := by
    have h8 : (1 / (8 : ℝ) ^ S) = (1 / 2 : ℝ) ^ S * ((1 / 2 : ℝ) ^ S * (1 / 2 : ℝ) ^ S) := by
      rw [← mul_pow, ← mul_pow, ← _root_.one_div_pow]
      norm_num
    rw [h8]; ring
  have hcomb_mid : 4 * (1 / (8 : ℝ) ^ S) =
      (1 / 2 : ℝ) ^ S * ((4 * (1 / 2 : ℝ) ^ S) * (1 / 2 : ℝ) ^ S) := by
    rw [hcomb]; ring
  have hcomb_top : 4 * (1 / (8 : ℝ) ^ S) =
      (4 * (1 / 2 : ℝ) ^ S) * ((1 / 2 : ℝ) ^ S * (1 / 2 : ℝ) ^ S) := by
    rw [hcomb]; ring
  dsimp only [θp, θm, p₀] at htail_cancel
  simp_rw [htail_cancel]
  have hj₀ : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by fin_cases j₀ <;> simp
  rcases hj₀ with hj₀ | hj₀ | hj₀
  · -- Case `j₀ = 0`: shifted `V_X^{(1)}`, unshifted `V_Y^{(2)}` and `V_X^{(3)}`
    subst hj₀
    have hne2 : (2 : Fin 3) ≠ 0 := by decide
    have hne1 : (1 : Fin 3) ≠ 0 := by decide
    have hθ_rew : ∀ θ,
        layerX (N := N) (rotAngles (θp θ) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (θp θ) ℓ₀ 2))ᴴ -
        layerX (N := N) (rotAngles (θm θ) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (θm θ) ℓ₀ 2))ᴴ =
        layerX (N := N) (rotAngles θ ℓ₀ 2) *
          (layerY (N := N) (rotAngles θ ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0))ᴴ -
             layerX (N := N) (rotAngles (θm θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles θ ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles θ ℓ₀ 2))ᴴ := fun θ ↦ by
      dsimp only [θp, θm, p₀]
      rw [rotAngles_update_inl_ne_sublayer _ _ _ hne2,
        rotAngles_update_inl_ne_sublayer _ _ _ hne1,
        rotAngles_update_inl_ne_sublayer _ _ _ hne2,
        rotAngles_update_inl_ne_sublayer _ _ _ hne1]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    dsimp only [θp, θm, p₀] at hθ_rew
    simp_rw [hθ_rew]
    let Δx : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun θ ↦
      layerX (N := N) (rotAngles (θp θ) ℓ₀ 0) * ρ_cz θ *
        (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0))ᴴ -
      layerX (N := N) (rotAngles (θm θ) ℓ₀ 0) * ρ_cz θ *
        (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0))ᴴ
    have hΔx_herm : ∀ θ, (Δx θ).IsHermitian := fun θ ↦
      (isHermitian_mul_mul_conjTranspose (hcz_herm θ) _).sub
        (isHermitian_mul_mul_conjTranspose (hcz_herm θ) _)
    have hΔx_meas : ∀ y x, Measurable (fun θ ↦ Δx θ y x) := fun y x ↦
      (measurable_matrix_conj_entry
        (U := fun θ ↦ layerX (N := N) (rotAngles (θp θ) ℓ₀ 0)) (Δ := ρ_cz)
        (fun a b ↦ (hx_meas 0 a b).comp hθp_meas) hcz_meas y x).sub
      (measurable_matrix_conj_entry
        (U := fun θ ↦ layerX (N := N) (rotAngles (θm θ) ℓ₀ 0)) (Δ := ρ_cz)
        (fun a b ↦ (hx_meas 0 a b).comp hθm_meas) hcz_meas y x)
    have hΔx_bd : ∀ θ y x, ‖Δx θ y x‖ ≤ 2 * (K * (K * (K * Cρ))) := fun θ y x ↦
      norm_conj_sub_entry_le (layerX_mem_unitaryGroup _) (layerX_mem_unitaryGroup _)
        (by positivity) (hcz_bd θ) y x
    have hΔx_indep : ∀ (j : Fin 3), j ≠ 0 → ∀ (n : Fin S) θ t,
        Δx (Function.update θ (Sum.inl (ℓ₀, n, j)) t) = Δx θ := fun j hj n θ t ↦ by
      have hne_p : (Sum.inl (ℓ₀, n, j) : ParamIdx L S extraDim) ≠ p₀ := by
        intro h; injection h with h'; exact hj (Prod.mk.inj (Prod.mk.inj h').2).2
      have hcomm : ∀ s : ℝ,
          rotAngles (Function.update (Function.update θ (Sum.inl (ℓ₀, n, j)) t) p₀ s) ℓ₀ 0 =
            rotAngles (Function.update θ p₀ s) ℓ₀ 0 := fun s ↦ by
        rw [Function.update_comm hne_p, rotAngles_update_inl_ne_sublayer _ _ _ hj.symm]
      have hp_val : Function.update θ (Sum.inl (ℓ₀, n, j)) t p₀ = θ p₀ :=
        Function.update_of_ne hne_p.symm _ _
      dsimp only [Δx, θp, θm]
      rw [hp_val, hcomm, hcomm, hcz_indep n j θ t]
    have hΔy_meas : ∀ y x, Measurable (fun θ ↦
        (layerY (N := N) (rotAngles θ ℓ₀ 1) * Δx θ *
          (layerY (N := N) (rotAngles θ ℓ₀ 1))ᴴ) y x) :=
      measurable_matrix_conj_entry (hy_meas 1) hΔx_meas
    have hΔy_bd : ∀ θ y x,
        ‖(layerY (N := N) (rotAngles θ ℓ₀ 1) * Δx θ *
          (layerY (N := N) (rotAngles θ ℓ₀ 1))ᴴ) y x‖ ≤
          K * (2 * (K * (K * (K * Cρ)))) := fun θ y x ↦
      norm_conj_entry_le (layerY_mem_unitaryGroup _) (by positivity) (hΔx_bd θ) y x
    have h3 := expectation_layerX_zLocal_sq_ge hSN ℓ₀ 2
      (fun θ ↦ isHermitian_mul_mul_conjTranspose (hΔx_herm θ) _)
      hΔy_meas (by positivity) hΔy_bd fun n θ t ↦ by
        have hne21 : (1 : Fin 3) ≠ 2 := by decide
        rw [rotAngles_update_inl_ne_sublayer _ _ _ hne21, hΔx_indep 2 hne2 n θ t]
    have h2 := expectation_layerY_zLocal_sq_ge hSN ℓ₀ 1 hΔx_herm hΔx_meas (by positivity) hΔx_bd
      (hΔx_indep 1 hne1)
    have h1 := expectation_shifted_layerRot_sq_ge hSN pauliX_isHermitian pauliX_mul_self hX_anti
      ℓ₀ n₀ 0 hcz_herm hcz_meas (by positivity) hcz_bd (fun n θ t ↦ hcz_indep n 0 θ t)
    simp_rw [← layerX_eq_layerRot, hcz_tr] at h1
    rw [hcomb, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
      (by positivity)).trans h3
  · -- Case `j₀ = 1`: unshifted `V_X^{(1)}`, shifted `V_Y^{(2)}`, unshifted `V_X^{(3)}`
    subst hj₀
    have hne2 : (2 : Fin 3) ≠ 1 := by decide
    have hne0 : (0 : Fin 3) ≠ 1 := by decide
    let ρ_x0 : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun θ ↦
      layerX (N := N) (rotAngles θ ℓ₀ 0) * ρ_cz θ * (layerX (N := N) (rotAngles θ ℓ₀ 0))ᴴ
    have hθ_rew : ∀ θ,
        layerX (N := N) (rotAngles (θp θ) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (θp θ) ℓ₀ 2))ᴴ -
        layerX (N := N) (rotAngles (θm θ) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (θm θ) ℓ₀ 2))ᴴ =
        layerX (N := N) (rotAngles θ ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1) * ρ_x0 θ *
            (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1))ᴴ -
           layerY (N := N) (rotAngles (θm θ) ℓ₀ 1) * ρ_x0 θ *
            (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles θ ℓ₀ 2))ᴴ := fun θ ↦ by
      dsimp only [ρ_x0, θp, θm, p₀]
      rw [rotAngles_update_inl_ne_sublayer _ _ _ hne2,
        rotAngles_update_inl_ne_sublayer _ _ _ hne0,
        rotAngles_update_inl_ne_sublayer _ _ _ hne2,
        rotAngles_update_inl_ne_sublayer _ _ _ hne0]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    dsimp only [θp, θm, p₀] at hθ_rew
    simp_rw [hθ_rew]
    have hx0_herm : ∀ θ, (ρ_x0 θ).IsHermitian := fun θ ↦
      isHermitian_mul_mul_conjTranspose (hcz_herm θ) _
    have hx0_meas : ∀ y x, Measurable (fun θ ↦ ρ_x0 θ y x) :=
      measurable_matrix_conj_entry (hx_meas 0) hcz_meas
    have hx0_bd : ∀ θ y x, ‖ρ_x0 θ y x‖ ≤ K * (K * (K * Cρ)) := fun θ y x ↦
      norm_conj_entry_le (layerX_mem_unitaryGroup _) (by positivity) (hcz_bd θ) y x
    have hx0_indep : ∀ (j : Fin 3), j ≠ 0 → ∀ (n : Fin S) θ t,
        ρ_x0 (Function.update θ (Sum.inl (ℓ₀, n, j)) t) = ρ_x0 θ := fun j hj n θ t ↦ by
      simp only [ρ_x0, rotAngles_update_inl_ne_sublayer _ _ _ hj.symm, hcz_indep n j θ t]
    let Δy : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun θ ↦
      layerY (N := N) (rotAngles (θp θ) ℓ₀ 1) * ρ_x0 θ *
        (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1))ᴴ -
      layerY (N := N) (rotAngles (θm θ) ℓ₀ 1) * ρ_x0 θ *
        (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1))ᴴ
    have hΔy_herm : ∀ θ, (Δy θ).IsHermitian := fun θ ↦
      (isHermitian_mul_mul_conjTranspose (hx0_herm θ) _).sub
        (isHermitian_mul_mul_conjTranspose (hx0_herm θ) _)
    have hΔy_meas : ∀ y x, Measurable (fun θ ↦ Δy θ y x) := fun y x ↦
      (measurable_matrix_conj_entry
        (U := fun θ ↦ layerY (N := N) (rotAngles (θp θ) ℓ₀ 1)) (Δ := ρ_x0)
        (fun a b ↦ (hy_meas 1 a b).comp hθp_meas) hx0_meas y x).sub
      (measurable_matrix_conj_entry
        (U := fun θ ↦ layerY (N := N) (rotAngles (θm θ) ℓ₀ 1)) (Δ := ρ_x0)
        (fun a b ↦ (hy_meas 1 a b).comp hθm_meas) hx0_meas y x)
    have hΔy_bd : ∀ θ y x, ‖Δy θ y x‖ ≤ 2 * (K * (K * (K * (K * Cρ)))) := fun θ y x ↦
      norm_conj_sub_entry_le (layerY_mem_unitaryGroup _) (layerY_mem_unitaryGroup _)
        (by positivity) (hx0_bd θ) y x
    have hΔy_indep : ∀ (n : Fin S) θ t,
        Δy (Function.update θ (Sum.inl (ℓ₀, n, 2)) t) = Δy θ := fun n θ t ↦ by
      have hne_p : (Sum.inl (ℓ₀, n, 2) : ParamIdx L S extraDim) ≠ p₀ := by
        intro h; injection h with h'; exact hne2 (Prod.mk.inj (Prod.mk.inj h').2).2
      have hcomm : ∀ s : ℝ,
          rotAngles (Function.update (Function.update θ (Sum.inl (ℓ₀, n, 2)) t) p₀ s) ℓ₀ 1 =
            rotAngles (Function.update θ p₀ s) ℓ₀ 1 := fun s ↦ by
        rw [Function.update_comm hne_p, rotAngles_update_inl_ne_sublayer _ _ _ hne2.symm]
      have hp_val : Function.update θ (Sum.inl (ℓ₀, n, 2)) t p₀ = θ p₀ :=
        Function.update_of_ne hne_p.symm _ _
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      dsimp only [Δy, θp, θm]
      rw [hp_val, hcomm, hcomm, hx0_indep 2 h20 n θ t]
    have h3 := expectation_layerX_zLocal_sq_ge hSN ℓ₀ 2 hΔy_herm hΔy_meas (by positivity)
      hΔy_bd hΔy_indep
    have h2 := expectation_shifted_layerRot_sq_ge hSN pauliY_isHermitian pauliY_mul_self hY_anti
      ℓ₀ n₀ 1 hx0_herm hx0_meas (by positivity) hx0_bd (hx0_indep 1 hne0.symm)
    simp_rw [← layerY_eq_layerRot] at h2
    have h1 := expectation_layerX_zLocal_sq_ge hSN ℓ₀ 0 hcz_herm hcz_meas (by positivity)
      hcz_bd (fun n θ t ↦ hcz_indep n 0 θ t)
    simp_rw [hcz_tr] at h1
    rw [hcomb_mid, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
      (by positivity)).trans h3
  · -- Case `j₀ = 2`: unshifted `V_X^{(1)}` and `V_Y^{(2)}`, shifted `V_X^{(3)}`
    subst hj₀
    have hne1 : (1 : Fin 3) ≠ 2 := by decide
    have hne0 : (0 : Fin 3) ≠ 2 := by decide
    let ρ_x0 : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun θ ↦
      layerX (N := N) (rotAngles θ ℓ₀ 0) * ρ_cz θ * (layerX (N := N) (rotAngles θ ℓ₀ 0))ᴴ
    let ρ_y1 : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun θ ↦
      layerY (N := N) (rotAngles θ ℓ₀ 1) * ρ_x0 θ * (layerY (N := N) (rotAngles θ ℓ₀ 1))ᴴ
    have hθ_rew : ∀ θ,
        layerX (N := N) (rotAngles (θp θ) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θp θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (θp θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (θp θ) ℓ₀ 2))ᴴ -
        layerX (N := N) (rotAngles (θm θ) ℓ₀ 2) *
          (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1) *
            (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0) * ρ_cz θ *
              (layerX (N := N) (rotAngles (θm θ) ℓ₀ 0))ᴴ) *
            (layerY (N := N) (rotAngles (θm θ) ℓ₀ 1))ᴴ) *
          (layerX (N := N) (rotAngles (θm θ) ℓ₀ 2))ᴴ =
        layerX (N := N) (rotAngles (θp θ) ℓ₀ 2) * ρ_y1 θ *
          (layerX (N := N) (rotAngles (θp θ) ℓ₀ 2))ᴴ -
        layerX (N := N) (rotAngles (θm θ) ℓ₀ 2) * ρ_y1 θ *
          (layerX (N := N) (rotAngles (θm θ) ℓ₀ 2))ᴴ := fun θ ↦ by
      dsimp only [ρ_y1, ρ_x0, θp, θm, p₀]
      rw [rotAngles_update_inl_ne_sublayer _ _ _ hne1,
        rotAngles_update_inl_ne_sublayer _ _ _ hne0,
        rotAngles_update_inl_ne_sublayer _ _ _ hne1,
        rotAngles_update_inl_ne_sublayer _ _ _ hne0]
    dsimp only [θp, θm, p₀] at hθ_rew
    simp_rw [hθ_rew]
    have hx0_herm : ∀ θ, (ρ_x0 θ).IsHermitian := fun θ ↦
      isHermitian_mul_mul_conjTranspose (hcz_herm θ) _
    have hx0_meas : ∀ y x, Measurable (fun θ ↦ ρ_x0 θ y x) :=
      measurable_matrix_conj_entry (hx_meas 0) hcz_meas
    have hx0_bd : ∀ θ y x, ‖ρ_x0 θ y x‖ ≤ K * (K * (K * Cρ)) := fun θ y x ↦
      norm_conj_entry_le (layerX_mem_unitaryGroup _) (by positivity) (hcz_bd θ) y x
    have hy1_herm : ∀ θ, (ρ_y1 θ).IsHermitian := fun θ ↦
      isHermitian_mul_mul_conjTranspose (hx0_herm θ) _
    have hy1_meas : ∀ y x, Measurable (fun θ ↦ ρ_y1 θ y x) :=
      measurable_matrix_conj_entry (hy_meas 1) hx0_meas
    have hy1_bd : ∀ θ y x, ‖ρ_y1 θ y x‖ ≤ K * (K * (K * (K * Cρ))) := fun θ y x ↦
      norm_conj_entry_le (layerY_mem_unitaryGroup _) (by positivity) (hx0_bd θ) y x
    have hy1_indep : ∀ (n : Fin S) θ t,
        ρ_y1 (Function.update θ (Sum.inl (ℓ₀, n, 2)) t) = ρ_y1 θ := fun n θ t ↦ by
      simp only [ρ_y1, ρ_x0, rotAngles_update_inl_ne_sublayer _ _ _ hne1,
        rotAngles_update_inl_ne_sublayer _ _ _ hne0, hcz_indep n 2 θ t]
    have h3 := expectation_shifted_layerRot_sq_ge hSN pauliX_isHermitian pauliX_mul_self hX_anti
      ℓ₀ n₀ 2 hy1_herm hy1_meas (by positivity) hy1_bd hy1_indep
    simp_rw [← layerX_eq_layerRot] at h3
    have h2 := expectation_layerY_zLocal_sq_ge hSN ℓ₀ 1 hx0_herm hx0_meas (by positivity) hx0_bd
      fun n θ t ↦ by
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        simp only [ρ_x0, rotAngles_update_inl_ne_sublayer _ _ _ h01, hcz_indep n 1 θ t]
    have h1 := expectation_layerX_zLocal_sq_ge hSN ℓ₀ 0 hcz_herm hcz_meas (by positivity)
      hcz_bd (fun n θ t ↦ hcz_indep n 0 θ t)
    simp_rw [hcz_tr] at h1
    have htop_lhs :
        4 * (1 / (8 : ℝ) ^ S) *
          ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ_base θ)).re ^ 2
            ∂uniformAnglePi (ParamIdx L S extraDim) =
        (4 * (1 / 2 : ℝ) ^ S) * ((1 / 2 : ℝ) ^ S * ((1 / 2 : ℝ) ^ S *
          ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ_base θ)).re ^ 2
            ∂uniformAnglePi (ParamIdx L S extraDim))) := by
      rw [hcomb_top]; ring
    rw [htop_lhs]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
      (by positivity)).trans h3

/-- Single outer-block peeling step for shifted prefix differences (`m.1 > ℓ₀.1`). -/
private theorem expectation_prefixDiff_step_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx)
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian)
    (ℓ₀ : Fin L) (n₀ : Fin S) (j₀ : Fin 3) (m : Fin L) (hm : ℓ₀.1 < m.1) :
    (1 / (8 : ℝ) ^ S) *
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (prefixUnitary C hSN m.1
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) * ρ *
          (prefixUnitary C hSN m.1
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)))ᴴ -
         prefixUnitary C hSN m.1
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) * ρ *
          (prefixUnitary C hSN m.1
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor idx *
        (prefixUnitary C hSN (m.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) * ρ *
          (prefixUnitary C hSN (m.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)))ᴴ -
         prefixUnitary C hSN (m.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) * ρ *
          (prefixUnitary C hSN (m.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  let p₀ : ParamIdx L S extraDim := Sum.inl (ℓ₀, n₀, j₀)
  let θp : (ParamIdx L S extraDim → ℝ) → (ParamIdx L S extraDim → ℝ) :=
    fun θ ↦ Function.update θ p₀ (θ p₀ + Real.pi / 4)
  let θm : (ParamIdx L S extraDim → ℝ) → (ParamIdx L S extraDim → ℝ) :=
    fun θ ↦ Function.update θ p₀ (θ p₀ - Real.pi / 4)
  let Δ_m : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun θ ↦
    prefixUnitary C hSN m.1 (θp θ) * ρ * (prefixUnitary C hSN m.1 (θp θ))ᴴ -
    prefixUnitary C hSN m.1 (θm θ) * ρ * (prefixUnitary C hSN m.1 (θm θ))ᴴ
  have hne_blk : m ≠ ℓ₀ := fun h ↦ by
    have hv : m.1 = ℓ₀.1 := congrArg Fin.val h
    omega
  have hstep_eq : ∀ θ,
      prefixUnitary C hSN (m.1 + 1) (θp θ) * ρ * (prefixUnitary C hSN (m.1 + 1) (θp θ))ᴴ -
      prefixUnitary C hSN (m.1 + 1) (θm θ) * ρ * (prefixUnitary C hSN (m.1 + 1) (θm θ))ᴴ =
      blockUnitary C hSN m θ * Δ_m θ * (blockUnitary C hSN m θ)ᴴ := fun θ ↦ by
    rw [prefixUnitary_succ_of_lt C hSN m.2, prefixUnitary_succ_of_lt C hSN m.2,
      blockUnitary_update_inl_ne C hSN hne_blk, blockUnitary_update_inl_ne C hSN hne_blk]
    simp only [Δ_m, Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  dsimp only [θp, θm, p₀] at hstep_eq
  simp_rw [hstep_eq]
  let Cρ : ℝ := ∑ a : Fin N → Bool, ∑ b : Fin N → Bool, ‖ρ a b‖
  have hCρ : 0 ≤ Cρ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hΔ_meas : ∀ y x, Measurable (fun θ ↦ Δ_m θ y x) := fun y x ↦
    (measurable_matrix_conj_entry
      (U := fun θ ↦ prefixUnitary C hSN m.1 (θp θ)) (Δ := fun _ ↦ ρ)
      (fun a b ↦ (measurable_prefixUnitary_entry C hSN hW m.1 a b).comp
        (measurable_update_add_const p₀ (Real.pi / 4)))
      (fun _ _ ↦ measurable_const) y x).sub
    (measurable_matrix_conj_entry
      (U := fun θ ↦ prefixUnitary C hSN m.1 (θm θ)) (Δ := fun _ ↦ ρ)
      (fun a b ↦ (measurable_prefixUnitary_entry C hSN hW m.1 a b).comp
        (measurable_update_sub_const p₀ (Real.pi / 4)))
      (fun _ _ ↦ measurable_const) y x)
  have hΔ_bd : ∀ θ y x, ‖Δ_m θ y x‖ ≤ 2 * ((Fintype.card (Fin N → Bool) : ℝ) ^ 2 * Cρ) :=
    fun θ y x ↦ norm_conj_sub_entry_le (prefixUnitary_mem_unitaryGroup C hSN m.1 _)
      (prefixUnitary_mem_unitaryGroup C hSN m.1 _) hCρ (norm_entry_le_sum_norm ρ) y x
  have hΔ_indep : ∀ (n : Fin S) (j : Fin 3) θ t,
      Δ_m (Function.update θ (Sum.inl (m, n, j)) t) = Δ_m θ := fun n j θ t ↦ by
    have hne_p : (Sum.inl (m, n, j) : ParamIdx L S extraDim) ≠ p₀ := fun h ↦ by
      injection h with h'; exact hne_blk (Prod.mk.inj h').1
    have hp_val : Function.update θ (Sum.inl (m, n, j)) t p₀ = θ p₀ :=
      Function.update_of_ne hne_p.symm _ _
    have hpref_eq : ∀ s : ℝ,
        prefixUnitary C hSN m.1
          (Function.update (Function.update θ (Sum.inl (m, n, j)) t) p₀ s) =
          prefixUnitary C hSN m.1 (Function.update θ p₀ s) := fun s ↦ by
      rw [Function.update_comm hne_p]
      exact prefixUnitary_update_of_ge C hSN le_rfl n j _ t
    dsimp only [Δ_m, θp, θm]
    rw [hp_val, hpref_eq, hpref_eq]
  exact expectation_block_sq_ge C hSN hidx m
    (fun θ ↦ (isHermitian_mul_mul_conjTranspose hρ _).sub
      (isHermitian_mul_mul_conjTranspose hρ _))
    hΔ_meas (by positivity) hΔ_bd hΔ_indep

/-- Inductive outer-block peeling for shifted state differences (`main.tex:756-759`). -/
private theorem expectation_outer_diff_blocks_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian)
    (ℓ₀ : Fin L) (n₀ : Fin S) (j₀ : Fin 3)
    {d : ℕ} (hd : ℓ₀.1 + 1 + d ≤ L) :
    (1 / (8 : ℝ) ^ (d * S)) *
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (prefixUnitary C hSN (ℓ₀.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) * ρ *
          (prefixUnitary C hSN (ℓ₀.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)))ᴴ -
         prefixUnitary C hSN (ℓ₀.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) * ρ *
          (prefixUnitary C hSN (ℓ₀.1 + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (prefixUnitary C hSN (ℓ₀.1 + 1 + d)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) * ρ *
          (prefixUnitary C hSN (ℓ₀.1 + 1 + d)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)))ᴴ -
         prefixUnitary C hSN (ℓ₀.1 + 1 + d)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) * ρ *
          (prefixUnitary C hSN (ℓ₀.1 + 1 + d)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hblk := expectation_prefixDiff_step_sq_ge C hSN hW (isSLocalPauliIdx_zLocalIdx N S) hρ
      ℓ₀ n₀ j₀ ⟨ℓ₀.1 + 1 + d, by omega⟩ (by dsimp; omega)
    have hpow : (1 / (8 : ℝ) ^ ((d + 1) * S)) = (1 / (8 : ℝ) ^ S) * (1 / (8 : ℝ) ^ (d * S)) := by
      rw [add_mul, one_mul, pow_add]
      ring
    rw [show ℓ₀.1 + 1 + (d + 1) = (ℓ₀.1 + 1 + d) + 1 by omega, hpow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans hblk

/-- **Partial-derivative squared expectation lower bound** (`main.tex:690`, Eq.
`tqnn_appendix_lemma_partial_derivative_equation`): for every block `ℓ₀` with `ℓ₀.1 + 1 < L`,
qubit `n₀ < S`, and sublayer `j₀ : Fin 3`,
`4 (Re Tr[σ_{3|i} ρ])² / 8^{L S} ≤ 𝔼_θ [(∂f / ∂θ_{ℓ₀, n₀}^{(j₀)})²]`. -/
theorem partial_derivative_sq_lower_bound {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx)
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian)
    (ℓ₀ : Fin L) (hℓ₀ : ℓ₀.1 + 1 < L) (n₀ : Fin S) (j₀ : Fin 3) :
    4 * (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S) ≤
      ∫ θ, (deriv (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ (Sum.inl (ℓ₀, n₀, j₀)) t))
          (θ (Sum.inl (ℓ₀, n₀, j₀)))) ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  have hL_eq : L = (L - 1) + 1 := by omega
  have hderiv_rew : ∀ θ,
      (deriv (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ (Sum.inl (ℓ₀, n₀, j₀)) t))
        (θ (Sum.inl (ℓ₀, n₀, j₀)))) ^ 2 =
      (Matrix.trace (pauliTensor idx *
        (prefixUnitary C hSN ((L - 1) + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) * ρ *
          (prefixUnitary C hSN ((L - 1) + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)))ᴴ -
         prefixUnitary C hSN ((L - 1) + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)) * ρ *
          (prefixUnitary C hSN ((L - 1) + 1)
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
              (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4)))ᴴ))).re ^ 2 := fun θ ↦ by
    rw [deriv_cost_inl C hSN idx ρ ℓ₀ n₀ j₀ θ, cost_eq_trace, cost_eq_trace,
      circuitUnitary_eq_prefixUnitary, circuitUnitary_eq_prefixUnitary,
      congrArg (fun k ↦ prefixUnitary C hSN k _) hL_eq,
      congrArg (fun k ↦ prefixUnitary C hSN k _) hL_eq]
    congr 1
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_assoc]
  simp_rw [hderiv_rew]
  have htop := expectation_prefixDiff_step_sq_ge C hSN hW hidx hρ ℓ₀ n₀ j₀
    ⟨L - 1, by omega⟩ (by dsimp; omega)
  let d : ℕ := (L - 1) - (ℓ₀.1 + 1)
  have hd_eq : ℓ₀.1 + 1 + d = L - 1 := by omega
  have houter := expectation_outer_diff_blocks_sq_ge C hSN hW hρ ℓ₀ n₀ j₀ (d := d) (by omega)
  rw [hd_eq] at houter
  have hshift := expectation_shifted_block_sq_ge C hSN hW hρ ℓ₀ n₀ j₀
  have hpref := expectation_prefix_zLocal_sq_ge C hSN hW hρ (k := ℓ₀.1) (by omega)
  have hpow :
      4 * (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S) =
      (1 / (8 : ℝ) ^ S) * ((1 / (8 : ℝ) ^ (d * S)) *
        (4 * (1 / (8 : ℝ) ^ S) *
          ((Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (ℓ₀.1 * S)))) := by
    have hLsum : L * S = S + (d * S + (S + ℓ₀.1 * S)) := by
      have : L = 1 + (d + (1 + ℓ₀.1)) := by omega
      calc
        L * S = (1 + (d + (1 + ℓ₀.1))) * S := by rw [← this]
        _ = S + (d * S + (S + ℓ₀.1 * S)) := by ring
    rw [hLsum, pow_add, pow_add, pow_add]
    ring
  rw [hpow]
  have hstep1 := (mul_le_mul_of_nonneg_left hpref (by positivity)).trans hshift
  have hstep2 := (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans houter
  exact (mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans htop

/-! ### Theorem 2 (`tqnn_appendix_theorem`, `main.tex:219-225`) -/

/-- **Theorem 2** (`tqnn_appendix_theorem`, `main.tex:219-225`, Eq. `tqnn_appendix_theorem_eq`)
for any Hermitian input matrix `ρ`:
`12 (L - 1) S (Re Tr[σ_{3|i} ρ])² / 8^{L S} ≤ 𝔼_θ [‖∇_θ f(θ)‖²]`. -/
theorem theorem_grad_norm_sq_lower_bound_of_isHermitian {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, ContDiff ℝ (1 : ℕ∞) (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx)
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (12 * ((L : ℝ) - 1) * (S : ℝ)) / (8 : ℝ) ^ (L * S) *
        (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 ≤
      ∫ θ, ‖gradient (costOnEuclidean C hSN idx ρ) (WithLp.toLp 2 θ)‖ ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  by_cases hL : L ≤ 1
  · have hle : (12 * ((L : ℝ) - 1) * (S : ℝ)) / (8 : ℝ) ^ (L * S) *
        (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 ≤ 0 := by
      have hL1 : (L : ℝ) - 1 ≤ 0 := by
        have : (L : ℝ) ≤ 1 := by exact_mod_cast hL
        linarith
      have hnum : 12 * ((L : ℝ) - 1) * (S : ℝ) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) S]
      have hdiv : (12 * ((L : ℝ) - 1) * (S : ℝ)) / (8 : ℝ) ^ (L * S) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg hdiv (sq_nonneg _)
    exact hle.trans (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hW_meas : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
        (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x) :=
      fun ℓ y x ↦ (hW ℓ y x).continuous.measurable
    have hcd := contDiff_costOnEuclidean C hSN hW idx ρ
    have hdiff : ∀ θ : ParamIdx L S extraDim → ℝ,
        DifferentiableAt ℝ (costOnEuclidean C hSN idx ρ) (WithLp.toLp 2 θ) := fun θ ↦
      hcd.differentiable (by decide) (WithLp.toLp 2 θ)
    have hint_grad : Integrable
        (fun θ ↦ ‖gradient (costOnEuclidean C hSN idx ρ) (WithLp.toLp 2 θ)‖ ^ 2)
        (uniformAnglePi (ParamIdx L S extraDim)) :=
      integrable_uniformAnglePi_of_continuous (continuous_norm_sq_gradient_of_contDiff hcd)
    let activeBlocks : Finset (Fin L) := Finset.univ.filter fun ℓ : Fin L ↦ ℓ.1 + 1 < L
    let activeParams : Finset (ParamIdx L S extraDim) :=
      (activeBlocks ×ˢ (Finset.univ : Finset (Fin S)) ×ˢ (Finset.univ : Finset (Fin 3))).image
        fun t ↦ Sum.inl t
    have hpt : ∀ θ : ParamIdx L S extraDim → ℝ,
        ∑ p ∈ activeParams,
          (deriv (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ p t)) (θ p)) ^ 2 ≤
        ‖gradient (costOnEuclidean C hSN idx ρ) (WithLp.toLp 2 θ)‖ ^ 2 := fun θ ↦ by
      unfold costOnEuclidean
      rw [norm_sq_gradient_eq_sum_deriv_sq (hdiff θ)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hcost_cont : Continuous (cost C hSN idx ρ) := (contDiff_cost C hSN hW idx ρ).continuous
    have hint_term : ∀ p ∈ activeParams, Integrable
        (fun θ ↦ (deriv (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ p t)) (θ p)) ^ 2)
        (uniformAnglePi (ParamIdx L S extraDim)) := by
      intro p hp
      obtain ⟨⟨ℓ₀, n₀, j₀⟩, _, rfl⟩ := Finset.mem_image.mp hp
      have hrew : (fun θ ↦
          (deriv (fun t : ℝ ↦ cost C hSN idx ρ
            (Function.update θ (Sum.inl (ℓ₀, n₀, j₀)) t))
            (θ (Sum.inl (ℓ₀, n₀, j₀)))) ^ 2) =
          fun θ ↦ (cost C hSN idx ρ
              (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
                (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4)) -
            cost C hSN idx ρ
              (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
                (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4))) ^ 2 := by
        ext θ; rw [deriv_cost_inl C hSN idx ρ ℓ₀ n₀ j₀ θ]
      rw [hrew]
      refine integrable_uniformAnglePi_of_continuous ?_
      have hc1 : Continuous (fun θ : ParamIdx L S extraDim → ℝ ↦
          cost C hSN idx ρ (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
            (θ (Sum.inl (ℓ₀, n₀, j₀)) + Real.pi / 4))) :=
        hcost_cont.comp (continuous_update_add_const (Sum.inl (ℓ₀, n₀, j₀)) (Real.pi / 4))
      have hc2 : Continuous (fun θ : ParamIdx L S extraDim → ℝ ↦
          cost C hSN idx ρ (Function.update θ (Sum.inl (ℓ₀, n₀, j₀))
            (θ (Sum.inl (ℓ₀, n₀, j₀)) - Real.pi / 4))) :=
        hcost_cont.comp (continuous_update_sub_const (Sum.inl (ℓ₀, n₀, j₀)) (Real.pi / 4))
      exact (hc1.sub hc2).pow 2
    have hint_sum : Integrable
        (fun θ ↦ ∑ p ∈ activeParams,
          (deriv (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ p t)) (θ p)) ^ 2)
        (uniformAnglePi (ParamIdx L S extraDim)) :=
      integrable_finsetSum activeParams hint_term
    have hmono := integral_mono hint_sum hint_grad hpt
    rw [integral_finsetSum activeParams hint_term] at hmono
    have hterm_ge : ∀ p ∈ activeParams,
        4 * (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S) ≤
          ∫ θ, (deriv (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ p t)) (θ p)) ^ 2
            ∂uniformAnglePi (ParamIdx L S extraDim) := by
      intro p hp
      obtain ⟨⟨ℓ₀, n₀, j₀⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
      have hℓ₀ : ℓ₀.1 + 1 < L := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      exact partial_derivative_sq_lower_bound C hSN hW_meas hidx hρ ℓ₀ hℓ₀ n₀ j₀
    have hsum_ge :
        (activeParams.card : ℝ) *
          (4 * (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S)) ≤
        ∑ p ∈ activeParams,
          ∫ θ, (deriv (fun t : ℝ ↦ cost C hSN idx ρ (Function.update θ p t)) (θ p)) ^ 2
            ∂uniformAnglePi (ParamIdx L S extraDim) := by
      calc
        (activeParams.card : ℝ) *
            (4 * (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S))
            = ∑ _p ∈ activeParams,
                (4 * (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 /
                  (8 : ℝ) ^ (L * S)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    have hcard_blocks : activeBlocks.card = L - 1 := by
      have hlast : (⟨L - 1, by omega⟩ : Fin L) ∈ (Finset.univ : Finset (Fin L)) :=
        Finset.mem_univ _
      have heq : activeBlocks = Finset.univ.erase ⟨L - 1, by omega⟩ := by
        ext ℓ
        have hℓ_lt : ℓ.1 < L := ℓ.2
        simp only [activeBlocks, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Finset.mem_erase, ne_eq, Fin.ext_iff]
        omega
      rw [heq, Finset.card_erase_of_mem hlast, Finset.card_fin]
    have hcard_params : activeParams.card = (L - 1) * (S * 3) := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_product, Finset.card_product, hcard_blocks, Finset.card_fin, Finset.card_fin]
    have hcast : ((activeParams.card : ℝ) : ℝ) = ((L : ℝ) - 1) * (S : ℝ) * 3 := by
      rw [hcard_params]
      have hL1 : 1 ≤ L := by omega
      push_cast [Nat.cast_sub hL1]
      ring
    have hlhs :
        (12 * ((L : ℝ) - 1) * (S : ℝ)) / (8 : ℝ) ^ (L * S) *
          (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 =
        (activeParams.card : ℝ) *
          (4 * (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S)) := by
      rw [hcast]
      ring
    rw [hlhs]
    exact hsum_ge.trans hmono

/-- **Theorem 2** (`tqnn_appendix_theorem`, `main.tex:219-225`, Eq. `tqnn_appendix_theorem_eq`):
for an `N`-qubit `L`-block CL-QNN `V(θ)`, an `S`-local Pauli observable `σ_i` (`S ≤ N`),
entrywise `C^1` parameterized tail unitaries `W'_ℓ`, and an input density matrix `ρ_in`,
`𝔼_θ [‖∇_θ f(θ)‖²] ≥ 12 (L - 1) S (Tr[σ_{3|i} ρ_in])² / 8^{L S}`. -/
theorem theorem_grad_norm_sq_lower_bound {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, ContDiff ℝ (1 : ℕ∞) (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx)
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    (12 * ((L : ℝ) - 1) * (S : ℝ)) / (8 : ℝ) ^ (L * S) *
        (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 ≤
      ∫ θ, ‖gradient (costOnEuclidean C hSN idx ρ) (WithLp.toLp 2 θ)‖ ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) :=
  theorem_grad_norm_sq_lower_bound_of_isHermitian C hSN hW hidx hρ.posSemidef.isHermitian

end Papers.arxiv_2112_15002
