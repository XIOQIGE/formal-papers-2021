module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, M. Mazza, S.
   Serra-Capizzano, "On the extreme eigenvalues and asymptotic conditioning of a class of
   Toeplitz matrix-sequences arising from fractional problems", arXiv:2112.02685,
   https://arxiv.org/abs/2112.02685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Definitions for Fractional Distributed-Order Toeplitz Matrix-Sequences

This module defines the step size `h = 1 / n`, the power symbols `g_j(θ) = |θ|^{2 - jh}` and
`η(θ) = θ^2`, the combined generating functions `F_n`, `\tilde{F}_n`, `\hat{F}_n`, the Toeplitz
matrix-sequences `\mathcal{T}_n`, `\tilde{\mathcal{T}}_n`, `\hat{\mathcal{T}}_n`, the remainder
symbols `\psi_{n,j}` and matrices `R_{n,j}`, and the averaged matrices `M_{n,q}` and `M_n` from
Bogoya, Grudsky, Mazza, and Serra-Capizzano (`arXiv:2112.02685`).

All matrices are built directly on the canonical 1D Toeplitz operator `Matrix.toeplitz1D` from
`PaperLib.Analysis.Toeplitz.Matrix`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2112_02685

/-! ### Step size and basic symbols -/

/-- The mesh step size `h = 1 / n` associated with matrix dimension `n`. -/
def stepSize (n : ℕ) : ℝ := 1 / (n : ℝ)

/-- Definitional expansion of `stepSize`. -/
theorem stepSize_def (n : ℕ) : stepSize n = 1 / (n : ℝ) := by rfl

/-- For `n ≥ 1`, the step size `h = 1 / n` is strictly positive. -/
theorem stepSize_pos (n : ℕ) [NeZero n] : 0 < stepSize n := by
  rw [stepSize_def]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))

/-- For `n ≥ 1`, `h = 1 / n ≤ 1`. -/
theorem stepSize_le_one (n : ℕ) [NeZero n] : stepSize n ≤ 1 := by
  rw [stepSize_def, div_le_one (Nat.cast_pos.mpr (NeZero.pos n))]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)

/-- For `n ≥ 1`, `h = 1 / n < π`. -/
theorem stepSize_lt_pi (n : ℕ) [NeZero n] : stepSize n < Real.pi :=
  lt_of_le_of_lt (stepSize_le_one n) (by linarith [Real.two_le_pi])

/-- For `n ≥ 1`, `n * stepSize n = 1`. -/
theorem natCast_mul_stepSize (n : ℕ) [NeZero n] : (n : ℝ) * stepSize n = 1 := by
  rw [stepSize_def, mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- The power symbol `|θ|^{2 - α}` for exponent `α : ℝ`. -/
def powerSymbol (α : ℝ) (θ : ℝ) : ℝ := |θ| ^ (2 - α)

/-- Definitional expansion of `powerSymbol`. -/
theorem powerSymbol_def (α : ℝ) : powerSymbol α = fun θ ↦ |θ| ^ (2 - α) := by rfl

/-- Pointwise evaluation of `powerSymbol`. -/
@[simp]
theorem powerSymbol_apply (α θ : ℝ) : powerSymbol α θ = |θ| ^ (2 - α) := by rfl

/-- The quadratic reference symbol `η(θ) = θ^2`. -/
def etaSymbol (θ : ℝ) : ℝ := θ ^ 2

/-- Definitional expansion of `etaSymbol`. -/
theorem etaSymbol_def : etaSymbol = fun θ ↦ θ ^ 2 := by rfl

/-- Pointwise evaluation of `etaSymbol`. -/
@[simp]
theorem etaSymbol_apply (θ : ℝ) : etaSymbol θ = θ ^ 2 := by rfl

/-- `powerSymbol 0` coincides with `etaSymbol`. -/
theorem powerSymbol_zero (θ : ℝ) : powerSymbol 0 θ = etaSymbol θ := by
  simp [powerSymbol_apply, etaSymbol_apply, sub_zero, sq_abs]

/-- The `j`-th model power symbol `g_j(θ) = |θ|^{2 - jh}` for `j : Fin n`, `h = 1 / n`. -/
def gSymbol (n : ℕ) (j : Fin n) (θ : ℝ) : ℝ :=
  powerSymbol ((j : ℝ) * stepSize n) θ

/-- Definitional expansion of `gSymbol`. -/
theorem gSymbol_def (n : ℕ) (j : Fin n) :
    gSymbol n j = fun θ ↦ |θ| ^ (2 - (j : ℝ) * stepSize n) := by rfl

/-- Pointwise evaluation of `gSymbol`. -/
@[simp]
theorem gSymbol_apply (n : ℕ) (j : Fin n) (θ : ℝ) :
    gSymbol n j θ = |θ| ^ (2 - (j : ℝ) * stepSize n) := by rfl

/-- For `j : Fin n`, the exponent `j * h` lies in `[0, 1]`. -/
theorem fin_mul_stepSize_mem_Icc (n : ℕ) [NeZero n] (j : Fin n) :
    (j : ℝ) * stepSize n ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (stepSize_pos n).le, ?_⟩
  rw [stepSize_def, mul_one_div, div_le_one (Nat.cast_pos.mpr (NeZero.pos n))]
  exact_mod_cast j.isLt.le

/-- For `j : Fin n`, the exponent `2 - j * h` is strictly positive (in fact `> 1`). -/
theorem one_lt_two_sub_fin_mul_stepSize (n : ℕ) [NeZero n] (j : Fin n) :
    1 < 2 - (j : ℝ) * stepSize n := by
  have hlt : (j : ℝ) * stepSize n < 1 := by
    rw [stepSize_def, mul_one_div, div_lt_one (Nat.cast_pos.mpr (NeZero.pos n))]
    exact_mod_cast j.isLt
  linarith

/-! ### Combined generating functions and Toeplitz matrix-sequences -/

/-- The combined generating function `F_n(θ) = ∑_{j=0}^{n-1} c_j h^{jh} f_j(θ)`. -/
def symbolFn (n : ℕ) (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ j : Fin n, c j * stepSize n ^ ((j : ℝ) * stepSize n) * f j θ

/-- Definitional expansion of `symbolFn`. -/
theorem symbolFn_def (n : ℕ) (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) :
    symbolFn n c f = fun θ ↦ ∑ j : Fin n, c j * stepSize n ^ ((j : ℝ) * stepSize n) * f j θ := by
  rfl

/-- Pointwise evaluation of `symbolFn`. -/
@[simp]
theorem symbolFn_apply (n : ℕ) (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (θ : ℝ) :
    symbolFn n c f θ = ∑ j : Fin n, c j * stepSize n ^ ((j : ℝ) * stepSize n) * f j θ := by rfl

/-- The model generating function `\tilde{F}_n(θ) = ∑_{j=0}^{n-1} c_j h^{jh} g_j(θ)`. -/
def tildeSymbolFn (n : ℕ) (c : Fin n → ℝ) (θ : ℝ) : ℝ :=
  symbolFn n c (gSymbol n) θ

/-- Definitional expansion of `tildeSymbolFn`. -/
theorem tildeSymbolFn_def (n : ℕ) (c : Fin n → ℝ) :
    tildeSymbolFn n c = fun θ ↦ ∑ j : Fin n,
      c j * stepSize n ^ ((j : ℝ) * stepSize n) * gSymbol n j θ := by rfl

/-- Pointwise evaluation of `tildeSymbolFn`. -/
@[simp]
theorem tildeSymbolFn_apply (n : ℕ) (c : Fin n → ℝ) (θ : ℝ) :
    tildeSymbolFn n c θ =
      ∑ j : Fin n, c j * stepSize n ^ ((j : ℝ) * stepSize n) * gSymbol n j θ := by rfl

/-- The unweighted generating function `\hat{F}_n(θ) = ∑_{j=0}^{n-1} h^{jh} g_j(θ)`
(Eq. `(eq:hatF)`). -/
def hatSymbolFn (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ j : Fin n, stepSize n ^ ((j : ℝ) * stepSize n) * gSymbol n j θ

/-- Definitional expansion of `hatSymbolFn`. -/
theorem hatSymbolFn_def (n : ℕ) :
    hatSymbolFn n = fun θ ↦
      ∑ j : Fin n, stepSize n ^ ((j : ℝ) * stepSize n) * gSymbol n j θ := by rfl

/-- Pointwise evaluation of `hatSymbolFn`. -/
@[simp]
theorem hatSymbolFn_apply (n : ℕ) (θ : ℝ) :
    hatSymbolFn n θ = ∑ j : Fin n, stepSize n ^ ((j : ℝ) * stepSize n) * gSymbol n j θ := by rfl

/-- The Toeplitz matrix `\mathcal{T}_n = ∑_{j=0}^{n-1} c_j h^{jh} T_n(f_j)` (Eq. `(eq_sum)`). -/
def calT (n : ℕ) (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j : Fin n, ((c j * stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) •
    Matrix.toeplitz1D n (fun θ ↦ (f j θ : ℂ))

/-- Definitional expansion of `calT`. -/
theorem calT_def (n : ℕ) (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) :
    calT n c f = ∑ j : Fin n, ((c j * stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) •
      Matrix.toeplitz1D n (fun θ ↦ (f j θ : ℂ)) := by rfl

/-- The model Toeplitz matrix `\tilde{\mathcal{T}}_n = ∑_{j=0}^{n-1} c_j h^{jh} T_n(g_j)`
(Eq. `(eq:tildeT)`). -/
def tildeCalT (n : ℕ) (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  calT n c (gSymbol n)

/-- Definitional expansion of `tildeCalT`. -/
theorem tildeCalT_def (n : ℕ) (c : Fin n → ℝ) :
    tildeCalT n c = ∑ j : Fin n, ((c j * stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) •
      Matrix.toeplitz1D n (fun θ ↦ (gSymbol n j θ : ℂ)) := by rfl

/-- The unweighted model Toeplitz matrix
`\hat{\mathcal{T}}_n = ∑_{j=0}^{n-1} h^{jh} T_n(g_j)` (Theorem `th:reduction-bis`). -/
def hatCalT (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j : Fin n, ((stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) •
    Matrix.toeplitz1D n (fun θ ↦ (gSymbol n j θ : ℂ))

/-- Definitional expansion of `hatCalT`. -/
theorem hatCalT_def (n : ℕ) :
    hatCalT n = ∑ j : Fin n, ((stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) •
      Matrix.toeplitz1D n (fun θ ↦ (gSymbol n j θ : ℂ)) := by rfl

/-! ### Remainder symbols, remainder matrices, and averaged matrices `M_{n,q}`, `M_n` -/

/-- The localized remainder symbol `\psi_{n,\alpha}(θ) = \chi_{[-h, h]}(θ)(|θ|^{2-\alpha} h^\alpha
- |θ|^2)` from Lemma `lm:Rnj`. -/
def psiSymbol (n : ℕ) (α : ℝ) (θ : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-stepSize n) (stepSize n))
    (fun t ↦ |t| ^ (2 - α) * stepSize n ^ α - |t| ^ 2) θ

/-- Definitional expansion of `psiSymbol`. -/
theorem psiSymbol_def (n : ℕ) (α : ℝ) :
    psiSymbol n α = Set.indicator (Set.Icc (-stepSize n) (stepSize n))
      (fun t ↦ |t| ^ (2 - α) * stepSize n ^ α - |t| ^ 2) := by rfl

/-- Pointwise evaluation of `psiSymbol`. -/
@[simp]
theorem psiSymbol_apply (n : ℕ) (α θ : ℝ) :
    psiSymbol n α θ = Set.indicator (Set.Icc (-stepSize n) (stepSize n))
      (fun t ↦ |t| ^ (2 - α) * stepSize n ^ α - |t| ^ 2) θ := by rfl

/-- The Toeplitz remainder matrix `R_{n,\alpha} = T_n(\psi_{n,\alpha})` from Lemma `lm:Rnj`. -/
def remainderMatrix (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.toeplitz1D n (fun θ ↦ (psiSymbol n α θ : ℂ))

/-- Definitional expansion of `remainderMatrix`. -/
theorem remainderMatrix_def (n : ℕ) (α : ℝ) :
    remainderMatrix n α = Matrix.toeplitz1D n (fun θ ↦ (psiSymbol n α θ : ℂ)) := by rfl

/-- The real-entry view of `remainderMatrix n α`, coinciding with `remainderMatrix n α` upon
coercion `ℝ → ℂ` since `\psi_{n,\alpha}` is real-valued and even. -/
def remainderMatrixReal (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (remainderMatrix n α).map Complex.re

/-- Definitional expansion of `remainderMatrixReal`. -/
theorem remainderMatrixReal_def (n : ℕ) (α : ℝ) :
    remainderMatrixReal n α = (remainderMatrix n α).map Complex.re := by rfl

/-- The averaged Toeplitz matrix `M_{n,q} = q^{-1} ∑_{j=0}^{q-1} T_n(|θ|^{2-\alpha_j}) h^{\alpha_j}`
from Lemma `lm:Mnq`. -/
def matMnq (n q : ℕ) (α : Fin q → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (q : ℝ) : ℝ) : ℂ) • ∑ j : Fin q,
    ((stepSize n ^ (α j) : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (powerSymbol (α j) θ : ℂ))

/-- Definitional expansion of `matMnq`. -/
theorem matMnq_def (n q : ℕ) (α : Fin q → ℝ) :
    matMnq n q α = ((1 / (q : ℝ) : ℝ) : ℂ) • ∑ j : Fin q,
      ((stepSize n ^ (α j) : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (powerSymbol (α j) θ : ℂ)) :=
  by rfl

/-- The rescaled Toeplitz matrix `M_n = h T_n(\hat{F}_n)` from the final main theorem of
Section 3. -/
def matMn (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ((stepSize n : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (hatSymbolFn n θ : ℂ))

/-- Definitional expansion of `matMn`. -/
theorem matMn_def (n : ℕ) :
    matMn n = ((stepSize n : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (hatSymbolFn n θ : ℂ)) := by
  rfl

/-! ### Basic regularity, evenness, and positivity properties of the symbols -/

/-- `powerSymbol α` is even for all `α : ℝ`. -/
theorem powerSymbol_neg (α θ : ℝ) : powerSymbol α (-θ) = powerSymbol α θ := by
  simp [powerSymbol_apply]

/-- `powerSymbol α` is nonnegative everywhere. -/
theorem powerSymbol_nonneg (α θ : ℝ) : 0 ≤ powerSymbol α θ :=
  Real.rpow_nonneg (abs_nonneg θ) _

/-- `powerSymbol α` is strictly positive whenever `θ ≠ 0`. -/
theorem powerSymbol_pos_of_ne_zero (α : ℝ) {θ : ℝ} (hθ : θ ≠ 0) : 0 < powerSymbol α θ :=
  Real.rpow_pos_of_pos (abs_pos.mpr hθ) _

/-- `powerSymbol α` is continuous whenever `α ≤ 2`. -/
theorem continuous_powerSymbol {α : ℝ} (hα : α ≤ 2) : Continuous (powerSymbol α) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)

/-- `powerSymbol α` is integrable on `[-π, π]` whenever `α ≤ 2`. -/
theorem integrableOn_powerSymbol {α : ℝ} (hα : α ≤ 2) :
    IntegrableOn (powerSymbol α) (Set.Icc (-Real.pi) Real.pi) volume :=
  (continuous_powerSymbol hα).continuousOn.integrableOn_Icc

/-- Complexified `powerSymbol α` is integrable on `[-π, π]` whenever `α ≤ 2`. -/
theorem integrableOn_ofReal_powerSymbol {α : ℝ} (hα : α ≤ 2) :
    IntegrableOn (fun θ ↦ (powerSymbol α θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
  (Complex.continuous_ofReal.comp (continuous_powerSymbol hα)).continuousOn.integrableOn_Icc

/-- `etaSymbol` is even. -/
theorem etaSymbol_neg (θ : ℝ) : etaSymbol (-θ) = etaSymbol θ := by
  simp [etaSymbol_apply]

/-- `etaSymbol` is nonnegative everywhere. -/
theorem etaSymbol_nonneg (θ : ℝ) : 0 ≤ etaSymbol θ := sq_nonneg θ

/-- `etaSymbol` is continuous. -/
theorem continuous_etaSymbol : Continuous etaSymbol := continuous_pow 2

/-- `etaSymbol` is integrable on `[-π, π]`. -/
theorem integrableOn_etaSymbol :
    IntegrableOn etaSymbol (Set.Icc (-Real.pi) Real.pi) volume :=
  continuous_etaSymbol.continuousOn.integrableOn_Icc

/-- Complexified `etaSymbol` is integrable on `[-π, π]`. -/
theorem integrableOn_ofReal_etaSymbol :
    IntegrableOn (fun θ ↦ (etaSymbol θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
  (Complex.continuous_ofReal.comp continuous_etaSymbol).continuousOn.integrableOn_Icc

/-- `gSymbol n j` is even. -/
theorem gSymbol_neg (n : ℕ) (j : Fin n) (θ : ℝ) : gSymbol n j (-θ) = gSymbol n j θ :=
  powerSymbol_neg _ θ

/-- `gSymbol n j` is nonnegative everywhere. -/
theorem gSymbol_nonneg (n : ℕ) (j : Fin n) (θ : ℝ) : 0 ≤ gSymbol n j θ :=
  powerSymbol_nonneg _ θ

/-- `gSymbol n j` is strictly positive for `θ ≠ 0`. -/
theorem gSymbol_pos_of_ne_zero (n : ℕ) (j : Fin n) {θ : ℝ} (hθ : θ ≠ 0) :
    0 < gSymbol n j θ :=
  powerSymbol_pos_of_ne_zero _ hθ

/-- `gSymbol n j` is continuous for `n ≥ 1`. -/
theorem continuous_gSymbol (n : ℕ) [NeZero n] (j : Fin n) : Continuous (gSymbol n j) :=
  continuous_powerSymbol (fin_mul_stepSize_mem_Icc n j |>.2.trans (by norm_num))

/-- `gSymbol n j` is integrable on `[-π, π]` for `n ≥ 1`. -/
theorem integrableOn_gSymbol (n : ℕ) [NeZero n] (j : Fin n) :
    IntegrableOn (gSymbol n j) (Set.Icc (-Real.pi) Real.pi) volume :=
  (continuous_gSymbol n j).continuousOn.integrableOn_Icc

/-- Complexified `gSymbol n j` is integrable on `[-π, π]` for `n ≥ 1`. -/
theorem integrableOn_ofReal_gSymbol (n : ℕ) [NeZero n] (j : Fin n) :
    IntegrableOn (fun θ ↦ (gSymbol n j θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
  (Complex.continuous_ofReal.comp (continuous_gSymbol n j)).continuousOn.integrableOn_Icc

/-- `hatSymbolFn n` is continuous for `n ≥ 1`. -/
theorem continuous_hatSymbolFn (n : ℕ) [NeZero n] : Continuous (hatSymbolFn n) := by
  rw [hatSymbolFn_def]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_gSymbol n j)

/-- `hatSymbolFn n` is integrable on `[-π, π]` for `n ≥ 1`. -/
theorem integrableOn_hatSymbolFn (n : ℕ) [NeZero n] :
    IntegrableOn (hatSymbolFn n) (Set.Icc (-Real.pi) Real.pi) volume :=
  (continuous_hatSymbolFn n).continuousOn.integrableOn_Icc

/-- Complexified `hatSymbolFn n` is integrable on `[-π, π]` for `n ≥ 1`. -/
theorem integrableOn_ofReal_hatSymbolFn (n : ℕ) [NeZero n] :
    IntegrableOn (fun θ ↦ (hatSymbolFn n θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
  (Complex.continuous_ofReal.comp (continuous_hatSymbolFn n)).continuousOn.integrableOn_Icc

/-- `psiSymbol n α` is even. -/
theorem psiSymbol_neg (n : ℕ) (α θ : ℝ) : psiSymbol n α (-θ) = psiSymbol n α θ := by
  simp only [psiSymbol_apply]
  by_cases hθ : θ ∈ Set.Icc (-stepSize n) (stepSize n)
  · have hneg : -θ ∈ Set.Icc (-stepSize n) (stepSize n) :=
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    simp [Set.indicator_of_mem hθ, Set.indicator_of_mem hneg]
  · have hneg : -θ ∉ Set.Icc (-stepSize n) (stepSize n) := fun h ↦
      hθ ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hneg]

/-- `psiSymbol n α` is nonnegative everywhere when `α ∈ [0, 1]`. -/
theorem psiSymbol_nonneg (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    0 ≤ psiSymbol n α θ := by
  rw [psiSymbol_apply]
  refine Set.indicator_nonneg (fun t ht ↦ ?_) θ
  have habs_le : |t| ≤ stepSize n := abs_le.mpr ht
  have h1 : |t| ^ α ≤ stepSize n ^ α := Real.rpow_le_rpow (abs_nonneg t) habs_le hα.1
  have h2 : |t| ^ (2 - α) * |t| ^ α ≤ |t| ^ (2 - α) * stepSize n ^ α :=
    mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg t) _)
  have hmul : |t| ^ (2 - α) * |t| ^ α = |t| ^ (2 : ℝ) := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [abs_zero]
      have h2a : (2 : ℝ) - α ≠ 0 := by linarith [hα.2]
      rw [Real.zero_rpow h2a, zero_mul, Real.zero_rpow (by norm_num)]
    · rw [← Real.rpow_add (abs_pos.mpr ht0)]; ring_nf
  have hsq : |t| ^ (2 : ℝ) = |t| ^ (2 : ℕ) := Real.rpow_two |t|
  rw [hmul, hsq] at h2
  linarith

/-- `psiSymbol n α` is integrable on `[-π, π]` whenever `α ≤ 2`. -/
theorem integrableOn_psiSymbol (n : ℕ) {α : ℝ} (hα : α ≤ 2) :
    IntegrableOn (psiSymbol n α) (Set.Icc (-Real.pi) Real.pi) volume := by
  rw [psiSymbol_def]
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ (2 - α) * stepSize n ^ α - |t| ^ 2) :=
    ((continuous_powerSymbol hα).mul continuous_const).sub (continuous_abs.pow 2)
  exact hcont.continuousOn.integrableOn_Icc.indicator measurableSet_Icc

/-- Complexified `psiSymbol n α` is integrable on `[-π, π]` whenever `α ≤ 2`. -/
theorem integrableOn_ofReal_psiSymbol (n : ℕ) {α : ℝ} (hα : α ≤ 2) :
    IntegrableOn (fun θ ↦ (psiSymbol n α θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
  Complex.ofRealCLM.integrableOn_comp (integrableOn_psiSymbol n hα)

end Papers.arxiv_2112_02685

end
end
