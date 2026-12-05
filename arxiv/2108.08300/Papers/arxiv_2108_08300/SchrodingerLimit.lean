module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Rodríguez Caballero,
   "Renormalized Wolfram model exhibiting non-relativistic quantum behavior", arXiv:2108.08300
   (v1), https://arxiv.org/abs/2108.08300. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.ExponentialLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2108_08300.Renormalization
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Continuum Schrödinger Limit of the Renormalized Wolfram Model

This module formalizes Section 4 of `JMRCaballero.tex`
(`arXiv:2108.08300v1`), defining the wave function $|\Psi(t)\rangle$, verifying that it is the
unique solution of the Schrödinger equation
$i \frac{d}{dt}|\Psi(t)\rangle = \sigma_x |\Psi(t)\rangle$ with initial condition
$|\Psi(0)\rangle = |0\rangle$, connecting it to the matrix exponential
$\exp(-i t \sigma_x)|0\rangle$, establishing the sharp normalized template convergence
$K^{-\lfloor tK \rfloor} |T_{\lfloor tK \rfloor}\rangle \to |\Psi(t)\rangle$, proving the
paper's literal normalization $(1 / K^K)^t |T_{\lfloor tK \rfloor}\rangle$ for integer times
$t \in \mathbb{N}$, and refuting that literal normalization for every non-integer time $t > 0$.

## Main declarations

- `Papers.arxiv_2108_08300.psi`: the explicit wave function
  $|\Psi(t)\rangle = (\cos t)|0\rangle - i(\sin t)|1\rangle$.
- `Papers.arxiv_2108_08300.hasDerivAt_psi`, `Papers.arxiv_2108_08300.I_smul_deriv_psi`,
  `Papers.arxiv_2108_08300.schrodinger_unique`: the Pauli-$x$ Schrödinger equation and
  uniqueness of its solution from $|0\rangle$.
- `Papers.arxiv_2108_08300.exp_neg_I_smul_pauliX_mulVec_ket0`,
  `Papers.arxiv_2108_08300.tendsto_exp_neg_I_smul_pauliX`: matrix-exponential representation and
  compound-interest limit for $-i \sigma_x$.
- `Papers.arxiv_2108_08300.tendsto_normalized_template_floor`,
  `Papers.arxiv_2108_08300.tendsto_inv_pow_floor_smul_template`: sharp normalized template
  convergence $K^{-\lfloor tK \rfloor} |T_{\lfloor tK \rfloor}\rangle \to |\Psi(t)\rangle$ for
  all $t \ge 0$.
- `Papers.arxiv_2108_08300.tendsto_paper_normalized_template_nat`,
  `Papers.arxiv_2108_08300.tendsto_paper_normalized_template_of_nat`: verbatim Section 4
  convergence at integer times $t = n \in \mathbb{N}$.
- `Papers.arxiv_2108_08300.tendsto_paper_normalized_template_half_odd_subseq`,
  `Papers.arxiv_2108_08300.not_tendsto_paper_normalized_template_half`,
  `Papers.arxiv_2108_08300.not_tendsto_paper_normalized_template_of_non_nat`,
  `Papers.arxiv_2108_08300.tendsto_paper_normalized_template_iff`: disproof and exact
  characterization of the literal Section 4 normalization.

## Source correspondence

- `JMRCaballero.tex` (`arXiv:2108.08300v1`), Section 4
  ("Schrödinger equation", lines 104–128):
  - Schrödinger equation, initial condition $|\Psi(0)\rangle = |0\rangle$, and explicit solution
    $|\Psi(t)\rangle = (\cos t)|0\rangle - i(\sin t)|1\rangle$ (lines 105–116): `psi`, `psi_def`,
    `psi_zero`, `psi_apply_zero`, `psi_apply_one`, `psi_ne_zero`, `hasDerivAt_psi`,
    `differentiableAt_psi`, `I_smul_deriv_psi`, `schrodinger_unique`,
    `exp_neg_I_smul_pauliX_mulVec_ket0`.
  - Matrix exponential limit formula $\lim_{n \to \infty} (1 + n^{-1} M)^n = e^M$ (lines 124–127):
    `Matrix.tendsto_one_add_inv_smul_pow_exp` from
    `PaperLib.Analysis.Matrix.ExponentialLimit` and `tendsto_exp_neg_I_smul_pauliX`.
  - Continuum limit of normalized templates (lines 119–122): `tendsto_normalized_template_floor`,
    `tendsto_inv_pow_floor_smul_template`, `tendsto_paper_normalized_template_nat`,
    `tendsto_paper_normalized_template_of_nat`,
    `tendsto_paper_normalized_template_half_odd_subseq`,
    `not_tendsto_paper_normalized_template_half`,
    `not_tendsto_paper_normalized_template_of_non_nat`, `tendsto_paper_normalized_template_iff`.

## Formalization Notes

- **Case 1 literal-normalization discrepancy**
  (`JMRCaballero.tex:121`, `arXiv:2108.08300v1`): The paper states
  $\lim_{K \to \infty} (1 / K^K)^t |T_{\lfloor tK \rfloor}\rangle = |\Psi(t)\rangle$. Because
  $|T_k\rangle = K^k (1 + K^{-1}(-i\sigma_x))^k |0\rangle$, the exact norm-cancelling prefactor
  for $k = \lfloor tK \rfloor$ is $K^{-\lfloor tK \rfloor}$, whereas $(1 / K^K)^t = K^{-tK}$
  leaves a discrepancy factor $K^{-(tK - \lfloor tK \rfloor)} = K^{-\{tK\}}$.
  - For every integer time $t = n \in \mathbb{N}$, $\{nK\} = 0$ and the literal expression holds
    (`tendsto_paper_normalized_template_nat`, `tendsto_paper_normalized_template_of_nat`).
  - For every non-integer $t \ge 0$, the literal expression fails to converge to $|\Psi(t)\rangle$
    (`not_tendsto_paper_normalized_template_of_non_nat`); explicitly, at $t = 1/2$ along odd
    $K = 2m + 1$ the sequence collapses to $0 \ne |\Psi(1/2)\rangle$
    (`tendsto_paper_normalized_template_half_odd_subseq`,
    `not_tendsto_paper_normalized_template_half`).
  - Replacing $(1 / K^K)^t$ by $1 / K^{\lfloor tK \rfloor}$ yields the sharp repair valid for all
    $t \ge 0$ (`tendsto_normalized_template_floor`).
-/

public section

namespace Papers.arxiv_2108_08300

open Filter Matrix
open scoped Topology

section WaveFunction

/-- The explicit wave function `cos(t) |0⟩ - i sin(t) |1⟩` in `Fin 2 → ℂ`. -/
noncomputable def psi (t : ℝ) : Fin 2 → ℂ :=
  (Real.cos t : ℂ) • ket0 - (Complex.I * Real.sin t) • ket1

/-- Unfolding identity for `psi`. -/
theorem psi_def :
    psi = fun t : ℝ ↦ (Real.cos t : ℂ) • ket0 - (Complex.I * Real.sin t) • ket1 := by
  rfl

/-- At `t = 0`, the wave function equals `ket0`. -/
@[simp]
theorem psi_zero : psi 0 = ket0 := by
  rw [psi_def]
  simp

/-- The `0`-th coordinate of `psi t` is `Real.cos t`. -/
@[simp]
theorem psi_apply_zero (t : ℝ) : psi t 0 = Real.cos t := by
  rw [psi_def]
  simp

/-- The `1`-st coordinate of `psi t` is `-(Complex.I * Real.sin t)`. -/
@[simp]
theorem psi_apply_one (t : ℝ) : psi t 1 = -(Complex.I * Real.sin t) := by
  rw [psi_def]
  simp

/-- The wave function `psi t` is nonzero at every time `t`. -/
theorem psi_ne_zero (t : ℝ) : psi t ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [psi_apply_zero, psi_apply_one, Pi.zero_apply, Complex.ofReal_eq_zero,
    neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or] at h0 h1
  have hid := Real.cos_sq_add_sin_sq t
  rw [h0, h1] at hid
  norm_num at hid

end WaveFunction

section SchrodingerEquation

/-- The wave function `psi` has derivative `(-Complex.I • pauliX) *ᵥ psi t` at every `t`. -/
theorem hasDerivAt_psi (t : ℝ) :
    HasDerivAt psi ((-Complex.I • pauliX) *ᵥ psi t) t := by
  have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using h
  have hsin : HasDerivAt (fun s : ℝ ↦ Complex.I * (Real.sin s : ℂ))
      (Complex.I * (Real.cos t : ℂ)) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
    have h' : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos t : ℂ) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h
    exact h'.const_mul Complex.I
  have hdiff : HasDerivAt psi
      ((-(Real.sin t : ℂ)) • ket0 - (Complex.I * (Real.cos t : ℂ)) • ket1) t := by
    rw [psi_def]
    exact (hcos.smul_const ket0).sub (hsin.smul_const ket1)
  refine hdiff.congr_deriv ?_
  rw [psi_def]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, pauliX_mulVec_ket0,
    pauliX_mulVec_ket1]
  ext i
  fin_cases i
  · simp
    ring_nf
    simp [Complex.I_sq]
  · simp
    ring

/-- The wave function `psi` is everywhere differentiable over `ℝ`. -/
theorem differentiableAt_psi (t : ℝ) : DifferentiableAt ℝ psi t :=
  (hasDerivAt_psi t).differentiableAt

/-- The wave function `psi` satisfies the Pauli-x Schrödinger equation
`i • deriv psi t = pauliX *ᵥ psi t`. -/
theorem I_smul_deriv_psi (t : ℝ) :
    Complex.I • deriv psi t = pauliX *ᵥ psi t := by
  rw [(hasDerivAt_psi t).deriv, Matrix.smul_mulVec, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul]

private noncomputable def negIPauliXCLM : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  { toLinearMap := (Matrix.mulVecLin (-Complex.I • pauliX)).restrictScalars ℝ
    cont := continuous_const.matrix_mulVec continuous_id }

private theorem negIPauliXCLM_apply (v : Fin 2 → ℂ) :
    negIPauliXCLM v = (-Complex.I • pauliX) *ᵥ v :=
  rfl

/-- Uniqueness of solutions to the Pauli-x Schrödinger equation starting from `ket0`. -/
theorem schrodinger_unique {Φ : ℝ → Fin 2 → ℂ} (hdiff : ∀ t, DifferentiableAt ℝ Φ t)
    (hODE : ∀ t, Complex.I • deriv Φ t = pauliX *ᵥ Φ t) (h0 : Φ 0 = ket0) (t : ℝ) :
    Φ t = psi t := by
  have hΦ : ∀ s : ℝ, HasDerivAt Φ (negIPauliXCLM (Φ s)) s := by
    intro s
    have hs := congrArg (fun v : Fin 2 → ℂ ↦ (-Complex.I) • v) (hODE s)
    simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hs
    rw [← Matrix.smul_mulVec, ← negIPauliXCLM_apply] at hs
    rw [← hs]
    exact (hdiff s).hasDerivAt
  have hpsi : ∀ s : ℝ, HasDerivAt psi (negIPauliXCLM (psi s)) s :=
    fun s ↦ hasDerivAt_psi s
  have h1 := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ : ℝ ↦ negIPauliXCLM) continuous_const
    hΦ t
  have h2 := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ : ℝ ↦ negIPauliXCLM) continuous_const
    hpsi t
  rw [h1, h2, h0, psi_zero]

/-- Applying the matrix exponential `exp (t • (-i • pauliX))` to `ket0` yields `psi t`. -/
theorem exp_neg_I_smul_pauliX_mulVec_ket0 (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (-Complex.I • pauliX)) *ᵥ ket0 = psi t := by
  let Φ : ℝ → Fin 2 → ℂ :=
    fun s ↦ NormedSpace.exp ((s : ℂ) • (-Complex.I • pauliX)) *ᵥ ket0
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ ((-Complex.I • pauliX) *ᵥ Φ s) s := by
    intro s
    open scoped Matrix.Norms.Operator in
    have hcomp_op : HasDerivAt Φ
        (((-Complex.I • pauliX) * NormedSpace.exp (s • (-Complex.I • pauliX))) *ᵥ ket0) s := by
      have hexp : HasDerivAt
          (fun u : ℝ ↦ NormedSpace.exp (u • (-Complex.I • pauliX)))
          ((-Complex.I • pauliX) * NormedSpace.exp (s • (-Complex.I • pauliX))) s :=
        hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Complex.I • pauliX) s
      let evalKet0 : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (Fin 2 → ℂ) :=
        { toFun := fun M ↦ M *ᵥ ket0
          map_add' := fun M N ↦ Matrix.add_mulVec M N ket0
          map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec]
          cont := continuous_id.matrix_mulVec continuous_const }
      have hcomp := evalKet0.hasFDerivAt.comp_hasDerivAt s hexp
      have heq :
          (⇑evalKet0 ∘ fun u : ℝ ↦ NormedSpace.exp (u • (-Complex.I • pauliX))) = Φ := by
        funext u
        simp [Φ, evalKet0]
      rw [heq] at hcomp
      exact hcomp
    refine hcomp_op.congr_deriv ?_
    rw [Matrix.mulVec_mulVec]
    simp
  have hdiff : ∀ s : ℝ, DifferentiableAt ℝ Φ s := fun s ↦ (hΦ_deriv s).differentiableAt
  have hODE : ∀ s : ℝ, Complex.I • deriv Φ s = pauliX *ᵥ Φ s := by
    intro s
    rw [(hΦ_deriv s).deriv, Matrix.smul_mulVec, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
  have h0 : Φ 0 = ket0 := by
    simp [Φ]
  exact schrodinger_unique hdiff hODE h0 t

end SchrodingerEquation

section ContinuumLimit

/-- Compound-interest matrix exponential limit for `-Complex.I • pauliX`. -/
theorem tendsto_exp_neg_I_smul_pauliX :
    Tendsto (fun n : ℕ ↦ (1 + (n : ℂ)⁻¹ • (-Complex.I • pauliX)) ^ n) atTop
      (𝓝 (NormedSpace.exp (-Complex.I • pauliX))) :=
  Matrix.tendsto_one_add_inv_smul_pow_exp (-Complex.I • pauliX)

/-- Sharp normalized template limit in complex inverse-power form for all `t ≥ 0`. -/
theorem tendsto_inv_pow_floor_smul_template {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K : ℕ ↦
      ((K : ℂ) ^ Nat.floor (t * K))⁻¹ • template K (Nat.floor (t * K)))
      atTop (𝓝 (psi t)) := by
  have hlim : Tendsto
      (fun K : ℕ ↦ (1 + (K : ℂ)⁻¹ • (-Complex.I • pauliX)) ^ Nat.floor (t * K) *ᵥ ket0)
      atTop (𝓝 (psi t)) := by
    rw [← exp_neg_I_smul_pauliX_mulVec_ket0 t]
    exact Matrix.tendsto_one_add_inv_smul_pow_mulVec_exp ht (-Complex.I • pauliX) ket0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [template_eq_inv_pow_mulVec K hK (Nat.floor (t * K)),
    smul_smul (((K : ℂ) ^ Nat.floor (t * K))⁻¹) ((K : ℂ) ^ Nat.floor (t * K)),
    inv_mul_cancel₀ (pow_ne_zero _ hKc), one_smul]

/-- Sharp normalized template convergence `K^{-⌊tK⌋} |T_{⌊tK⌋}⟩ → |Ψ(t)⟩` for all `t ≥ 0`. -/
theorem tendsto_normalized_template_floor {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K : ℕ ↦
      (((1 / (K : ℝ) ^ Nat.floor (t * K)) : ℝ) : ℂ) • template K (Nat.floor (t * K)))
      atTop (𝓝 (psi t)) := by
  refine (tendsto_inv_pow_floor_smul_template ht).congr fun K ↦ ?_
  push_cast
  rw [one_div]

/-- Verbatim normalized template convergence at natural-number times `n : ℕ`. -/
theorem tendsto_paper_normalized_template_nat (n : ℕ) :
    Tendsto (fun K : ℕ ↦ (((1 / (K : ℝ) ^ K) ^ n : ℝ) : ℂ) • template K (n * K))
      atTop (𝓝 (psi n)) := by
  refine (tendsto_normalized_template_floor (Nat.cast_nonneg n)).congr fun K ↦ ?_
  have hfloor : Nat.floor ((n : ℝ) * (K : ℝ)) = n * K := by
    have hcast : (n : ℝ) * (K : ℝ) = ((n * K : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, Nat.floor_natCast]
  rw [hfloor]
  congr 2
  rw [one_div, one_div, inv_pow, ← pow_mul, mul_comm K n]

/-- Verbatim normalized template convergence at coerced natural times `(n : ℝ)`. -/
theorem tendsto_paper_normalized_template_of_nat (n : ℕ) :
    Tendsto (fun K : ℕ ↦
      (((1 / (K : ℝ) ^ K) ^ (n : ℝ) : ℝ) : ℂ) • template K (Nat.floor ((n : ℝ) * K)))
      atTop (𝓝 (psi n)) := by
  refine (tendsto_paper_normalized_template_nat n).congr fun K ↦ ?_
  have hfloor : Nat.floor ((n : ℝ) * (K : ℝ)) = n * K := by
    have hcast : (n : ℝ) * (K : ℝ) = ((n * K : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, Nat.floor_natCast]
  rw [hfloor, Real.rpow_natCast]

end ContinuumLimit

section ErratumCharacterization

private theorem odd_subseq_tendsto_atTop :
    Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩

private theorem floor_half_odd (m : ℕ) :
    Nat.floor ((1 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) = m := by
  have heq : (1 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [heq, Nat.floor_eq_iff (by positivity)]
  constructor
  · linarith
  · linarith

/-- Along odd `K = 2 * m + 1`, the literal normalized sequence at `t = 1 / 2` converges to
`0`. -/
theorem tendsto_paper_normalized_template_half_odd_subseq :
    Tendsto (fun m : ℕ ↦
      (((1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
        template (2 * m + 1) (Nat.floor ((1 / 2 : ℝ) * (2 * m + 1))))
      atTop (𝓝 0) := by
  have hvec : Tendsto (fun m : ℕ ↦
      (1 + ((2 * m + 1 : ℕ) : ℂ)⁻¹ • (-Complex.I • pauliX)) ^
        Nat.floor ((1 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) *ᵥ ket0)
      atTop (𝓝 (psi (1 / 2))) := by
    rw [← exp_neg_I_smul_pauliX_mulVec_ket0 (1 / 2)]
    exact (Matrix.tendsto_one_add_inv_smul_pow_mulVec_exp (by norm_num) (-Complex.I • pauliX)
      ket0).comp odd_subseq_tendsto_atTop
  have hscalar_real :
      Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp odd_subseq_tendsto_atTop)
  have hscalar :
      Tendsto (fun m : ℕ ↦ ((((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
        atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hscalar_real
  have hprod : Tendsto (fun m : ℕ ↦
      ((((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        ((1 + ((2 * m + 1 : ℕ) : ℂ)⁻¹ • (-Complex.I • pauliX)) ^
          Nat.floor ((1 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) *ᵥ ket0))
      atTop (𝓝 (0 : Fin 2 → ℂ)) := by
    simpa only [zero_smul] using hscalar.smul hvec
  refine hprod.congr fun m ↦ ?_
  have hpos : 0 < 2 * m + 1 := Nat.succ_pos (2 * m)
  have hK_nonneg : (0 : ℝ) ≤ (2 * m + 1 : ℕ) := Nat.cast_nonneg _
  have hK_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.mpr hpos
  have hfloor : Nat.floor ((1 / 2 : ℝ) * (2 * m + 1)) = m := by
    simpa using floor_half_odd m
  have hfloor' : Nat.floor ((1 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) = m := floor_half_odd m
  have hpow_eq :
      (1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1)) ^ (1 / 2 : ℝ) *
        ((2 * m + 1 : ℕ) : ℝ) ^ m =
      ((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_natCast ((2 * m + 1 : ℕ) : ℝ) (2 * m + 1),
      ← Real.rpow_neg hK_nonneg, ← Real.rpow_mul hK_nonneg,
      ← Real.rpow_natCast ((2 * m + 1 : ℕ) : ℝ) m, ← Real.rpow_add hK_pos]
    congr 1
    push_cast
    ring
  rw [template_eq_inv_pow_mulVec (2 * m + 1) hpos, hfloor, hfloor']
  rw [smul_smul (((1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
    (((2 * m + 1 : ℕ) : ℂ) ^ m)]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hpow_eq]

/-- At `t = 1 / 2`, the literal paper normalization fails to converge to `psi (1 / 2)`. -/
theorem not_tendsto_paper_normalized_template_half :
    ¬ Tendsto (fun K : ℕ ↦
      (((1 / (K : ℝ) ^ K) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • template K (Nat.floor ((1 / 2 : ℝ) * K)))
      atTop (𝓝 (psi (1 / 2))) := by
  intro hlim
  have hsub : Tendsto (fun m : ℕ ↦
      (((1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
        template (2 * m + 1) (Nat.floor ((1 / 2 : ℝ) * (2 * m + 1))))
      atTop (𝓝 (psi (1 / 2))) := by
    refine (hlim.comp odd_subseq_tendsto_atTop).congr fun m ↦ ?_
    simp only [Function.comp_def]
    push_cast
    rfl
  have heq : psi (1 / 2) = 0 :=
    tendsto_nhds_unique hsub tendsto_paper_normalized_template_half_odd_subseq
  exact psi_ne_zero (1 / 2) heq

/-- For every non-integer `t ≥ 0`, the literal paper normalization fails to converge to
`psi t`. -/
theorem not_tendsto_paper_normalized_template_of_non_nat {t : ℝ} (ht : 0 ≤ t)
    (hnot : ∀ n : ℕ, t ≠ n) :
    ¬ Tendsto (fun K : ℕ ↦
      (((1 / (K : ℝ) ^ K) ^ t : ℝ) : ℂ) • template K (Nat.floor (t * K)))
      atTop (𝓝 (psi t)) := by
  intro hlim
  let f : ℕ → Fin 2 → ℂ := fun K ↦
    (((1 / (K : ℝ) ^ K) ^ t : ℝ) : ℂ) • template K (Nat.floor (t * K))
  let v : ℕ → Fin 2 → ℂ := fun K ↦
    (1 + (K : ℂ)⁻¹ • (-Complex.I • pauliX)) ^ Nat.floor (t * K) *ᵥ ket0
  let c : ℕ → ℝ := fun K ↦ (1 / (K : ℝ) ^ K) ^ t * (K : ℝ) ^ Nat.floor (t * K)
  let r : ℕ → ℝ := fun K ↦ t * K - (Nat.floor (t * K) : ℝ)
  have hv : Tendsto v atTop (𝓝 (psi t)) := by
    rw [← exp_neg_I_smul_pauliX_mulVec_ket0 t]
    exact Matrix.tendsto_one_add_inv_smul_pow_mulVec_exp ht (-Complex.I • pauliX) ket0
  have hf_eq : ∀ K : ℕ, 0 < K → f K = (c K : ℂ) • v K := by
    intro K hK
    calc
      f K = (((1 / (K : ℝ) ^ K) ^ t : ℝ) : ℂ) •
          ((K : ℂ) ^ Nat.floor (t * K) • v K) := by
        simp only [f, v, template_eq_inv_pow_mulVec K hK (Nat.floor (t * K))]
      _ = ((((1 / (K : ℝ) ^ K) ^ t : ℝ) : ℂ) * ((K : ℂ) ^ Nat.floor (t * K))) • v K :=
        smul_smul _ _ _
      _ = (c K : ℂ) • v K := by
        simp only [c, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hc_nonneg : ∀ K : ℕ, 0 ≤ c K := by
    intro K
    dsimp [c]
    positivity
  have hnorm_psi : ‖psi t‖ ≠ 0 := norm_ne_zero_iff.mpr (psi_ne_zero t)
  have hlim' : Tendsto f atTop (𝓝 (psi t)) := hlim
  have hdiv0 : Tendsto (fun K ↦ ‖f K‖ / ‖v K‖) atTop (𝓝 (‖psi t‖ / ‖psi t‖)) :=
    hlim'.norm.div hv.norm hnorm_psi
  have hdiv : Tendsto (fun K ↦ ‖f K‖ / ‖v K‖) atTop (𝓝 1) := by
    simpa only [div_self hnorm_psi] using hdiv0
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    refine hdiv.congr' ?_
    have hv_ne : ∀ᶠ K in atTop, ‖v K‖ ≠ 0 :=
      hv.norm.eventually (eventually_ne_nhds hnorm_psi)
    filter_upwards [eventually_gt_atTop 0, hv_ne] with K hK hvK
    rw [hf_eq K hK, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hc_nonneg K), mul_div_cancel_right₀ _ hvK]
  have hlog : Tendsto (fun K ↦ Real.log (c K)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hc_tendsto
  have hc_rpow : ∀ K : ℕ, 0 < K → c K = (K : ℝ) ^ (-r K) := by
    intro K hK
    have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    dsimp [c, r]
    rw [one_div, ← Real.rpow_natCast (K : ℝ) K, ← Real.rpow_neg hK_nonneg,
      ← Real.rpow_mul hK_nonneg, ← Real.rpow_natCast (K : ℝ) (Nat.floor (t * K)),
      ← Real.rpow_add hK_pos]
    congr 1
    ring
  have hr_nonneg : ∀ K : ℕ, 0 ≤ r K := by
    intro K
    dsimp [r]
    exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg K)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_le : ∀ᶠ K in atTop, r K ≤ (-Real.log (c K)) / Real.log 2 := by
    filter_upwards [eventually_ge_atTop 2] with K hK2
    have hK : 0 < K := lt_of_lt_of_le (by norm_num) hK2
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hlogK : Real.log 2 ≤ Real.log (K : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hK2)
    have hlog_eq : Real.log (c K) = (-r K) * Real.log (K : ℝ) := by
      rw [hc_rpow K hK, Real.log_rpow hK_pos]
    rw [le_div_iff₀ hlog2_pos]
    have hmul : r K * Real.log 2 ≤ r K * Real.log (K : ℝ) :=
      mul_le_mul_of_nonneg_left hlogK (hr_nonneg K)
    linarith
  have hr_rhs : Tendsto (fun K ↦ (-Real.log (c K)) / Real.log 2) atTop (𝓝 0) := by
    simpa using hlog.neg.div_const (Real.log 2)
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_rhs
      (Eventually.of_forall hr_nonneg) hr_le
  have hnot_int : ∀ z : ℤ, t ≠ z := by
    intro z hz
    have hz0 : 0 ≤ z := by
      have : (0 : ℝ) ≤ z := hz ▸ ht
      exact_mod_cast this
    refine hnot z.toNat ?_
    rw [hz, ← Int.cast_natCast z.toNat, Int.toNat_of_nonneg hz0]
  have hfract_pos : 0 < Int.fract t := by
    refine lt_of_le_of_ne (Int.fract_nonneg t) ?_
    intro h0
    have hz : t = (⌊t⌋ : ℝ) := by
      have hsub : t - (⌊t⌋ : ℝ) = 0 := by
        rw [← Int.fract]
        exact h0.symm
      linarith
    exact hnot_int ⌊t⌋ hz
  have hone_sub_pos : 0 < 1 - Int.fract t := sub_pos.mpr (Int.fract_lt_one t)
  let ε : ℝ := min (Int.fract t) (1 - Int.fract t)
  have hε_pos : 0 < ε := lt_min hfract_pos hone_sub_pos
  have hdist_int : ∀ z : ℤ, ε ≤ |t - (z : ℝ)| := by
    intro z
    rcases le_or_gt z ⌊t⌋ with hz | hz
    · have hz' : (z : ℝ) ≤ ⌊t⌋ := by exact_mod_cast hz
      have h1 : ε ≤ Int.fract t := min_le_left _ _
      have h2 : Int.fract t ≤ t - (z : ℝ) := by
        rw [Int.fract]
        linarith
      exact (h1.trans h2).trans (le_abs_self _)
    · have hz1 : ⌊t⌋ + 1 ≤ z := Int.add_one_le_of_lt hz
      have hz' : (⌊t⌋ : ℝ) + 1 ≤ z := by exact_mod_cast hz1
      have h1 : ε ≤ 1 - Int.fract t := min_le_right _ _
      have h2 : 1 - Int.fract t ≤ (z : ℝ) - t := by
        rw [Int.fract]
        linarith
      exact (h1.trans h2).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hdiff_tendsto : Tendsto (fun K ↦ |r (K + 1) - r K|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, abs_zero] using
      ((hr_tendsto.comp (tendsto_add_atTop_nat 1)).sub hr_tendsto).abs
  have hev_lt : ∀ᶠ K in atTop, |r (K + 1) - r K| < ε :=
    hdiff_tendsto.eventually (gt_mem_nhds hε_pos)
  rcases hev_lt.exists with ⟨K, hK_lt⟩
  let zK : ℤ := (Nat.floor (t * ↑(K + 1)) : ℤ) - (Nat.floor (t * K) : ℤ)
  have hzK : t - (zK : ℝ) = r (K + 1) - r K := by
    dsimp [zK, r]
    push_cast
    ring
  have hge := hdist_int zK
  rw [hzK] at hge
  linarith

/-- Exact characterization: the literal normalized sequence converges to `psi t` for `t ≥ 0` if
and only if `t` is a natural number. -/
theorem tendsto_paper_normalized_template_iff {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K : ℕ ↦
      (((1 / (K : ℝ) ^ K) ^ t : ℝ) : ℂ) • template K (Nat.floor (t * K)))
      atTop (𝓝 (psi t)) ↔ ∃ n : ℕ, t = n := by
  constructor
  · intro hlim
    by_contra hne
    push Not at hne
    exact not_tendsto_paper_normalized_template_of_non_nat ht hne hlim
  · rintro ⟨n, rfl⟩
    exact tendsto_paper_normalized_template_of_nat n

end ErratumCharacterization

end Papers.arxiv_2108_08300
