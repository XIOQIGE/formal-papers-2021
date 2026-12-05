module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Campos, D. Rabinovich, V. Akshay, J.
   Biamonte, "Training Saturation in Layerwise Quantum Approximate Optimisation",
   arXiv:2106.13814, https://arxiv.org/abs/2106.13814, DOI:
   https://doi.org/10.1103/PhysRevA.104.L030401. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13814.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Layerwise Overlap Formula and $\gamma$-Maximization (`arXiv:2106.13814`, §4)

Formalizes the Dicke-basis single-layer overlap expansion (`main.tex:157-165`, Eq.
`\eqref{ll_overlap}`) and its closed-form maximization over the phase-separator angle $\gamma$
(`main.tex:169-174`, Eq. `\eqref{max_gamma}`), together with compiling counterexamples for the two
sign discrepancies in the source expressions:

1. `main.tex:162` Eq. `\eqref{ll_overlap}` writes `(i \sin\beta_c)^k` instead of
   `(-i \sin\beta_c)^k` (the authors themselves use `(-i \tan\beta_c)^k` in Eq.
   `\eqref{max_gamma}`). We prove `ll_overlap_pos_sign_counterexample` showing both amplitude and
   modulus disagreement, and prove the exact identity `inner_ketZero_qaoaLayer_zero`.
2. `main.tex:172` Eq. `\eqref{max_gamma}` factors out `\cos^n \beta_c` without absolute value,
   which is negative for odd $n$ and $\beta_c \in (\pi/2, \pi)$. We prove
   `max_gamma_odd_sign_counterexample`, the exact formula `layerMaxAmp_eq_cos_pow_mul` for
   $\cos\beta > 0$, the sign-corrected formula `layerMaxAmp_eq_abs_cos_pow_mul` for
   $\cos\beta \ne 0$, and the globally valid identity `layerMaxAmp_eq` for all
   $\beta \in \mathbb{R}$. -/

public section

noncomputable section

open Complex Finset
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2106_13814

/-! ### 1. Exact Layerwise Overlap in the Dicke Basis (`main.tex:157-165`) -/

/-- The weight-$k \ge 1$ mixer sum
$\sum_{k=1}^n (\cos\beta)^{n-k} (-i \sin\beta)^k A_k \sqrt{\binom{n}{k}}$
for a symmetric state $\psi \in H_s$ (`main.tex:162`, with the sign matching $e^{-i\beta H_x}$). -/
def dickeSinSum {n : ℕ} (ψ : QubitSpace n) (β : ℝ) : ℂ :=
  ∑ k : Fin n,
    (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (-Complex.I * (Real.sin β : ℂ)) ^ (k.1 + 1) *
      dickeCoeff k.succ ψ * (Real.sqrt (n.choose (k.1 + 1)) : ℂ)

/-- The $\tan\beta$ Dicke sum
$\sum_{k=1}^n (-i \tan\beta)^k A_k \sqrt{\binom{n}{k}}$ appearing in Eq. `\eqref{max_gamma}`
(`main.tex:173`). -/
def dickeTanSum {n : ℕ} (ψ : QubitSpace n) (β : ℝ) : ℂ :=
  ∑ k : Fin n,
    (-Complex.I * (Real.tan β : ℂ)) ^ (k.1 + 1) *
      dickeCoeff k.succ ψ * (Real.sqrt (n.choose (k.1 + 1)) : ℂ)

/-- At $\beta = 0$, `dickeSinSum ψ 0 = 0`. -/
@[simp]
theorem dickeSinSum_zero {n : ℕ} (ψ : QubitSpace n) : dickeSinSum ψ 0 = 0 := by
  simp [dickeSinSum]

/-- At $\beta = 0$, `dickeTanSum ψ 0 = 0`. -/
@[simp]
theorem dickeTanSum_zero {n : ℕ} (ψ : QubitSpace n) : dickeTanSum ψ 0 = 0 := by
  simp [dickeTanSum]

/-- Factorization `dickeSinSum ψ β = (cos β)^n * dickeTanSum ψ β` whenever `cos β ≠ 0`. -/
theorem dickeSinSum_eq_cos_pow_mul_dickeTanSum {n : ℕ} (ψ : QubitSpace n) {β : ℝ}
    (hcos : Real.cos β ≠ 0) :
    dickeSinSum ψ β = (Real.cos β : ℂ) ^ n * dickeTanSum ψ β := by
  rw [dickeSinSum, dickeTanSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcosC : (Real.cos β : ℂ) ≠ 0 := by exact_mod_cast hcos
  have hle : k.1 + 1 ≤ n := k.2
  have htan : (Real.tan β : ℂ) = (Real.sin β : ℂ) / (Real.cos β : ℂ) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have hsplit : (Real.cos β : ℂ) ^ n =
      (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (Real.cos β : ℂ) ^ (k.1 + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [htan, hsplit]
  have hpow : (Real.cos β : ℂ) ^ (k.1 + 1) *
      (-Complex.I * ((Real.sin β : ℂ) / (Real.cos β : ℂ))) ^ (k.1 + 1) =
      (-Complex.I * (Real.sin β : ℂ)) ^ (k.1 + 1) := by
    rw [← mul_pow]
    congr 1
    field_simp [hcosC]
  calc
    (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (-Complex.I * (Real.sin β : ℂ)) ^ (k.1 + 1) *
        dickeCoeff k.succ ψ * (Real.sqrt (n.choose (k.1 + 1)) : ℂ)
      = (Real.cos β : ℂ) ^ (n - (k.1 + 1)) *
          ((Real.cos β : ℂ) ^ (k.1 + 1) *
            (-Complex.I * ((Real.sin β : ℂ) / (Real.cos β : ℂ))) ^ (k.1 + 1)) *
          dickeCoeff k.succ ψ * (Real.sqrt (n.choose (k.1 + 1)) : ℂ) := by rw [hpow]
    _ = (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (Real.cos β : ℂ) ^ (k.1 + 1) *
          ((-Complex.I * ((Real.sin β : ℂ) / (Real.cos β : ℂ))) ^ (k.1 + 1) *
            dickeCoeff k.succ ψ * (Real.sqrt (n.choose (k.1 + 1)) : ℂ)) := by ring

/-- First-order sine factorization of `dickeSinSum`: every term carries at least one factor of
`sin β`. -/
theorem dickeSinSum_eq_sin_mul_sum {n : ℕ} (ψ : QubitSpace n) (β : ℝ) :
    dickeSinSum ψ β =
      (Real.sin β : ℂ) *
        ∑ k : Fin n,
          (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (-Complex.I) ^ (k.1 + 1) *
            (Real.sin β : ℂ) ^ k.1 * dickeCoeff k.succ ψ *
            (Real.sqrt (n.choose (k.1 + 1)) : ℂ) := by
  rw [dickeSinSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, pow_succ']
  ring

/-- Second-order sine factorization of `dickeSinSum` when $A_1 = 0$: every surviving term carries
at least a factor of `sin² β`. -/
theorem dickeSinSum_eq_sin_sq_mul_sum {n : ℕ} (hn : 1 ≤ n) {ψ : QubitSpace n}
    (hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0) (β : ℝ) :
    dickeSinSum ψ β =
      ((Real.sin β : ℂ) ^ 2) *
        ∑ j : Fin (n - 1),
          (Real.cos β : ℂ) ^ (n - (j.1 + 2)) * (-Complex.I) ^ (j.1 + 2) *
            (Real.sin β : ℂ) ^ j.1 *
            dickeCoeff ⟨j.1 + 2, by omega⟩ ψ * (Real.sqrt (n.choose (j.1 + 2)) : ℂ) := by
  rw [dickeSinSum, Finset.mul_sum]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Fin.sum_univ_succ]
  have hfirst : (0 : Fin (m + 1)).succ = ⟨1, by omega⟩ := rfl
  rw [hfirst, hA1, mul_zero, zero_mul, zero_add]
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  refine Fintype.sum_equiv (finCongr hsub.symm) _ _ fun j ↦ ?_
  have hsucc : j.succ.succ = ⟨j.1 + 2, by omega⟩ := rfl
  have hval : (finCongr hsub.symm j).1 = j.1 := rfl
  simp only [Fin.val_succ, hval]
  rw [hsucc, mul_pow, pow_add, pow_add]
  ring

/-- Evaluation of `dickeSinSum` when only the $k = 2$ Dicke amplitude can be nonzero among
$k \ge 1$. -/
theorem dickeSinSum_of_support_two {n : ℕ} (hn : 2 ≤ n) {ψ : QubitSpace n}
    (hsupp : ∀ k : Fin n, k.1 ≠ 1 → dickeCoeff k.succ ψ = 0) (β : ℝ) :
    dickeSinSum ψ β =
      (Real.cos β : ℂ) ^ (n - 2) * (-Complex.I * (Real.sin β : ℂ)) ^ 2 *
        dickeCoeff ⟨2, by omega⟩ ψ * (Real.sqrt (n.choose 2) : ℂ) := by
  rw [dickeSinSum, Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
  · rfl
  · intro k _ hk
    have hk1 : k.1 ≠ 1 := fun h ↦ hk (Fin.ext h)
    rw [hsupp k hk1]; simp
  · intro h; exact (h (mem_univ _)).elim

/-- Exact single-layer target amplitude formula for any symmetric state $\psi \in H_s$
(sign-corrected Eq. `\eqref{ll_overlap}`, `main.tex:157-165`):
$\langle 0^{\otimes n} | e^{-i\beta \mathcal{H}_x} e^{-i\gamma |0\rangle\langle 0|} |\psi\rangle
= A_0 \cos^n \beta \, e^{-i\gamma} + \sum_{k=1}^n (\cos\beta)^{n-k}(-i\sin\beta)^k A_k
\sqrt{\binom{n}{k}}$. -/
theorem inner_ketZero_qaoaLayer_zero {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (γ β : ℝ) :
    ⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ =
      dickeCoeff 0 ψ * (Real.cos β : ℂ) ^ n * Complex.exp (-Complex.I * (γ : ℂ)) +
        dickeSinSum ψ β := by
  rw [inner_ketZero_left, qaoaLayer_apply, mixerOp_apply_ofLp]
  have hdist0 : ∀ y : Fin n → ZMod 2, hammingDist (0 : Fin n → ZMod 2) y = hammingNorm y := by
    intro y
    simp only [hammingDist, hammingNorm, Pi.zero_apply, ne_comm]
  have hpart :
      (∑ y : Fin n → ZMod 2, mixerMatrix n β 0 y * (phaseOp 0 γ ψ).ofLp y) =
        ∑ k : Fin (n + 1),
          ∑ y ∈ weightFinset n k.1, mixerMatrix n β 0 y * (phaseOp 0 γ ψ).ofLp y := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (g := fun y : Fin n → ZMod 2 ↦
      (⟨hammingNorm y, Nat.lt_succ_of_le (by
        change (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0).card ≤ n
        simpa [Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ y i ≠ 0))⟩ : Fin (n + 1)))
      (fun _ _ ↦ Finset.mem_univ _) _ |>.symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp [Fin.ext_iff, mem_weightFinset]
  rw [hpart, Fin.sum_univ_succ]
  congr 1
  · have hwf0 : weightFinset n 0 = {0} := by
      ext y; simp [mem_weightFinset, hammingNorm_eq_zero]
    rw [Fin.val_zero, hwf0, Finset.sum_singleton, mixerMatrix_apply, hdist0, hammingNorm_zero,
      Nat.sub_zero, pow_zero, mul_one, phaseOp_apply_ofLp, ← inner_ketZero_left,
      ← dickeCoeff_zero]
    simp only [↓reduceIte]
    ring
  · rw [dickeSinSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : (0 : ℝ) < (n.choose (k.1 + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos k.2
    have hne_sqrt : (Real.sqrt (n.choose (k.1 + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hterm : ∀ y ∈ weightFinset n (k.1 + 1),
        mixerMatrix n β 0 y * (phaseOp 0 γ ψ).ofLp y =
          (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (-Complex.I * (Real.sin β : ℂ)) ^ (k.1 + 1) *
            (((Real.sqrt (n.choose (k.1 + 1)) : ℂ)⁻¹) * dickeCoeff k.succ ψ) := by
      intro y hy
      have hwt : hammingNorm y = k.1 + 1 := mem_weightFinset.mp hy
      have hy0 : y ≠ 0 := by
        intro h; rw [h, hammingNorm_zero] at hwt; exact Nat.succ_ne_zero k.1 hwt.symm
      rw [mixerMatrix_apply, hdist0, hwt, phaseOp_apply_ofLp,
        ite_eq_right_iff.mpr fun hc ↦ (hy0 hc).elim,
        ofLp_eq_dickeCoeff_of_mem_symmetricSubspace hψ k.succ hwt, Fin.val_succ]
    rw [Fin.val_succ, Finset.sum_congr rfl hterm, Finset.sum_const, card_weightFinset,
      nsmul_eq_mul]
    have hsq : (n.choose (k.1 + 1) : ℂ) =
        (Real.sqrt (n.choose (k.1 + 1)) : ℂ) * (Real.sqrt (n.choose (k.1 + 1)) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
    calc
      (n.choose (k.1 + 1) : ℂ) *
          ((Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (-Complex.I * (Real.sin β : ℂ)) ^ (k.1 + 1) *
            ((Real.sqrt (n.choose (k.1 + 1)) : ℂ)⁻¹ * dickeCoeff k.succ ψ))
        = (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (-Complex.I * (Real.sin β : ℂ)) ^ (k.1 + 1) *
            dickeCoeff k.succ ψ *
            ((Real.sqrt (n.choose (k.1 + 1)) : ℂ)⁻¹ * (n.choose (k.1 + 1) : ℂ)) := by ring
      _ = (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (-Complex.I * (Real.sin β : ℂ)) ^ (k.1 + 1) *
            dickeCoeff k.succ ψ * (Real.sqrt (n.choose (k.1 + 1)) : ℂ) := by
          rw [hsq, inv_mul_cancel_left₀ hne_sqrt]

/-- Literal RHS of Eq. `\eqref{ll_overlap}` (`main.tex:161-162`) with the positive sign
`(+i \sin\beta)^k` printed in the source preprint. -/
def llOverlapPosSign {n : ℕ} (ψ : QubitSpace n) (γ β : ℝ) : ℂ :=
  dickeCoeff 0 ψ * (Real.cos β : ℂ) ^ n * Complex.exp (-Complex.I * (γ : ℂ)) +
    ∑ k : Fin n,
      (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (Complex.I * (Real.sin β : ℂ)) ^ (k.1 + 1) *
        dickeCoeff k.succ ψ * (Real.sqrt (n.choose (k.1 + 1)) : ℂ)

/-- **Source discrepancy counterexample (`main.tex:162`, Eq. `\eqref{ll_overlap}`)**: the printed
factor `(i \sin\beta_c)^k` disagrees with the true amplitude (from $e^{-i\beta H_x}$) already on
$n = 1$ qubit at $|\psi\rangle = |e_1\rangle$, and even disagrees in modulus on $n = 2$ qubits at
the unit symmetric state $|\psi\rangle = \frac{1}{\sqrt{2}}|e_1\rangle +
\frac{i}{\sqrt{2}}|e_2\rangle$. -/
theorem ll_overlap_pos_sign_counterexample :
    (dickeState 1 1 ∈ symmetricSubspace 1 ∧ ‖dickeState 1 1‖ = 1 ∧
      ⟪ketZero 1, qaoaLayer 0 0 (Real.pi / 2) (dickeState 1 1)⟫_ℂ ≠
        llOverlapPosSign (dickeState 1 1) 0 (Real.pi / 2)) ∧
    ∃ ψ : QubitSpace 2, ψ ∈ symmetricSubspace 2 ∧ ‖ψ‖ = 1 ∧
      ‖⟪ketZero 2, qaoaLayer 0 0 (Real.pi / 4) ψ⟫_ℂ‖ ≠
        ‖llOverlapPosSign ψ 0 (Real.pi / 4)‖ := by
  constructor
  · refine ⟨dickeState_mem_symmetricSubspace 1 1, norm_dickeState 1 1, ?_⟩
    rw [inner_ketZero_qaoaLayer_zero (dickeState_mem_symmetricSubspace 1 1)]
    have h0 : dickeCoeff (0 : Fin 2) (dickeState 1 1) = 0 := by simp
    simp [dickeSinSum, llOverlapPosSign, h0, Complex.ext_iff]
    norm_num
  · let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let ψ : QubitSpace 2 :=
      c • dickeState 2 ⟨1, by omega⟩ + (Complex.I * c) • dickeState 2 ⟨2, by omega⟩
    have hψ : ψ ∈ symmetricSubspace 2 :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (dickeState_mem_symmetricSubspace 2 ⟨1, by omega⟩))
        (Submodule.smul_mem _ _ (dickeState_mem_symmetricSubspace 2 ⟨2, by omega⟩))
    have hc_norm : ‖c‖ = (Real.sqrt 2)⁻¹ := by
      simp [c, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hA0 : dickeCoeff (0 : Fin 3) ψ = 0 := by
      simp [ψ, dickeCoeff_add, dickeCoeff_smul]
    have hA1 : dickeCoeff ⟨1, by omega⟩ ψ = c := by
      simp [ψ, dickeCoeff_add, dickeCoeff_smul]
    have hA2 : dickeCoeff ⟨2, by omega⟩ ψ = Complex.I * c := by
      simp [ψ, dickeCoeff_add, dickeCoeff_smul]
    have hnorm : ‖ψ‖ = 1 := by
      have hsq := sum_norm_dickeCoeff_sq hψ
      rw [Fin.sum_univ_three] at hsq
      have h1' : (1 : Fin 3) = ⟨1, by omega⟩ := rfl
      have h2' : (2 : Fin 3) = ⟨2, by omega⟩ := rfl
      rw [h1', h2', hA0, hA1, hA2] at hsq
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, norm_mul, Complex.norm_I,
        one_mul, hc_norm, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      nlinarith [norm_nonneg ψ]
    refine ⟨ψ, hψ, hnorm, ?_⟩
    rw [inner_ketZero_qaoaLayer_zero hψ]
    have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hactual :
        dickeCoeff 0 ψ * (Real.cos (Real.pi / 4) : ℂ) ^ 2 * Complex.exp (-Complex.I * (0 : ℝ)) +
          dickeSinSum ψ (Real.pi / 4) =
          -Complex.I * ((((1 / 2 : ℝ) + Real.sqrt 2 / 4 : ℝ) : ℂ)) := by
      rw [hA0, zero_mul, zero_mul, zero_add, dickeSinSum, Fin.sum_univ_two]
      have hsucc0 : (0 : Fin 2).succ = ⟨1, by omega⟩ := rfl
      have hsucc1 : (1 : Fin 2).succ = ⟨2, by omega⟩ := rfl
      rw [hsucc0, hsucc1, hA1, hA2, hcos, hsin]
      have hch1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
      have hch2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
      simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero,
        one_mul, hch1, hch2, Real.sqrt_one, Complex.ofReal_one, mul_one, c]
      have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      push_cast
      field_simp [hrt2]
      ring_nf
      simp only [Complex.I_sq, hsq2]
      ring
    have hpos_val :
        llOverlapPosSign ψ 0 (Real.pi / 4) =
          Complex.I * ((((1 / 2 : ℝ) - Real.sqrt 2 / 4 : ℝ) : ℂ)) := by
      rw [llOverlapPosSign, hA0, zero_mul, zero_mul, zero_add, Fin.sum_univ_two]
      have hsucc0 : (0 : Fin 2).succ = ⟨1, by omega⟩ := rfl
      have hsucc1 : (1 : Fin 2).succ = ⟨2, by omega⟩ := rfl
      rw [hsucc0, hsucc1, hA1, hA2, hcos, hsin]
      have hch1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
      have hch2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
      simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero,
        one_mul, hch1, hch2, Real.sqrt_one, Complex.ofReal_one, mul_one, c]
      have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      push_cast
      field_simp [hrt2]
      ring_nf
      simp only [Complex.I_sq, hsq2]
      ring
    rw [hactual, hpos_val]
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 + Real.sqrt 2 / 4),
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - Real.sqrt 2 / 4)]
    linarith

/-! ### 2. Maximization over $\gamma$ (`main.tex:169-174`, Eq. `\eqref{max_gamma}`) -/

/-- Upper bound `‖A e^{-iγ} + B‖ ≤ ‖A‖ + ‖B‖` for any complex numbers `A, B` (`main.tex:169`). -/
theorem norm_mul_exp_neg_I_add_le (A B : ℂ) (γ : ℝ) :
    ‖A * Complex.exp (-Complex.I * (γ : ℂ)) + B‖ ≤ ‖A‖ + ‖B‖ := by
  have hexp : ‖Complex.exp (-Complex.I * (γ : ℂ))‖ = 1 := by
    have h : -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  calc
    ‖A * Complex.exp (-Complex.I * (γ : ℂ)) + B‖
      ≤ ‖A * Complex.exp (-Complex.I * (γ : ℂ))‖ + ‖B‖ := norm_add_le _ _
    _ = ‖A‖ + ‖B‖ := by rw [norm_mul, hexp, mul_one]

/-- Attainment of the geometric maximum `max_γ |A e^{-iγ} + B| = |A| + |B|` on `[0, 2π)`
(`main.tex:169`). -/
theorem exists_gamma_mem_Ico_norm_mul_exp_eq (A B : ℂ) :
    ∃ γ ∈ Set.Ico 0 (2 * Real.pi),
      ‖A * Complex.exp (-Complex.I * (γ : ℂ)) + B‖ = ‖A‖ + ‖B‖ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  by_cases hA : A = 0
  · refine ⟨0, ⟨le_rfl, h2pi⟩, ?_⟩
    simp [hA]
  · by_cases hB : B = 0
    · refine ⟨0, ⟨le_rfl, h2pi⟩, ?_⟩
      simp [hB]
    · let θ₀ : ℝ := Complex.arg A - Complex.arg B
      let γ : ℝ := Int.fract (θ₀ / (2 * Real.pi)) * (2 * Real.pi)
      have hγ_mem : γ ∈ Set.Ico 0 (2 * Real.pi) := by
        refine ⟨mul_nonneg (Int.fract_nonneg _) h2pi.le, ?_⟩
        exact (mul_lt_iff_lt_one_left h2pi).mpr (Int.fract_lt_one _)
      refine ⟨γ, hγ_mem, ?_⟩
      have hγ_sub : θ₀ - γ = (⌊θ₀ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        dsimp only [γ]
        rw [Int.fract, sub_mul, div_mul_cancel₀ _ h2pi.ne']
        ring
      have hexp_eq : Complex.exp (-Complex.I * (γ : ℂ)) =
          Complex.exp (-Complex.I * (θ₀ : ℂ)) := by
        have hdiff : -Complex.I * (γ : ℂ) =
            -Complex.I * (θ₀ : ℂ) + (⌊θ₀ / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * Complex.I) := by
          have hC : (θ₀ : ℂ) - (γ : ℂ) = (⌊θ₀ / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi) := by
            exact_mod_cast hγ_sub
          linear_combination Complex.I * hC
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp_eq]
      have hA_pol := Complex.norm_mul_exp_arg_mul_I A
      have hB_pol := Complex.norm_mul_exp_arg_mul_I B
      have hcomb : A * Complex.exp (-Complex.I * (θ₀ : ℂ)) + B =
          (((‖A‖ + ‖B‖ : ℝ) : ℂ)) * Complex.exp ((Complex.arg B : ℂ) * Complex.I) := by
        conv_lhs => rw [← hA_pol, ← hB_pol]
        rw [mul_assoc, ← Complex.exp_add]
        have harg : (Complex.arg A : ℂ) * Complex.I + -Complex.I * (θ₀ : ℂ) =
            (Complex.arg B : ℂ) * Complex.I := by
          dsimp only [θ₀]; push_cast; ring
        rw [harg]
        push_cast
        ring
      rw [hcomb, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg B))]

/-- Supremum identity $\sup_{\gamma \in \mathbb{R}} |A e^{-i\gamma} + B| = |A| + |B|$
(`main.tex:169`). -/
theorem iSup_norm_mul_exp_neg_I_add (A B : ℂ) :
    (⨆ γ : ℝ, ‖A * Complex.exp (-Complex.I * (γ : ℂ)) + B‖) = ‖A‖ + ‖B‖ := by
  apply le_antisymm
  · exact ciSup_le fun γ ↦ norm_mul_exp_neg_I_add_le A B γ
  · obtain ⟨γ, -, hγ⟩ := exists_gamma_mem_Ico_norm_mul_exp_eq A B
    rw [← hγ]
    exact le_ciSup ⟨‖A‖ + ‖B‖, Set.forall_mem_range.mpr (norm_mul_exp_neg_I_add_le A B)⟩ γ

/-- The $\gamma$-maximized single-layer overlap amplitude
$g(\beta) = \max_\gamma |\langle 0^{\otimes n} | e^{-i\beta \mathcal{H}_x}
e^{-i\gamma |0\rangle\langle 0|} |\psi\rangle|$ (`main.tex:172`, Eq. `\eqref{max_gamma}`). -/
def layerMaxAmp {n : ℕ} (ψ : QubitSpace n) (β : ℝ) : ℝ :=
  ⨆ γ : ℝ, ‖⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ‖

/-- Value of `layerMaxAmp` at $\beta = 0$: `layerMaxAmp ψ 0 = ‖⟪ketZero n, ψ⟫_ℂ‖`. -/
@[simp]
theorem layerMaxAmp_zero {n : ℕ} (ψ : QubitSpace n) :
    layerMaxAmp ψ 0 = ‖⟪ketZero n, ψ⟫_ℂ‖ := by
  have hconst : ∀ γ : ℝ, ‖⟪ketZero n, qaoaLayer 0 γ 0 ψ⟫_ℂ‖ = ‖⟪ketZero n, ψ⟫_ℂ‖ := fun γ ↦ by
    simp only [qaoaLayer_apply, mixerOp_zero, LinearMap.id_apply,
      inner_ketZero_left, phaseOp_apply_ofLp, ↓reduceIte, norm_mul]
    have hexp : ‖Complex.exp (-Complex.I * (γ : ℂ))‖ = 1 := by
      have h : -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  rw [layerMaxAmp]
  simp_rw [hconst]
  exact ciSup_const

/-- `layerMaxAmp` is always nonnegative. -/
theorem layerMaxAmp_nonneg {n : ℕ} (ψ : QubitSpace n) (β : ℝ) : 0 ≤ layerMaxAmp ψ β := by
  have hbdd : BddAbove (Set.range fun γ : ℝ ↦ ‖⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ‖) := by
    refine ⟨‖ψ‖, Set.forall_mem_range.mpr fun γ ↦ ?_⟩
    calc ‖⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ‖
        ≤ ‖ketZero n‖ * ‖qaoaLayer 0 γ β ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ := by simp
  exact le_trans (norm_nonneg _) (le_ciSup hbdd 0)

/-- `layerMaxAmp` is $\pi$-periodic in $\beta$. -/
theorem layerMaxAmp_add_pi {n : ℕ} (ψ : QubitSpace n) (β : ℝ) :
    layerMaxAmp ψ (β + Real.pi) = layerMaxAmp ψ β := by
  simp only [layerMaxAmp]
  congr 1; ext γ
  rw [qaoaLayer_add_pi_beta, inner_smul_right, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]

/-- Globally valid closed form for $g(\beta)$ for every $\psi \in H_s$ and every
$\beta \in \mathbb{R}$:
$g(\beta) = |\cos\beta|^n |A_0| + \left|\sum_{k=1}^n (\cos\beta)^{n-k} (-i\sin\beta)^k A_k
\sqrt{\binom{n}{k}}\right|$. -/
theorem layerMaxAmp_eq {n : ℕ} {ψ : QubitSpace n} (hψ : ψ ∈ symmetricSubspace n) (β : ℝ) :
    layerMaxAmp ψ β = |Real.cos β| ^ n * ‖dickeCoeff 0 ψ‖ + ‖dickeSinSum ψ β‖ := by
  simp only [layerMaxAmp, inner_ketZero_qaoaLayer_zero hψ]
  rw [iSup_norm_mul_exp_neg_I_add, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    mul_comm]

/-- Sign-corrected factored Eq. `\eqref{max_gamma}` valid for all $\beta \in \mathbb{R}$ with
$\cos\beta \ne 0$:
$g(\beta) = |\cos\beta|^n \left(|A_0| + \left|\sum_{k=1}^n (-i\tan\beta)^k A_k
\sqrt{\binom{n}{k}}\right|\right)$. -/
theorem layerMaxAmp_eq_abs_cos_pow_mul {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) {β : ℝ} (hcos : Real.cos β ≠ 0) :
    layerMaxAmp ψ β = |Real.cos β| ^ n * (‖dickeCoeff 0 ψ‖ + ‖dickeTanSum ψ β‖) := by
  rw [layerMaxAmp_eq hψ, dickeSinSum_eq_cos_pow_mul_dickeTanSum ψ hcos, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, mul_add]

/-- Literal Eq. `\eqref{max_gamma}` (`main.tex:172-173`) on the open half-period where
$\cos\beta > 0$ (in particular, $\beta \in (-\pi/2, \pi/2)$):
$g(\beta) = \cos^n \beta \left(|A_0| + \left|\sum_{k=1}^n (-i\tan\beta)^k A_k
\sqrt{\binom{n}{k}}\right|\right)$. -/
theorem layerMaxAmp_eq_cos_pow_mul {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) {β : ℝ} (hcos : 0 < Real.cos β) :
    layerMaxAmp ψ β = Real.cos β ^ n * (‖dickeCoeff 0 ψ‖ + ‖dickeTanSum ψ β‖) := by
  rw [layerMaxAmp_eq_abs_cos_pow_mul hψ hcos.ne', abs_of_pos hcos]

/-- **Source discrepancy counterexample (`main.tex:172`, Eq. `\eqref{max_gamma}`)**: omitting
absolute values on $\cos^n \beta_c$ gives a strictly negative RHS for odd $n$ and
$\beta_c \in (\pi/2, \pi)$ (here $n = 1$, $|\psi\rangle = |0\rangle$, $\beta_c = 3\pi/4$). -/
theorem max_gamma_odd_sign_counterexample :
    layerMaxAmp (ketZero 1) (3 * Real.pi / 4) ≠
      Real.cos (3 * Real.pi / 4) ^ 1 *
        (‖dickeCoeff 0 (ketZero 1)‖ + ‖dickeTanSum (ketZero 1) (3 * Real.pi / 4)‖) ∧
    Real.cos (3 * Real.pi / 4) ^ 1 *
        (‖dickeCoeff 0 (ketZero 1)‖ + ‖dickeTanSum (ketZero 1) (3 * Real.pi / 4)‖) < 0 := by
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have hsplit : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hsplit, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hcos_neg : Real.cos (3 * Real.pi / 4) < 0 := by
    rw [hcos]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hA0 : dickeCoeff (0 : Fin 2) (ketZero 1) = 1 := by simp
  have htan0 : dickeTanSum (ketZero 1) (3 * Real.pi / 4) = 0 := by
    simp only [dickeTanSum, Fin.sum_univ_one]
    have h1 : dickeCoeff (1 : Fin 2) (ketZero 1) = 0 := by
      rw [← dickeState_zero 1, dickeCoeff_dickeState]
      simp
    change (-Complex.I * (Real.tan (3 * Real.pi / 4) : ℂ)) ^ 1 *
      dickeCoeff (1 : Fin 2) (ketZero 1) * (Real.sqrt (Nat.choose 1 1) : ℂ) = 0
    rw [h1]
    simp
  have hpos_amp : 0 < layerMaxAmp (ketZero 1) (3 * Real.pi / 4) := by
    rw [layerMaxAmp_eq_abs_cos_pow_mul (ketZero_mem_symmetricSubspace 1) hcos_neg.ne,
      hA0, htan0, norm_one, norm_zero, add_zero, mul_one, pow_one]
    exact abs_pos.mpr hcos_neg.ne
  have hrhs_neg : Real.cos (3 * Real.pi / 4) ^ 1 *
      (‖dickeCoeff 0 (ketZero 1)‖ + ‖dickeTanSum (ketZero 1) (3 * Real.pi / 4)‖) < 0 := by
    rw [hA0, htan0, norm_one, norm_zero, add_zero, mul_one, pow_one]
    exact hcos_neg
  exact ⟨ne_of_gt (lt_trans hrhs_neg hpos_amp), hrhs_neg⟩

/-- For any $\psi \in H_s$ and any $\beta \in \mathbb{R}$, the maximum amplitude `layerMaxAmp ψ β`
is attained at some $\gamma \in [0, 2\pi)$. -/
theorem exists_gamma_norm_eq_layerMaxAmp {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (β : ℝ) :
    ∃ γ ∈ Set.Ico 0 (2 * Real.pi),
      ‖⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ‖ = layerMaxAmp ψ β := by
  obtain ⟨γ, hγ, heq⟩ := exists_gamma_mem_Ico_norm_mul_exp_eq
    (dickeCoeff 0 ψ * (Real.cos β : ℂ) ^ n) (dickeSinSum ψ β)
  refine ⟨γ, hγ, ?_⟩
  rw [inner_ketZero_qaoaLayer_zero hψ, heq, layerMaxAmp_eq hψ, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, mul_comm]

/-- A symmetric state $\psi \in H_s$ is non-trainable iff $g(\beta) \le g(0)$ for all
$\beta \in \mathbb{R}$. -/
theorem isNonTrainable_zero_iff_layerMaxAmp {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) :
    IsNonTrainable 0 ψ ↔ ∀ β : ℝ, layerMaxAmp ψ β ≤ layerMaxAmp ψ 0 := by
  rw [isNonTrainable_iff]
  constructor
  · intro hnt β
    obtain ⟨γ, -, hγ⟩ := exists_gamma_norm_eq_layerMaxAmp hψ β
    rw [← hγ, layerMaxAmp_zero]
    have hsq := hnt γ β
    rw [qaoaOverlap_zero_eq_norm_sq, qaoaOverlap_zero_eq_norm_sq] at hsq
    nlinarith [norm_nonneg ⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ, norm_nonneg ⟪ketZero n, ψ⟫_ℂ]
  · intro hle γ β
    have h1 : ‖⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ‖ ≤ layerMaxAmp ψ β := by
      have hbdd : BddAbove (Set.range fun γ' : ℝ ↦ ‖⟪ketZero n, qaoaLayer 0 γ' β ψ⟫_ℂ‖) := by
        refine ⟨‖ψ‖, Set.forall_mem_range.mpr fun γ' ↦ ?_⟩
        calc ‖⟪ketZero n, qaoaLayer 0 γ' β ψ⟫_ℂ‖
            ≤ ‖ketZero n‖ * ‖qaoaLayer 0 γ' β ψ‖ := norm_inner_le_norm _ _
          _ = ‖ψ‖ := by simp
      exact le_ciSup hbdd γ
    have h2 : ‖⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ‖ ≤ ‖⟪ketZero n, ψ⟫_ℂ‖ :=
      le_trans h1 ((hle β).trans_eq (layerMaxAmp_zero ψ))
    rw [qaoaOverlap_zero_eq_norm_sq, qaoaOverlap_zero_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg ⟪ketZero n, qaoaLayer 0 γ β ψ⟫_ℂ]) h2

/-- Because $g(\beta)$ is $\pi$-periodic, non-trainability over all $\beta \in \mathbb{R}$ is
equivalent to $g(\beta) \le g(0)$ on $\beta \in [0, \pi)$ (`main.tex:80`). -/
theorem isNonTrainable_zero_iff_layerMaxAmp_Ico {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) :
    IsNonTrainable 0 ψ ↔ ∀ β ∈ Set.Ico 0 Real.pi, layerMaxAmp ψ β ≤ layerMaxAmp ψ 0 := by
  rw [isNonTrainable_zero_iff_layerMaxAmp hψ]
  constructor
  · intro h β _; exact h β
  · intro h β
    have hpi : 0 < Real.pi := Real.pi_pos
    let β₀ : ℝ := Int.fract (β / Real.pi) * Real.pi
    have hβ₀_mem : β₀ ∈ Set.Ico 0 Real.pi := by
      refine ⟨mul_nonneg (Int.fract_nonneg _) hpi.le, ?_⟩
      exact (mul_lt_iff_lt_one_left hpi).mpr (Int.fract_lt_one _)
    have hshift : ∀ k : ℤ, layerMaxAmp ψ (β₀ + k * Real.pi) = layerMaxAmp ψ β₀ := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        have hstep : β₀ + (((m : ℤ) + 1 : ℤ) : ℝ) * Real.pi =
            (β₀ + ((m : ℤ) : ℝ) * Real.pi) + Real.pi := by push_cast; ring
        rw [hstep, layerMaxAmp_add_pi, ih]
      | pred m ih =>
        have hstep : β₀ + ((-(m : ℤ) : ℤ) : ℝ) * Real.pi =
            (β₀ + ((-(m : ℤ) - 1 : ℤ) : ℝ) * Real.pi) + Real.pi := by push_cast; ring
        have h' := layerMaxAmp_add_pi ψ (β₀ + ((-(m : ℤ) - 1 : ℤ) : ℝ) * Real.pi)
        rw [← hstep] at h'
        exact h'.symm.trans ih
    have hβ_eq : β = β₀ + (⌊β / Real.pi⌋ : ℤ) * Real.pi := by
      dsimp only [β₀]
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ hpi.ne']
      ring
    rw [hβ_eq, hshift]
    exact h β₀ hβ₀_mem

end Papers.arxiv_2106_13814
