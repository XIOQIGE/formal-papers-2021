module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Davis, "Benchmarks for quantum
   computers from Shor's algorithm", arXiv:2111.13856, https://arxiv.org/abs/2111.13856.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Papers.arxiv_2111_13856.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Period-Finding Superposition, Structure Factor, and Appendix A (`arXiv:2111.13856`, §2.1 & App. A)

This module formalizes the quantum period-finding register state, its quantum Fourier transform
measurement probabilities (`eq:superposition`, `eq:StructureFactor`, `eq:explicitS`), nearest
frequencies and continued-fraction recovery (`eq:LocusMaximum`, `eq:nearestinteger`), and the
Appendix A congruence-class reduction to absolute least residues (`eq:Delta`, `eq:deltajalt`,
`eq:DeltaSimple`, `eq:reducedPtotal`, `eq:Ptotq0`) from E. D. Davis, *Benchmarks for quantum
computers from Shor's algorithm* (`arXiv:2111.13856`).

## Main definitions

- `Papers.arxiv_2111_13856.periodSuperposition`: the normalized `m`-qubit register state
  `m_k⁻¹/² ∑_{l=0}^{m_k - 1} |k + l r⟩` in `EuclideanSpace ℂ (ZMod (2 ^ m))` (`eq:superposition`).
- `Papers.arxiv_2111_13856.qftPeriodState`: the state obtained by applying `Cslib.Quantum.qft`
  to `periodSuperposition`.
- `Papers.arxiv_2111_13856.structureFactor`: the structure factor `S_k(x)` (`eq:StructureFactor`).
- `Papers.arxiv_2111_13856.condMeasureProb`: `P(x | k) = S_k(x) / 2 ^ m`.
- `Papers.arxiv_2111_13856.nearestFreq`, `Papers.arxiv_2111_13856.freqOffset`,
  `Papers.arxiv_2111_13856.reducedOffset`: `x_j`, `Δ_j`, and Appendix A's reduced offset.

## Main results

- `Papers.arxiv_2111_13856.norm_periodSuperposition`: unit normalization of `periodSuperposition`.
- `Papers.arxiv_2111_13856.measureProb_qftPeriodState_singleton`: QFT measurement probability
  equals `condMeasureProb m r k x.val` (`eq:StructureFactor`).
- `Papers.arxiv_2111_13856.structureFactor_eq_normSinc_sq`: closed-form `sinc²` ratio
  (`eq:explicitS`).
- `Papers.arxiv_2111_13856.exists_convergent_eq_div`: continued-fraction recovery of `j / r`
  from `x_j / 2 ^ m` when `2 ^ m > r ^ 2` (`main.tex:252-255`).
- `Papers.arxiv_2111_13856.sum_Ico_freqOffset_eq`: Appendix A reduction to absolute least
  residues `𝔅[r_o]` (`eq:deltajalt`, `eq:DeltaSimple`, `eq:reducedPtotal`).
- `Papers.arxiv_2111_13856.sum_condMeasureProb_nearestFreq_eq`: exact `q = 0` reduction
  (`eq:Ptotq0`).
-/

public section

namespace Papers.arxiv_2111_13856

open Real Finset Cslib.Quantum
open scoped Matrix

/-- The normalized `m`-qubit period-finding superposition state
`m_k⁻¹/² ∑_{l=0}^{m_k - 1} |k + l r⟩` (`eq:superposition`, `main.tex:198-199`). -/
noncomputable def periodSuperposition (m r k : ℕ) : EuclideanSpace ℂ (ZMod (2 ^ m)) :=
  (((Real.sqrt (superpositionSize m r k))⁻¹ : ℝ) : ℂ) •
    ∑ l ∈ Finset.range (superpositionSize m r k),
      Cslib.Quantum.ket (((k + l * r : ℕ) : ZMod (2 ^ m)))

/-- The quantum state obtained by applying the quantum Fourier transform `Cslib.Quantum.qft`
to `periodSuperposition m r k`. -/
noncomputable def qftPeriodState (m r k : ℕ) : EuclideanSpace ℂ (ZMod (2 ^ m)) :=
  WithLp.toLp 2
    ((Cslib.Quantum.qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ) *ᵥ
      (periodSuperposition m r k).ofLp)

/-- The structure factor `S_k(x) = m_k⁻¹ |∑_{l=0}^{m_k - 1} exp(2πi l r x / 2^m)|²`
(`eq:StructureFactor`, `main.tex:218`). -/
noncomputable def structureFactor (m r k : ℕ) (x : ℝ) : ℝ :=
  (superpositionSize m r k : ℝ)⁻¹ *
    ‖∑ l ∈ Finset.range (superpositionSize m r k),
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖ ^ 2

/-- Conditional detection probability `P(x | k) = S_k(x) / 2 ^ m` (`main.tex:220-221`). -/
noncomputable def condMeasureProb (m r k : ℕ) (x : ℝ) : ℝ :=
  structureFactor m r k x / (2 : ℝ) ^ m

/-- Explicit formula for `structureFactor` (`eq:StructureFactor`). -/
theorem structureFactor_eq (m r k : ℕ) (x : ℝ) :
    structureFactor m r k x =
      (superpositionSize m r k : ℝ)⁻¹ *
        ‖∑ l ∈ Finset.range (superpositionSize m r k),
          Complex.exp
            (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖ ^ 2 := by
  rfl

/-- Explicit formula for `condMeasureProb` (`main.tex:221`). -/
theorem condMeasureProb_eq (m r k : ℕ) (x : ℝ) :
    condMeasureProb m r k x = structureFactor m r k x / (2 : ℝ) ^ m := by
  rfl

/-- Helper: indices `k + l * r` for `l < m_k` embed injectively into `ZMod (2 ^ m)`. -/
private theorem injOn_natCast_add_mul {m r k : ℕ} (hr : 0 < r) (hk : k < 2 ^ m) :
    Set.InjOn (fun l : ℕ ↦ ((k + l * r : ℕ) : ZMod (2 ^ m)))
      (Finset.range (superpositionSize m r k) : Set ℕ) := by
  intro l₁ hl₁ l₂ hl₂ heq
  rw [Finset.mem_coe, Finset.mem_range, lt_superpositionSize_iff hr hk] at hl₁ hl₂
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hl₁, ZMod.val_natCast_of_lt hl₂] at hv
  have hmul : l₁ * r = l₂ * r := by omega
  exact Nat.eq_of_mul_eq_mul_right hr hmul

/-- Unit normalization `‖periodSuperposition m r k‖ = 1` (`eq:superposition`). -/
theorem norm_periodSuperposition {m r k : ℕ} (hr : 0 < r) (hk : k < 2 ^ m) :
    ‖periodSuperposition m r k‖ = 1 := by
  unfold periodSuperposition
  set M := superpositionSize m r k with hM_def
  have hM_pos : 0 < M := superpositionSize_pos m r k
  have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hinj := injOn_natCast_add_mul hr hk
  have hket_ofLp : ∀ y : ZMod (2 ^ m),
      (∑ l ∈ Finset.range M, Cslib.Quantum.ket (((k + l * r : ℕ) : ZMod (2 ^ m)))).ofLp y =
        if y ∈ (Finset.range M).image (fun l ↦ ((k + l * r : ℕ) : ZMod (2 ^ m))) then 1 else 0 := by
    intro y
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Cslib.Quantum.ket_apply]
    by_cases hy : y ∈ (Finset.range M).image (fun l ↦ ((k + l * r : ℕ) : ZMod (2 ^ m)))
    · simp only [hy, ↓reduceIte]
      rcases Finset.mem_image.mp hy with ⟨l₀, hl₀, rfl⟩
      rw [Finset.sum_eq_single l₀]
      · simp
      · intro l hl hne
        have hne' : ((k + l₀ * r : ℕ) : ZMod (2 ^ m)) ≠ ((k + l * r : ℕ) : ZMod (2 ^ m)) := by
          intro heq
          exact hne (hinj (Finset.mem_coe.mpr hl) (Finset.mem_coe.mpr hl₀) heq.symm)
        simp only [hne', ↓reduceIte]
      · intro hnot; exact absurd hl₀ hnot
    · simp only [hy, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro l hl
      have hne' : y ≠ ((k + l * r : ℕ) : ZMod (2 ^ m)) := by
        intro heq
        exact hy (Finset.mem_image.mpr ⟨l, hl, heq.symm⟩)
      simp only [hne', ↓reduceIte]
  have hnorm_sum_sq :
      ‖∑ l ∈ Finset.range M, Cslib.Quantum.ket (((k + l * r : ℕ) : ZMod (2 ^ m)))‖ ^ 2 = M := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hket_ofLp]
    have hterm : ∀ y : ZMod (2 ^ m),
        ‖(if y ∈ (Finset.range M).image (fun l ↦ ((k + l * r : ℕ) : ZMod (2 ^ m)))
          then (1 : ℂ) else 0)‖ ^ 2 =
        if y ∈ (Finset.range M).image (fun l ↦ ((k + l * r : ℕ) : ZMod (2 ^ m)))
          then (1 : ℝ) else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injOn hinj, Finset.card_range]
  have hnorm_sum :
      ‖∑ l ∈ Finset.range M, Cslib.Quantum.ket (((k + l * r : ℕ) : ZMod (2 ^ m)))‖ =
        Real.sqrt M := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sum_sq]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_sum,
    inv_mul_cancel₀ (by positivity)]

/-- Applying `Cslib.Quantum.qft (2 ^ m)` to `periodSuperposition m r k` and measuring basis
state `|x⟩` yields probability `P(x | k) = S_k(x) / 2 ^ m` (`eq:StructureFactor`). -/
theorem measureProb_qftPeriodState_singleton {m r k : ℕ} (hr : 0 < r) (hk : k < 2 ^ m)
    (x : ZMod (2 ^ m)) :
    Cslib.Quantum.measureProb (qftPeriodState m r k) {x} =
      condMeasureProb m r k (x.val : ℝ) := by
  unfold Cslib.Quantum.measureProb qftPeriodState periodSuperposition
  rw [Finset.sum_singleton]
  set M := superpositionSize m r k with hM_def
  have hM_pos : 0 < M := superpositionSize_pos m r k
  have h2m_pos : 0 < 2 ^ m := by positivity
  have hval : ∀ l ∈ Finset.range M, (((k + l * r : ℕ) : ZMod (2 ^ m)).val) = k + l * r := by
    intro l hl
    rw [Finset.mem_range, lt_superpositionSize_iff hr hk] at hl
    exact ZMod.val_natCast_of_lt hl
  have hamp :
      ((Cslib.Quantum.qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ) *ᵥ
        ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) •
          ∑ l ∈ Finset.range M, Cslib.Quantum.ket (((k + l * r : ℕ) : ZMod (2 ^ m)))).ofLp) x =
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) * (k : ℂ) / ((2 : ℂ) ^ m)) *
          ∑ l ∈ Finset.range M,
            Complex.exp
              (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x.val : ℂ) / ((2 : ℂ) ^ m)) := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      Cslib.Quantum.ket_apply]
    simp_rw [mul_left_comm _ ((((Real.sqrt M)⁻¹ : ℝ) : ℂ)), ← Finset.mul_sum]
    rw [mul_assoc ((((Real.sqrt M)⁻¹ : ℝ) : ℂ)), mul_assoc ((((Real.sqrt M)⁻¹ : ℝ) : ℂ))]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ l ∈ Finset.range M,
        ∑ y : ZMod (2 ^ m),
          (Cslib.Quantum.qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ) x y *
            (if y = ((k + l * r : ℕ) : ZMod (2 ^ m)) then (1 : ℂ) else 0) =
          (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) * (k : ℂ) / ((2 : ℂ) ^ m)) *
            Complex.exp
              (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x.val : ℂ) / ((2 : ℂ) ^ m)) := by
      intro l hl
      rw [Finset.sum_eq_single (((k + l * r : ℕ) : ZMod (2 ^ m)))]
      · simp only [↓reduceIte, mul_one]
        rw [Cslib.Quantum.qft_apply_eq_exp, hval l hl, div_eq_inv_mul, ← Complex.ofReal_inv,
          mul_assoc ((((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)), ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · intro y _ hy; simp only [hy, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, mul_assoc]
  rw [WithLp.ofLp_toLp, hamp]
  rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
  have hphase :
      ‖Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) * (k : ℂ) / ((2 : ℂ) ^ m))‖ = 1 := by
    have heq :
        2 * Real.pi * Complex.I * (x.val : ℂ) * (k : ℂ) / ((2 : ℂ) ^ m) =
          (((2 * Real.pi * (x.val : ℝ) * (k : ℝ) / ((2 : ℝ) ^ m) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hphase, one_pow, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [condMeasureProb_eq, structureFactor_eq]
  push_cast
  ring

/-- `S_k(0) = m_k` (`main.tex:406`). -/
@[simp]
theorem structureFactor_zero (m r k : ℕ) :
    structureFactor m r k 0 = (superpositionSize m r k : ℝ) := by
  rw [structureFactor_eq]
  have hpos : (superpositionSize m r k : ℝ) ≠ 0 := by
    exact_mod_cast (superpositionSize_pos m r k).ne'
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  field_simp [hpos]

/-- Nonnegativity of `structureFactor`. -/
theorem structureFactor_nonneg (m r k : ℕ) (x : ℝ) : 0 ≤ structureFactor m r k x := by
  rw [structureFactor_eq]
  positivity

/-- Upper bound `S_k(x) ≤ S_k(0) = m_k`. -/
theorem structureFactor_le_zero (m r k : ℕ) (x : ℝ) :
    structureFactor m r k x ≤ structureFactor m r k 0 := by
  rw [structureFactor_eq, structureFactor_zero]
  set M := superpositionSize m r k
  have hM : (0 : ℝ) < M := by exact_mod_cast superpositionSize_pos m r k
  have htri :
      ‖∑ l ∈ Finset.range M,
          Complex.exp
            (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖ ≤
        (M : ℝ) := by
    calc
      ‖∑ l ∈ Finset.range M,
          Complex.exp
            (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖
        ≤ ∑ l ∈ Finset.range M,
            ‖Complex.exp
              (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖ :=
          norm_sum_le _ _
      _ = ∑ _l ∈ Finset.range M, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have heq :
              2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m) =
                (((2 * Real.pi * (l : ℝ) * (r : ℝ) * x / (2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
      _ = (M : ℝ) := by simp
  have hsq :
      ‖∑ l ∈ Finset.range M,
          Complex.exp
            (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖ ^ 2 ≤
        (M : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (∑ l ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m)))]
  calc
    (M : ℝ)⁻¹ * ‖∑ l ∈ Finset.range M,
        Complex.exp
          (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖ ^ 2
      ≤ (M : ℝ)⁻¹ * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (M : ℝ) := by field_simp [hM.ne']

/-- Evenness of `structureFactor`: `S_k(-x) = S_k(x)`. -/
@[simp]
theorem structureFactor_neg (m r k : ℕ) (x : ℝ) :
    structureFactor m r k (-x) = structureFactor m r k x := by
  rw [structureFactor_eq, structureFactor_eq]
  congr 1
  have hconj :
      ∑ l ∈ Finset.range (superpositionSize m r k),
        Complex.exp
          (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * ((-x : ℝ) : ℂ) / ((2 : ℂ) ^ m)) =
      star (∑ l ∈ Finset.range (superpositionSize m r k),
        Complex.exp
          (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, Complex.ofReal_neg]
    ring
  rw [hconj, norm_star]

/-- Periodicity of `structureFactor`: `S_k(x + 2^m / r) = S_k(x)` (`main.tex:272`). -/
theorem structureFactor_add_period {m r k : ℕ} (hr : r ≠ 0) (x : ℝ) :
    structureFactor m r k (x + (2 : ℝ) ^ m / r) = structureFactor m r k x := by
  rw [structureFactor_eq, structureFactor_eq]
  have hsum :
      ∑ l ∈ Finset.range (superpositionSize m r k),
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) *
          ((x + (2 : ℝ) ^ m / r : ℝ) : ℂ) / ((2 : ℂ) ^ m)) =
      ∑ l ∈ Finset.range (superpositionSize m r k),
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    have h2mC : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    have hexp :
        2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * ((x + (2 : ℝ) ^ m / r : ℝ) : ℂ) /
            ((2 : ℂ) ^ m) =
          2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m) +
            (l : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hrC, h2mC]
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hsum]

/-- Integer-multiple periodicity `S_k(x + j * (2^m / r)) = S_k(x)` (`main.tex:272`). -/
theorem structureFactor_add_int_mul_period {m r k : ℕ} (hr : r ≠ 0) (j : ℤ) (x : ℝ) :
    structureFactor m r k (x + (j : ℝ) * ((2 : ℝ) ^ m / r)) = structureFactor m r k x := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : x + ((n + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ m / r) =
        (x + ((n : ℤ) : ℝ) * ((2 : ℝ) ^ m / r)) + (2 : ℝ) ^ m / r := by push_cast; ring
    rw [h, structureFactor_add_period hr, ih]
  | pred n ih =>
    have h : (x + ((-n - 1 : ℤ) : ℝ) * ((2 : ℝ) ^ m / r)) + (2 : ℝ) ^ m / r =
        x + ((-n : ℤ) : ℝ) * ((2 : ℝ) ^ m / r) := by push_cast; ring
    rw [← structureFactor_add_period hr, h, ih]

/-- Norm of `exp(2πi α) - 1` equals `2 * |sin(π α)|`. -/
private theorem norm_exp_two_pi_I_mul_sub_one (α : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
  have hfac :
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) - 1 =
        Complex.exp (Real.pi * Complex.I * (α : ℂ)) *
          (2 * Complex.I * (Real.sin (Real.pi * α) : ℂ)) := by
    have h1 : Complex.exp (Real.pi * Complex.I * (α : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (α : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (Real.pi * Complex.I * (α : ℂ)) *
        Complex.exp (-(Real.pi * Complex.I * (α : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsin_eq : 2 * Complex.I * (Real.sin (Real.pi * α) : ℂ) =
        Complex.exp (Real.pi * Complex.I * (α : ℂ)) -
          Complex.exp (-(Real.pi * Complex.I * (α : ℂ))) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have harg1 : (Real.pi * (α : ℂ)) * Complex.I = Real.pi * Complex.I * (α : ℂ) := by ring
      have harg2 : -(Real.pi * (α : ℂ)) * Complex.I = -(Real.pi * Complex.I * (α : ℂ)) := by ring
      push_cast
      rw [harg1, harg2]
      linear_combination
        (Complex.exp (-(Real.pi * Complex.I * (α : ℂ))) -
          Complex.exp (Real.pi * Complex.I * (α : ℂ))) * Complex.I_sq
    rw [hsin_eq, mul_sub, h1, h2]
  rw [hfac, norm_mul, norm_mul, norm_mul]
  have hunit : ‖Complex.exp (Real.pi * Complex.I * (α : ℂ))‖ = 1 := by
    have heq : Real.pi * Complex.I * (α : ℂ) = (((Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- Explicit `sinc²` ratio formula for `S_k(x)` (`eq:explicitS`, `main.tex:401-408`), valid whenever
`r x / 2^m` is not a nonzero integer (in particular whenever `|r x / 2^m| < 1`). -/
theorem structureFactor_eq_normSinc_sq {m r k : ℕ} {x : ℝ}
    (hnot : ∀ n : ℤ, n ≠ 0 → (r : ℝ) * x / (2 : ℝ) ^ m ≠ (n : ℝ)) :
    structureFactor m r k x =
      structureFactor m r k 0 *
        (normSinc ((superpositionSize m r k : ℝ) * (r : ℝ) * x / (2 : ℝ) ^ m) /
          normSinc ((r : ℝ) * x / (2 : ℝ) ^ m)) ^ 2 := by
  set M := superpositionSize m r k with hM_def
  set θ : ℝ := (r : ℝ) * x / (2 : ℝ) ^ m
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast superpositionSize_pos m r k
  by_cases hθ : θ = 0
  · have hmul : (M : ℝ) * (r : ℝ) * x / (2 : ℝ) ^ m = 0 := by
      calc
        (M : ℝ) * (r : ℝ) * x / (2 : ℝ) ^ m = (M : ℝ) * θ := by simp [θ]; ring
        _ = 0 := by rw [hθ, mul_zero]
    have hrx : (r : ℝ) * x = 0 := by
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hθ).resolve_right h2m
    rw [hmul, hθ, normSinc_zero, div_one, one_pow, mul_one,
      structureFactor_eq, structureFactor_zero]
    have hsum :
        ∑ l ∈ Finset.range M,
          Complex.exp
            (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m)) =
        (M : ℂ) := by
      calc
        ∑ l ∈ Finset.range M,
            Complex.exp
              (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))
          = ∑ _l ∈ Finset.range M, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              have hrxC : (r : ℂ) * (x : ℂ) = 0 := by exact_mod_cast hrx
              have hexp :
                  2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m) = 0 := by
                calc
                  2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m)
                    = 2 * Real.pi * Complex.I * (l : ℂ) * ((r : ℂ) * (x : ℂ)) / ((2 : ℂ) ^ m) := by
                      ring
                  _ = 0 := by rw [hrxC]; ring
              rw [hexp, Complex.exp_zero]
        _ = (M : ℂ) := by simp
    change (M : ℝ)⁻¹ * ‖∑ l ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖ ^ 2 =
      (M : ℝ)
    rw [hsum, Complex.norm_natCast]
    field_simp [hM_pos.ne']
  · have hMθ_ne : (M : ℝ) * θ ≠ 0 := mul_ne_zero hM_pos.ne' hθ
    have hz_ne : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      have hθC : (θ : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        simpa [mul_comm, mul_left_comm, mul_assoc] using hn
      have hθn : θ = (n : ℝ) := by exact_mod_cast hθC
      by_cases hn0 : n = 0
      · exact hθ (by simpa [hn0] using hθn)
      · exact hnot n hn0 hθn
    have hgeom :
        ∑ l ∈ Finset.range M,
          Complex.exp
            (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m)) =
        (Complex.exp (2 * Real.pi * Complex.I * ((M * θ : ℝ) : ℂ)) - 1) /
          (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1) := by
      have hpow : ∀ l : ℕ,
          Complex.exp
            (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m)) =
          (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ l := by
        intro l
        rw [← Complex.exp_nat_mul]
        congr 1
        simp only [θ]
        push_cast
        ring
      simp_rw [hpow]
      rw [geom_sum_eq hz_ne, ← Complex.exp_nat_mul]
      rw [show (M : ℂ) * (2 * Real.pi * Complex.I * (θ : ℂ)) =
          2 * Real.pi * Complex.I * ((M * θ : ℝ) : ℂ) by push_cast; ring]
    have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := by
      intro hsin
      rw [Real.sin_eq_zero_iff] at hsin
      rcases hsin with ⟨n, hn⟩
      have hθn : θ = (n : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        linarith
      by_cases hn0 : n = 0
      · exact hθ (by simpa [hn0] using hθn)
      · exact hnot n hn0 hθn
    rw [structureFactor_eq, structureFactor_zero]
    change (M : ℝ)⁻¹ * ‖∑ l ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) * (x : ℂ) / ((2 : ℂ) ^ m))‖ ^ 2 =
      (M : ℝ) * (normSinc ((M : ℝ) * (r : ℝ) * x / (2 : ℝ) ^ m) /
        normSinc ((r : ℝ) * x / (2 : ℝ) ^ m)) ^ 2
    rw [hgeom, norm_div, norm_exp_two_pi_I_mul_sub_one (M * θ), norm_exp_two_pi_I_mul_sub_one θ]
    have hmul_eq : (M : ℝ) * (r : ℝ) * x / (2 : ℝ) ^ m = (M : ℝ) * θ := by
      simp [θ]; ring
    rw [hmul_eq, normSinc_of_ne_zero hMθ_ne, normSinc_of_ne_zero hθ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [div_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    field_simp [hM_pos.ne', hθ, hpi, hsin_ne]

/-- `2 ^ m * j / r` is never a half-integer when `r < 2 ^ m` (`main.tex:237`). -/
theorem pow_mul_div_ne_half_int {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) (j a : ℤ) :
    (2 : ℝ) ^ m * (j : ℝ) / (r : ℝ) ≠ (a : ℝ) + 1 / 2 := by
  intro heq
  have hr_pos : (0 : ℝ) < r := by positivity
  have hnr : padicValNat 2 r < m := padicValNat_two_lt_of_lt_pow hr hm
  have hfac : oddPart r * 2 ^ padicValNat 2 r = r := oddPart_mul_pow_padicValNat r
  have hodd : Odd (oddPart r) := odd_oddPart hr
  have hmul : (2 : ℝ) * ((2 : ℝ) ^ m * (j : ℝ)) = (2 * (a : ℝ) + 1) * (r : ℝ) := by
    have h1 := (div_eq_iff hr_pos.ne').mp heq
    linarith
  have hZ : (2 : ℤ) * ((2 : ℤ) ^ m * j) = (2 * a + 1) * (r : ℤ) := by
    exact_mod_cast hmul
  have hfacZ : (r : ℤ) = (oddPart r : ℤ) * (2 : ℤ) ^ padicValNat 2 r := by
    exact_mod_cast hfac.symm
  have hpow : (2 : ℤ) ^ m = (2 : ℤ) ^ (m - padicValNat 2 r) * (2 : ℤ) ^ padicValNat 2 r := by
    rw [← pow_add, Nat.sub_add_cancel hnr.le]
  rw [hfacZ, hpow] at hZ
  have hcancel : (2 : ℤ) * ((2 : ℤ) ^ (m - padicValNat 2 r) * j) =
      (2 * a + 1) * (oddPart r : ℤ) := by
    have h2pos : ((2 : ℤ) ^ padicValNat 2 r) ≠ 0 := by positivity
    apply mul_right_cancel₀ h2pos
    linarith
  have hlhs : (2 : ℤ) ∣ (2 * a + 1) * (oddPart r : ℤ) := by
    rw [← hcancel]
    exact dvd_mul_right 2 _
  rcases hodd with ⟨t, ht⟩
  have htZ : (oddPart r : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  rw [htZ] at hlhs
  rcases hlhs with ⟨c, hc⟩
  have hpar : ((2 * a + 1) * (2 * (t : ℤ) + 1)) % 2 = (2 * c) % 2 := congrArg (· % 2) hc
  have h1 : ((2 * a + 1) * (2 * (t : ℤ) + 1)) % 2 = 1 := by
    rw [show (2 * a + 1) * (2 * (t : ℤ) + 1) = 2 * (2 * a * t + a + t) + 1 by ring]
    omega
  omega

/-- Nearest integer `x_j = ⌊2 ^ m j / r + 1 / 2⌋` (`eq:nearestinteger`, `main.tex:240`). -/
noncomputable def nearestFreq (m r j : ℕ) : ℤ :=
  ⌊(2 : ℝ) ^ m * (j : ℝ) / (r : ℝ) + 1 / 2⌋

/-- Explicit formula for `nearestFreq` (`eq:nearestinteger`). -/
theorem nearestFreq_eq (m r j : ℕ) :
    nearestFreq m r j = ⌊(2 : ℝ) ^ m * (j : ℝ) / (r : ℝ) + 1 / 2⌋ := by
  rfl

/-- Strict nearest-integer bound `|x_j - j * 2 ^ m / r| < 1 / 2` (`eq:LocusMaximum`). -/
theorem abs_nearestFreq_sub_lt_half {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) (j : ℕ) :
    |(nearestFreq m r j : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))| < 1 / 2 := by
  rw [nearestFreq_eq, abs_lt]
  set y : ℝ := (2 : ℝ) ^ m * (j : ℝ) / (r : ℝ) with hy_def
  have hy_eq : (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)) = y := by simp [hy_def]; ring
  rw [hy_eq]
  have hle : (⌊y + 1 / 2⌋ : ℝ) ≤ y + 1 / 2 := Int.floor_le _
  have hlt : y + 1 / 2 < (⌊y + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hne : y ≠ ((⌊y + 1 / 2⌋ - 1 : ℤ) : ℝ) + 1 / 2 := by
    have := pow_mul_div_ne_half_int hr hm (j : ℤ) (⌊y + 1 / 2⌋ - 1)
    simpa [hy_def] using this
  constructor
  · linarith
  · have hstrict : (⌊y + 1 / 2⌋ : ℝ) < y + 1 / 2 := by
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hne
        push_cast
        linarith
    linarith

/-- Uniqueness of `nearestFreq`: any integer `x` with `|x - j * 2^m / r| < 1/2` equals `x_j`. -/
theorem eq_nearestFreq_of_abs_sub_lt_half {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) {j : ℕ} {x : ℤ}
    (hx : |(x : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))| < 1 / 2) :
    x = nearestFreq m r j := by
  have hxj := abs_nearestFreq_sub_lt_half hr hm j
  rw [abs_lt] at hx hxj
  have hdiff : |(x : ℝ) - (nearestFreq m r j : ℝ)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hZ : |x - nearestFreq m r j| < 1 := by exact_mod_cast hdiff
  rw [abs_lt] at hZ
  omega

/-- Continued-fraction recovery (`main.tex:252-255`): if `2 ^ m > r ^ 2` and
`|x - j * 2 ^ m / r| < 1 / 2`, then the reduced fraction `j / r` is a continued-fraction
convergent of `x / 2 ^ m`. -/
theorem exists_convergent_eq_div {m r j : ℕ} (hr : 0 < r) (hm : (r : ℝ) ^ 2 < (2 : ℝ) ^ m)
    {x : ℤ} (hx : |(x : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))| < 1 / 2) :
    ∃ n : ℕ, ((j : ℚ) / (r : ℚ)) = Real.convergent ((x : ℝ) / (2 : ℝ) ^ m) n := by
  apply Real.exists_rat_eq_convergent
  set q : ℚ := (j : ℚ) / (r : ℚ) with hq_def
  have hq_real : (q : ℝ) = (j : ℝ) / (r : ℝ) := by simp [q]
  have hden_le : q.den ≤ r := by
    have hmulQ : q * (r : ℚ) = (j : ℚ) := by
      rw [hq_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')]
    have hnum_den : (q.num : ℚ) * (r : ℚ) = (j : ℚ) * (q.den : ℚ) := by
      have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [hq_eq, div_mul_eq_mul_div, div_eq_iff hden_ne] at hmulQ
      exact hmulQ
    have hZ : q.num * (r : ℤ) = (j : ℤ) * (q.den : ℤ) := by exact_mod_cast hnum_den
    have hdvd_Z : (q.den : ℤ) ∣ q.num * (r : ℤ) := ⟨(j : ℤ), by linarith⟩
    have hdvd_nat : q.den ∣ q.num.natAbs * r := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_Z
      simpa [Int.natAbs_mul] using this
    have hdvd : q.den ∣ r := (q.reduced.symm).dvd_of_dvd_mul_left hdvd_nat
    exact Nat.le_of_dvd hr hdvd
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hden_le_r : (q.den : ℝ) ≤ (r : ℝ) := by exact_mod_cast hden_le
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdist : |(x : ℝ) / (2 : ℝ) ^ m - (q : ℝ)| < 1 / (2 * (2 : ℝ) ^ m) := by
    rw [hq_real]
    have heq : (x : ℝ) / (2 : ℝ) ^ m - (j : ℝ) / (r : ℝ) =
        ((x : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))) / (2 : ℝ) ^ m := by
      field_simp [h2m_pos.ne']
    rw [heq, abs_div, abs_of_pos h2m_pos, div_lt_iff₀ h2m_pos]
    calc
      |(x : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))| < 1 / 2 := hx
      _ = 1 / (2 * (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by field_simp [h2m_pos.ne']
  have hbound : 1 / (2 * (2 : ℝ) ^ m) < 1 / (2 * (q.den : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    have hsq : (q.den : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by nlinarith
    linarith
  exact hdist.trans hbound

/-- Frequency offset `Δ_j = x_j - 2 ^ m j / r` (`eq:Delta`, `main.tex:275`). -/
noncomputable def freqOffset (m r j : ℕ) : ℝ :=
  (nearestFreq m r j : ℝ) - (2 : ℝ) ^ m * (j : ℝ) / (r : ℝ)

/-- Explicit formula for `freqOffset` (`eq:Delta`). -/
theorem freqOffset_eq (m r j : ℕ) :
    freqOffset m r j = (nearestFreq m r j : ℝ) - (2 : ℝ) ^ m * (j : ℝ) / (r : ℝ) := by
  rfl

/-- `Δ_0 = 0` (`main.tex:872`). -/
@[simp]
theorem freqOffset_zero (m r : ℕ) : freqOffset m r 0 = 0 := by
  rw [freqOffset_eq, nearestFreq_eq]
  norm_num

/-- Strict bound `|Δ_j| < 1 / 2` (`eq:LocusMaximum`). -/
theorem abs_freqOffset_lt_half {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) (j : ℕ) :
    |freqOffset m r j| < 1 / 2 := by
  rw [freqOffset_eq]
  simpa [mul_div_assoc, mul_comm ((2 : ℝ) ^ m)] using abs_nearestFreq_sub_lt_half hr hm j

/-- Appendix A reduction `eq:deltajalt` (`main.tex:847-850`):
`Δ_j = ⌊((2^(m - n_r) j mod r_o) / r_o) + 1/2⌋ - (2^(m - n_r) j mod r_o) / r_o`. -/
theorem freqOffset_eq_mod {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) (j : ℕ) :
    freqOffset m r j =
      (⌊(((2 ^ (m - padicValNat 2 r) * j) % oddPart r : ℕ) : ℝ) / (oddPart r : ℝ) +
          1 / 2⌋ : ℝ) -
        (((2 ^ (m - padicValNat 2 r) * j) % oddPart r : ℕ) : ℝ) / (oddPart r : ℝ) := by
  rw [freqOffset_eq, nearestFreq_eq]
  set nr := padicValNat 2 r
  set rOdd := oddPart r
  have hnr : nr < m := padicValNat_two_lt_of_lt_pow hr hm
  have hfac : rOdd * 2 ^ nr = r := oddPart_mul_pow_padicValNat r
  have hrOdd_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast oddPart_pos hr
  have hrat : (2 : ℝ) ^ m * (j : ℝ) / (r : ℝ) =
      ((2 ^ (m - nr) * j : ℕ) : ℝ) / (rOdd : ℝ) := by
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - nr) * (2 : ℝ) ^ nr := by
      rw [← pow_add, Nat.sub_add_cancel hnr.le]
    have hfacR : (r : ℝ) = (rOdd : ℝ) * (2 : ℝ) ^ nr := by exact_mod_cast hfac.symm
    rw [hpow, hfacR]
    push_cast
    have h2nr : (2 : ℝ) ^ nr ≠ 0 := by positivity
    field_simp [hrOdd_pos.ne', h2nr]
  set A := 2 ^ (m - nr) * j
  have hdiv : (A : ℝ) / (rOdd : ℝ) = ((A / rOdd : ℕ) : ℝ) + ((A % rOdd : ℕ) : ℝ) / (rOdd : ℝ) := by
    have hnat : A = rOdd * (A / rOdd) + A % rOdd := (Nat.div_add_mod A rOdd).symm
    have hR : (A : ℝ) = (rOdd : ℝ) * ((A / rOdd : ℕ) : ℝ) + ((A % rOdd : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hR]
    field_simp [hrOdd_pos.ne']
  rw [hrat, hdiv]
  have hfl :
      ⌊((A / rOdd : ℕ) : ℝ) + ((A % rOdd : ℕ) : ℝ) / (rOdd : ℝ) + 1 / 2⌋ =
        ((A / rOdd : ℕ) : ℤ) + ⌊((A % rOdd : ℕ) : ℝ) / (rOdd : ℝ) + 1 / 2⌋ := by
    rw [add_assoc, show ((A / rOdd : ℕ) : ℝ) = (((A / rOdd : ℕ) : ℤ) : ℝ) by norm_cast,
      Int.floor_intCast_add]
  rw [hfl, Int.cast_add, Int.cast_natCast]
  ring

/-- `Δ_j` is periodic in `j` with period `r_o = oddPart r` (`main.tex:279`). -/
theorem freqOffset_periodic {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) (j : ℕ) :
    freqOffset m r (j + oddPart r) = freqOffset m r j := by
  rw [freqOffset_eq_mod hr hm, freqOffset_eq_mod hr hm]
  have hmod : (2 ^ (m - padicValNat 2 r) * (j + oddPart r)) % oddPart r =
      (2 ^ (m - padicValNat 2 r) * j) % oddPart r := by
    rw [mul_add, Nat.add_mul_mod_self_right]
  rw [hmod]

/-- Canonical reduced offset `⌊j / r_o + 1/2⌋ - j / r_o` (`eq:DeltaSimple`, `main.tex:860`). -/
noncomputable def reducedOffset (rOdd j : ℕ) : ℝ :=
  (⌊(j : ℝ) / (rOdd : ℝ) + 1 / 2⌋ : ℝ) - (j : ℝ) / (rOdd : ℝ)

/-- Explicit evaluation of `reducedOffset` on the lower half (`main.tex:864-866`). -/
theorem reducedOffset_eq_of_le_half {rOdd j : ℕ} (hodd : Odd rOdd) (hj : 2 * j < rOdd) :
    reducedOffset rOdd j = -(j : ℝ) / (rOdd : ℝ) := by
  unfold reducedOffset
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by
    rcases hodd with ⟨k, rfl⟩; positivity
  have hfl : ⌊(j : ℝ) / (rOdd : ℝ) + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    constructor
    · positivity
    · have hjR : 2 * (j : ℝ) < (rOdd : ℝ) := by exact_mod_cast hj
      have hdiv : (j : ℝ) / (rOdd : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hr_pos (by norm_num)]; linarith
      linarith
  rw [hfl]
  push_cast
  ring

/-- Upper-half evaluation `Δ_{r_o - j} = + j / r_o` (`main.tex:869`). -/
theorem reducedOffset_sub_eq_of_le_half {rOdd j : ℕ} (hodd : Odd rOdd) (hj0 : 0 < j)
    (hj : 2 * j < rOdd) :
    reducedOffset rOdd (rOdd - j) = (j : ℝ) / (rOdd : ℝ) := by
  unfold reducedOffset
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by
    rcases hodd with ⟨k, rfl⟩; positivity
  have hj_le : j ≤ rOdd := by omega
  have hsub : ((rOdd - j : ℕ) : ℝ) / (rOdd : ℝ) = 1 - (j : ℝ) / (rOdd : ℝ) := by
    rw [Nat.cast_sub hj_le]
    field_simp [hr_pos.ne']
  have hfl : ⌊((rOdd - j : ℕ) : ℝ) / (rOdd : ℝ) + 1 / 2⌋ = 1 := by
    rw [hsub, Int.floor_eq_iff]
    have hjR : 2 * (j : ℝ) < (rOdd : ℝ) := by exact_mod_cast hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
    have hdiv1 : 0 < (j : ℝ) / (rOdd : ℝ) := div_pos hj_pos hr_pos
    have hdiv2 : (j : ℝ) / (rOdd : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hr_pos (by norm_num)]; linarith
    constructor <;> push_cast <;> linarith
  rw [hfl, hsub]
  push_cast
  ring

/-- Helper: bijection from `Finset.range rOdd` to `absLeastResidues rOdd` representing
`reducedOffset rOdd j = k / rOdd` (`main.tex:860-873`). -/
private theorem sum_range_reducedOffset_eq_sum_absLeastResidues {rOdd : ℕ} (hodd : Odd rOdd)
    (F : ℝ → ℝ) :
    ∑ j ∈ Finset.range rOdd, F (reducedOffset rOdd j) =
      ∑ k ∈ absLeastResidues (rOdd : ℝ), F ((k : ℝ) / (rOdd : ℝ)) := by
  rcases hodd with ⟨h, rfl⟩
  have hfl : ⌊((2 * h + 1 : ℕ) : ℝ) / 2⌋₊ = h := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> push_cast <;> linarith
  rw [absLeastResidues_eq, hfl]
  refine Finset.sum_bij (fun j _ ↦ if j ≤ h then -(j : ℤ) else ((2 * h + 1 - j : ℕ) : ℤ))
    ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    split_ifs <;> omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    split_ifs at heq <;> omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hk0 : k ≤ 0
    · refine ⟨(-k).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      split_ifs <;> omega
    · refine ⟨2 * h + 1 - k.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      split_ifs <;> omega
  · intro j hj
    rw [Finset.mem_range] at hj
    have hodd' : Odd (2 * h + 1) := ⟨h, rfl⟩
    split_ifs with hle
    · rw [reducedOffset_eq_of_le_half hodd' (by omega)]
      push_cast
      rfl
    · have hj' : 0 < 2 * h + 1 - j := by omega
      have hlt' : 2 * (2 * h + 1 - j) < 2 * h + 1 := by omega
      have hsub : 2 * h + 1 - (2 * h + 1 - j) = j := by omega
      have hev := reducedOffset_sub_eq_of_le_half hodd' hj' hlt'
      rw [hsub] at hev
      rw [hev]
      push_cast
      rfl

/-- Appendix A master summation reduction (`eq:reducedPtotal`, `main.tex:288-308, 838-873`):
for any function `F : ℝ → ℝ`, summing `F (Δ_j)` over `j ∈ {1, …, r - 1}` collapses to
`(r / r_o) * ∑_{k ∈ 𝔅[r_o]} F (k / r_o) - F 0`. -/
theorem sum_Ico_freqOffset_eq {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) (F : ℝ → ℝ) :
    ∑ j ∈ Finset.Ico 1 r, F (freqOffset m r j) =
      ((r / oddPart r : ℕ) : ℝ) *
        (∑ k ∈ absLeastResidues (oddPart r : ℝ), F ((k : ℝ) / (oddPart r : ℝ))) - F 0 := by
  set rOdd := oddPart r with hrOdd_def
  set nr := padicValNat 2 r
  have hrOdd_pos : 0 < rOdd := oddPart_pos hr
  have hodd : Odd rOdd := odd_oddPart hr
  have hfac : rOdd * 2 ^ nr = r := oddPart_mul_pow_padicValNat r
  have hq_eq : r / rOdd = 2 ^ nr := by
    rw [← hfac, Nat.mul_div_cancel_left _ hrOdd_pos]
  -- Step 1: Add back `j = 0` so the sum runs over `Finset.range r`.
  have hadd0 :
      ∑ j ∈ Finset.Ico 1 r, F (freqOffset m r j) =
        (∑ j ∈ Finset.range r, F (freqOffset m r j)) - F 0 := by
    have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), freqOffset_zero]
    ring
  rw [hadd0]
  congr 1
  -- Step 2: Partition `range r = range (2^nr * rOdd)` into `2^nr` blocks of length `rOdd`.
  have hblock :
      ∑ j ∈ Finset.range r, F (freqOffset m r j) =
        ((2 ^ nr : ℕ) : ℝ) * ∑ j ∈ Finset.range rOdd, F (freqOffset m r j) := by
    have hper : ∀ t j : ℕ, freqOffset m r (j + t * rOdd) = freqOffset m r j := by
      intro t
      induction t with
      | zero => intro j; simp
      | succ t ih =>
        intro j
        rw [show j + (t + 1) * rOdd = (j + t * rOdd) + rOdd by ring,
          freqOffset_periodic hr hm, ih]
    have hbij :
        ∑ j ∈ Finset.range r, F (freqOffset m r j) =
          ∑ p ∈ Finset.range (2 ^ nr) ×ˢ Finset.range rOdd,
            F (freqOffset m r (p.2 + p.1 * rOdd)) := by
      refine Finset.sum_bij (fun j _ ↦ (j / rOdd, j % rOdd)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨?_, Nat.mod_lt j hrOdd_pos⟩
        rw [Nat.div_lt_iff_lt_mul hrOdd_pos]
        linarith
      · intro j₁ _ j₂ _ heq
        have h1 : j₁ / rOdd = j₂ / rOdd := congrArg Prod.fst heq
        have h2 : j₁ % rOdd = j₂ % rOdd := congrArg Prod.snd heq
        have hd1 : rOdd * (j₁ / rOdd) + j₁ % rOdd = j₁ := Nat.div_add_mod j₁ rOdd
        have hd2 : rOdd * (j₂ / rOdd) + j₂ % rOdd = j₂ := Nat.div_add_mod j₂ rOdd
        rw [h1, h2] at hd1
        exact hd1.symm.trans hd2
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        refine ⟨p.2 + p.1 * rOdd, Finset.mem_range.mpr ?_, ?_⟩
        · nlinarith
        · ext
          · simp only [Nat.add_mul_div_right _ _ hrOdd_pos, Nat.div_eq_of_lt hp.2, zero_add]
          · simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
      · intro j _
        congr 2
        have hdiv : rOdd * (j / rOdd) + j % rOdd = j := Nat.div_add_mod j rOdd
        change j = j % rOdd + (j / rOdd) * rOdd
        linarith
    rw [hbij, Finset.sum_product]
    simp_rw [hper, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hq_eq, hblock]
  congr 1
  -- Step 3: Change variables `j ↦ (2 ^ (m - nr) * j) % rOdd` on `range rOdd`.
  have hcop : Nat.Coprime (2 ^ (m - nr)) rOdd := by
    rw [hrOdd_def, oddPart_eq]
    exact (Nat.coprime_ordCompl Nat.prime_two hr.ne').pow_left _
  have hperm :
      ∑ j ∈ Finset.range rOdd, F (freqOffset m r j) =
        ∑ j ∈ Finset.range rOdd, F (reducedOffset rOdd j) := by
    refine Finset.sum_bij (fun j _ ↦ (2 ^ (m - nr) * j) % rOdd) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hrOdd_pos)
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      have hmod : 2 ^ (m - nr) * j₁ ≡ 2 ^ (m - nr) * j₂ [MOD rOdd] := heq
      have hmod' : j₁ ≡ j₂ [MOD rOdd] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod'
      exact hmod'
    · intro b hb
      rw [Finset.mem_range] at hb
      have : NeZero rOdd := ⟨hrOdd_pos.ne'⟩
      let u : (ZMod rOdd)ˣ := ZMod.unitOfCoprime (2 ^ (m - nr)) hcop
      let a : ℕ := (u⁻¹.val * (b : ZMod rOdd)).val
      refine ⟨a, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hZ : (((2 ^ (m - nr) * a) : ℕ) : ZMod rOdd) = (b : ZMod rOdd) := by
        rw [Nat.cast_mul]
        have ha : (a : ZMod rOdd) = u⁻¹.val * (b : ZMod rOdd) := ZMod.natCast_zmod_val _
        have hu : ((2 ^ (m - nr) : ℕ) : ZMod rOdd) = u.val := by
          simp [u, ZMod.coe_unitOfCoprime]
        rw [ha, hu, ← mul_assoc, Units.mul_inv, one_mul]
      have hv := congrArg ZMod.val hZ
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hb] at hv
      exact hv
    · intro j _
      rw [freqOffset_eq_mod hr hm j]
      rfl
  rw [hperm, sum_range_reducedOffset_eq_sum_absLeastResidues hodd]

/-- Exact formula `eq:Ptotq0` (`main.tex:305-307`) for the `q = 0` sum over nearest frequencies
`x_j`, valid for any `m` with `r < 2 ^ m`. -/
theorem sum_condMeasureProb_nearestFreq_eq {m r k : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) :
    ∑ j ∈ Finset.Ico 1 r, condMeasureProb m r k (nearestFreq m r j : ℝ) =
      ((r : ℝ) / (2 : ℝ) ^ m) *
        (((oddPart r : ℝ)⁻¹ *
            ∑ j ∈ absLeastResidues (oddPart r : ℝ),
              structureFactor m r k ((j : ℝ) / (oddPart r : ℝ))) -
          (r : ℝ)⁻¹ * structureFactor m r k 0) := by
  have hrew : ∀ j ∈ Finset.Ico 1 r,
      condMeasureProb m r k (nearestFreq m r j : ℝ) =
        ((2 : ℝ) ^ m)⁻¹ * structureFactor m r k (freqOffset m r j) := by
    intro j _
    rw [condMeasureProb_eq, div_eq_inv_mul]
    congr 1
    have hx : (nearestFreq m r j : ℝ) =
        freqOffset m r j + (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)) := by
      rw [freqOffset_eq]; ring
    rw [hx, show (j : ℝ) = ((j : ℤ) : ℝ) by norm_cast,
      structureFactor_add_int_mul_period hr.ne']
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
    sum_Ico_freqOffset_eq hr hm (structureFactor m r k)]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hrOdd_pos : (0 : ℝ) < (oddPart r : ℝ) := by exact_mod_cast oddPart_pos hr
  have hdiv : ((r / oddPart r : ℕ) : ℝ) = (r : ℝ) / (oddPart r : ℝ) :=
    Nat.cast_div (oddPart_dvd r) hrOdd_pos.ne'
  rw [hdiv]
  field_simp [hr_pos.ne', hrOdd_pos.ne']

end Papers.arxiv_2111_13856
