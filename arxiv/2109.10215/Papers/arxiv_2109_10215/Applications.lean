module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Average-Case
   Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation",
   arXiv:2109.10215, https://arxiv.org/abs/2109.10215, DOI:
   https://doi.org/10.22331/q-2022-12-07-872. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10215.PhaseEstimation
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Period-Finding and Amplitude Estimation, plus Non-Vacuity Witnesses

This module formalizes Section 4 of Noah Linden and Ronald de Wolf, *Average-Case Verification of
the Quantum Fourier Transform Enables Worst-Case Phase Estimation* (`arXiv:2109.10215`), together
with concrete non-degenerate joint-hypothesis witnesses for the main theorems.

## Main definitions

* `Papers.arxiv_2109_10215.shiftUnitary`: the `+1 mod 2^n` unitary `U |x⟩ = |x + 1 mod N⟩`
  (`main.tex:428`).
* `Papers.arxiv_2109_10215.invQftBasis`: the eigenbasis `F_N⁻¹ |j⟩` of `shiftUnitary`.
* `Papers.arxiv_2109_10215.periodicCount`, `periodicState`: the periodic state
  `|π_s⟩ = p^{-1/2} ∑_{z=0}^{p-1} |s + z r⟩` (`main.tex:420`).
* `Papers.arxiv_2109_10215.reflectKet`, `pauliZOnSecond`, `groverUnitary`: the Brassard et al.
  amplitude-estimation iterate `U = A R_0 A⁻¹ (I ⊗ Z)` (`main.tex:472`).
* `Papers.arxiv_2109_10215.angleEstimate`: folding a phase estimate `k / 2^n ∈ [0, 1)` to
  `π · min(k / 2^n, 1 - k / 2^n) ∈ [0, π / 2]` (`main.tex:487`).
* `Papers.arxiv_2109_10215.noisyInvQft`: an explicit mixed (non-unitary for `p ∈ (0, 1)`) CPTP
  channel with exact average infidelity `p`.

## Main results

* `shiftUnitary_invQftBasis`: `U (F_N⁻¹ |j⟩) = ω_N^j (F_N⁻¹ |j⟩)` (`main.tex:430`).
* `qft_periodicState_apply`: exact Fourier expansion of `|π_s⟩` (`main.tex:435-438`).
* `norm_sq_qft_periodicState_of_dvd`, `norm_sq_qft_periodicState_ge`: squared amplitudes in the
  exact (`r ∣ 2^n`) and general cases (`main.tex:441-450`).
* `periodFinding_imperfectQFT_reduction`, `periodFinding_dvd_imperfectQFT`: period-finding
  success-probability preservation by factor `1 - η` under an average-case-correct inverse QFT
  (`main.tex:457-459`).
* `groverUnitary_eigenvector_pos`, `groverUnitary_eigenvector_neg`,
  `amplitudeInit_eq_sum_eigenvectors`: spectral decomposition of `U = A R_0 A⁻¹ (I ⊗ Z)` in the
  2D invariant subspace (`main.tex:475-486`).
* `amplitudeEstimation_bound`, `amplitudeEstimation_sin_bound`: worst-case error bound for
  amplitude estimation with an average-case-correct inverse QFT (`main.tex:490-491`).
* `noisyInvQft_avgInfidelity`, `witness_main_theorems_nonvacuous`,
  `witness_amplitudeEstimation_nonvacuous`: unconditional non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2109_10215

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder ComplexOrder Real

/-! ### Section 4.1: Period-finding -/

section PeriodFinding

/-- The `+1 mod 2^n` shift unitary `U |x⟩ = |x + 1 mod 2^n⟩` (`main.tex:428`). -/
noncomputable def shiftUnitary (n : ℕ) : unitaryGroup (ZMod (2 ^ n)) ℂ :=
  let σ : Equiv.Perm (ZMod (2 ^ n)) := Equiv.addRight (1 : ZMod (2 ^ n))
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]⟩

/-- Action of `shiftUnitary n` on computational basis states: `U |x⟩ = |x + 1⟩`. -/
theorem unitaryEquiv_shiftUnitary_ket (n : ℕ) (x : ZMod (2 ^ n)) :
    unitaryEquiv (shiftUnitary n) (ket x) = ket (x + 1) := by
  ext y
  rw [unitaryEquiv_apply, shiftUnitary, permMatrix_mulVec]
  simp only [Function.comp_apply, ket_apply, Equiv.Perm.inv_eq_iff_eq, Equiv.coe_addRight]

/-- Action of `shiftUnitary n` on an arbitrary state vector: `(U ψ)_y = ψ_{y - 1}`. -/
theorem unitaryEquiv_shiftUnitary_apply (n : ℕ) (ψ : EuclideanSpace ℂ (ZMod (2 ^ n)))
    (y : ZMod (2 ^ n)) :
    (unitaryEquiv (shiftUnitary n) ψ).ofLp y = ψ.ofLp (y - 1) := by
  rw [unitaryEquiv_apply, shiftUnitary, permMatrix_mulVec]
  simp [Function.comp_apply, sub_eq_add_neg]

/-- The inverse-Fourier basis states `F_N⁻¹ |j⟩`, forming the eigenbasis of `shiftUnitary n`. -/
noncomputable def invQftBasis (n : ℕ) (j : ZMod (2 ^ n)) : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
  unitaryEquiv (qft (2 ^ n))⁻¹ (ket j)

/-- Explicit amplitudes of `F_N⁻¹ |j⟩`: `(F_N⁻¹ |j⟩)_x = exp(-2πi x j / 2^n) / √(2^n)`. -/
theorem invQftBasis_apply (n : ℕ) (j x : ZMod (2 ^ n)) :
    (invQftBasis n j).ofLp x =
      Complex.exp (-(2 * π * Complex.I * x.val * j.val / (2 ^ n : ℕ))) / Real.sqrt (2 ^ n : ℕ) := by
  rw [invQftBasis, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single j]
  · simp only [ket_apply, ↓reduceIte, mul_one]
    have hinv : (((qft (2 ^ n))⁻¹ : unitaryGroup (ZMod (2 ^ n)) ℂ) : Matrix _ _ ℂ) x j =
        star ((qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) j x) := rfl
    rw [hinv, qft_apply_eq_exp, Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  · intro y _ hyj
    simp [ket_apply, hyj]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The states `{F_N⁻¹ |j⟩}` form an orthonormal basis. -/
theorem orthonormal_invQftBasis (n : ℕ) : Orthonormal ℂ (invQftBasis n) := by
  have hket : Orthonormal ℂ (fun j : ZMod (2 ^ n) ↦ ket j) := by
    rw [orthonormal_iff_ite]
    intro a b
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, eq_comm]
  rw [orthonormal_iff_ite]
  intro a b
  rw [invQftBasis, invQftBasis, LinearIsometryEquiv.inner_map_map]
  exact orthonormal_iff_ite.mp hket a b

/-- **Eigenstates of the shift operator (`main.tex:430`)**:
`shiftUnitary n (F_N⁻¹ |j⟩) = exp(2πi j / 2^n) • (F_N⁻¹ |j⟩)`. -/
theorem shiftUnitary_invQftBasis (n : ℕ) (j : ZMod (2 ^ n)) :
    unitaryEquiv (shiftUnitary n) (invQftBasis n j) =
      Complex.exp (2 * π * Complex.I * ((j.val : ℝ) / (2 ^ n : ℕ))) • invQftBasis n j := by
  ext x
  rw [unitaryEquiv_shiftUnitary_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    invQftBasis_apply, invQftBasis_apply, mul_div_assoc', ← Complex.exp_add]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ ((x - 1).val : ℤ) - ((x.val : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨-(q * (j.val : ℤ)), ?_⟩
  have hqC : (((x - 1).val : ℂ)) = (x.val : ℂ) - 1 + ((2 ^ n : ℕ) : ℂ) * (q : ℂ) := by
    have : (((x - 1).val : ℤ) : ℂ) = ((x.val : ℤ) - 1 + ((2 ^ n : ℕ) : ℤ) * q : ℂ) := by
      exact_mod_cast (show ((x - 1).val : ℤ) = (x.val : ℤ) - 1 + ((2 ^ n : ℕ) : ℤ) * q by omega)
    simpa using this
  have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
  rw [hqC]
  push_cast
  field_simp [hNne]
  ring

/-- Number `p = |{z : 0 ≤ s + z r < 2^n}|` of computational basis states in `|π_s⟩`
(`main.tex:422`). -/
def periodicCount (n r s : ℕ) : ℕ :=
  (2 ^ n - 1 - s) / r + 1

/-- `periodicCount n r s ≥ 1`. -/
theorem periodicCount_pos (n r s : ℕ) : 0 < periodicCount n r s :=
  Nat.succ_pos _

/-- For `0 < r` and `s < 2^n`, `z < periodicCount n r s ↔ s + z * r < 2^n`. -/
theorem lt_periodicCount_iff {n r s z : ℕ} (hr : 0 < r) (hs : s < 2 ^ n) :
    z < periodicCount n r s ↔ s + z * r < 2 ^ n := by
  unfold periodicCount
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr]
  omega

/-- When `r ∣ 2^n` and `s < r`, `periodicCount n r s = 2^n / r`. -/
theorem periodicCount_of_dvd {n r s : ℕ} (hdvd : r ∣ 2 ^ n) (hs : s < r) :
    periodicCount n r s = 2 ^ n / r := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    subst this
    have := (Nat.two_pow_pos n).ne'
    omega
  unfold periodicCount
  have hsub : 2 ^ n - 1 - s = r * (q - 1) + (r - 1 - s) := by
    have h2 : r * q = r * (q - 1) + r := by
      cases q with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  have hrem : r - 1 - s < r := by omega
  rw [hsub, Nat.mul_add_div hr, Nat.div_eq_of_lt hrem, add_zero, hq, Nat.mul_div_cancel_left q hr]
  omega

/-- The periodic state `|π_s⟩ = p^{-1/2} ∑_{z=0}^{p-1} |s + z r⟩` (`main.tex:420`). -/
noncomputable def periodicState (n r s : ℕ) : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
  ((Real.sqrt (periodicCount n r s))⁻¹ : ℂ) •
    ∑ z ∈ Finset.range (periodicCount n r s), ket ((s + z * r : ℕ) : ZMod (2 ^ n))

/-- The periodic state `|π_s⟩` is normalized whenever `0 < r` and `s < 2^n`. -/
theorem norm_periodicState (n r s : ℕ) (hr : 0 < r) (hs : s < 2 ^ n) :
    ‖periodicState n r s‖ = 1 := by
  have hinj : ∀ z₁ ∈ Finset.range (periodicCount n r s),
      ∀ z₂ ∈ Finset.range (periodicCount n r s),
        ((s + z₁ * r : ℕ) : ZMod (2 ^ n)) = ((s + z₂ * r : ℕ) : ZMod (2 ^ n)) → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : s + z₁ * r < 2 ^ n := (lt_periodicCount_iff hr hs).mp (Finset.mem_range.mp hz₁)
    have h2 : s + z₂ * r < 2 ^ n := (lt_periodicCount_iff hr hs).mp (Finset.mem_range.mp hz₂)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact mul_right_cancel₀ hr.ne' (Nat.add_left_cancel hval)
  have hsum_norm :
      ‖∑ z ∈ Finset.range (periodicCount n r s),
          ket ((s + z * r : ℕ) : ZMod (2 ^ n))‖ ^ 2 = (periodicCount n r s : ℝ) := by
    rw [← @inner_self_eq_norm_sq ℂ, inner_sum]
    have hterm : ∀ z₁ ∈ Finset.range (periodicCount n r s),
        inner ℂ (∑ z₂ ∈ Finset.range (periodicCount n r s),
            ket ((s + z₂ * r : ℕ) : ZMod (2 ^ n)))
          (ket ((s + z₁ * r : ℕ) : ZMod (2 ^ n))) = (1 : ℂ) := by
      intro z₁ hz₁
      rw [sum_inner, Finset.sum_eq_single z₁]
      · simp
      · intro z₂ hz₂ hne
        have hkne : ((s + z₂ * r : ℕ) : ZMod (2 ^ n)) ≠ ((s + z₁ * r : ℕ) : ZMod (2 ^ n)) :=
          fun h ↦ hne (hinj z₂ hz₂ z₁ hz₁ h)
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp only [Pi.star_apply, ket_apply]
        split_ifs with h1 h2
        · exact absurd (h2.symm.trans h1) hkne
        · simp
        · simp
        · simp
      · intro h
        exact absurd hz₁ h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    simp
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [periodicState, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsum_norm]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (periodicCount_pos n r s).ne')

/-- Expansion of `|π_s⟩` in the eigenbasis `F_N⁻¹ |j⟩` of `shiftUnitary n` (`main.tex:433-438`). -/
theorem periodicState_eq_sum_invQftBasis (n r s : ℕ) :
    periodicState n r s =
      ∑ j : ZMod (2 ^ n),
        (unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j • invQftBasis n j := by
  let v := unitaryEquiv (qft (2 ^ n)) (periodicState n r s)
  have hinv : unitaryEquiv (qft (2 ^ n))⁻¹ v = periodicState n r s :=
    invQft_qft_apply n (periodicState n r s)
  conv_lhs => rw [← hinv, ← sum_smul_ket v, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, invQftBasis]

/-- **Exact QFT amplitude of `|π_s⟩` (`main.tex:438`)**:
`(F_N |π_s⟩)_j = (ω_N^{j s} / √(p N)) ∑_{z=0}^{p-1} ω_N^{j z r}`. -/
theorem qft_periodicState_apply (n r s : ℕ) (hr : 0 < r) (hs : s < 2 ^ n) (j : ZMod (2 ^ n)) :
    (unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j =
      Complex.exp (2 * π * Complex.I * j.val * s / (2 ^ n : ℕ)) /
          (Real.sqrt (periodicCount n r s) * Real.sqrt (2 ^ n : ℕ)) *
        ∑ z ∈ Finset.range (periodicCount n r s),
          Complex.exp (2 * π * Complex.I * j.val * z * r / (2 ^ n : ℕ)) := by
  rw [periodicState, map_smul, map_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ z ∈ Finset.range (periodicCount n r s),
      (unitaryEquiv (qft (2 ^ n)) (ket ((s + z * r : ℕ) : ZMod (2 ^ n)))).ofLp j =
        Complex.exp (2 * π * Complex.I * j.val * s / (2 ^ n : ℕ)) *
          Complex.exp (2 * π * Complex.I * j.val * z * r / (2 ^ n : ℕ)) /
            Real.sqrt (2 ^ n : ℕ) := by
    intro z hz
    have hlt : s + z * r < 2 ^ n := (lt_periodicCount_iff hr hs).mp (Finset.mem_range.mp hz)
    have hfb : unitaryEquiv (qft (2 ^ n)) (ket ((s + z * r : ℕ) : ZMod (2 ^ n))) =
        fourierBasis n ((s + z * r : ℕ) : ZMod (2 ^ n)) := by
      ext y
      rw [unitaryEquiv_apply, mulVec, dotProduct,
        Finset.sum_eq_single ((s + z * r : ℕ) : ZMod (2 ^ n))]
      · simp only [ket_apply, ↓reduceIte, mul_one, qft_apply_eq_exp, fourierBasis_apply]
      · intro a _ ha
        simp only [ket_apply, ha, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hfb, fourierBasis_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- **Exact period-dividing case (`main.tex:441`)**: if `r ∣ 2^n` and `s < r`, then
`|(F_N |π_s⟩)_j|² = 1 / r` when `2^n / r ∣ j.val` and `0` otherwise. -/
theorem norm_sq_qft_periodicState_of_dvd (n r s : ℕ) (hdvd : r ∣ 2 ^ n) (hs : s < r)
    (j : ZMod (2 ^ n)) :
    ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 =
      if 2 ^ n / r ∣ j.val then (r : ℝ)⁻¹ else 0 := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hsN : s < 2 ^ n :=
    lt_of_lt_of_le hs (Nat.le_of_dvd (Nat.two_pow_pos n) hdvd)
  have hp : periodicCount n r s = 2 ^ n / r := periodicCount_of_dvd hdvd hs
  rw [qft_periodicState_apply n r s hr hsN j, hp]
  let p : ℕ := 2 ^ n / r
  have hp_mul : p * r = 2 ^ n := Nat.div_mul_cancel hdvd
  have hp_pos : 0 < p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.two_pow_pos n) hdvd) hr
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * j.val * r / (2 ^ n : ℕ))
  have hsum_eq :
      (∑ z ∈ Finset.range p, Complex.exp (2 * π * Complex.I * j.val * z * r / (2 ^ n : ℕ))) =
        ∑ z ∈ Finset.range p, ζ ^ z := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum_eq]
  have hζ_iff : ζ = 1 ↔ p ∣ j.val := by
    constructor
    · intro h1
      rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
        Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 : ℂ) * π * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
      have hq' : ((j.val * r : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) * (q : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have hNne2 : (2 : ℂ) ^ n ≠ 0 := by positivity
        have hq2 :
            2 * ↑π * Complex.I * ↑j.val * ↑r / (2 : ℂ) ^ n =
              (q : ℂ) * (2 * ↑π * Complex.I) := by
          simpa using hq
        have hq3 := (div_eq_iff hNne2).mp hq2
        push_cast
        linear_combination hq3
      have hqZ : ((j.val * r : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) * q := by exact_mod_cast hq'
      have hq0 : (0 : ℤ) ≤ q := by
        have hpos : (0 : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
          exact_mod_cast Nat.two_pow_pos n
        nlinarith
      refine ⟨q.toNat, ?_⟩
      have hqN : j.val * r = p * r * q.toNat := by
        have h1 : ((j.val * r : ℕ) : ℤ) = ((p * r * q.toNat : ℕ) : ℤ) := by
          rw [hqZ, hp_mul]
          push_cast
          rw [Int.toNat_of_nonneg hq0]
        exact_mod_cast h1
      have : j.val * r = p * q.toNat * r := by linarith
      exact mul_right_cancel₀ hr.ne' this
    · rintro ⟨q, hq⟩
      dsimp only [ζ]
      rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(q : ℤ), ?_⟩
      have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
      have hcast : ((j.val : ℂ) * (r : ℂ)) = ((2 ^ n : ℕ) : ℂ) * (q : ℂ) := by
        have : j.val * r = 2 ^ n * q := by
          calc j.val * r = p * q * r := by rw [hq]
            _ = p * r * q := by ring
            _ = 2 ^ n * q := by rw [hp_mul]
        exact_mod_cast this
      field_simp [hNne]
      push_cast at hcast ⊢
      linear_combination 2 * ↑π * Complex.I * hcast
  split_ifs with hdiv
  · have hζ1 : ζ = 1 := hζ_iff.mpr hdiv
    rw [hζ1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, norm_mul,
      norm_div, Complex.norm_natCast]
    have hexp : ‖Complex.exp (2 * π * Complex.I * j.val * s / (2 ^ n : ℕ))‖ = 1 := by
      have harg :
          2 * π * Complex.I * (j.val : ℂ) * (s : ℂ) / ((2 ^ n : ℕ) : ℂ) =
            ((2 * π * (j.val : ℝ) * (s : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
      mul_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hpR : (p : ℝ) * (r : ℝ) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hp_mul
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    field_simp [hpne, hrne, hNpos.ne']
    change (p : ℝ) ^ 2 * (r : ℝ) = (p : ℝ) * ((2 ^ n : ℕ) : ℝ)
    nlinarith [hpR]
  · have hζne : ζ ≠ 1 := fun h ↦ hdiv (hζ_iff.mp h)
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(j.val : ℤ), ?_⟩
      have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
      have hpC : (p : ℂ) * (r : ℂ) = ((2 ^ n : ℕ) : ℂ) := by exact_mod_cast hp_mul
      field_simp [hNne]
      push_cast at hpC ⊢
      linear_combination 2 * ↑π * Complex.I * (j.val : ℂ) * hpC
    rw [geom_sum_eq hζne, hζp, sub_self, zero_div, mul_zero, norm_zero, zero_pow two_ne_zero]

/-- **General amplitude lower bound (`main.tex:445-450`)**: if `j = c N / r + δ` with `δ ≠ 0` and
`p |δ| r ≤ N / 2`, then `|(F_N |π_s⟩)_j|² ≥ 4 p / (π² N)`. -/
theorem norm_sq_qft_periodicState_ge (n r s c : ℕ) (hr : 0 < r) (hs : s < 2 ^ n)
    (j : ZMod (2 ^ n)) {δ : ℝ} (hδ_eq : (j.val : ℝ) = (c : ℝ) * (2 ^ n : ℕ) / (r : ℝ) + δ)
    (hδ_ne : δ ≠ 0)
    (hsmall : (periodicCount n r s : ℝ) * |δ| * (r : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) / 2) :
    4 * (periodicCount n r s : ℝ) / (π ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤
      ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 := by
  let p : ℕ := periodicCount n r s
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (periodicCount_pos n r s)
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ_ne
  have hsmall_one : |δ| * (r : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) / 2 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast periodicCount_pos n r s
    nlinarith
  rw [qft_periodicState_apply n r s hr hs j]
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * (δ * (r : ℝ) / (2 ^ n : ℕ)))
  have hexp_eq :
      Complex.exp (2 * π * Complex.I * j.val * r / (2 ^ n : ℕ)) = ζ := by
    dsimp only [ζ]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(c : ℤ), ?_⟩
    have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
    have hrne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hδC : ((j.val : ℝ) : ℂ) = (c : ℂ) * ((2 ^ n : ℕ) : ℂ) / (r : ℂ) + (δ : ℂ) := by
      rw [hδ_eq]
      push_cast
      rfl
    simp only [Complex.ofReal_natCast] at hδC
    rw [hδC]
    push_cast
    field_simp [hNne, hrne]
    ring
  have hsum_eq :
      (∑ z ∈ Finset.range p, Complex.exp (2 * π * Complex.I * j.val * z * r / (2 ^ n : ℕ))) =
        ∑ z ∈ Finset.range p, ζ ^ z := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← hexp_eq, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
      Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨q, hq⟩ := h1
    have h2piI : (2 : ℂ) * π * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq' : ((δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) = (q : ℂ) := by
      apply mul_left_cancel₀ h2piI
      push_cast at hq ⊢
      linear_combination hq
    have hqR : δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hq'
    have hq_abs : |(q : ℝ)| ≤ 1 / 2 := by
      rw [← hqR, abs_div, abs_mul, abs_of_pos hrpos, abs_of_pos hNpos, div_le_iff₀ hNpos]
      linarith
    have hq0 : q = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    rw [hq0, Int.cast_zero, div_eq_zero_iff] at hqR
    have h0 : δ * (r : ℝ) = 0 := hqR.resolve_right hNpos.ne'
    exact hδ_ne ((mul_eq_zero.mp h0).resolve_right hrpos.ne')
  have hζp :
      ζ ^ p = Complex.exp (2 * π * Complex.I *
        (((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hζ_cast :
      ζ = Complex.exp (2 * π * Complex.I * ((δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) := by
    dsimp only [ζ]
    congr 1
    push_cast
    ring
  rw [hsum_eq, geom_sum_eq hζ_ne, hζp, hζ_cast, norm_mul, norm_div, norm_div]
  have hexp1 : ‖Complex.exp (2 * π * Complex.I * j.val * s / (2 ^ n : ℕ))‖ = 1 := by
    have harg :
        2 * π * Complex.I * (j.val : ℂ) * (s : ℂ) / ((2 ^ n : ℕ) : ℂ) =
          ((2 * π * (j.val : ℝ) * (s : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    norm_exp_two_pi_I_sub_one, norm_exp_two_pi_I_sub_one, mul_div_mul_left _ _ two_ne_zero,
    mul_pow, div_pow, div_pow, mul_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), sq_abs, sq_abs]
  -- Apply `(2 / π) x ≤ sin x` to numerator and `|sin y| ≤ |y|` to denominator.
  have hnum_arg0 : 0 ≤ π * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by positivity
  have hnum_arg_le : π * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤ π / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hNpos (by positivity)]
    nlinarith [Real.pi_pos]
  have hnum_ge :
      (2 * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 ≤
        Real.sin (π * ((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
    have h1 := Real.mul_le_sin hnum_arg0 hnum_arg_le
    have h2 : 2 / π * (π * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
        2 * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
      field_simp [Real.pi_ne_zero]
    have h3 :
        Real.sin (π * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 =
          Real.sin (π * ((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
      rcases le_or_gt 0 δ with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt]
        have harg :
            π * ((p : ℝ) * -δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)) =
              -(π * ((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by ring
        rw [harg, Real.sin_neg, neg_sq]
    rw [← h3]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hden_le :
      Real.sin (π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 ≤
        (π * (|δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
    have h1 := Real.abs_sin_le_abs (x := π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    have hrhs :
        |π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))| ^ 2 =
          (π * (|δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hrpos, abs_of_pos hNpos]
    linarith
  have hden_pos : 0 < Real.sin (π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
    have hsin_ne : Real.sin (π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ≠ 0 := by
      intro hzero
      have harg_ne : δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      have harg_lt : |π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))| < π := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hrpos, abs_of_pos hNpos,
          ← mul_div_assoc, div_lt_iff₀ hNpos]
        nlinarith [Real.pi_pos]
      rw [Real.sin_eq_zero_iff] at hzero
      obtain ⟨z, hz⟩ := hzero
      have hz0 : z = 0 := by
        by_contra hzne
        have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hzne
        have : |π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))| = |(z : ℝ)| * π := by
          rw [← hz, abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      rw [hz0, Int.cast_zero, zero_mul] at hz
      exact harg_ne ((mul_eq_zero.mp hz.symm).resolve_left Real.pi_ne_zero)
    exact sq_pos_of_ne_zero hsin_ne
  have hfrac :
      (2 * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 /
          (π * (|δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 ≤
        Real.sin (π * ((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 /
          Real.sin (π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 :=
    div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
  have hsimp :
      1 / ((p : ℝ) * ((2 ^ n : ℕ) : ℝ)) *
          ((2 * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 /
            (π * (|δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2) =
        4 * (p : ℝ) / (π ^ 2 * ((2 ^ n : ℕ) : ℝ)) := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hp_pos.ne', hNpos.ne', hrpos.ne', hδ_pos.ne', hpi]
    norm_num
  rw [← hsimp]
  exact mul_le_mul_of_nonneg_left hfrac (by positivity)

/-- **Period-finding with an average-case-correct inverse QFT (`main.tex:457-459`)**:
for any set `G` of good outcomes, if ideal phase estimation on `|π_s⟩` with `shiftUnitary n`
succeeds with probability `q = ∑_{j ∈ G} |(F_N |π_s⟩)_j|²`, then randomized phase estimation
using a channel `C` with average infidelity `≤ η` succeeds with probability at least
`q (1 - η)`. -/
theorem periodFinding_imperfectQFT_reduction (n r s : ℕ) (hr : 0 < r) (hs : s < 2 ^ n)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η)
    (G : Finset (ZMod (2 ^ n))) :
    (∑ j ∈ G, ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2) * (1 - η) ≤
      ((randomizedPhaseEstCircuitPMF n C (shiftUnitary n) (periodicState n r s)
          (norm_periodicState n r s hr hs)).toOuterMeasure (G : Set (ZMod (2 ^ n)))).toReal := by
  have hexp := periodicState_eq_sum_invQftBasis n r s
  have hsup := bound_nbits_superposition n C hη (shiftUnitary n) (invQftBasis n)
    (orthonormal_invQftBasis n) (fun j ↦ (unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j)
    (shiftUnitary_invQftBasis n) (by rw [← hexp]; exact norm_periodicState n r s hr hs) G
  simpa only [← hexp] using hsup

/-- **Exact period-finding (`r ∣ 2^n`) with an average-case-correct inverse QFT**:
randomized phase estimation on `|π_s⟩` with `C` (average infidelity `≤ η`) outputs a multiple of
`2^n / r` with probability at least `1 - η`. -/
theorem periodFinding_dvd_imperfectQFT (n r s : ℕ) (hdvd : r ∣ 2 ^ n) (hs : s < r)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η) :
    let hr : 0 < r := Nat.pos_of_ne_zero (by omega)
    let hsN : s < 2 ^ n :=
      lt_of_lt_of_le hs (Nat.le_of_dvd (Nat.two_pow_pos n) hdvd)
    1 - η ≤
      ((randomizedPhaseEstCircuitPMF n C (shiftUnitary n) (periodicState n r s)
          (norm_periodicState n r s hr hsN)).toOuterMeasure
        {j : ZMod (2 ^ n) | 2 ^ n / r ∣ j.val}).toReal := by
  intro hr hsN
  let G : Finset (ZMod (2 ^ n)) := Finset.univ.filter (fun j : ZMod (2 ^ n) ↦ 2 ^ n / r ∣ j.val)
  have hGset : (G : Set (ZMod (2 ^ n))) = {j : ZMod (2 ^ n) | 2 ^ n / r ∣ j.val} := by
    ext j; simp [G]
  have hsumG :
      ∑ j ∈ G, ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 = 1 := by
    have htot :
        ∑ j : ZMod (2 ^ n),
          ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map,
        norm_periodicState n r s hr hsN, one_pow]
    rw [← htot]
    refine Finset.sum_subset (Finset.subset_univ G) fun j _ hj ↦ ?_
    rw [norm_sq_qft_periodicState_of_dvd n r s hdvd hs j, ite_eq_right]
    simpa [G] using hj
  have hred := periodFinding_imperfectQFT_reduction n r s hr hsN C hη G
  rw [hsumG, one_mul, hGset] at hred
  exact hred

end PeriodFinding

/-! ### Section 4.2: Amplitude estimation -/

section AmplitudeEstimation

/-- Reflection unitary `R_{x₀} = 2 |x₀⟩⟨x₀| - I` about a basis state `|x₀⟩` (`main.tex:474`). -/
noncomputable def reflectKet {κ : Type*} [Fintype κ] [DecidableEq κ] (x₀ : κ) :
    unitaryGroup κ ℂ :=
  ⟨(2 : ℂ) • pureState (ket x₀) - 1, by
    rw [mem_unitaryGroup_iff]
    have hP : (pureState (ket x₀)).IsHermitian := (posSemidef_pureState (ket x₀)).isHermitian
    have hP2 : pureState (ket x₀) * pureState (ket x₀) = pureState (ket x₀) := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, ket_apply]
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ x₀) h
    have hstar : star ((2 : ℂ) • pureState (ket x₀) - 1) = (2 : ℂ) • pureState (ket x₀) - 1 := by
      rw [star_sub, star_smul, star_one, star_ofNat, star_eq_conjTranspose, hP.eq]
    rw [hstar, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP2,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    have h4 : ((2 : ℂ) * 2) • pureState (ket x₀) =
        (2 : ℂ) • pureState (ket x₀) + (2 : ℂ) • pureState (ket x₀) := by
      rw [← add_smul]
      norm_num
    rw [h4]
    abel⟩

/-- Action of `reflectKet x₀` on any vector `v`: `R_{x₀} v = 2 ⟨x₀|v⟩ |x₀⟩ - v`. -/
theorem unitaryEquiv_reflectKet {κ : Type*} [Fintype κ] [DecidableEq κ] (x₀ : κ)
    (v : EuclideanSpace ℂ κ) :
    unitaryEquiv (reflectKet x₀) v = ((2 : ℂ) * inner ℂ (ket x₀) v) • ket x₀ - v := by
  ext y
  rw [unitaryEquiv_apply]
  change (((2 : ℂ) • pureState (ket x₀) - 1) *ᵥ v.ofLp) y = _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, smul_eq_mul, mulVec,
    dotProduct, pureState_apply, ket_apply, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single x₀, Finset.sum_eq_single x₀]
  · simp only [↓reduceIte, star_one, mul_one]
    split_ifs <;> ring
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ x₀) h
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ x₀) h

/-- The operator `I ⊗ Z` on `ι × Bool` with `Z |false⟩ = |false⟩` and `Z |true⟩ = -|true⟩`
(`main.tex:472, 480`). -/
noncomputable def pauliZOnSecond (ι : Type*) [Fintype ι] [DecidableEq ι] :
    unitaryGroup (ι × Bool) ℂ :=
  ⟨Matrix.diagonal (fun p : ι × Bool ↦ if p.2 then (-1 : ℂ) else 1), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun p : ι × Bool ↦
        (if p.2 then (-1 : ℂ) else 1) *
          star (fun q : ι × Bool ↦ if q.2 then (-1 : ℂ) else 1) p) = fun _ ↦ 1 := by
      funext ⟨_, b⟩
      cases b <;> simp
    rw [h1, Matrix.diagonal_one]⟩

/-- Action of `I ⊗ Z` on `|φ⟩ ⊗ |false⟩`: leaves it fixed. -/
theorem pauliZOnSecond_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι) :
    unitaryEquiv (pauliZOnSecond ι) (prodState φ (ket false)) = prodState φ (ket false) := by
  ext ⟨i, b⟩
  rw [unitaryEquiv_apply, pauliZOnSecond, Matrix.mulVec_diagonal]
  cases b <;> simp [prodState_apply, ket_apply]

/-- Action of `I ⊗ Z` on `|φ⟩ ⊗ |true⟩`: negates it. -/
theorem pauliZOnSecond_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι) :
    unitaryEquiv (pauliZOnSecond ι) (prodState φ (ket true)) = -prodState φ (ket true) := by
  ext ⟨i, b⟩
  rw [unitaryEquiv_apply, pauliZOnSecond, Matrix.mulVec_diagonal]
  cases b <;> simp [prodState_apply, ket_apply]

/-- The Brassard et al. amplitude-estimation unitary `U = A R_{x₀} A⁻¹ (I ⊗ Z)`
(`main.tex:472`). -/
noncomputable def groverUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool) : unitaryGroup (ι × Bool) ℂ :=
  A * reflectKet x₀ * A⁻¹ * pauliZOnSecond ι

/-- Action of `A R_{x₀} A⁻¹` on any vector `v`: reflection `2 ⟨A x₀ | v⟩ (A x₀) - v`. -/
private theorem reflect_about_A {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool) (v : EuclideanSpace ℂ (ι × Bool)) :
    unitaryEquiv (A * reflectKet x₀ * A⁻¹) v =
      ((2 : ℂ) * inner ℂ (unitaryEquiv A (ket x₀)) v) • unitaryEquiv A (ket x₀) - v := by
  have hcomp : ∀ (U₁ U₂ : unitaryGroup (ι × Bool) ℂ) (w : EuclideanSpace ℂ (ι × Bool)),
      unitaryEquiv (U₁ * U₂) w = unitaryEquiv U₁ (unitaryEquiv U₂ w) := fun U₁ U₂ w ↦ by
    ext p
    simp [unitaryEquiv_apply, mulVec_mulVec]
  have hAinv : ∀ w, unitaryEquiv A (unitaryEquiv A⁻¹ w) = w := fun w ↦ by
    rw [← hcomp, mul_inv_cancel]
    ext p
    simp
  rw [hcomp, hcomp, unitaryEquiv_reflectKet, map_sub, map_smul, hAinv]
  congr 2
  have hinner :
      inner ℂ (ket x₀) (unitaryEquiv A⁻¹ v) = inner ℂ (unitaryEquiv A (ket x₀)) v := by
    rw [← LinearIsometryEquiv.inner_map_map (unitaryEquiv A), hAinv]
  rw [hinner]

/-- Positive-phase eigenvector `v_+ = (|φ₀⟩|0⟩ - i |φ₁⟩|1⟩) / √2` of `groverUnitary`
(`main.tex:482`). -/
noncomputable def groverEigenvectorPos {ι : Type*}
    (φ₀ φ₁ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Bool) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (prodState φ₀ (ket false) - Complex.I • prodState φ₁ (ket true))

/-- Negative-phase eigenvector `v_- = (|φ₀⟩|0⟩ + i |φ₁⟩|1⟩) / √2` of `groverUnitary`
(`main.tex:482`). -/
noncomputable def groverEigenvectorNeg {ι : Type*}
    (φ₀ φ₁ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Bool) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (prodState φ₀ (ket false) + Complex.I • prodState φ₁ (ket true))

private theorem inner_prodState_false_true {ι : Type*} [Fintype ι]
    (φ₀ φ₁ : EuclideanSpace ℂ ι) :
    inner ℂ (prodState φ₀ (ket false)) (prodState φ₁ (ket true)) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [prodState_apply, ket_apply]

/-- The two Grover eigenvectors `v_+` and `v_-` are orthonormal whenever `‖φ₀‖ = ‖φ₁‖ = 1`. -/
theorem orthonormal_groverEigenvectors {ι : Type*} [Fintype ι]
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    Orthonormal ℂ (fun b : Bool ↦
      bif b then groverEigenvectorNeg φ₀ φ₁ else groverEigenvectorPos φ₀ φ₁) := by
  have he₀ : inner ℂ (prodState φ₀ (ket false)) (prodState φ₀ (ket false)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₀, norm_ket]
    simp
  have he₁ : inner ℂ (prodState φ₁ (ket true)) (prodState φ₁ (ket true)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₁, norm_ket]
    simp
  have h01 : inner ℂ (prodState φ₀ (ket false)) (prodState φ₁ (ket true)) = 0 :=
    inner_prodState_false_true φ₀ φ₁
  have h10 : inner ℂ (prodState φ₁ (ket true)) (prodState φ₀ (ket false)) = 0 := by
    rw [← inner_conj_symm, h01, map_zero]
  have hsq2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have hconj2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [orthonormal_iff_ite]
  intro a b
  cases a <;> cases b <;>
    simp only [Bool.cond_false, Bool.cond_true, groverEigenvectorPos, groverEigenvectorNeg,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hconj2, Complex.conj_I, he₀, he₁, h01, h10, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
  · ring_nf
    rw [Complex.I_sq]
    linear_combination 2 * hsq2
  · ring_nf
    rw [Complex.I_sq]
    ring
  · ring_nf
    rw [Complex.I_sq]
    ring
  · ring_nf
    rw [Complex.I_sq]
    linear_combination 2 * hsq2

/-- **Positive eigenvalue of `groverUnitary` (`main.tex:482`)**:
`U v_+ = exp(2πi (μ / π)) • v_+`. -/
theorem groverUnitary_eigenvector_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool)
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (μ : ℝ)
    (hA : unitaryEquiv A (ket x₀) =
      (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false)) :
    unitaryEquiv (groverUnitary A x₀) (groverEigenvectorPos φ₀ φ₁) =
      Complex.exp (2 * π * Complex.I * (μ / π)) • groverEigenvectorPos φ₀ φ₁ := by
  let e₀ := prodState φ₀ (ket false)
  let e₁ := prodState φ₁ (ket true)
  have he₀ : inner ℂ e₀ e₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₀, norm_ket]; simp
  have he₁ : inner ℂ e₁ e₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₁, norm_ket]; simp
  have h01 : inner ℂ e₀ e₁ = 0 := inner_prodState_false_true φ₀ φ₁
  have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hcomp : ∀ (U₁ U₂ : unitaryGroup (ι × Bool) ℂ) (w : EuclideanSpace ℂ (ι × Bool)),
      unitaryEquiv (U₁ * U₂) w = unitaryEquiv U₁ (unitaryEquiv U₂ w) := fun U₁ U₂ w ↦ by
    ext p; simp [unitaryEquiv_apply, mulVec_mulVec]
  have hUe0 : unitaryEquiv (groverUnitary A x₀) e₀ =
      (Real.cos (2 * μ) : ℂ) • e₀ + (Real.sin (2 * μ) : ℂ) • e₁ := by
    rw [groverUnitary, hcomp, pauliZOnSecond_false, reflect_about_A, hA]
    have hin : inner ℂ ((Real.sin μ : ℂ) • e₁ + (Real.cos μ : ℂ) • e₀) e₀ = (Real.cos μ : ℂ) := by
      simp only [inner_add_left, inner_smul_left, h10, he₀, Complex.conj_ofReal, mul_zero, zero_add,
        mul_one]
    rw [hin]
    ext p
    dsimp only [e₀, e₁]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring
  have hUe1 : unitaryEquiv (groverUnitary A x₀) e₁ =
      (-(Real.sin (2 * μ) : ℂ)) • e₀ + (Real.cos (2 * μ) : ℂ) • e₁ := by
    rw [groverUnitary, hcomp, pauliZOnSecond_true, reflect_about_A, hA]
    have hin : inner ℂ ((Real.sin μ : ℂ) • e₁ + (Real.cos μ : ℂ) • e₀) (-e₁) =
        -(Real.sin μ : ℂ) := by
      simp only [inner_neg_right, inner_add_left, inner_smul_left, he₁, h01, Complex.conj_ofReal,
        mul_one, mul_zero, add_zero]
    rw [hin]
    ext p
    dsimp only [e₀, e₁]
    have hpyth : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq μ
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Real.cos_two_mul', Real.sin_two_mul]
    push_cast at hpyth ⊢
    linear_combination -(prodState φ₁ (ket true)).ofLp p * hpyth
  have hexp :
      Complex.exp (2 * π * Complex.I * ((μ : ℂ) / (π : ℂ))) =
        (Real.cos (2 * μ) : ℂ) + (Real.sin (2 * μ) : ℂ) * Complex.I := by
    have harg : 2 * ↑π * Complex.I * ((μ : ℂ) / (π : ℂ)) = ((2 * μ : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [groverEigenvectorPos, map_smul, map_sub, map_smul, hUe0, hUe1, hexp]
  ext p
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Negative eigenvalue of `groverUnitary` (`main.tex:482`)**:
`U v_- = exp(2πi (1 - μ / π)) • v_- = exp(-2i μ) • v_-`. -/
theorem groverUnitary_eigenvector_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool)
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (μ : ℝ)
    (hA : unitaryEquiv A (ket x₀) =
      (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false)) :
    unitaryEquiv (groverUnitary A x₀) (groverEigenvectorNeg φ₀ φ₁) =
      Complex.exp (2 * π * Complex.I * (1 - μ / π)) • groverEigenvectorNeg φ₀ φ₁ := by
  let e₀ := prodState φ₀ (ket false)
  let e₁ := prodState φ₁ (ket true)
  have he₀ : inner ℂ e₀ e₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₀, norm_ket]; simp
  have he₁ : inner ℂ e₁ e₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₁, norm_ket]; simp
  have h01 : inner ℂ e₀ e₁ = 0 := inner_prodState_false_true φ₀ φ₁
  have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hcomp : ∀ (U₁ U₂ : unitaryGroup (ι × Bool) ℂ) (w : EuclideanSpace ℂ (ι × Bool)),
      unitaryEquiv (U₁ * U₂) w = unitaryEquiv U₁ (unitaryEquiv U₂ w) := fun U₁ U₂ w ↦ by
    ext p; simp [unitaryEquiv_apply, mulVec_mulVec]
  have hUe0 : unitaryEquiv (groverUnitary A x₀) e₀ =
      (Real.cos (2 * μ) : ℂ) • e₀ + (Real.sin (2 * μ) : ℂ) • e₁ := by
    rw [groverUnitary, hcomp, pauliZOnSecond_false, reflect_about_A, hA]
    have hin : inner ℂ ((Real.sin μ : ℂ) • e₁ + (Real.cos μ : ℂ) • e₀) e₀ = (Real.cos μ : ℂ) := by
      simp only [inner_add_left, inner_smul_left, h10, he₀, Complex.conj_ofReal, mul_zero, zero_add,
        mul_one]
    rw [hin]
    ext p
    dsimp only [e₀, e₁]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring
  have hUe1 : unitaryEquiv (groverUnitary A x₀) e₁ =
      (-(Real.sin (2 * μ) : ℂ)) • e₀ + (Real.cos (2 * μ) : ℂ) • e₁ := by
    rw [groverUnitary, hcomp, pauliZOnSecond_true, reflect_about_A, hA]
    have hin : inner ℂ ((Real.sin μ : ℂ) • e₁ + (Real.cos μ : ℂ) • e₀) (-e₁) =
        -(Real.sin μ : ℂ) := by
      simp only [inner_neg_right, inner_add_left, inner_smul_left, he₁, h01, Complex.conj_ofReal,
        mul_one, mul_zero, add_zero]
    rw [hin]
    ext p
    dsimp only [e₀, e₁]
    have hpyth : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq μ
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Real.cos_two_mul', Real.sin_two_mul]
    push_cast at hpyth ⊢
    linear_combination -(prodState φ₁ (ket true)).ofLp p * hpyth
  have hexp :
      Complex.exp (2 * π * Complex.I * (1 - μ / π)) =
        (Real.cos (2 * μ) : ℂ) - (Real.sin (2 * μ) : ℂ) * Complex.I := by
    have hshift :
        Complex.exp (2 * π * Complex.I * (1 - μ / π)) =
          Complex.exp (((-(2 * μ) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [hshift, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [groverEigenvectorNeg, map_smul, map_add, map_smul, hUe0, hUe1, hexp]
  ext p
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Decomposition of `A |x₀⟩` into an equal-amplitude superposition of `v_+` and `v_-`
(`main.tex:485`). -/
theorem amplitudeInit_eq_sum_eigenvectors {ι : Type*}
    (φ₀ φ₁ : EuclideanSpace ℂ ι) (μ : ℝ) :
    (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false) =
      (Complex.exp ((μ : ℂ) * Complex.I) / Real.sqrt 2) • groverEigenvectorPos φ₀ φ₁ +
        (Complex.exp (-((μ : ℂ) * Complex.I)) / Real.sqrt 2) • groverEigenvectorNeg φ₀ φ₁ := by
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  ext p
  simp only [groverEigenvectorPos, groverEigenvectorNeg, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.exp_mul_I, show -((μ : ℂ) * Complex.I) = ((-μ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hdiv : ∀ z : ℂ, z / (Real.sqrt 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = z * (2 : ℂ)⁻¹ := fun z ↦ by
    rw [div_eq_mul_inv, mul_assoc]
    have : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
      simpa using hsq2
    rw [this]
  calc (Real.sin μ : ℂ) * (prodState φ₁ (ket true)).ofLp p +
          (Real.cos μ : ℂ) * (prodState φ₀ (ket false)).ofLp p
      = ((Real.cos μ : ℂ) + (Real.sin μ : ℂ) * Complex.I) * (2 : ℂ)⁻¹ *
            ((prodState φ₀ (ket false)).ofLp p - Complex.I * (prodState φ₁ (ket true)).ofLp p) +
          ((Real.cos μ : ℂ) + (-(Real.sin μ) : ℝ) * Complex.I) * (2 : ℂ)⁻¹ *
            ((prodState φ₀ (ket false)).ofLp p + Complex.I * (prodState φ₁ (ket true)).ofLp p) := by
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
    _ = _ := by
          rw [← hdiv, ← hdiv]
          ring

/-- Classical angle estimator folding `k / 2^n ∈ [0, 1)` into `[0, π / 2]` (`main.tex:487`):
`μ̂(k) = π · min(k / 2^n, 1 - k / 2^n)`. -/
noncomputable def angleEstimate (n : ℕ) (k : ZMod (2 ^ n)) : ℝ :=
  π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ))

/-- **Amplitude estimation with an average-case-correct inverse QFT (`main.tex:484-491`)**:
running randomized phase estimation with channel `C` (average infidelity `≤ η`) on
`U = A R_{x₀} A⁻¹ (I ⊗ Z)` and initial state `A |x₀⟩`, then mapping outcome `k` to
`angleEstimate n k`, fails to approximate `μ ∈ [0, π / 2]` within `π K / 2^n` with probability
at most `4 K η + (1 / 2 - K η) (1 / K + 1 / (K - 1))` for every `K ≥ 2`. -/
theorem amplitudeEstimation_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (n K : ℕ) (hK : 2 ≤ K)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η)
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool)
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ π / 2)
    (hA : unitaryEquiv A (ket x₀) =
      (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false)) :
    let hnorm : ‖unitaryEquiv A (ket x₀)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_ket]
    ((randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀) (unitaryEquiv A (ket x₀))
        hnorm).toOuterMeasure
      {k | π * (K : ℝ) / (2 ^ n : ℕ) < |angleEstimate n k - μ|}).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
  intro hnorm
  let v : Bool → EuclideanSpace ℂ (ι × Bool) :=
    fun b ↦ bif b then groverEigenvectorNeg φ₀ φ₁ else groverEigenvectorPos φ₀ φ₁
  let c : Bool → ℂ := fun b ↦
    bif b then Complex.exp (-((μ : ℂ) * Complex.I)) / Real.sqrt 2
    else Complex.exp ((μ : ℂ) * Complex.I) / Real.sqrt 2
  let θ_b : Bool → ℝ := fun b ↦ bif b then 1 - μ / π else μ / π
  have hφ_eq : unitaryEquiv A (ket x₀) = ∑ b : Bool, c b • v b := by
    rw [hA, amplitudeInit_eq_sum_eigenvectors, Fintype.sum_bool, add_comm]
    rfl
  have heig : ∀ b : Bool,
      unitaryEquiv (groverUnitary A x₀) (v b) =
        Complex.exp (2 * π * Complex.I * θ_b b) • v b := by
    intro b
    cases b
    · simpa [v, θ_b, Complex.ofReal_div] using
        groverUnitary_eigenvector_pos A x₀ hφ₀ hφ₁ μ hA
    · simpa [v, θ_b, Complex.ofReal_sub, Complex.ofReal_div] using
        groverUnitary_eigenvector_neg A x₀ hφ₀ hφ₁ μ hA
  have hcnorm : ∀ b : Bool, ‖c b‖ ^ 2 = (1 / 2 : ℝ) := by
    intro b
    have hexp_pos : ‖Complex.exp ((μ : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I μ
    have hexp_neg : ‖Complex.exp (-((μ : ℂ) * Complex.I))‖ = 1 := by
      rw [show -((μ : ℂ) * Complex.I) = ((-μ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-μ)
    cases b <;>
      simp only [c, Bool.cond_false, Bool.cond_true, norm_div, hexp_pos, hexp_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  -- Express the reduced state on the first register as an exact 1/2 - 1/2 mixture.
  have hred : ∀ l : ZMod (2 ^ n),
      partialTraceRight
          (pureState
            (unitaryEquiv (controlledPowUnitary n (groverUnitary A x₀))
              (prodState (phaseState n ((l.val : ℝ) / (2 ^ n : ℕ)))
                (unitaryEquiv A (ket x₀))))) =
        ((1 / 2 : ℝ) : ℂ) • pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))) +
          ((1 / 2 : ℝ) : ℂ) •
            pureState (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ))) := fun l ↦ by
    rw [hφ_eq, partialTraceRight_controlledPowUnitary_superposition n (groverUnitary A x₀) v
      (orthonormal_groverEigenvectors hφ₀ hφ₁) c θ_b heig ((l.val : ℝ) / (2 ^ n : ℕ)),
      Fintype.sum_bool, add_comm]
    simp only [θ_b, Bool.cond_false, Bool.cond_true, ← Complex.ofReal_pow, hcnorm]
  -- Show that the circuit PMF equals the 1/2 - 1/2 average of the two `randomizedPhaseEstPMF`s.
  have hpmf_pt : ∀ k : ZMod (2 ^ n),
      (randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀)
          (unitaryEquiv A (ket x₀)) hnorm k).toReal =
        (1 / 2 : ℝ) * (randomizedPhaseEstPMF n C (μ / π) k).toReal +
          (1 / 2 : ℝ) * (randomizedPhaseEstPMF n C (1 - μ / π) k).toReal := by
    intro k
    have hbind :
        randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀) (unitaryEquiv A (ket x₀)) hnorm k =
          ∑ l : ZMod (2 ^ n),
            ((2 ^ n : ℕ) : ENNReal)⁻¹ *
              ENNReal.ofReal
                (POVM.basis.densityProb
                  (C (((1 / 2 : ℝ) : ℂ) •
                        pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))) +
                      ((1 / 2 : ℝ) : ℂ) •
                        pureState (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ)))))
                  (k + l)) := by
      rw [randomizedPhaseEstCircuitPMF_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hred l]
    rw [hbind, ENNReal.toReal_sum]
    · rw [randomizedPhaseEstPMF_apply_toReal, randomizedPhaseEstPMF_apply_toReal]
      have hterm : ∀ l : ZMod (2 ^ n),
          (((2 ^ n : ℕ) : ENNReal)⁻¹ *
              ENNReal.ofReal
                (POVM.basis.densityProb
                  (C (((1 / 2 : ℝ) : ℂ) •
                        pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))) +
                      ((1 / 2 : ℝ) : ℂ) •
                        pureState (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ)))))
                  (k + l))).toReal =
            ((2 ^ n : ℕ) : ℝ)⁻¹ *
              ((1 / 2 : ℝ) *
                  POVM.basis.densityProb
                    (C (pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))))) (k + l) +
                (1 / 2 : ℝ) *
                  POVM.basis.densityProb
                    (C (pureState (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ)))))
                    (k + l)) := fun l ↦ by
        have hpsd :
            (C (((1 / 2 : ℝ) : ℂ) •
                  pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))) +
                ((1 / 2 : ℝ) : ℂ) •
                  pureState
                    (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ))))).PosSemidef := by
          rw [← hred l]
          exact C.map_posSemidef (posSemidef_partialTraceRight (posSemidef_pureState _))
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal (POVM.densityProb_nonneg _ hpsd _)]
        congr 1
        simp only [map_add, map_smul, POVM.densityProb_basis, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    · intro l _
      exact ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')))
        ENNReal.ofReal_ne_top
  -- Event inclusion into both circular-distance bad events.
  let E : Set (ZMod (2 ^ n)) := {k | π * (K : ℝ) / (2 ^ n : ℕ) < |angleEstimate n k - μ|}
  have hprob_split :
      ((randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀) (unitaryEquiv A (ket x₀))
          hnorm).toOuterMeasure E).toReal =
        (1 / 2 : ℝ) * ((randomizedPhaseEstPMF n C (μ / π)).toOuterMeasure E).toReal +
          (1 / 2 : ℝ) * ((randomizedPhaseEstPMF n C (1 - μ / π)).toOuterMeasure E).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact hpmf_pt k
    · ring
  have hE_sub1 :
      E ⊆ {k : ZMod (2 ^ n) |
        (K : ℝ) / (2 ^ n : ℕ) < circleDist (μ / π) ((k.val : ℝ) / (2 ^ n : ℕ))} := by
    intro k hk
    simp only [E, Set.mem_ofPred_eq, angleEstimate] at hk ⊢
    have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.two_pow_pos n)
    have ha0 : 0 ≤ μ / π := div_nonneg hμ0 Real.pi_pos.le
    have ha1 : μ / π ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have hb0 : 0 ≤ (k.val : ℝ) / (2 ^ n : ℕ) := by positivity
    have hb1 : (k.val : ℝ) / (2 ^ n : ℕ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast k.val_lt.le
    have hle := (abs_min_sub_le_circleDist ha0 ha1 hb0 hb1).1
    have hpi_fac :
        |π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ| =
          π * |min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π| := by
      calc |π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ|
          = |π * (min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π)| := by
            congr 1; field_simp [Real.pi_ne_zero]
        _ = π * |min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [hpi_fac] at hk
    have hmul :
        π * ((K : ℝ) / (2 ^ n : ℕ)) < π * circleDist (μ / π) ((k.val : ℝ) / (2 ^ n : ℕ)) := by
      have h1 : π * ((K : ℝ) / (2 ^ n : ℕ)) = π * (K : ℝ) / (2 ^ n : ℕ) := by ring
      nlinarith [Real.pi_pos]
    exact lt_of_mul_lt_mul_left hmul Real.pi_pos.le
  have hE_sub2 :
      E ⊆ {k : ZMod (2 ^ n) |
        (K : ℝ) / (2 ^ n : ℕ) < circleDist (1 - μ / π) ((k.val : ℝ) / (2 ^ n : ℕ))} := by
    intro k hk
    simp only [E, Set.mem_ofPred_eq, angleEstimate] at hk ⊢
    have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.two_pow_pos n)
    have ha0 : 0 ≤ μ / π := div_nonneg hμ0 Real.pi_pos.le
    have ha1 : μ / π ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have hb0 : 0 ≤ (k.val : ℝ) / (2 ^ n : ℕ) := by positivity
    have hb1 : (k.val : ℝ) / (2 ^ n : ℕ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast k.val_lt.le
    have hle := (abs_min_sub_le_circleDist ha0 ha1 hb0 hb1).2
    have hpi_fac :
        |π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ| =
          π * |min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π| := by
      calc |π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ|
          = |π * (min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π)| := by
            congr 1; field_simp [Real.pi_ne_zero]
        _ = π * |min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [hpi_fac] at hk
    have hmul :
        π * ((K : ℝ) / (2 ^ n : ℕ)) < π * circleDist (1 - μ / π) ((k.val : ℝ) / (2 ^ n : ℕ)) := by
      have h1 : π * ((K : ℝ) / (2 ^ n : ℕ)) = π * (K : ℝ) / (2 ^ n : ℕ) := by ring
      nlinarith [Real.pi_pos]
    exact lt_of_mul_lt_mul_left hmul Real.pi_pos.le
  have hθ1_0 : 0 ≤ μ / π := div_nonneg hμ0 Real.pi_pos.le
  have hθ1_1 : μ / π < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_pos]
  have hb1 :
      ((randomizedPhaseEstPMF n C (μ / π)).toOuterMeasure E).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) :=
    (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hE_sub1)).trans
      (bound_general n K hK C hη hθ1_0 hθ1_1)
  have hb2 :
      ((randomizedPhaseEstPMF n C (1 - μ / π)).toOuterMeasure E).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
    rcases eq_or_lt_of_le hμ0 with rfl | hμ_pos
    · have hpmf1 : randomizedPhaseEstPMF n C (1 - 0 / π) = randomizedPhaseEstPMF n C 0 := by
        refine randomizedPhaseEstPMF_congr_phaseState n C fun l ↦ ?_
        ext j
        rw [phaseState_apply, phaseState_apply]
        congr 1
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨(j.val : ℤ), ?_⟩
        push_cast
        ring
      rw [hpmf1]
      have h0sub :
          E ⊆ {k : ZMod (2 ^ n) |
            (K : ℝ) / (2 ^ n : ℕ) < circleDist 0 ((k.val : ℝ) / (2 ^ n : ℕ))} := by
        simpa using hE_sub1
      exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono h0sub)).trans (bound_general n K hK C hη le_rfl zero_lt_one)
    · have hθ2_0 : 0 ≤ 1 - μ / π := by linarith
      have hθ2_1 : 1 - μ / π < 1 := by
        have : 0 < μ / π := div_pos hμ_pos Real.pi_pos
        linarith
      exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hE_sub2)).trans (bound_general n K hK C hη hθ2_0 hθ2_1)
  rw [hprob_split]
  linarith

/-- Corollary for estimating the amplitude `sin μ` directly via `|sin μ̂ - sin μ| ≤ |μ̂ - μ|`. -/
theorem amplitudeEstimation_sin_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (n K : ℕ)
    (hK : 2 ≤ K) (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ}
    (hη : avgInfidelity n C ≤ η) (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool)
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ π / 2)
    (hA : unitaryEquiv A (ket x₀) =
      (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false)) :
    let hnorm : ‖unitaryEquiv A (ket x₀)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_ket]
    ((randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀) (unitaryEquiv A (ket x₀))
        hnorm).toOuterMeasure
      {k | π * (K : ℝ) / (2 ^ n : ℕ) < |Real.sin (angleEstimate n k) - Real.sin μ|}).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
  intro hnorm
  have hsub :
      {k : ZMod (2 ^ n) |
          π * (K : ℝ) / (2 ^ n : ℕ) < |Real.sin (angleEstimate n k) - Real.sin μ|} ⊆
        {k : ZMod (2 ^ n) | π * (K : ℝ) / (2 ^ n : ℕ) < |angleEstimate n k - μ|} := by
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    exact lt_of_lt_of_le hk (Real.abs_sin_sub_sin_le _ _)
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)).trans
    (amplitudeEstimation_bound n K hK C hη A x₀ hφ₀ hφ₁ hμ0 hμ1 hA)

end AmplitudeEstimation

/-! ### Non-degenerate joint-hypothesis witnesses -/

section Witnesses

/-- A noisy inverse-QFT channel `(1 - p) · F_N⁻¹ + p · (U_shift F_N⁻¹)` with `p ∈ [0, 1]`.
For `n ≥ 1` and `p ∈ (0, 1)`, this is a non-unitary CPTP channel with average infidelity `p`. -/
noncomputable def noisyInvQft (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n)) :=
  QuantumChannel.convexCombo p hp0 hp1
    (QuantumChannel.ofUnitary (qft (2 ^ n))⁻¹)
    (QuantumChannel.ofUnitary (shiftUnitary n * (qft (2 ^ n))⁻¹))

/-- For `n ≥ 1`, `noisyInvQft n p` has exact average infidelity `p`. -/
theorem noisyInvQft_avgInfidelity (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    avgInfidelity n (noisyInvQft n p hp0 hp1) = p := by
  have h1ne0 : (1 : ZMod (2 ^ n)) ≠ 0 := by
    intro h0
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have : Fact (1 < 2 ^ n) := ⟨by omega⟩
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at hval
    omega
  have hpt : ∀ k : ZMod (2 ^ n), pointwiseInfidelity n (noisyInvQft n p hp0 hp1) k = p := by
    intro k
    rw [pointwiseInfidelity_eq_one_sub_diag, noisyInvQft, QuantumChannel.convexCombo_apply,
      QuantumChannel.ofUnitary_pureState, QuantumChannel.ofUnitary_pureState, invQft_fourierBasis]
    have hshift :
        unitaryEquiv (shiftUnitary n * (qft (2 ^ n))⁻¹) (fourierBasis n k) = ket (k + 1) := by
      have hcomp :
          unitaryEquiv (shiftUnitary n * (qft (2 ^ n))⁻¹) (fourierBasis n k) =
            unitaryEquiv (shiftUnitary n) (unitaryEquiv (qft (2 ^ n))⁻¹ (fourierBasis n k)) := by
        ext j
        simp [unitaryEquiv_apply, mulVec_mulVec]
      rw [hcomp, invQft_fourierBasis, unitaryEquiv_shiftUnitary_ket]
    rw [hshift]
    have hkne : k ≠ k + 1 := by
      intro h
      exact h1ne0 (by linear_combination -h)
    simp [Matrix.add_apply, Matrix.smul_apply, pureState_apply, ket_apply, hkne]
  rw [avgInfidelity_eq_avg_pointwise]
  simp only [hpt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')), one_mul]

/-- Joint non-vacuity witness for Theorems 1, 3, 5 and Proposition 2 on a genuinely mixed
4-qubit channel (`n = 4`, `N = 16`, `K = 4`, `η = 0.015`, `θ = 1 / 3`). -/
theorem witness_main_theorems_nonvacuous :
    ∃ C : QuantumChannel (ZMod (2 ^ 4)) (ZMod (2 ^ 4)),
      avgInfidelity 4 C = 0.015 ∧
      ((randomizedPhaseEstPMF 4 C (1 / 3 : ℝ)).toOuterMeasure
        {k | (4 : ℝ) / (2 ^ 4 : ℕ) < circleDist (1 / 3 : ℝ) ((k.val : ℝ) / (2 ^ 4 : ℕ))}).toReal <
          0.497 := by
  let C := noisyInvQft 4 0.015 (by norm_num) (by norm_num)
  have havg : avgInfidelity 4 C = 0.015 :=
    noisyInvQft_avgInfidelity 4 (by norm_num) 0.015 (by norm_num) (by norm_num)
  refine ⟨C, havg, ?_⟩
  exact bound_general_K4_example 4 C havg.le le_rfl (by norm_num) (by norm_num)

/-- Concrete 1-qubit rotation unitary `R_y(2 μ)` on `Unit × Bool` preparing
`sin μ |()⟩|true⟩ + cos μ |()⟩|false⟩` from `|()⟩|false⟩`. -/
private noncomputable def demoAmpUnitary (μ : ℝ) : unitaryGroup (Unit × Bool) ℂ :=
  ⟨Matrix.of fun p q ↦
    match p.2, q.2 with
    | false, false => (Real.cos μ : ℂ)
    | false, true => -(Real.sin μ : ℂ)
    | true, false => (Real.sin μ : ℂ)
    | true, true => (Real.cos μ : ℂ), by
    rw [mem_unitaryGroup_iff]
    ext ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, of_apply,
      Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_bool,
      Matrix.one_apply, Prod.mk.injEq, true_and]
    cases b₁ <;> cases b₂ <;>
      simp only [Complex.star_def, map_neg, Complex.conj_ofReal, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte]
    · have h := Real.cos_sq_add_sin_sq μ
      have hC : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by exact_mod_cast h
      linear_combination hC
    · ring
    · ring
    · have h := Real.cos_sq_add_sin_sq μ
      have hC : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by exact_mod_cast h
      linear_combination hC⟩

/-- Joint non-vacuity witness for `amplitudeEstimation_bound` with `n = 4`, `K = 4`, `μ = π / 6`,
and a genuinely mixed channel `C` of average infidelity `0.015`. -/
theorem witness_amplitudeEstimation_nonvacuous :
    ∃ (C : QuantumChannel (ZMod (2 ^ 4)) (ZMod (2 ^ 4))) (A : unitaryGroup (Unit × Bool) ℂ),
      avgInfidelity 4 C = 0.015 ∧
      unitaryEquiv A (ket ((), false)) =
        (Real.sin (π / 6) : ℂ) • prodState (ket ()) (ket true) +
          (Real.cos (π / 6) : ℂ) • prodState (ket ()) (ket false) ∧
      ((randomizedPhaseEstCircuitPMF 4 C (groverUnitary A ((), false))
          (unitaryEquiv A (ket ((), false)))
          (by rw [LinearIsometryEquiv.norm_map, norm_ket])).toOuterMeasure
        {k | π * (4 : ℝ) / (2 ^ 4 : ℕ) < |angleEstimate 4 k - π / 6|}).toReal < 0.497 := by
  let C := noisyInvQft 4 0.015 (by norm_num) (by norm_num)
  let A := demoAmpUnitary (π / 6)
  have havg : avgInfidelity 4 C = 0.015 :=
    noisyInvQft_avgInfidelity 4 (by norm_num) 0.015 (by norm_num) (by norm_num)
  have hA :
      unitaryEquiv A (ket ((), false)) =
        (Real.sin (π / 6) : ℂ) • prodState (ket ()) (ket true) +
          (Real.cos (π / 6) : ℂ) • prodState (ket ()) (ket false) := by
    ext ⟨⟨⟩, b⟩
    rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.sum_bool, A, demoAmpUnitary,
      of_apply, ket_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      prodState_apply, smul_eq_mul]
    cases b <;> simp
  refine ⟨C, A, havg, hA, ?_⟩
  have hbound := amplitudeEstimation_bound 4 4 (by norm_num) C havg.le A ((), false)
    (norm_ket ()) (norm_ket ()) (by positivity) (by linarith [Real.pi_pos]) hA
  have hnum :
      4 * ((4 : ℕ) : ℝ) * 0.015 +
        (1 / 2 - ((4 : ℕ) : ℝ) * 0.015) * (1 / ((4 : ℕ) : ℝ) + 1 / (((4 : ℕ) : ℝ) - 1)) <
          0.497 := by
    push_cast
    linarith
  exact lt_of_le_of_lt hbound hnum

end Witnesses

end Papers.arxiv_2109_10215
