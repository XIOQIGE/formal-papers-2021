module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.HardwareEfficientTransfer

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Section 4.1: Hardware-Efficient Circuit Construction and Variance Peeling

Constructs the concrete `n`-qubit, `L`-layer Assumption-1 hardware-efficient ansatz
`hardwareEfficientPQC n hn L` (`eq:hardware-efficient-circuit`, `main.tex:433-437`), proves
Pauli Plancherel identities and elementary density-matrix purity bounds (`2^{-n} ≤ Tr(ρ²) ≤ 1`),
and peels `uniformVariance` of any layer parameter down to iterates of `pauliLayerLT` and the
differentiated layer operator `heaDiffLayerOp`.

## Main definitions

* `heaParamCount`, `heaLayerParam`, `heaFinalParam`, `hardwareEfficientPQC`: concrete `n`-qubit,
  `L`-layer Assumption-1 hardware-efficient ansatz.
* `pauliDiffBlock`, `pauliDiffBlockAdj`, `heaDiffLayerOp`, `heaDiffLayerAdj`, `heaFinalDiagAux`:
  differentiated layer and final-layer diagonal Pauli operators.

## Main results

* `sum_pauliCoord_re_sq_eq`, `sum_pauliExpect_sq_eq`, `densityMatrix_trace_sq_bounds`.
* `hardwareEfficientPQC_isAssumptionOne`, `hardwareEfficientPQC_distinctParams`.
* `hea_variance_peeled`, `heaFinalDiag_props`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Part 1: Pauli Plancherel Identities and Elementary Density-Matrix Purity Bounds -/

/-- Formula `pauliCoord A p = 2⁻ⁿ Tr(A P_p)` recovered from `matrix_eq_sum_pauliCoord`. -/
private theorem pauliCoord_eq_trace {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : Fin n → Fin 4) :
    pauliCoord A p = ((2 : ℂ) ^ n)⁻¹ * (A * pauliString p).trace := by
  have htr : (A * pauliString p).trace = (2 : ℂ) ^ n * pauliCoord A p := by
    conv_lhs => rw [matrix_eq_sum_pauliCoord A]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, trace_pauliString_mul]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte]; ring
    · intro q _ hqp; simp [hqp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]

/-- Pauli Plancherel identity for Hermitian `H`:
`∑_p (Re (pauliCoord H p))² = 2⁻ⁿ Re Tr(H²)` and `Re (pauliCoord H 0) = 2⁻ⁿ Re Tr(H)`. -/
theorem sum_pauliCoord_re_sq_eq {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) :
    (∑ p : Fin n → Fin 4, (pauliCoord H p).re ^ 2) = ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re ∧
    (pauliCoord H 0).re = ((2 : ℝ) ^ n)⁻¹ * H.trace.re := by
  have h0 : pauliString (0 : Fin n → Fin 4) = 1 := by
    ext y x
    simp only [pauliString_apply, Pi.zero_apply, pauliOp_zero, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      rcases Function.ne_iff.mp hyx with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have htr0 : (pauliCoord H 0).re = ((2 : ℝ) ^ n)⁻¹ * H.trace.re := by
    rw [pauliCoord_eq_trace, h0, Matrix.mul_one]
    have hc : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨?_, htr0⟩
  have htr : (H * H).trace = (2 : ℂ) ^ n * ∑ p : Fin n → Fin 4, (pauliCoord H p) ^ 2 := by
    have h1 : (H * H).trace = ∑ p : Fin n → Fin 4, pauliCoord H p * (H * pauliString p).trace := by
      conv_lhs => arg 1; arg 2; rw [matrix_eq_sum_pauliCoord H]
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := pauliCoord_eq_trace H p
    have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have htrp : (H * pauliString p).trace = (2 : ℂ) ^ n * pauliCoord H p := by
      rw [hp, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    rw [htrp]; ring
  have hre := congrArg Complex.re htr
  have hc2 : ((2 : ℂ) ^ n : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hc2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum] at hre
  have hsq : ∀ p : Fin n → Fin 4, ((pauliCoord H p) ^ 2).re = (pauliCoord H p).re ^ 2 := fun p => by
    rw [sq, Complex.mul_re, pauliCoord_im_eq_zero hH p, mul_zero, sub_zero, sq]
  simp_rw [hsq] at hre
  have h2ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hre, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-- Pauli expectation identity for Hermitian `ρ`:
`∑_p (pauliExpect ρ p)² = 2ⁿ Re Tr(ρ²)`. -/
theorem sum_pauliExpect_sq_eq {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (∑ p : Fin n → Fin 4, (pauliExpect ρ p) ^ 2) = (2 : ℝ) ^ n * (ρ * ρ).trace.re := by
  have hrel : ∀ p : Fin n → Fin 4, pauliExpect ρ p = (2 : ℝ) ^ n * (pauliCoord ρ p).re := by
    intro p
    rw [pauliExpect_eq, pauliCoord_eq_trace]
    have hc : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  simp_rw [hrel, mul_pow, ← Finset.mul_sum, (sum_pauliCoord_re_sq_eq hρ).1]
  have h2ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2ne]

/-- For any density matrix `ρ`, `pauliExpect ρ 0 = 1`, `1 ≤ 2ⁿ Re Tr(ρ²)`, and `Re Tr(ρ²) ≤ 1`. -/
theorem densityMatrix_trace_sq_bounds {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    pauliExpect ρ 0 = 1 ∧
    (1 : ℝ) ≤ (2 : ℝ) ^ n * (ρ * ρ).trace.re ∧
    (ρ * ρ).trace.re ≤ 1 := by
  have h0 : pauliString (0 : Fin n → Fin 4) = 1 := by
    ext y x
    simp only [pauliString_apply, Pi.zero_apply, pauliOp_zero, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      rcases Function.ne_iff.mp hyx with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hpe0 : pauliExpect ρ 0 = 1 := by
    rw [pauliExpect_eq, h0, Matrix.mul_one, hρ.2, Complex.one_re]
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (ρ * ρ).trace.re := by
    rw [← sum_pauliExpect_sq_eq hρ.1.1]
    calc (1 : ℝ) = (pauliExpect ρ 0) ^ 2 := by rw [hpe0]; norm_num
      _ ≤ ∑ p : Fin n → Fin 4, (pauliExpect ρ p) ^ 2 :=
          Finset.single_le_sum (fun p _ => sq_nonneg _) (Finset.mem_univ 0)
  -- Elementary PSD 2×2 principal-minor bound: `normSq (ρ x y) ≤ (ρ x x).re * (ρ y y).re`!
  have hpsd_quad : ∀ v : (Fin n → Bool) → ℂ,
      0 ≤ (star v ⬝ᵥ ρ.mulVec v).re := fun v => by
    have hq := hρ.1.dotProduct_mulVec_nonneg v
    rw [RCLike.nonneg_iff] at hq
    exact hq.1
  have hdiag_nn : ∀ x : Fin n → Bool, 0 ≤ (ρ x x).re ∧ (ρ x x).im = 0 := by
    intro x
    have h1 := hρ.1.dotProduct_mulVec_nonneg (Pi.single x (1 : ℂ))
    rw [RCLike.nonneg_iff] at h1
    have hval : star (Pi.single x (1 : ℂ)) ⬝ᵥ ρ.mulVec (Pi.single x (1 : ℂ)) = ρ x x := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hval] at h1
  have hminor : ∀ x y : Fin n → Bool,
      Complex.normSq (ρ x y) ≤ (ρ x x).re * (ρ y y).re := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [Complex.normSq_apply, (hdiag_nn x).2]; ring_nf; exact le_rfl
    · have hher : ρ y x = star (ρ x y) := by
        have := congrFun (congrFun hρ.1.1.eq y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hsingle : ∀ (u w : Fin n → Bool) (a b : ℂ),
          star (Pi.single u a) ⬝ᵥ ρ.mulVec (Pi.single w b) = star a * b * ρ u w := by
        intro u w a b
        have hmv : ρ.mulVec (Pi.single w b) = fun z => ρ z w * b := by
          funext z; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hmv, dotProduct]
        rw [Finset.sum_eq_single u]
        · simp; ring
        · intro z _ hzu; simp [hzu]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hquad_ab : ∀ a b : ℂ,
          0 ≤ (Complex.normSq a * (ρ x x).re + Complex.normSq b * (ρ y y).re +
            2 * (star a * b * ρ x y).re) := by
        intro a b
        let v : (Fin n → Bool) → ℂ := Pi.single x a + Pi.single y b
        have hv := hpsd_quad v
        have hexp : star v ⬝ᵥ ρ.mulVec v =
            star a * a * ρ x x + star a * b * ρ x y + star b * a * ρ y x + star b * b * ρ y y := by
          simp only [v, Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, hsingle]
          ring
        rw [hexp, hher] at hv
        have h1 : (star a * a * ρ x x).re = Complex.normSq a * (ρ x x).re := by
          have : star a * a = (Complex.normSq a : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have h2 : (star b * b * ρ y y).re = Complex.normSq b * (ρ y y).re := by
          have : star b * b = (Complex.normSq b : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have h3 : (star b * a * star (ρ x y)).re = (star a * b * ρ x y).re := by
          have hcj : star (star a * b * ρ x y) = star b * a * star (ρ x y) := by
            simp only [star_mul', star_star]; ring
          rw [← hcj, Complex.star_def, Complex.conj_re]
        simp only [Complex.add_re] at hv
        linarith
      by_cases hy0 : (ρ y y).re = 0
      · by_contra hgt
        push Not at hgt
        rw [hy0, mul_zero] at hgt
        have hns_ne : Complex.normSq (ρ x y) ≠ 0 := hgt.ne'
        have hsim : (-(1 + (ρ x x).re) / (2 * Complex.normSq (ρ x y)) * Complex.normSq (ρ x y)) =
            -(1 + (ρ x x).re) / 2 := by field_simp [hns_ne]
        have hq2 := hquad_ab 1 ((-(1 +
          (ρ x x).re) / (2 * Complex.normSq (ρ x y)) : ℝ) * star (ρ x y))
        have hcs2 : star (1 : ℂ) *
            (((-(1 + (ρ x x).re) / (2 * Complex.normSq (ρ x y)) : ℝ) : ℂ) * star (ρ x y)) *
              ρ x y =
            (((-(1 + (ρ x x).re) / (2 * Complex.normSq (ρ x y))) * Complex.normSq (ρ x y) : ℝ) : ℂ)
              := by
          rw [star_one, one_mul, mul_assoc, Complex.star_def,
            mul_comm ((starRingEnd ℂ) (ρ x y)), Complex.mul_conj, Complex.ofReal_mul]
        rw [hy0, mul_zero, add_zero, hcs2, Complex.ofReal_re, hsim, Complex.normSq_one,
          one_mul] at hq2
        linarith
      · have hypos : 0 < (ρ y y).re := lt_of_le_of_ne (hdiag_nn y).1 (Ne.symm hy0)
        have hq := hquad_ab ((ρ y y).re : ℂ) (-star (ρ x y))
        have ha : Complex.normSq ((ρ y y).re : ℂ) = (ρ y y).re ^ 2 := by
          simp [Complex.normSq_ofReal, sq]
        have hb : Complex.normSq (-star (ρ x y)) = Complex.normSq (ρ x y) := by
          simp [Complex.normSq_neg, Complex.normSq_conj]
        have hab : (star ((ρ y y).re : ℂ) * (-star (ρ x y)) * ρ x y).re =
            -((ρ y y).re * Complex.normSq (ρ x y)) := by
          rw [Complex.star_def, Complex.conj_ofReal, mul_neg, neg_mul, mul_assoc,
            mul_comm ((starRingEnd ℂ) (ρ x y)), Complex.mul_conj,
            ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
        rw [ha, hb, hab] at hq
        nlinarith
  have htr_le : (ρ * ρ).trace.re ≤ 1 := by
    have htr_eq : (ρ * ρ).trace.re = ∑ x : Fin n → Bool, ∑ y : Fin n →
      Bool, Complex.normSq (ρ x y) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hher : ρ y x = star (ρ x y) := by
        have := congrFun (congrFun hρ.1.1.eq y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hher, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [htr_eq]
    calc (∑ x, ∑ y, Complex.normSq (ρ x y))
        ≤ ∑ x, ∑ y, (ρ x x).re * (ρ y y).re :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hminor x y
      _ = (∑ x, (ρ x x).re) * (∑ y, (ρ y y).re) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      _ = ρ.trace.re * ρ.trace.re := by simp [Matrix.trace, Matrix.diag, Complex.re_sum]
      _ = 1 := by rw [hρ.2, Complex.one_re, mul_one]
  exact ⟨hpe0, hge1, htr_le⟩

/-! ### Part 2: Concrete Hardware-Efficient PQC `hardwareEfficientPQC` -/

/-- Total parameter count `3 n L + 2 n` of the `n`-qubit, `L`-layer hardware-efficient ansatz. -/
@[expose] def heaParamCount (n L : ℕ) : ℕ := 3 * n * L + 2 * n

/-- Parameter index for layer `l : Fin L`, block `k : Fin n`, rotation slot `s : Fin 3`. -/
def heaLayerParam (n L : ℕ) (l : Fin L) (k : Fin n) (s : Fin 3) : Fin (heaParamCount n L) :=
  ⟨3 * (l.1 * n + k.1) + s.1, by
    have h1 : l.1 * n + k.1 + 1 ≤ L * n := by
      have : (l.1 + 1) * n ≤ L * n := Nat.mul_le_mul_right n l.2
      nlinarith [k.2]
    unfold heaParamCount
    nlinarith [s.2]⟩

/-- Parameter index for the final single-qubit layer on qubit `q : Fin n`, slot `s : Fin 2`. -/
def heaFinalParam (n L : ℕ) (q : Fin n) (s : Fin 2) : Fin (heaParamCount n L) :=
  ⟨3 * n * L + 2 * q.1 + s.1, by
    unfold heaParamCount
    omega⟩

private theorem heaLayerParam_inj {n L : ℕ} {l₁ l₂ : Fin L} {k₁ k₂ : Fin n} {s₁ s₂ : Fin 3}
    (h : heaLayerParam n L l₁ k₁ s₁ = heaLayerParam n L l₂ k₂ s₂) :
    l₁ = l₂ ∧ k₁ = k₂ ∧ s₁ = s₂ := by
  have hv : 3 * (l₁.1 * n + k₁.1) + s₁.1 = 3 * (l₂.1 * n + k₂.1) + s₂.1 := congrArg Fin.val h
  have hs : s₁.1 = s₂.1 := by omega
  have hlk : l₁.1 * n + k₁.1 = l₂.1 * n + k₂.1 := by omega
  have hk : k₁.1 = k₂.1 := by
    have h1 : (l₁.1 * n + k₁.1) % n = k₁.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k₁.2]
    have h2 : (l₂.1 * n + k₂.1) % n = k₂.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k₂.2]
    rw [← h1, hlk, h2]
  have hl : l₁.1 = l₂.1 := by
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 k₁)
    have : l₁.1 * n = l₂.1 * n := by omega
    exact Nat.eq_of_mul_eq_mul_right hn this
  exact ⟨Fin.ext hl, Fin.ext hk, Fin.ext hs⟩

private theorem heaFinalParam_inj {n L : ℕ} {q₁ q₂ : Fin n} {s₁ s₂ : Fin 2}
    (h : heaFinalParam n L q₁ s₁ = heaFinalParam n L q₂ s₂) :
    q₁ = q₂ ∧ s₁ = s₂ := by
  have hv : 3 * n * L + 2 * q₁.1 + s₁.1 = 3 * n * L + 2 * q₂.1 + s₂.1 := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem heaLayerParam_ne_final {n L : ℕ} (l : Fin L) (k : Fin n) (s : Fin 3)
    (q : Fin n) (t : Fin 2) :
    heaLayerParam n L l k s ≠ heaFinalParam n L q t := by
  intro h
  have hv : 3 * (l.1 * n + k.1) + s.1 = 3 * n * L + 2 * q.1 + t.1 := congrArg Fin.val h
  have h1 : l.1 * n + k.1 + 1 ≤ L * n := by
    have : (l.1 + 1) * n ≤ L * n := Nat.mul_le_mul_right n l.2
    nlinarith [k.2]
  nlinarith [s.2]

/-- Single HEA 2-qubit block `[R_Z(b), R_X(b), R_Z(b), CNOT(a → b)]`. -/
def heaBlockPQC (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) (k : Fin n) :
    PQC n (heaParamCount n L) :=
  let b := nextIdx n hn k
  [.rotZ b (heaLayerParam n L l k 0),
   .rotX b (heaLayerParam n L l k 1),
   .rotZ b (heaLayerParam n L l k 2),
   .cnot k b (nextIdx_ne hn k)]

/-- Partial HEA layer `heaBlock (r-1) ++ ⋯ ++ heaBlock 0` (so peeling right-to-left applies
`pauliBlock 0, 1, …, r-1`, matching `pauliLayerAux`). -/
def heaLayerPQCAux (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) :
    (r : ℕ) → r ≤ n → PQC n (heaParamCount n L)
  | 0, _ => []
  | r + 1, hr => heaBlockPQC n hn L l ⟨r, by omega⟩ ++ heaLayerPQCAux n hn L l r (by omega)

/-- Full HEA layer `l : Fin L`. -/
def heaLayerPQC (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) : PQC n (heaParamCount n L) :=
  heaLayerPQCAux n hn L l n le_rfl

/-- Stack of the first `d` HEA layers (`d ≤ L`). -/
def heaLayersPQC (n : ℕ) (hn : 2 ≤ n) (L : ℕ) :
    (d : ℕ) → d ≤ L → PQC n (heaParamCount n L)
  | 0, _ => []
  | d + 1, hd => heaLayersPQC n hn L d (by omega) ++ heaLayerPQC n hn L ⟨d, by omega⟩

/-- Final single-qubit `[R_Z(q), R_X(q)]` layer on qubits `0, …, r - 1`. -/
def heaFinalLayerAux (n L : ℕ) : (r : ℕ) → r ≤ n → PQC n (heaParamCount n L)
  | 0, _ => []
  | r + 1, hr =>
      let q : Fin n := ⟨r, by omega⟩
      heaFinalLayerAux n L r (by omega) ++
        [.rotZ q (heaFinalParam n L q 0), .rotX q (heaFinalParam n L q 1)]

/-- Concrete `n`-qubit, `L`-layer hardware-efficient ansatz PQC (`eq:hardware-efficient-circuit`,
`main.tex:433-437`). -/
def hardwareEfficientPQC (n : ℕ) (hn : 2 ≤ n) (L : ℕ) : PQC n (heaParamCount n L) :=
  heaLayersPQC n hn L L le_rfl ++ heaFinalLayerAux n L n le_rfl

private theorem heaBlockPQC_paramCount (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) (k : Fin n)
    (j : Fin (heaParamCount n L)) :
    (heaBlockPQC n hn L l k).paramCount j =
      if ∃ s : Fin 3, heaLayerParam n L l k s = j then 1 else 0 := by
  unfold heaBlockPQC
  simp only [PQC.paramCount_cons, PQC.paramCount_nil, ParameterizedGate.param?_rotZ,
    ParameterizedGate.param?_rotX, ParameterizedGate.param?_cnot, Option.some.injEq,
    reduceCtorEq, ↓reduceIte, add_zero]
  by_cases h0 : heaLayerParam n L l k 0 = j
  · have h1 : heaLayerParam n L l k 1 ≠ j := fun h => by
      have := (heaLayerParam_inj (h.trans h0.symm)).2.2; exact absurd this (by decide)
    have h2 : heaLayerParam n L l k 2 ≠ j := fun h => by
      have := (heaLayerParam_inj (h.trans h0.symm)).2.2; exact absurd this (by decide)
    have hex : ∃ s : Fin 3, heaLayerParam n L l k s = j := ⟨0, h0⟩
    simp [h0, h1, h2, hex]
  · by_cases h1 : heaLayerParam n L l k 1 = j
    · have h2 : heaLayerParam n L l k 2 ≠ j := fun h => by
        have := (heaLayerParam_inj (h.trans h1.symm)).2.2; exact absurd this (by decide)
      have hex : ∃ s : Fin 3, heaLayerParam n L l k s = j := ⟨1, h1⟩
      simp [h0, h1, h2, hex]
    · by_cases h2 : heaLayerParam n L l k 2 = j
      · have hex : ∃ s : Fin 3, heaLayerParam n L l k s = j := ⟨2, h2⟩
        simp [h0, h1, h2, hex]
      · have hno : ¬∃ s : Fin 3, heaLayerParam n L l k s = j := by
          rintro ⟨s, hs⟩; fin_cases s
          · exact h0 hs
          · exact h1 hs
          · exact h2 hs
        simp [h0, h1, h2, hno]

private theorem heaLayerPQCAux_paramCount (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) :
    ∀ (r : ℕ) (hr : r ≤ n) (j : Fin (heaParamCount n L)),
      (heaLayerPQCAux n hn L l r hr).paramCount j =
        if ∃ (k : Fin n) (s : Fin 3), k.1 < r ∧ heaLayerParam n L l k s = j then 1 else 0
  | 0, _, j => by simp [heaLayerPQCAux]
  | r + 1, hr, j => by
    rw [heaLayerPQCAux, PQC.paramCount_append, heaBlockPQC_paramCount,
      heaLayerPQCAux_paramCount n hn L l r (by omega) j]
    by_cases hb : ∃ s : Fin 3, heaLayerParam n L l ⟨r, by omega⟩ s = j
    · rcases hb with ⟨s, hs⟩
      have hno : ¬∃ (k : Fin n) (t : Fin 3), k.1 < r ∧ heaLayerParam n L l k t = j := by
        rintro ⟨k, t, hkr, hkt⟩
        have hkeq := (heaLayerParam_inj (hkt.trans hs.symm)).2.1
        have : k.1 = r := congrArg Fin.val hkeq
        omega
      have hex : ∃ (k : Fin n) (t : Fin 3), k.1 < r + 1 ∧ heaLayerParam n L l k t = j :=
        ⟨⟨r, by omega⟩, s, Nat.lt_succ_self r, hs⟩
      have hb' : ∃ s : Fin 3, heaLayerParam n L l ⟨r, by omega⟩ s = j := ⟨s, hs⟩
      simp only [iff_true_intro hb', iff_false_intro hno, iff_true_intro hex, ↓reduceIte]
    · have hiff : (∃ (k : Fin n) (t : Fin 3), k.1 < r + 1 ∧ heaLayerParam n L l k t = j) ↔
          ∃ (k : Fin n) (t : Fin 3), k.1 < r ∧ heaLayerParam n L l k t = j := by
        constructor
        · rintro ⟨k, t, hkr, hkt⟩
          by_cases hlt : k.1 < r
          · exact ⟨k, t, hlt, hkt⟩
          · exfalso; apply hb
            have hkeq : k = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
            exact ⟨t, hkeq ▸ hkt⟩
        · rintro ⟨k, t, hkr, hkt⟩; exact ⟨k, t, by omega, hkt⟩
      simp only [iff_false_intro hb, hiff, ↓reduceIte, zero_add]

private theorem heaLayersPQC_paramCount (n : ℕ) (hn : 2 ≤ n) (L : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ L) (j : Fin (heaParamCount n L)),
      (heaLayersPQC n hn L d hd).paramCount j =
        if ∃ (l : Fin L) (k : Fin n) (s : Fin 3), l.1 < d ∧ heaLayerParam n L l k s = j
        then 1 else 0
  | 0, _, j => by simp [heaLayersPQC]
  | d + 1, hd, j => by
    rw [heaLayersPQC, PQC.paramCount_append, heaLayersPQC_paramCount n hn L d (by omega) j,
      heaLayerPQC, heaLayerPQCAux_paramCount]
    have hall_n : (∃ (k : Fin n) (s : Fin 3), k.1 < n ∧ heaLayerParam n L ⟨d, by omega⟩ k s = j) ↔
          ∃ (k : Fin n) (s : Fin 3), heaLayerParam n L ⟨d, by omega⟩ k s = j :=
      ⟨fun ⟨k, s, _, h⟩ => ⟨k, s, h⟩, fun ⟨k, s, h⟩ => ⟨k, s, k.2, h⟩⟩
    simp_rw [hall_n]
    by_cases hcur : ∃ (k : Fin n) (s : Fin 3), heaLayerParam n L ⟨d, by omega⟩ k s = j
    · rcases hcur with ⟨k, s, hks⟩
      have hprev : ¬∃ (l : Fin L) (k' : Fin n) (s' : Fin 3),
          l.1 < d ∧ heaLayerParam n L l k' s' = j := by
        rintro ⟨l, k', s', hld, hlk⟩
        have hleq := (heaLayerParam_inj (hlk.trans hks.symm)).1
        have : l.1 = d := congrArg Fin.val hleq
        omega
      have hex : ∃ (l : Fin L) (k' : Fin n) (s' : Fin 3),
          l.1 < d + 1 ∧ heaLayerParam n L l k' s' = j :=
        ⟨⟨d, by omega⟩, k, s, Nat.lt_succ_self d, hks⟩
      have hcur' : ∃ (k : Fin n) (s : Fin 3), heaLayerParam n L ⟨d, by omega⟩ k s = j :=
        ⟨k, s, hks⟩
      simp only [iff_true_intro hcur', iff_false_intro hprev, iff_true_intro hex, ↓reduceIte,
        zero_add]
    · have hiff :
          (∃ (l : Fin L) (k : Fin n) (s : Fin 3), l.1 < d + 1 ∧ heaLayerParam n L l k s = j) ↔
          ∃ (l : Fin L) (k : Fin n) (s : Fin 3), l.1 < d ∧ heaLayerParam n L l k s = j := by
        constructor
        · rintro ⟨l, k, s, hld, hlk⟩
          by_cases hlt : l.1 < d
          · exact ⟨l, k, s, hlt, hlk⟩
          · exfalso; apply hcur
            have hleq : l = ⟨d, by omega⟩ := Fin.ext (by dsimp; omega)
            exact ⟨k, s, hleq ▸ hlk⟩
        · rintro ⟨l, k, s, hld, hlk⟩; exact ⟨l, k, s, by omega, hlk⟩
      simp only [iff_false_intro hcur, hiff, ↓reduceIte, add_zero]

private theorem heaFinalLayerAux_paramCount (n L : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n) (j : Fin (heaParamCount n L)),
      (heaFinalLayerAux n L r hr).paramCount j =
        if ∃ (q : Fin n) (s : Fin 2), q.1 < r ∧ heaFinalParam n L q s = j then 1 else 0
  | 0, _, j => by simp [heaFinalLayerAux]
  | r + 1, hr, j => by
    rw [heaFinalLayerAux, PQC.paramCount_append, heaFinalLayerAux_paramCount n L r (by omega) j]
    simp only [PQC.paramCount_cons, PQC.paramCount_nil, ParameterizedGate.param?_rotZ,
      ParameterizedGate.param?_rotX, Option.some.injEq, add_zero]
    by_cases h0 : heaFinalParam n L ⟨r, by omega⟩ 0 = j
    · have h1 : heaFinalParam n L ⟨r, by omega⟩ 1 ≠ j := fun h => by
        have := (heaFinalParam_inj (h.trans h0.symm)).2; exact absurd this (by decide)
      have hprev : ¬∃ (q : Fin n) (s : Fin 2), q.1 < r ∧ heaFinalParam n L q s = j := by
        rintro ⟨q, s, hqr, hqs⟩
        have hqeq := (heaFinalParam_inj (hqs.trans h0.symm)).1
        have : q.1 = r := congrArg Fin.val hqeq
        omega
      have hex : ∃ (q : Fin n) (s : Fin 2), q.1 < r + 1 ∧ heaFinalParam n L q s = j :=
        ⟨⟨r, by omega⟩, 0, Nat.lt_succ_self r, h0⟩
      simp only [iff_true_intro h0, iff_false_intro h1, iff_false_intro hprev, iff_true_intro hex,
        ↓reduceIte, zero_add, add_zero]
    · by_cases h1 : heaFinalParam n L ⟨r, by omega⟩ 1 = j
      · have hprev : ¬∃ (q : Fin n) (s : Fin 2), q.1 < r ∧ heaFinalParam n L q s = j := by
          rintro ⟨q, s, hqr, hqs⟩
          have hqeq := (heaFinalParam_inj (hqs.trans h1.symm)).1
          have : q.1 = r := congrArg Fin.val hqeq
          omega
        have hex : ∃ (q : Fin n) (s : Fin 2), q.1 < r + 1 ∧ heaFinalParam n L q s = j :=
          ⟨⟨r, by omega⟩, 1, Nat.lt_succ_self r, h1⟩
        simp only [iff_false_intro h0, iff_true_intro h1, iff_false_intro hprev,
          iff_true_intro hex, ↓reduceIte, zero_add]
      · have hiff : (∃ (q : Fin n) (s : Fin 2), q.1 < r + 1 ∧ heaFinalParam n L q s = j) ↔
            ∃ (q : Fin n) (s : Fin 2), q.1 < r ∧ heaFinalParam n L q s = j := by
          constructor
          · rintro ⟨q, s, hqr, hqs⟩
            by_cases hlt : q.1 < r
            · exact ⟨q, s, hlt, hqs⟩
            · exfalso
              have hqeq : q = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hqeq] at hqs; fin_cases s
              · exact h0 hqs
              · exact h1 hqs
          · rintro ⟨q, s, hqr, hqs⟩; exact ⟨q, s, by omega, hqs⟩
        simp only [iff_false_intro h0, iff_false_intro h1, hiff, ↓reduceIte, add_zero]

/-- `hardwareEfficientPQC n hn L` satisfies Assumption 1(1) (`main.tex:192`). -/
theorem hardwareEfficientPQC_isAssumptionOne (n : ℕ) (hn : 2 ≤ n) (L : ℕ) :
    (hardwareEfficientPQC n hn L).IsAssumptionOne := by
  have hblk : ∀ (l : Fin L) (k : Fin n), (heaBlockPQC n hn L l k).IsAssumptionOne := by
    intro l k; rw [PQC.isAssumptionOne_iff]; intro g hg
    simp only [heaBlockPQC, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ParameterizedGate.isAssumptionOne_rotZ _ _
    · exact ParameterizedGate.isAssumptionOne_rotX _ _
    · exact ParameterizedGate.isAssumptionOne_rotZ _ _
    · exact ParameterizedGate.isAssumptionOne_cnot _ _ _
  have hlay : ∀ (l : Fin L) (r : ℕ) (hr : r ≤
    n), (heaLayerPQCAux n hn L l r hr).IsAssumptionOne := by
    intro l r hr
    induction r with
    | zero => rw [PQC.isAssumptionOne_iff]; simp [heaLayerPQCAux]
    | succ r ih =>
      rw [heaLayerPQCAux, PQC.isAssumptionOne_append]
      exact ⟨hblk l ⟨r, by omega⟩, ih (by omega)⟩
  have hlays : ∀ (d : ℕ) (hd : d ≤ L), (heaLayersPQC n hn L d hd).IsAssumptionOne := by
    intro d hd
    induction d with
    | zero => rw [PQC.isAssumptionOne_iff]; simp [heaLayersPQC]
    | succ d ih =>
      rw [heaLayersPQC, PQC.isAssumptionOne_append]
      exact ⟨ih (by omega), hlay ⟨d, by omega⟩ n le_rfl⟩
  have hfin : ∀ (r : ℕ) (hr : r ≤ n), (heaFinalLayerAux n L r hr).IsAssumptionOne := by
    intro r hr
    induction r with
    | zero => rw [PQC.isAssumptionOne_iff]; simp [heaFinalLayerAux]
    | succ r ih =>
      rw [heaFinalLayerAux, PQC.isAssumptionOne_append]
      refine ⟨ih (by omega), ?_⟩
      rw [PQC.isAssumptionOne_iff]; intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ParameterizedGate.isAssumptionOne_rotZ _ _
      · exact ParameterizedGate.isAssumptionOne_rotX _ _
  rw [hardwareEfficientPQC, PQC.isAssumptionOne_append]
  exact ⟨hlays L le_rfl, hfin n le_rfl⟩

/-- `hardwareEfficientPQC n hn L` has distinct parameters (every `θ_j` appears exactly once). -/
theorem hardwareEfficientPQC_distinctParams (n : ℕ) (hn : 2 ≤ n) (L : ℕ) :
    (hardwareEfficientPQC n hn L).DistinctParams := by
  rw [PQC.distinctParams_iff]; intro j
  rw [hardwareEfficientPQC, PQC.paramCount_append, heaLayersPQC_paramCount,
    heaFinalLayerAux_paramCount]
  by_cases hlay : ∃ (l : Fin L) (k : Fin n) (s : Fin 3), l.1 < L ∧ heaLayerParam n L l k s = j
  · rcases hlay with ⟨l, k, s, hl, hlk⟩
    have hno : ¬∃ (q : Fin n) (t : Fin 2), q.1 < n ∧ heaFinalParam n L q t = j := by
      rintro ⟨q, t, _, hqt⟩
      exact heaLayerParam_ne_final l k s q t (hlk.trans hqt.symm)
    have hlay' : ∃ (l : Fin L) (k : Fin n) (s : Fin 3), l.1 < L ∧ heaLayerParam n L l k s = j :=
      ⟨l, k, s, hl, hlk⟩
    simp only [iff_true_intro hlay', iff_false_intro hno, ↓reduceIte, add_zero, le_refl]
  · split_ifs <;> omega

/-! ### Part 3: Differentiated Layer Operator and Exact Circuit Peeling -/

/-- Differentiated HEA block operator for slot `s ∈ {0, 1, 2}` (`R_Z, R_X, R_Z`). -/
noncomputable def pauliDiffBlock {n : ℕ} (a b : Fin n) (s : Fin 3) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  match s with
  | 0 => diagDerivRot .Z b (diagAvgRot .X b (diagAvgRot .Z b (diagCnotPullback a b w)))
  | 1 => diagAvgRot .Z b (diagDerivRot .X b (diagAvgRot .Z b (diagCnotPullback a b w)))
  | 2 => diagAvgRot .Z b (diagAvgRot .X b (diagDerivRot .Z b (diagCnotPullback a b w)))

/-- Adjoint of `pauliDiffBlock a b s`. -/
noncomputable def pauliDiffBlockAdj {n : ℕ} (a b : Fin n) (s : Fin 3) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  match s with
  | 0 => diagCnotPullback a b (diagAvgRot .Z b (diagAvgRot .X b (diagDerivRot .Z b w)))
  | 1 => diagCnotPullback a b (diagAvgRot .Z b (diagDerivRot .X b (diagAvgRot .Z b w)))
  | 2 => diagCnotPullback a b (diagDerivRot .Z b (diagAvgRot .X b (diagAvgRot .Z b w)))

/-- Recursive differentiated layer operator: applies `pauliDiffBlock` at block `k` and `pauliBlock`
at all other blocks `r ≠ k`. -/
noncomputable def heaDiffLayerAux (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3) :
    (r : ℕ) → r ≤ n → ((Fin n → Fin 4) → ℝ) → ((Fin n → Fin 4) → ℝ)
  | 0, _, w => w
  | r + 1, hr, w =>
      let kr : Fin n := ⟨r, by omega⟩
      if kr = k then pauliDiffBlock kr (nextIdx n hn kr) s (heaDiffLayerAux n hn k s r (by omega) w)
      else pauliBlock kr (nextIdx n hn kr) (heaDiffLayerAux n hn k s r (by omega) w)

/-- Full differentiated HEA layer operator for block `k : Fin n` and slot `s : Fin 3`. -/
noncomputable def heaDiffLayerOp (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3)
    (w : (Fin n → Fin 4) → ℝ) : (Fin n → Fin 4) → ℝ :=
  heaDiffLayerAux n hn k s n le_rfl w

/-- Recursive adjoint of `heaDiffLayerAux`. -/
noncomputable def heaDiffLayerAdjAux (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3) :
    (r : ℕ) → r ≤ n → ((Fin n → Fin 4) → ℝ) → ((Fin n → Fin 4) → ℝ)
  | 0, _, w => w
  | r + 1, hr, w =>
      let kr : Fin n := ⟨r, by omega⟩
      heaDiffLayerAdjAux n hn k s r (by omega)
        (if kr = k then pauliDiffBlockAdj kr (nextIdx n hn kr) s w
         else pauliBlockAdj kr (nextIdx n hn kr) w)

/-- Adjoint of `heaDiffLayerOp n hn k s`. -/
noncomputable def heaDiffLayerAdj (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3)
    (w : (Fin n → Fin 4) → ℝ) : (Fin n → Fin 4) → ℝ :=
  heaDiffLayerAdjAux n hn k s n le_rfl w

/-- Output diagonal weight after peeling `heaFinalLayerAux`: applies
`diagAvgRot .Z q ∘ diagAvgRot .X q` across all qubits `q = 0, …, r - 1`. -/
noncomputable def heaFinalDiagAux (n : ℕ) :
    (r : ℕ) → r ≤ n → ((Fin n → Fin 4) → ℝ) → ((Fin n → Fin 4) → ℝ)
  | 0, _, w => w
  | r + 1, hr, w =>
      let q : Fin n := ⟨r, by omega⟩
      heaFinalDiagAux n r (by omega) (diagAvgRot .Z q (diagAvgRot .X q w))

/-- Elementary structural properties of `diagAvgRot`. -/
theorem diagAvgRot_basic {n : ℕ} (ax : RotAxis) (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    diagAvgRot ax q w 0 = w 0 ∧
    (∑ p : Fin n → Fin 4, diagAvgRot ax q w p) = ∑ p : Fin n → Fin 4, w p ∧
    ((∀ p, 0 ≤ w p) → ∀ p, 0 ≤ diagAvgRot ax q w p) ∧
    (∀ c : ℝ, (∀ p, p ≠ 0 → w p ≤ c) → ∀ p, p ≠ 0 → diagAvgRot ax q w p ≤ c) ∧
    (∀ c₀ c₁ : ℝ, (∀ p, w p = if p = 0 then c₀ else c₁) →
      ∀ p, diagAvgRot ax q w p = if p = 0 then c₀ else c₁) := by
  have hpart_ne0 : ∀ p : Fin n → Fin 4, ¬(p q = 0 ∨ p q = ax.idx) →
      Function.update p q (ax.partner (p q)) ≠ 0 := by
    intro p hfix h0
    have hq := congrFun h0 q
    simp only [Function.update_self, Pi.zero_apply] at hq
    have : ax.partner (p q) ≠ 0 := by
      generalize p q = a at hfix ⊢
      cases ax <;> fin_cases a <;> simp at hfix ⊢
    exact this hq
  refine ⟨by rw [diagAvgRot_apply]; simp, ?_, ?_, ?_, ?_⟩
  · have h := diagAvgRot_selfAdjoint ax q w (fun _ => 1)
    have h1 : diagAvgRot ax q (fun _ => (1 : ℝ)) = fun _ => 1 := by
      funext p; rw [diagAvgRot_apply]; split_ifs <;> ring
    simpa [pauliDot_eq, h1] using h
  · intro hnn p; rw [diagAvgRot_apply]; split_ifs
    · exact hnn p
    · linarith [hnn p, hnn (Function.update p q (ax.partner (p q)))]
  · intro c hle p hp0; rw [diagAvgRot_apply]; split_ifs with hfix
    · exact hle p hp0
    · linarith [hle p hp0, hle _ (hpart_ne0 p hfix)]
  · intro c₀ c₁ hconst p; rw [diagAvgRot_apply]
    by_cases hfix : p q = 0 ∨ p q = ax.idx
    · simp only [iff_true_intro hfix, ↓reduceIte]; exact hconst p
    · have hp0 : p ≠ 0 := fun h => hfix (Or.inl (by simp [h]))
      have hp'0 := hpart_ne0 p hfix
      simp only [iff_false_intro hfix, ↓reduceIte, hconst p, hconst _,
        iff_false_intro hp0, iff_false_intro hp'0]; ring

/-- Elementary structural properties of `diagCnotPullback`. -/
theorem diagCnotPullback_basic {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (w : (Fin n → Fin 4) → ℝ) :
    diagCnotPullback a b w 0 = w 0 ∧
    (∑ p : Fin n → Fin 4, diagCnotPullback a b w p) = ∑ p : Fin n → Fin 4, w p ∧
    ((∀ p, 0 ≤ w p) → ∀ p, 0 ≤ diagCnotPullback a b w p) ∧
    (∀ c : ℝ, (∀ p, p ≠ 0 → w p ≤ c) → ∀ p, p ≠ 0 → diagCnotPullback a b w p ≤ c) ∧
    (∀ c₀ c₁ : ℝ, (∀ p, w p = if p = 0 then c₀ else c₁) →
      ∀ p, diagCnotPullback a b w p = if p = 0 then c₀ else c₁) := by
  have hiff0 : ∀ p : Fin n → Fin 4,
      Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
        (cnotPerm (p a, p b)).2 = 0 ↔ p = 0 := by
    intro p; constructor
    · intro h
      have ha := congrFun h a; have hb := congrFun h b
      simp only [Function.update_of_ne hne, Function.update_self, Pi.zero_apply] at ha hb
      have hpab : p a = 0 ∧ p b = 0 :=
        (cnotPerm_eq_zero_iff (p a) (p b)).mp (Prod.ext ha hb)
      funext i; by_cases hib : i = b
      · subst hib; exact hpab.2
      · by_cases hia : i = a
        · subst hia; exact hpab.1
        · have hi := congrFun h i
          simpa [Function.update_of_ne hib, Function.update_of_ne hia] using hi
    · rintro rfl; funext i; by_cases hib : i = b
      · subst hib; simp
      · by_cases hia : i = a
        · subst hia; simp [hib]
        · simp [hib]
  refine ⟨by rw [diagCnotPullback_apply, (hiff0 0).mpr rfl], ?_, ?_, ?_, ?_⟩
  · have h := diagCnotPullback_selfAdjoint a b hne w (fun _ => 1)
    simpa [pauliDot_eq, diagCnotPullback_apply] using h
  · intro hnn p; rw [diagCnotPullback_apply]; exact hnn _
  · intro c hle p hp0; rw [diagCnotPullback_apply]
    exact hle _ (fun h => hp0 ((hiff0 p).mp h))
  · intro c₀ c₁ hconst p; rw [diagCnotPullback_apply, hconst _]; simp [hiff0 p]

/-- Elementary structural properties of `diagDerivRot`. -/
theorem diagDerivRot_basic {n : ℕ} (ax : RotAxis) (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    diagDerivRot ax q w 0 = 0 ∧
    (∑ p : Fin n → Fin 4, (diagDerivRot ax q w p) ^ 2) ≤ ∑ p : Fin n → Fin 4, (w p) ^ 2 ∧
    ((∀ p, 0 ≤ w p) → ∀ p, 0 ≤ diagDerivRot ax q w p) ∧
    (∀ c : ℝ, 0 ≤ c → (∀ p, p ≠ 0 → w p ≤ c) → ∀ p, diagDerivRot ax q w p ≤ c) := by
  have hle_avg : ∀ p, (diagDerivRot ax q w p) ^ 2 ≤ (diagAvgRot ax q w p) ^ 2 := fun p => by
    rw [diagDerivRot_apply, diagAvgRot_apply]; split_ifs
    · rw [zero_pow (by decide)]; exact sq_nonneg _
    · exact le_rfl
  refine ⟨by rw [diagDerivRot_apply]; simp,
    (Finset.sum_le_sum fun p _ => hle_avg p).trans (diagAvgRot_normSq_le ax q w), ?_, ?_⟩
  · intro hnn p; rw [diagDerivRot_apply]; split_ifs
    · exact le_rfl
    · linarith [hnn p, hnn (Function.update p q (ax.partner (p q)))]
  · intro c hc hle p; rw [diagDerivRot_apply]; split_ifs with hfix
    · exact hc
    · have hp0 : p ≠ 0 := fun h => hfix (Or.inl (by simp [h]))
      have hp'0 : Function.update p q (ax.partner (p q)) ≠ 0 := by
        intro h0; have hq := congrFun h0 q; simp only [Function.update_self, Pi.zero_apply] at hq
        have : ax.partner (p q) ≠ 0 := by
          generalize p q = a at hfix ⊢
          cases ax <;> fin_cases a <;> simp at hfix ⊢
        exact this hq
      linarith [hle p hp0, hle _ hp'0]

/-- Exact sum of `diagDerivRot` on a piecewise-constant weight. -/
theorem diagDerivRot_sum_const {n : ℕ} (ax : RotAxis) (q : Fin n) (c₀ c₁ : ℝ) :
    (∑ p : Fin n → Fin 4, diagDerivRot ax q (fun r => if r = 0 then c₀ else c₁) p) =
      ((4 : ℝ) ^ n / 2) * c₁ := by
  have hterm : ∀ p : Fin n → Fin 4,
      diagDerivRot ax q (fun r => if r = 0 then c₀ else c₁) p =
        if p q = 0 ∨ p q = ax.idx then 0 else c₁ := by
    intro p; rw [diagDerivRot_apply]
    by_cases hfix : p q = 0 ∨ p q = ax.idx
    · simp only [iff_true_intro hfix, ↓reduceIte]
    · have hp0 : p ≠ 0 := fun h => hfix (Or.inl (by simp [h]))
      have hp'0 : Function.update p q (ax.partner (p q)) ≠ 0 := by
        intro h0; have hq := congrFun h0 q; simp only [Function.update_self, Pi.zero_apply] at hq
        have : ax.partner (p q) ≠ 0 := by
          generalize p q = a at hfix ⊢
          cases ax <;> fin_cases a <;> simp at hfix ⊢
        exact this hq
      simp only [iff_false_intro hfix, iff_false_intro hp0, iff_false_intro hp'0, ↓reduceIte]; ring
  simp_rw [hterm]
  let e : (Fin n → Fin 4) ≃ ({i : Fin n // i ≠ q} → Fin 4) × Fin 4 :=
    { toFun := fun p => (fun i => p i.1, p q)
      invFun := fun t i => if h : i = q then t.2 else t.1 ⟨i, h⟩
      left_inv := fun p => by funext i; by_cases h : i = q <;> simp [h]
      right_inv := fun ⟨r, a⟩ => by
        apply Prod.ext
        · funext ⟨i, h⟩; simp [h]
        · simp }
  rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  have hinner : ∀ r : {i : Fin n // i ≠ q} → Fin 4,
      (∑ a : Fin 4, if e.symm (r, a) q = 0 ∨ e.symm (r, a) q = ax.idx then (0 : ℝ) else c₁) =
        2 * c₁ := by
    intro r
    have hq : ∀ a : Fin 4, e.symm (r, a) q = a := fun a => by simp [e]
    simp_rw [hq]
    cases ax <;> simp only [Fin.sum_univ_four, RotAxis.idx_X, RotAxis.idx_Y, RotAxis.idx_Z,
      Fin.reduceEq, or_self, or_true, or_false, ↓reduceIte] <;> ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 q)
  have h4 : (4 : ℝ) ^ n = (4 : ℝ) ^ (n - 1) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
  rw [h4]; ring

private theorem heaFinalLayer_peel (n : ℕ) (L : ℕ) (C : PQC n (heaParamCount n L))
    (hC0 : ∀ (q : Fin n) (s : Fin 2), C.paramCount (heaFinalParam n L q s) = 0)
    (l : Fin L) (k : Fin n) (s : Fin 3)
    (hdist : (C ++ heaFinalLayerAux n L n le_rfl).DistinctParams)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (C ++ heaFinalLayerAux n L n le_rfl) (heaLayerParam n L l k s) T ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq C (heaLayerParam n L l k s)
          (pauliDiag (heaFinalDiagAux n n le_rfl fun p => T p p)) ρ) := by
  -- Peel qubits `n-1` down to `0`, tracking the set of already-diagonalized qubits `{i | i.1 ≥ r}`!
  have hstep : ∀ (r : ℕ) (hr : r ≤ n) (U : PauliPairTensor n),
      (∀ p₁ p₂ : Fin n → Fin 4, (∃ i : Fin n, r ≤ i.1 ∧ p₁ i ≠ p₂ i) → U p₁ p₂ = 0) →
      (C ++ heaFinalLayerAux n L r hr).DistinctParams →
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (C ++ heaFinalLayerAux n L r hr) (heaLayerParam n L l k s) U ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq C (heaLayerParam n L l k s)
          (pauliDiag (heaFinalDiagAux n r hr fun p => U p p)) ρ) := by
    intro r
    induction r with
    | zero =>
      intro hr U hdiag _
      simp only [heaFinalLayerAux, List.append_nil, heaFinalDiagAux]
      refine uniformExpect_congr fun θ => circuit2CopyDerivSq_congr_tensor C _ (fun p₁ p₂ => ?_) ρ θ
      rw [pauliDiag_apply]
      by_cases h : p₁ = p₂
      · subst h; simp
      · simp only [h, ↓reduceIte]
        rcases Function.ne_iff.mp h with ⟨i, hi⟩
        exact hdiag p₁ p₂ ⟨i, Nat.zero_le _, hi⟩
    | succ r ih =>
      intro hr U hdiag hdist_r
      let qr : Fin n := ⟨r, by omega⟩
      let C1 := C ++ heaFinalLayerAux n L r (by omega)
      have happ : C ++ heaFinalLayerAux n L (r + 1) hr =
          (C1 ++ RotAxis.Z.gadget qr (heaFinalParam n L qr 0)) ++
            RotAxis.X.gadget qr (heaFinalParam n L qr 1) := by
        simp only [heaFinalLayerAux, C1, qr, RotAxis.gadget_Z, RotAxis.gadget_X, List.append_assoc,
          List.cons_append, List.nil_append]
      have hdist_x : ((C1 ++ RotAxis.Z.gadget qr (heaFinalParam n L qr 0)) ++
          RotAxis.X.gadget qr (heaFinalParam n L qr 1)).DistinctParams := happ ▸ hdist_r
      have hdist_z : (C1 ++ RotAxis.Z.gadget qr (heaFinalParam n L qr 0)).DistinctParams := by
        rw [PQC.distinctParams_iff]; intro j
        have := PQC.distinctParams_apply hdist_x j
        rw [PQC.paramCount_append] at this; omega
      have hdist_prev : C1.DistinctParams := by
        rw [PQC.distinctParams_iff]; intro j
        have := PQC.distinctParams_apply hdist_z j
        rw [PQC.paramCount_append] at this; omega
      have hc1_x : (C1 ++ RotAxis.Z.gadget qr (heaFinalParam n L qr 0)).paramCount
          (heaFinalParam n L qr 1) = 0 := by
        have h10 : heaFinalParam n L qr 1 ≠ heaFinalParam n L qr 0 := fun h =>
          absurd (heaFinalParam_inj h).2 (by decide)
        rw [PQC.paramCount_append, PQC.paramCount_append, hC0 qr 1, heaFinalLayerAux_paramCount,
          RotAxis.gadget_paramCount_ne .Z qr h10]
        have hno : ¬∃ (q : Fin n) (t : Fin 2), q.1 < r ∧ heaFinalParam n L q t =
            heaFinalParam n L qr 1 := by
          rintro ⟨q, t, hqr, hqt⟩
          have : q.1 = r := congrArg Fin.val (heaFinalParam_inj hqt).1
          omega
        simp only [iff_false_intro hno, ↓reduceIte, add_zero]
      have hc1_z : C1.paramCount (heaFinalParam n L qr 0) = 0 := by
        rw [PQC.paramCount_append, hC0 qr 0, heaFinalLayerAux_paramCount]
        have hno : ¬∃ (q : Fin n) (t : Fin 2), q.1 < r ∧ heaFinalParam n L q t =
            heaFinalParam n L qr 0 := by
          rintro ⟨q, t, hqr, hqt⟩
          have : q.1 = r := congrArg Fin.val (heaFinalParam_inj hqt).1
          omega
        simp only [iff_false_intro hno, ↓reduceIte, add_zero]
      rw [happ,
        uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X qr
          (heaLayerParam_ne_final l k s qr 1).symm hc1_x hdist_x,
        uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Z qr
          (heaLayerParam_ne_final l k s qr 0).symm hc1_z hdist_z]
      let U' := avgRotPullback .Z qr (avgRotPullback .X qr U)
      have hdiag' : ∀ p₁ p₂ : Fin n → Fin 4, (∃ i : Fin n, r ≤ i.1 ∧ p₁ i ≠ p₂ i) →
        U' p₁ p₂ = 0 := by
        rintro p₁ p₂ ⟨i, hir, hine⟩
        by_cases hiq : i = qr
        · subst hiq
          exact avgRotPullback_two_axes_eq_zero_of_ne (by decide) qr U hine
        · have hir' : r + 1 ≤ i.1 := by
            have : i.1 ≠ r := fun h => hiq (Fin.ext h); omega
          have hpres : ∀ (ax : RotAxis) (V : PauliPairTensor n),
              (∀ a b, a i ≠ b i → V a b = 0) →
              ∀ a b, a i ≠ b i → avgRotPullback ax qr V a b = 0 := by
            intro ax V hV a b hab
            rw [avgRotPullback_apply]
            have hupd_ne : Function.update a qr (ax.partner (a qr)) i ≠
                Function.update b qr (ax.partner (b qr)) i := by
              rw [Function.update_of_ne hiq, Function.update_of_ne hiq]; exact hab
            split_ifs
            · exact hV a b hab
            · rw [hV a b hab, hV _ _ hupd_ne]; ring
            · rfl
          exact hpres .Z _ (hpres .X U (fun a b hab => hdiag a b ⟨i, hir', hab⟩)) p₁ p₂ hine
      have hdiag_eq : (fun p => U' p p) = diagAvgRot .Z qr (diagAvgRot .X qr fun p => U p p) := by
        have hdiag_one : ∀ (ax : RotAxis) (V : PauliPairTensor n) (p : Fin n → Fin 4),
            avgRotPullback ax qr V p p = diagAvgRot ax qr (fun r => V r r) p := by
          intro ax V p
          rw [avgRotPullback_apply, diagAvgRot_apply]
          by_cases hfix : p qr = 0 ∨ p qr = ax.idx
          · simp [hfix]
          · simp only [hfix, not_false_eq_true, and_self, ↓reduceIte]
            have hsq : ax.sinSign (p qr) * ax.sinSign (p qr) = 1 := by
              generalize p qr = a at hfix ⊢
              cases ax <;> fin_cases a <;> simp at hfix ⊢
            rw [hsq, one_mul]
        funext p
        simp only [U', hdiag_one .Z, hdiag_one .X]
      rw [ih (by omega) U' hdiag' hdist_prev]
      simp only [heaFinalDiagAux, hdiag_eq]
      rfl
  exact hstep n le_rfl T (fun _ _ ⟨i, hi, _⟩ => absurd hi (not_le.mpr i.2)) hdist

private theorem heaBlock_peel_setup (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) (k : Fin n)
    (C : PQC n (heaParamCount n L))
    (hC0 : ∀ s : Fin 3, C.paramCount (heaLayerParam n L l k s) = 0) :
    let b := nextIdx n hn k
    let c1 := C ++ RotAxis.Z.gadget b (heaLayerParam n L l k 0)
    let c2 := c1 ++ RotAxis.X.gadget b (heaLayerParam n L l k 1)
    let c3 := c2 ++ RotAxis.Z.gadget b (heaLayerParam n L l k 2)
    C ++ heaBlockPQC n hn L l k = c3 ++ [.cnot k b (nextIdx_ne hn k)] ∧
    c2.paramCount (heaLayerParam n L l k 2) = 0 ∧
    c1.paramCount (heaLayerParam n L l k 1) = 0 ∧
    ((C ++ heaBlockPQC n hn L l k).DistinctParams →
      c3.DistinctParams ∧ c2.DistinctParams ∧ c1.DistinctParams) := by
  intro b c1 c2 c3
  have happ : C ++ heaBlockPQC n hn L l k = c3 ++ [.cnot k b (nextIdx_ne hn k)] := by
    simp only [heaBlockPQC, c3, c2, c1, b, RotAxis.gadget_Z, RotAxis.gadget_X, List.append_assoc,
      List.cons_append, List.nil_append]
  have hne_s : ∀ a c : Fin 3, a ≠ c → heaLayerParam n L l k a ≠ heaLayerParam n L l k c :=
    fun a c hac h => hac (heaLayerParam_inj h).2.2
  have hc2 : c2.paramCount (heaLayerParam n L l k 2) = 0 := by
    simp only [c2, c1, PQC.paramCount_append, hC0 2,
      RotAxis.gadget_paramCount_ne .Z b (hne_s 2 0 (by decide)),
      RotAxis.gadget_paramCount_ne .X b (hne_s 2 1 (by decide)), add_zero]
  have hc1 : c1.paramCount (heaLayerParam n L l k 1) = 0 := by
    simp only [c1, PQC.paramCount_append, hC0 1,
      RotAxis.gadget_paramCount_ne .Z b (hne_s 1 0 (by decide)), add_zero]
  refine ⟨happ, hc2, hc1, fun hdist => ?_⟩
  have hdl : ∀ {A B : PQC n (heaParamCount n L)},
      (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB; rw [PQC.distinctParams_iff]; intro r
    have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
  have hd3 : c3.DistinctParams := hdl (happ ▸ hdist)
  exact ⟨hd3, hdl hd3, hdl (hdl hd3)⟩

private theorem peel_heaBlock_expect (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) (k : Fin n)
    (C : PQC n (heaParamCount n L))
    (hC0 : ∀ s : Fin 3, C.paramCount (heaLayerParam n L l k s) = 0)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect (heaParamCount n L)
        (circuit2CopyExpect (C ++ heaBlockPQC n hn L l k) (pauliDiag w) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyExpect C (pauliDiag (pauliBlock k (nextIdx n hn k) w)) ρ) := by
  let b := nextIdx n hn k
  rcases heaBlock_peel_setup n hn L l k C hC0 with ⟨happ, hc2, hc1, _⟩
  rw [happ,
    uniformExpect_congr fun θ => circuit2CopyExpect_append_cnot _ k b (nextIdx_ne hn k) _ _ θ,
    cnotPullback_pauliDiag k b (nextIdx_ne hn k),
    uniformExpect_circuit2CopyExpect_append_rot _ .Z b (heaLayerParam n L l k 2) hc2,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyExpect_append_rot _ .X b (heaLayerParam n L l k 1) hc1,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyExpect_append_rot C .Z b (heaLayerParam n L l k 0) (hC0 0),
    avgRotPullback_pauliDiag, pauliBlock_eq]

private theorem peel_heaBlock_derivSq_ne (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) (k : Fin n)
    (C : PQC n (heaParamCount n L)) {j : Fin (heaParamCount n L)}
    (hne : ∀ s : Fin 3, heaLayerParam n L l k s ≠ j)
    (hC0 : ∀ s : Fin 3, C.paramCount (heaLayerParam n L l k s) = 0)
    (hdist : (C ++ heaBlockPQC n hn L l k).DistinctParams)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (C ++ heaBlockPQC n hn L l k) j (pauliDiag w) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq C j (pauliDiag (pauliBlock k (nextIdx n hn k) w)) ρ) := by
  let b := nextIdx n hn k
  rcases heaBlock_peel_setup n hn L l k C hC0 with ⟨happ, hc2, hc1, hd⟩
  rcases hd hdist with ⟨hd3, hd2, hd1⟩
  rw [happ,
    uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j k b (nextIdx_ne hn k) _ _ θ,
    cnotPullback_pauliDiag k b (nextIdx_ne hn k),
    uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Z b (hne 2) hc2 hd3,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X b (hne 1) hc1 hd2,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne C .Z b (hne 0) (hC0 0) hd1,
    avgRotPullback_pauliDiag, pauliBlock_eq]

private theorem peel_heaBlock_derivSq_eq (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) (k : Fin n)
    (s : Fin 3) (C : PQC n (heaParamCount n L))
    (hC0 : ∀ t : Fin 3, C.paramCount (heaLayerParam n L l k t) = 0)
    (hdist : (C ++ heaBlockPQC n hn L l k).DistinctParams)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (C ++ heaBlockPQC n hn L l k) (heaLayerParam n L l k s)
          (pauliDiag w) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyExpect C (pauliDiag (pauliDiffBlock k (nextIdx n hn k) s w)) ρ) := by
  let b := nextIdx n hn k
  rcases heaBlock_peel_setup n hn L l k C hC0 with ⟨happ, hc2, hc1, hd⟩
  rcases hd hdist with ⟨hd3, hd2, hd1⟩
  have hne : ∀ a c : Fin 3, a ≠ c → heaLayerParam n L l k a ≠ heaLayerParam n L l k c :=
    fun a c hac h => hac (heaLayerParam_inj h).2.2
  rw [happ,
    uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ _ k b (nextIdx_ne hn k) _ _ θ,
    cnotPullback_pauliDiag k b (nextIdx_ne hn k)]
  fin_cases s
  · change uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq _ (heaLayerParam n L l k 0)
          (pauliDiag (diagCnotPullback k b w)) ρ) = _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Z b (hne 2 0 (by decide)) hc2 hd3,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X b (hne 1 0 (by decide)) hc1 hd2,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyDerivSq_append_rot_eq C .Z b (heaLayerParam n L l k 0) (hC0 0) hd1,
      derivRotPullback_pauliDiag]; rfl
  · change uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq _ (heaLayerParam n L l k 1)
          (pauliDiag (diagCnotPullback k b w)) ρ) = _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Z b (hne 2 1 (by decide)) hc2 hd3,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .X b (heaLayerParam n L l k 1) hc1 hd2,
      derivRotPullback_pauliDiag,
      uniformExpect_circuit2CopyExpect_append_rot C .Z b (heaLayerParam n L l k 0) (hC0 0),
      avgRotPullback_pauliDiag]; rfl
  · change uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq _ (heaLayerParam n L l k 2)
          (pauliDiag (diagCnotPullback k b w)) ρ) = _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .Z b (heaLayerParam n L l k 2) hc2 hd3,
      derivRotPullback_pauliDiag,
      uniformExpect_circuit2CopyExpect_append_rot _ .X b (heaLayerParam n L l k 1) hc1,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyExpect_append_rot C .Z b (heaLayerParam n L l k 0) (hC0 0),
      avgRotPullback_pauliDiag]; rfl

private theorem heaLayer_peel_step (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) (r : ℕ)
    (hr : r + 1 ≤ n) (C' : PQC n (heaParamCount n L))
    (hC'0 : ∀ (k : Fin n) (s : Fin 3), k.1 < r + 1 → C'.paramCount (heaLayerParam n L l k s) = 0) :
    C' ++ heaLayerPQCAux n hn L l (r + 1) hr =
      (C' ++ heaBlockPQC n hn L l ⟨r, by omega⟩) ++ heaLayerPQCAux n hn L l r (by omega) ∧
    ∀ (k : Fin n) (s : Fin 3), k.1 < r →
      (C' ++ heaBlockPQC n hn L l ⟨r, by omega⟩).paramCount (heaLayerParam n L l k s) = 0 := by
  refine ⟨by simp only [heaLayerPQCAux, List.append_assoc], fun k s hkr => ?_⟩
  rw [PQC.paramCount_append, hC'0 k s (by omega), heaBlockPQC_paramCount]
  have hno : ¬∃ t : Fin 3, heaLayerParam n L l ⟨r, by omega⟩ t = heaLayerParam n L l k s := by
    rintro ⟨t, ht⟩
    have : r = k.1 := congrArg Fin.val (heaLayerParam_inj ht).2.1
    omega
  simp [hno]

private theorem peel_heaLayer_expect (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L)
    (C : PQC n (heaParamCount n L))
    (hC0 : ∀ (k : Fin n) (s : Fin 3), C.paramCount (heaLayerParam n L l k s) = 0)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect (heaParamCount n L)
        (circuit2CopyExpect (C ++ heaLayerPQC n hn L l) (pauliDiag w) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyExpect C (pauliDiag (pauliLayerLT n hn w)) ρ) := by
  have hstep : ∀ (r : ℕ) (hr : r ≤ n) (C' : PQC n (heaParamCount n L)),
      (∀ (k : Fin n) (s : Fin 3), k.1 < r → C'.paramCount (heaLayerParam n L l k s) = 0) →
      ∀ (u : (Fin n → Fin 4) → ℝ),
      uniformExpect (heaParamCount n L)
        (circuit2CopyExpect (C' ++ heaLayerPQCAux n hn L l r hr) (pauliDiag u) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyExpect C' (pauliDiag (pauliLayerAux n hn r hr u)) ρ) := by
    intro r
    induction r with
    | zero => intro _ C' _ u; simp [heaLayerPQCAux, pauliLayerAux_zero]
    | succ r ih =>
      intro hr C' hC'0 u
      rcases heaLayer_peel_step n hn L l r hr C' hC'0 with ⟨happ, hC1⟩
      rw [happ, ih (by omega) _ hC1 u,
        peel_heaBlock_expect n hn L l ⟨r, by omega⟩ C'
          (fun s => hC'0 ⟨r, by omega⟩ s (by dsimp; omega)),
        pauliLayerAux_succ]
  rw [heaLayerPQC, pauliLayerLT_eq]
  exact hstep n le_rfl C (fun k s _ => hC0 k s) w

private theorem peel_heaLayer_derivSq_ne (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L)
    (C : PQC n (heaParamCount n L)) {j : Fin (heaParamCount n L)}
    (hne : ∀ (k : Fin n) (s : Fin 3), heaLayerParam n L l k s ≠ j)
    (hC0 : ∀ (k : Fin n) (s : Fin 3), C.paramCount (heaLayerParam n L l k s) = 0)
    (hdist : (C ++ heaLayerPQC n hn L l).DistinctParams)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (C ++ heaLayerPQC n hn L l) j (pauliDiag w) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq C j (pauliDiag (pauliLayerLT n hn w)) ρ) := by
  have hdl : ∀ {A B : PQC n (heaParamCount n L)}, (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB; rw [PQC.distinctParams_iff]; intro r
    have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
  have hstep : ∀ (r : ℕ) (hr : r ≤ n) (C' : PQC n (heaParamCount n L)),
      (∀ (k : Fin n) (s : Fin 3), k.1 < r → C'.paramCount (heaLayerParam n L l k s) = 0) →
      (C' ++ heaLayerPQCAux n hn L l r hr).DistinctParams →
      ∀ (u : (Fin n → Fin 4) → ℝ),
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (C' ++ heaLayerPQCAux n hn L l r hr) j (pauliDiag u) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq C' j (pauliDiag (pauliLayerAux n hn r hr u)) ρ) := by
    intro r
    induction r with
    | zero => intro _ C' _ _ u; simp [heaLayerPQCAux, pauliLayerAux_zero]
    | succ r ih =>
      intro hr C' hC'0 hd' u
      rcases heaLayer_peel_step n hn L l r hr C' hC'0 with ⟨happ, hC1⟩
      have hd1 : ((C' ++ heaBlockPQC n hn L l ⟨r, by omega⟩) ++
          heaLayerPQCAux n hn L l r (by omega)).DistinctParams := happ ▸ hd'
      rw [happ, ih (by omega) _ hC1 hd1 u,
        peel_heaBlock_derivSq_ne n hn L l ⟨r, by omega⟩ C' (fun s => hne ⟨r, by omega⟩ s)
          (fun s => hC'0 ⟨r, by omega⟩ s (by dsimp; omega)) (hdl hd1),
        pauliLayerAux_succ]
  rw [heaLayerPQC, pauliLayerLT_eq]
  exact hstep n le_rfl C (fun k s _ => hC0 k s) hdist w

private theorem peel_heaLayer_derivSq_eq (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L)
    (k₀ : Fin n) (s₀ : Fin 3) (C : PQC n (heaParamCount n L))
    (hC0 : ∀ (k : Fin n) (s : Fin 3), C.paramCount (heaLayerParam n L l k s) = 0)
    (hdist : (C ++ heaLayerPQC n hn L l).DistinctParams)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (C ++ heaLayerPQC n hn L l) (heaLayerParam n L l k₀ s₀)
          (pauliDiag w) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyExpect C (pauliDiag (heaDiffLayerOp n hn k₀ s₀ w)) ρ) := by
  have hdl : ∀ {A B : PQC n (heaParamCount n L)}, (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB; rw [PQC.distinctParams_iff]; intro r
    have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
  have hstep : ∀ (r : ℕ) (hr : r ≤ n) (C' : PQC n (heaParamCount n L)),
      (∀ (k : Fin n) (s : Fin 3), k.1 < r → C'.paramCount (heaLayerParam n L l k s) = 0) →
      (C' ++ heaLayerPQCAux n hn L l r hr).DistinctParams →
      ∀ (u : (Fin n → Fin 4) → ℝ),
      if k₀.1 < r then
        uniformExpect (heaParamCount n L)
          (circuit2CopyDerivSq (C' ++ heaLayerPQCAux n hn L l r hr) (heaLayerParam n L l k₀ s₀)
            (pauliDiag u) ρ) =
        uniformExpect (heaParamCount n L)
          (circuit2CopyExpect C' (pauliDiag (heaDiffLayerAux n hn k₀ s₀ r hr u)) ρ)
      else
        uniformExpect (heaParamCount n L)
          (circuit2CopyDerivSq (C' ++ heaLayerPQCAux n hn L l r hr) (heaLayerParam n L l k₀ s₀)
            (pauliDiag u) ρ) =
        uniformExpect (heaParamCount n L)
          (circuit2CopyDerivSq C' (heaLayerParam n L l k₀ s₀)
            (pauliDiag (heaDiffLayerAux n hn k₀ s₀ r hr u)) ρ) := by
    intro r
    induction r with
    | zero => intro _ C' _ _ u; simp [heaLayerPQCAux, heaDiffLayerAux]
    | succ r ih =>
      intro hr C' hC'0 hd' u
      let kr : Fin n := ⟨r, by omega⟩
      rcases heaLayer_peel_step n hn L l r hr C' hC'0 with ⟨happ, hC1⟩
      have hd1 : ((C' ++ heaBlockPQC n hn L l kr) ++
          heaLayerPQCAux n hn L l r (by omega)).DistinctParams := happ ▸ hd'
      have hih := ih (by omega) (C' ++ heaBlockPQC n hn L l kr) hC1 hd1 u
      split_ifs with hlt
      · by_cases hlt' : k₀.1 < r
        · simp only [hlt', ↓reduceIte] at hih
          have hne_kr : kr ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [kr] at this; omega
          rw [happ, hih,
            peel_heaBlock_expect n hn L l kr C' (fun s => hC'0 kr s (by dsimp [kr]; omega))]
          simp [heaDiffLayerAux, kr, hne_kr]
        · simp only [hlt', ↓reduceIte] at hih
          have heq_kr : kr = k₀ := Fin.ext (by dsimp [kr]; omega)
          rw [happ, hih]
          subst heq_kr
          rw [peel_heaBlock_derivSq_eq n hn L l kr s₀ C'
            (fun s => hC'0 kr s (by dsimp [kr]; omega)) (hdl hd1)]
          simp [heaDiffLayerAux, kr]
      · have hlt' : ¬k₀.1 < r := by omega
        simp only [hlt', ↓reduceIte] at hih
        have hne_kr : kr ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [kr] at this; omega
        rw [happ, hih,
          peel_heaBlock_derivSq_ne n hn L l kr C'
            (fun s h => hne_kr (heaLayerParam_inj h).2.1)
            (fun s => hC'0 kr s (by dsimp [kr]; omega)) (hdl hd1)]
        simp [heaDiffLayerAux, kr, hne_kr]
  have hmain := hstep n le_rfl C (fun k s _ => hC0 k s) hdist w
  simpa [heaLayerPQC, heaDiffLayerOp, k₀.2] using hmain

/-- Exact peeled expression for `uniformVariance` of any layer parameter `heaLayerParam n L l k s`
of `hardwareEfficientPQC n hn L`. -/
theorem hea_variance_peeled (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (l : Fin L) (k : Fin n)
    (s : Fin 3) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) :
    uniformVariance (heaParamCount n L)
        (fun θ => partialDeriv
          (fun φ => realCostExpectation ρ H
            ((hardwareEfficientPQC n hn L).unitary φ : Matrix _ _ ℂ))
          (heaLayerParam n L l k s) θ) =
      pauliDot
        ((pauliLayerLT n hn)^[l.1]
          (heaDiffLayerOp n hn k s
            ((pauliLayerLT n hn)^[L - 1 - l.1]
              (heaFinalDiagAux n n le_rfl fun p => (pauliCoord H p).re ^ 2))))
        (fun p => (pauliExpect ρ p) ^ 2) := by
  rw [uniformVariance_pqc_eq_circuit2CopyDerivSq _
    (hardwareEfficientPQC_distinctParams n hn L) ρ hH]
  have hC0_fin : ∀ (q : Fin n) (t : Fin 2),
      (heaLayersPQC n hn L L le_rfl).paramCount (heaFinalParam n L q t) = 0 := by
    intro q t; rw [heaLayersPQC_paramCount]
    have hno : ¬∃ (l' : Fin L) (k' : Fin n) (s' : Fin 3),
        l'.1 < L ∧ heaLayerParam n L l' k' s' = heaFinalParam n L q t := by
      rintro ⟨l', k', s', _, h⟩; exact heaLayerParam_ne_final l' k' s' q t h
    simp only [iff_false_intro hno, ↓reduceIte]
  rw [hardwareEfficientPQC, heaFinalLayer_peel n L _ hC0_fin l k s
    (hardwareEfficientPQC_distinctParams n hn L)]
  have houter_diag : (fun p : Fin n → Fin 4 =>
      pauliOuter (fun r => (pauliCoord H r).re) p p) = fun p => (pauliCoord H p).re ^ 2 := by
    funext p; rw [pauliOuter_apply, sq]
  rw [houter_diag]
  have hdl : ∀ {A B : PQC n (heaParamCount n L)}, (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB; rw [PQC.distinctParams_iff]; intro r
    have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
  have hd_layers : ∀ (d : ℕ) (hd : d ≤ L), (heaLayersPQC n hn L d hd).DistinctParams := by
    intro d hd
    rw [PQC.distinctParams_iff]; intro j
    rw [heaLayersPQC_paramCount]; split_ifs <;> omega
  have hpeel_above : ∀ (d : ℕ) (hd : d ≤ L) (hgt : l.1 + 1 ≤ d) (u : (Fin n → Fin 4) → ℝ),
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (heaLayersPQC n hn L d hd) (heaLayerParam n L l k s)
          (pauliDiag u) ρ) =
      uniformExpect (heaParamCount n L)
        (circuit2CopyDerivSq (heaLayersPQC n hn L (l.1 + 1) l.2) (heaLayerParam n L l k s)
          (pauliDiag ((pauliLayerLT n hn)^[d - (l.1 + 1)] u)) ρ) := by
    intro d
    induction d with
    | zero => intro _ hgt; omega
    | succ d ih =>
      intro hd hgt u
      by_cases heq : d = l.1
      · subst heq; simp
      · have hgt' : l.1 + 1 ≤ d := by omega
        have hne : ∀ (k' : Fin n) (s' : Fin 3),
            heaLayerParam n L ⟨d, by omega⟩ k' s' ≠ heaLayerParam n L l k s := by
          intro k' s' h; have : d = l.1 := congrArg Fin.val (heaLayerParam_inj h).1; omega
        have hC0 : ∀ (k' : Fin n) (s' : Fin 3),
            (heaLayersPQC n hn L d (by omega)).paramCount (heaLayerParam n L ⟨d, by omega⟩ k' s') =
              0 := by
          intro k' s'; rw [heaLayersPQC_paramCount]
          have hno : ¬∃ (l' : Fin L) (k'' : Fin n) (s'' : Fin 3),
              l'.1 < d ∧ heaLayerParam n L l' k'' s'' = heaLayerParam n L ⟨d, by omega⟩ k' s' := by
            rintro ⟨l', k'', s'', hl', h⟩
            have : l'.1 = d := congrArg Fin.val (heaLayerParam_inj h).1; omega
          simp only [iff_false_intro hno, ↓reduceIte]
        rw [heaLayersPQC,
          peel_heaLayer_derivSq_ne n hn L ⟨d, by omega⟩ _ hne hC0 (hd_layers (d + 1) hd),
          ih (by omega) hgt' (pauliLayerLT n hn u)]
        have hsub : d + 1 - (l.1 + 1) = (d - (l.1 + 1)) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply]
  have hpeel_below : ∀ (d : ℕ) (hd : d ≤ L) (u : (Fin n → Fin 4) → ℝ),
      uniformExpect (heaParamCount n L)
        (circuit2CopyExpect (heaLayersPQC n hn L d hd) (pauliDiag u) ρ) =
      pauliDot ((pauliLayerLT n hn)^[d] u) (fun p => (pauliExpect ρ p) ^ 2) := by
    intro d
    induction d with
    | zero =>
      intro _ u
      rw [heaLayersPQC, uniformExpect_congr fun θ => circuit2CopyExpect_nil_diag u ρ θ,
        uniformExpect_const, Function.iterate_zero, id_eq, pauliDot_eq]
    | succ d ih =>
      intro hd u
      have hC0 : ∀ (k' : Fin n) (s' : Fin 3),
          (heaLayersPQC n hn L d (by omega)).paramCount (heaLayerParam n L ⟨d, by omega⟩ k' s') =
            0 := by
        intro k' s'; rw [heaLayersPQC_paramCount]
        have hno : ¬∃ (l' : Fin L) (k'' : Fin n) (s'' : Fin 3),
            l'.1 < d ∧ heaLayerParam n L l' k'' s'' = heaLayerParam n L ⟨d, by omega⟩ k' s' := by
          rintro ⟨l', k'', s'', hl', h⟩
          have : l'.1 = d := congrArg Fin.val (heaLayerParam_inj h).1; omega
        simp only [iff_false_intro hno, ↓reduceIte]
      rw [heaLayersPQC, peel_heaLayer_expect n hn L ⟨d, by omega⟩ _ hC0,
        ih (by omega), Function.iterate_succ_apply]
  have hC0_l : ∀ (k' : Fin n) (s' : Fin 3),
      (heaLayersPQC n hn L l.1 (by omega)).paramCount (heaLayerParam n L l k' s') = 0 := by
    intro k' s'; rw [heaLayersPQC_paramCount]
    have hno : ¬∃ (l' : Fin L) (k'' : Fin n) (s'' : Fin 3),
        l'.1 < l.1 ∧ heaLayerParam n L l' k'' s'' = heaLayerParam n L l k' s' := by
      rintro ⟨l', k'', s'', hl', h⟩
      have : l'.1 = l.1 := congrArg Fin.val (heaLayerParam_inj h).1; omega
    simp only [iff_false_intro hno, ↓reduceIte]
  rw [hpeel_above L le_rfl l.2, heaLayersPQC]
  have hl_eta : (⟨l.1, l.2⟩ : Fin L) = l := rfl
  have hsub_eq : L - (l.1 + 1) = L - 1 - l.1 := by omega
  rw [hl_eta, hsub_eq,
    peel_heaLayer_derivSq_eq n hn L l k s _ hC0_l (hd_layers (l.1 + 1) l.2),
    hpeel_below l.1 (by omega)]


/-- Unfolding lemma for `pauliDiffBlock`. -/
theorem pauliDiffBlock_eq {n : ℕ} (a b : Fin n) (s : Fin 3) (w : (Fin n → Fin 4) → ℝ) :
    pauliDiffBlock a b s w =
      match s with
      | 0 => diagDerivRot .Z b (diagAvgRot .X b (diagAvgRot .Z b (diagCnotPullback a b w)))
      | 1 => diagAvgRot .Z b (diagDerivRot .X b (diagAvgRot .Z b (diagCnotPullback a b w)))
      | 2 => diagAvgRot .Z b (diagAvgRot .X b (diagDerivRot .Z b (diagCnotPullback a b w))) := by
  rfl

/-- Unfolding lemma for `pauliDiffBlockAdj`. -/
theorem pauliDiffBlockAdj_eq {n : ℕ} (a b : Fin n) (s : Fin 3) (w : (Fin n → Fin 4) → ℝ) :
    pauliDiffBlockAdj a b s w =
      match s with
      | 0 => diagCnotPullback a b (diagAvgRot .Z b (diagAvgRot .X b (diagDerivRot .Z b w)))
      | 1 => diagCnotPullback a b (diagAvgRot .Z b (diagDerivRot .X b (diagAvgRot .Z b w)))
      | 2 => diagCnotPullback a b (diagDerivRot .Z b (diagAvgRot .X b (diagAvgRot .Z b w))) := by
  rfl

/-- Base unfolding lemma for `heaDiffLayerAux`. -/
theorem heaDiffLayerAux_zero (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3)
    (w : (Fin n → Fin 4) → ℝ) :
    heaDiffLayerAux n hn k s 0 (Nat.zero_le n) w = w := by rfl

/-- Step unfolding lemma for `heaDiffLayerAux`. -/
theorem heaDiffLayerAux_succ (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3)
    (r : ℕ) (hr : r + 1 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    heaDiffLayerAux n hn k s (r + 1) hr w =
      let kr : Fin n := ⟨r, by omega⟩
      if kr = k then pauliDiffBlock kr (nextIdx n hn kr) s (heaDiffLayerAux n hn k s r (by omega) w)
      else pauliBlock kr (nextIdx n hn kr) (heaDiffLayerAux n hn k s r (by omega) w) := by rfl

/-- Unfolding lemma for `heaDiffLayerOp`. -/
theorem heaDiffLayerOp_eq (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3)
    (w : (Fin n → Fin 4) → ℝ) :
    heaDiffLayerOp n hn k s w = heaDiffLayerAux n hn k s n le_rfl w := by rfl

/-- Base unfolding lemma for `heaDiffLayerAdjAux`. -/
theorem heaDiffLayerAdjAux_zero (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3)
    (w : (Fin n → Fin 4) → ℝ) :
    heaDiffLayerAdjAux n hn k s 0 (Nat.zero_le n) w = w := by rfl

/-- Step unfolding lemma for `heaDiffLayerAdjAux`. -/
theorem heaDiffLayerAdjAux_succ (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3)
    (r : ℕ) (hr : r + 1 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    heaDiffLayerAdjAux n hn k s (r + 1) hr w =
      let kr : Fin n := ⟨r, by omega⟩
      heaDiffLayerAdjAux n hn k s r (by omega)
        (if kr = k then pauliDiffBlockAdj kr (nextIdx n hn kr) s w
         else pauliBlockAdj kr (nextIdx n hn kr) w) := by rfl

/-- Unfolding lemma for `heaDiffLayerAdj`. -/
theorem heaDiffLayerAdj_eq (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3)
    (w : (Fin n → Fin 4) → ℝ) :
    heaDiffLayerAdj n hn k s w = heaDiffLayerAdjAux n hn k s n le_rfl w := by rfl

/-- Structural invariants of `heaFinalDiagAux`: Z-invariance, value at 0, sum, nonnegativity. -/
theorem heaFinalDiag_props (n : ℕ) (w : (Fin n → Fin 4) → ℝ) :
    IsZInvariant (heaFinalDiagAux n n le_rfl w) ∧
    heaFinalDiagAux n n le_rfl w 0 = w 0 ∧
    (∑ p : Fin n → Fin 4, heaFinalDiagAux n n le_rfl w p) = ∑ p : Fin n → Fin 4, w p ∧
    ((∀ p, 0 ≤ w p) → ∀ p, 0 ≤ heaFinalDiagAux n n le_rfl w p) := by
  have hstep : ∀ (r : ℕ) (hr : r ≤ n) (u : (Fin n → Fin 4) → ℝ),
      (∀ q : Fin n, r ≤ q.1 → IsZInvariantAt q u) →
      IsZInvariant (heaFinalDiagAux n r hr u) ∧
      heaFinalDiagAux n r hr u 0 = u 0 ∧
      (∑ p, heaFinalDiagAux n r hr u p) = ∑ p, u p ∧
      ((∀ p, 0 ≤ u p) → ∀ p, 0 ≤ heaFinalDiagAux n r hr u p) := by
    intro r; induction r with
    | zero =>
      intro _ u hu
      exact ⟨isZInvariant_of_forall_at fun q => hu q (Nat.zero_le _), rfl, rfl, fun h => h⟩
    | succ r ih =>
      intro hr u hu
      let qr : Fin n := ⟨r, by omega⟩
      let u' := diagAvgRot .Z qr (diagAvgRot .X qr u)
      have hu' : ∀ q : Fin n, r ≤ q.1 → IsZInvariantAt q u' := by
        intro q hqr
        by_cases hqq : q = qr
        · subst hqq; rw [isZInvariantAt_iff]; intro p
          simp only [u', diagAvgRot_apply, Function.update_self, RotAxis.idx_Z,
            RotAxis.partner_Z_one, RotAxis.partner_Z_two, Function.update_idem, Fin.reduceEq,
            or_self, ↓reduceIte]
          ring
        · have hqr' : r + 1 ≤ q.1 := by have : q.1 ≠ r := fun h => hqq (Fin.ext h); omega
          have hpres : ∀ (ax : RotAxis) (f : (Fin n → Fin 4) → ℝ),
              IsZInvariantAt q f → IsZInvariantAt q (diagAvgRot ax qr f) := by
            intro ax f hqf
            rw [isZInvariantAt_iff] at hqf ⊢
            intro p
            simp only [diagAvgRot_apply, Function.update_of_ne (Ne.symm hqq)]
            have hcomm : ∀ c d : Fin 4,
                Function.update (Function.update p q c) qr d =
                  Function.update (Function.update p qr d) q c := fun c d =>
              Function.update_comm hqq c d p
            split_ifs
            · exact hqf p
            · rw [hqf p, hcomm 1, hcomm 2, hqf _]
          exact hpres .Z _ (hpres .X u (hu q hqr'))
      rcases ih (by omega) u' hu' with ⟨hz, h0, hs, hnn⟩
      refine ⟨hz, ?_, ?_, ?_⟩
      · exact h0.trans ((diagAvgRot_basic .Z qr _).1.trans (diagAvgRot_basic .X qr u).1)
      · exact hs.trans ((diagAvgRot_basic .Z qr _).2.1.trans (diagAvgRot_basic .X qr u).2.1)
      · intro hu_nn
        exact hnn ((diagAvgRot_basic .Z qr _).2.2.1 ((diagAvgRot_basic .X qr u).2.2.1 hu_nn))
  exact hstep n le_rfl w (fun q hq => absurd hq (not_le.mpr q.2))


end Papers.arxiv_2102_01828

end
