module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.QSVTRobust
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex/Real Even-Odd Polynomial Decomposition and Generic LCU-QSVT Compiler

This module provides the reusable algebraic and circuit-level infrastructure for arbitrary-parity
complex and real Quantum Signal Value Transformation (Lemma 3, `\label{QSVT}`, and Theorem 4,
`\label{NTCAalg}`):

1. Complex-to-real and even/odd polynomial decomposition (`polyRe`, `polyIm`, `polyEvenPart`,
   `polyOddPart`) with degree, evaluation, and parity lemmas.
2. Generic `c`-qubit LCU register layout `[a ancillas | c LCU | n system]` (`lcuWire`, `innerWire`,
   `lcuSplitEquiv`, `ctrlProjWireEmb`, `selectGate`, `lcuHadamardCircuit`, `lcuHadamardGate`,
   `lcuWeightGate`, and master identity `blockExtract_lcuGate`).
3. Disjoint wire commutativity (`place_comm_of_disjoint`) and shared-`U` select-QSVT compiler
   (`selectProjPhaseCircuit`, `qsvtSharedLoop`, `ctrlOracleWireEmb`, `sharedCtrlUStep`).
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator

/-! ### Complex-to-Real and Even/Odd Polynomial Decomposition -/

/-- Real-part polynomial of `P ∈ ℂ[X]`, satisfying `(polyRe P).eval x = (P.eval x).re`. -/
noncomputable def polyRe (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k).re

/-- Imaginary-part polynomial of `P ∈ ℂ[X]`, satisfying `(polyIm P).eval x = (P.eval x).im`. -/
noncomputable def polyIm (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k).im

/-- Coefficient formula for `polyRe`. -/
@[simp] theorem polyRe_coeff (P : ℂ[X]) (k : ℕ) : (polyRe P).coeff k = (P.coeff k).re := by
  unfold polyRe
  rw [show (∑ j ∈ P.support, Polynomial.monomial j (P.coeff j).re).coeff k =
      ∑ j ∈ P.support, (Polynomial.monomial j (P.coeff j).re).coeff k from
      map_sum (Polynomial.lcoeff ℝ k) _ _]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
    · intro h; exact absurd hk h
  · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [h0, Complex.zero_re]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp [Polynomial.coeff_monomial, hjk]

/-- Coefficient formula for `polyIm`. -/
@[simp] theorem polyIm_coeff (P : ℂ[X]) (k : ℕ) : (polyIm P).coeff k = (P.coeff k).im := by
  unfold polyIm
  rw [show (∑ j ∈ P.support, Polynomial.monomial j (P.coeff j).im).coeff k =
      ∑ j ∈ P.support, (Polynomial.monomial j (P.coeff j).im).coeff k from
      map_sum (Polynomial.lcoeff ℝ k) _ _]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
    · intro h; exact absurd hk h
  · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [h0, Complex.zero_im]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp [Polynomial.coeff_monomial, hjk]

/-- Decomposition `P = polyOfReal (polyRe P) + i * polyOfReal (polyIm P)`. -/
theorem polyOfReal_polyRe_add_I_polyIm (P : ℂ[X]) :
    polyOfReal (polyRe P) + C Complex.I * polyOfReal (polyIm P) = P := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, polyOfReal_coeff, polyRe_coeff,
    polyIm_coeff]
  simpa [mul_comm] using Complex.re_add_im (P.coeff k)

/-- Real evaluation of `polyRe P`. -/
theorem polyRe_eval (P : ℂ[X]) (x : ℝ) : (polyRe P).eval x = (P.eval (x : ℂ)).re := by
  have h := congrArg (fun Q : ℂ[X] ↦ Q.eval (x : ℂ)) (polyOfReal_polyRe_add_I_polyIm P)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, polyOfReal_eval] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hre
  exact hre

/-- Real evaluation of `polyIm P`. -/
theorem polyIm_eval (P : ℂ[X]) (x : ℝ) : (polyIm P).eval x = (P.eval (x : ℂ)).im := by
  have h := congrArg (fun Q : ℂ[X] ↦ Q.eval (x : ℂ)) (polyOfReal_polyRe_add_I_polyIm P)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, polyOfReal_eval] at h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
  exact him

/-- Degree bound for `polyRe`. -/
theorem polyRe_natDegree_le (P : ℂ[X]) : (polyRe P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyRe_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]

/-- Degree bound for `polyIm`. -/
theorem polyIm_natDegree_le (P : ℂ[X]) : (polyIm P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyIm_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_im]

/-- Even part of a real polynomial: `(Q(X) + Q(-X)) / 2`. -/
noncomputable def polyEvenPart (Q : ℝ[X]) : ℝ[X] :=
  C (1 / 2 : ℝ) * (Q + Q.comp (-X))

/-- Odd part of a real polynomial: `(Q(X) - Q(-X)) / 2`. -/
noncomputable def polyOddPart (Q : ℝ[X]) : ℝ[X] :=
  C (1 / 2 : ℝ) * (Q - Q.comp (-X))

private theorem coeff_comp_neg_X (Q : ℝ[X]) (k : ℕ) :
    (Q.comp (-X)).coeff k = (-1 : ℝ) ^ k * Q.coeff k := by
  rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, Polynomial.comp_C_mul_X_coeff]
  ring

/-- Sum of even and odd parts recovers `Q`. -/
theorem polyEvenPart_add_polyOddPart (Q : ℝ[X]) : polyEvenPart Q + polyOddPart Q = Q := by
  ext k
  simp only [polyEvenPart, polyOddPart, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_sub]
  ring

/-- Evaluation formula for `polyEvenPart`. -/
theorem eval_polyEvenPart (Q : ℝ[X]) (x : ℝ) :
    (polyEvenPart Q).eval x = (Q.eval x + Q.eval (-x)) / 2 := by
  simp only [polyEvenPart, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  ring

/-- Evaluation formula for `polyOddPart`. -/
theorem eval_polyOddPart (Q : ℝ[X]) (x : ℝ) :
    (polyOddPart Q).eval x = (Q.eval x - Q.eval (-x)) / 2 := by
  simp only [polyOddPart, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  ring

/-- `polyEvenPart Q` has even parity. -/
theorem hasParity_polyEvenPart (Q : ℝ[X]) : HasParity 0 (polyEvenPart Q) := by
  rw [hasParity_iff]
  intro k hk
  simp only [polyEvenPart, Polynomial.coeff_C_mul, Polynomial.coeff_add, coeff_comp_neg_X]
  have hodd : Odd k := Nat.odd_iff.mpr (by omega)
  rw [hodd.neg_one_pow]
  ring

/-- `polyOddPart Q` has odd parity. -/
theorem hasParity_polyOddPart (Q : ℝ[X]) : HasParity 1 (polyOddPart Q) := by
  rw [hasParity_iff]
  intro k hk
  simp only [polyOddPart, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_comp_neg_X]
  have heven : Even k := Nat.even_iff.mpr (by omega)
  rw [heven.neg_one_pow]
  ring

/-- Degree bound for `polyEvenPart`. -/
theorem natDegree_polyEvenPart_le {Q : ℝ[X]} {d : ℕ} (hdeg : Q.natDegree ≤ d) :
    (polyEvenPart Q).natDegree ≤ if d % 2 = 0 then d else d - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases hpar : k % 2 = 0
  · have hkgt : d < k := by split_ifs at hk <;> omega
    simp only [polyEvenPart, Polynomial.coeff_C_mul, Polynomial.coeff_add, coeff_comp_neg_X,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hkgt), mul_zero, add_zero]
  · exact (hasParity_iff.mp (hasParity_polyEvenPart Q)) k (by omega)

/-- Degree bound for `polyOddPart`. -/
theorem natDegree_polyOddPart_le {Q : ℝ[X]} {d : ℕ} (hdeg : Q.natDegree ≤ d) :
    (polyOddPart Q).natDegree ≤ if d % 2 = 1 then d else d - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases hpar : k % 2 = 1
  · have hkgt : d < k := by split_ifs at hk <;> omega
    simp only [polyOddPart, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_comp_neg_X,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hkgt), mul_zero, sub_zero]
  · exact (hasParity_iff.mp (hasParity_polyOddPart Q)) k (by omega)

/-- A degree-0 polynomial has zero odd part. -/
theorem polyOddPart_eq_zero_of_deg_zero {Q : ℝ[X]} (hdeg : Q.natDegree ≤ 0) :
    polyOddPart Q = 0 := by
  ext k
  by_cases hk0 : k = 0
  · subst hk0; exact (hasParity_iff.mp (hasParity_polyOddPart Q)) 0 (by decide)
  · simp only [polyOddPart, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_comp_neg_X,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.pos_of_ne_zero hk0)),
      mul_zero, sub_zero, Polynomial.coeff_zero]

/-! ### Disjoint-Wire Commutativity and Generic `c`-Qubit LCU Register Layout -/

/-- Two gates placed on disjoint sets of wires commute. -/
theorem place_comm_of_disjoint {k₁ k₂ m : ℕ} {A₁ : Fin k₁ ↪ Fin m} {A₂ : Fin k₂ ↪ Fin m}
    (hdisj : ∀ i j, A₁ i ≠ A₂ j) (G₁ : Gate k₁) (G₂ : Gate k₂) :
    place A₁ G₁ * place A₂ G₂ = place A₂ G₂ * place A₁ G₁ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, place_apply]
  -- Both sums have at most one surviving intermediate bitstring `z`!
  let z12 : Fin m → Bool := fun j ↦
    if ∃ i : Fin k₂, A₂ i = j then y j else x j
  let z21 : Fin m → Bool := fun j ↦
    if ∃ i : Fin k₁, A₁ i = j then y j else x j
  have hL : ∀ z : Fin m → Bool,
      ((if ∀ j, (¬∃ i, A₁ i = j) → y j = z j then (G₁ : Matrix _ _ ℂ) (y ∘ A₁) (z ∘ A₁) else 0) *
       (if ∀ j, (¬∃ i, A₂ i = j) → z j = x j then (G₂ : Matrix _ _ ℂ) (z ∘ A₂) (x ∘ A₂) else 0)) ≠
      0 → z = z12 := by
    intro z hne
    have h1 : ∀ j, (¬∃ i, A₁ i = j) → y j = z j := by
      by_contra h; simp only [h, ↓reduceIte, zero_mul, ne_eq, not_true_eq_false] at hne
    have h2 : ∀ j, (¬∃ i, A₂ i = j) → z j = x j := by
      by_contra h; simp only [h, ↓reduceIte, mul_zero, ne_eq, not_true_eq_false] at hne
    ext j
    simp only [z12]
    split_ifs with hj
    · obtain ⟨i, rfl⟩ := hj
      exact (h1 (A₂ i) (fun ⟨r, hr⟩ ↦ hdisj r i hr)).symm
    · exact h2 j hj
  have hR : ∀ z : Fin m → Bool,
      ((if ∀ j, (¬∃ i, A₂ i = j) → y j = z j then (G₂ : Matrix _ _ ℂ) (y ∘ A₂) (z ∘ A₂) else 0) *
       (if ∀ j, (¬∃ i, A₁ i = j) → z j = x j then (G₁ : Matrix _ _ ℂ) (z ∘ A₁) (x ∘ A₁) else 0)) ≠
      0 → z = z21 := by
    intro z hne
    have h1 : ∀ j, (¬∃ i, A₂ i = j) → y j = z j := by
      by_contra h; simp only [h, ↓reduceIte, zero_mul, ne_eq, not_true_eq_false] at hne
    have h2 : ∀ j, (¬∃ i, A₁ i = j) → z j = x j := by
      by_contra h; simp only [h, ↓reduceIte, mul_zero, ne_eq, not_true_eq_false] at hne
    ext j
    simp only [z21]
    split_ifs with hj
    · obtain ⟨i, rfl⟩ := hj
      exact (h1 (A₁ i) (fun ⟨r, hr⟩ ↦ hdisj i r hr.symm)).symm
    · exact h2 j hj
  rw [Finset.sum_eq_single z12 (fun z _ hz ↦ by_contra fun hne ↦ hz (hL z hne)) (by simp),
    Finset.sum_eq_single z21 (fun z _ hz ↦ by_contra fun hne ↦ hz (hR z hne)) (by simp)]
  have hz12_A1 : z12 ∘ A₁ = x ∘ A₁ := by
    ext i; simp only [Function.comp_apply, z12]
    have hnot : ¬∃ r : Fin k₂, A₂ r = A₁ i := fun ⟨r, hr⟩ ↦ hdisj i r hr.symm
    simp only [hnot, ↓reduceIte]
  have hz12_A2 : z12 ∘ A₂ = y ∘ A₂ := by
    ext i; simp only [Function.comp_apply, z12]
    have hex : ∃ r : Fin k₂, A₂ r = A₂ i := ⟨i, rfl⟩
    simp only [hex, ↓reduceIte]
  have hz21_A1 : z21 ∘ A₁ = y ∘ A₁ := by
    ext i; simp only [Function.comp_apply, z21]
    have hex : ∃ r : Fin k₁, A₁ r = A₁ i := ⟨i, rfl⟩
    simp only [hex, ↓reduceIte]
  have hz21_A2 : z21 ∘ A₂ = x ∘ A₂ := by
    ext i; simp only [Function.comp_apply, z21]
    have hnot : ¬∃ r : Fin k₁, A₁ r = A₂ i := fun ⟨r, hr⟩ ↦ hdisj r i hr
    simp only [hnot, ↓reduceIte]
  have hcond1 : (∀ j, (¬∃ i, A₁ i = j) → y j = z12 j) ∧
      (∀ j, (¬∃ i, A₂ i = j) → z12 j = x j) ↔
      ∀ j, (¬∃ i, A₁ i = j) → (¬∃ i, A₂ i = j) → y j = x j := by
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2; exact (h1 j hj1).trans (h2 j hj2)
    · intro h
      refine ⟨fun j hj1 ↦ ?_, fun j hj2 ↦ ?_⟩
      · simp only [z12]; split_ifs with hj2
        · rfl
        · exact h j hj1 hj2
      · simp only [z12, hj2, ↓reduceIte]
  have hcond2 : (∀ j, (¬∃ i, A₂ i = j) → y j = z21 j) ∧
      (∀ j, (¬∃ i, A₁ i = j) → z21 j = x j) ↔
      ∀ j, (¬∃ i, A₁ i = j) → (¬∃ i, A₂ i = j) → y j = x j := by
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2; exact (h1 j hj2).trans (h2 j hj1)
    · intro h
      refine ⟨fun j hj2 ↦ ?_, fun j hj1 ↦ ?_⟩
      · simp only [z21]; split_ifs with hj1
        · rfl
        · exact h j hj1 hj2
      · simp only [z21, hj1, ↓reduceIte]
  by_cases hall : ∀ j, (¬∃ i, A₁ i = j) → (¬∃ i, A₂ i = j) → y j = x j
  · obtain ⟨h1a, h1b⟩ := hcond1.mpr hall
    obtain ⟨h2a, h2b⟩ := hcond2.mpr hall
    simp only [eq_true h1a, eq_true h1b, eq_true h2a, eq_true h2b, hz12_A1, hz12_A2, hz21_A1,
      hz21_A2, ↓reduceIte, mul_comm]
  · have hnot1 := hcond1.not.mpr hall
    have hnot2 := hcond2.not.mpr hall
    have hL0 : ((if ∀ j, (¬∃ i, A₁ i = j) → y j = z12 j then
          (G₁ : Matrix _ _ ℂ) (y ∘ A₁) (z12 ∘ A₁) else 0) *
        (if ∀ j, (¬∃ i, A₂ i = j) → z12 j = x j then
          (G₂ : Matrix _ _ ℂ) (z12 ∘ A₂) (x ∘ A₂) else 0)) = 0 := by
      by_cases ha1 : ∀ j, (¬∃ i, A₁ i = j) → y j = z12 j
      · have hb1 : ¬∀ j, (¬∃ i, A₂ i = j) → z12 j = x j := fun hb ↦ hnot1 ⟨ha1, hb⟩
        simp only [eq_false hb1, ↓reduceIte, mul_zero]
      · simp only [eq_false ha1, ↓reduceIte, zero_mul]
    have hR0 : ((if ∀ j, (¬∃ i, A₂ i = j) → y j = z21 j then
          (G₂ : Matrix _ _ ℂ) (y ∘ A₂) (z21 ∘ A₂) else 0) *
        (if ∀ j, (¬∃ i, A₁ i = j) → z21 j = x j then
          (G₁ : Matrix _ _ ℂ) (z21 ∘ A₁) (x ∘ A₁) else 0)) = 0 := by
      by_cases ha2 : ∀ j, (¬∃ i, A₂ i = j) → y j = z21 j
      · have hb2 : ¬∀ j, (¬∃ i, A₁ i = j) → z21 j = x j := fun hb ↦ hnot2 ⟨ha2, hb⟩
        simp only [eq_false hb2, ↓reduceIte, mul_zero]
      · simp only [eq_false ha2, ↓reduceIte, zero_mul]
    rw [hL0, hR0]

/-- Index of the `i`-th LCU ancilla wire inside `[a ancillas | c LCU | n system]`. -/
def lcuWire (a c n : ℕ) (i : Fin c) : Fin (a + c + n) :=
  ⟨a + i.1, by omega⟩

@[simp] theorem lcuWire_val (a c n : ℕ) (i : Fin c) : (lcuWire a c n i).1 = a + i.1 := by rfl

/-- Embedding of the `(a + n)` inner wires (`a` block-encoding ancillas + `n` system wires)
into `[a ancillas | c LCU | n system]`. -/
def innerWire (a c n : ℕ) : Fin (a + n) ↪ Fin (a + c + n) where
  toFun j := if h : j.1 < a then ⟨j.1, by omega⟩ else ⟨j.1 + c, by omega⟩
  inj' j₁ j₂ h := by
    ext
    have hv := congrArg Fin.val h
    by_cases h1 : j₁.1 < a <;> by_cases h2 : j₂.1 < a <;>
      simp only [h1, h2, ↓reduceDIte] at hv <;> omega

@[simp] theorem innerWire_val (a c n : ℕ) (j : Fin (a + n)) :
    (innerWire a c n j).1 = if j.1 < a then j.1 else j.1 + c := by
  change (if h : j.1 < a then (⟨j.1, by omega⟩ : Fin (a + c + n))
    else ⟨j.1 + c, by omega⟩).1 = _
  split_ifs <;> rfl

/-- Inner wires and LCU wires are always disjoint. -/
theorem innerWire_ne_lcuWire (a c n : ℕ) (j : Fin (a + n)) (i : Fin c) :
    innerWire a c n j ≠ lcuWire a c n i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [innerWire_val, lcuWire_val] at hv
  split_ifs at hv <;> omega

/-- Equivalence splitting an `(a + c + n)`-qubit bitstring into its `c` LCU bits and its
`(a + n)` inner bits. -/
def lcuSplitEquiv (a c n : ℕ) :
    (Fin (a + c + n) → Bool) ≃ (Fin c → Bool) × (Fin (a + n) → Bool) where
  toFun z := (fun i ↦ z (lcuWire a c n i), fun j ↦ z (innerWire a c n j))
  invFun p r :=
    if h1 : r.1 < a then p.2 ⟨r.1, by omega⟩
    else if h2 : r.1 < a + c then p.1 ⟨r.1 - a, by omega⟩
    else p.2 ⟨r.1 - c, by omega⟩
  left_inv z := by
    ext r
    dsimp only
    split_ifs with h1 h2
    · congr 1; apply Fin.ext; simp [h1]
    · congr 1; apply Fin.ext; simp; omega
    · congr 1; apply Fin.ext
      have hnot : ¬(r.1 - c < a) := by omega
      simp [hnot]; omega
  right_inv p := by
    ext i
    · dsimp only
      have h1 : ¬(a + i.1 < a) := by omega
      have h2 : a + i.1 < a + c := by omega
      simp only [lcuWire_val, h1, h2, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by dsimp; omega))
    · dsimp only
      by_cases h : i.1 < a
      · have hval : (innerWire a c n i).1 = i.1 := by simp [h]
        have hlt : (innerWire a c n i).1 < a := by omega
        simp only [hlt, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext hval)
      · have hval : (innerWire a c n i).1 = i.1 + c := by simp [h]
        have h1 : ¬((innerWire a c n i).1 < a) := by omega
        have h2 : ¬((innerWire a c n i).1 < a + c) := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- First component of `lcuSplitEquiv` reads the LCU wires. -/
theorem lcuSplitEquiv_fst (a c n : ℕ) (z : Fin (a + c + n) → Bool) (i : Fin c) :
    (lcuSplitEquiv a c n z).1 i = z (lcuWire a c n i) := by rfl

/-- Second component of `lcuSplitEquiv` reads the inner `(a + n)` wires. -/
theorem lcuSplitEquiv_snd (a c n : ℕ) (z : Fin (a + c + n) → Bool) (j : Fin (a + n)) :
    (lcuSplitEquiv a c n z).2 j = z (innerWire a c n j) := by rfl

theorem lcuSplitEquiv_zeroAncEmbed (a c n : ℕ) (y : Fin n → Bool) :
    lcuSplitEquiv a c n (zeroAncEmbed (a + c) n y) = (zeroBits c, zeroAncEmbed a n y) := by
  ext i
  · change zeroAncEmbed (a + c) n y (Fin.castAdd n (Fin.natAdd a i)) = false
    simp
  · change zeroAncEmbed (a + c) n y (innerWire a c n i) = zeroAncEmbed a n y i
    by_cases h : i.1 < a
    · have h1 : innerWire a c n i = Fin.castAdd n ⟨i.1, by omega⟩ := Fin.ext (by simp [h])
      have h2 : i = Fin.castAdd n ⟨i.1, h⟩ := rfl
      rw [h1, zeroAncEmbed_castAdd]
      conv_rhs => rw [h2, zeroAncEmbed_castAdd]
    · have h1 : innerWire a c n i = Fin.natAdd (a + c) ⟨i.1 - a, by omega⟩ :=
        Fin.ext (by simp [h]; omega)
      have h2 : i = Fin.natAdd a ⟨i.1 - a, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, zeroAncEmbed_natAdd]
      conv_rhs => rw [h2, zeroAncEmbed_natAdd]

/-- Wire embedding mapping `c + (a + n)` (from `ctrlProjPhaseGate`) onto `a + c + n`. -/
def ctrlProjWireEmb (a c n : ℕ) : Fin (c + (a + n)) ↪ Fin (a + c + n) where
  toFun := Fin.addCases (lcuWire a c n) (innerWire a c n)
  inj' x y hxy := by
    revert hxy
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) x
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun j₂ h ↦ ?_) y
      · simp only [Fin.addCases_left] at h
        have hv := congrArg Fin.val h
        simp only [lcuWire_val] at hv
        exact congrArg (Fin.castAdd (a + n)) (Fin.ext (by omega))
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (innerWire_ne_lcuWire a c n j₂ i₁)
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun j₂ h ↦ ?_) y
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (innerWire_ne_lcuWire a c n j₁ i₂)
      · simp only [Fin.addCases_right] at h
        exact congrArg (Fin.natAdd c) ((innerWire a c n).injective h)

@[simp] theorem ctrlProjWireEmb_castAdd (a c n : ℕ) (i : Fin c) :
    ctrlProjWireEmb a c n (Fin.castAdd (a + n) i) = lcuWire a c n i := by
  change Fin.addCases (lcuWire a c n) (innerWire a c n) (Fin.castAdd (a + n) i) = lcuWire a c n i
  exact Fin.addCases_left i

@[simp] theorem ctrlProjWireEmb_natAdd (a c n : ℕ) (j : Fin (a + n)) :
    ctrlProjWireEmb a c n (Fin.natAdd c j) = innerWire a c n j := by
  change Fin.addCases (lcuWire a c n) (innerWire a c n) (Fin.natAdd c j) = innerWire a c n j
  exact Fin.addCases_right j

/-- Block-diagonal controlled unitary `∑_p |p⟩⟨p|_LCU ⊗ V(p)` on `a + c + n` qubits. -/
noncomputable def selectGate (a c n : ℕ) (V : (Fin c → Bool) → Gate (a + n)) :
    Gate (a + c + n) :=
  let M : Matrix (Fin (a + c + n) → Bool) (Fin (a + c + n) → Bool) ℂ :=
    Matrix.of fun y x ↦
      if (lcuSplitEquiv a c n y).1 = (lcuSplitEquiv a c n x).1 then
        (V (lcuSplitEquiv a c n x).1 : Matrix _ _ ℂ)
          (lcuSplitEquiv a c n y).2 (lcuSplitEquiv a c n x).2
      else 0
  ⟨M, by
    change M ∈ Matrix.unitaryGroup (Fin (a + c + n) → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [← (lcuSplitEquiv a c n).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    by_cases hp : (lcuSplitEquiv a c n y).1 = (lcuSplitEquiv a c n x).1
    · rw [Finset.sum_eq_single (lcuSplitEquiv a c n x).1]
      · simp only [hp, ↓reduceIte]
        have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
          (V (lcuSplitEquiv a c n x).1).2) (lcuSplitEquiv a c n y).2) (lcuSplitEquiv a c n x).2
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] at hV
        rw [hV]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h2 ↦ (lcuSplitEquiv a c n).injective (Prod.ext hp h2), fun hyx ↦ by rw [hyx]⟩
      · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [Ne.symm hpx]
      · simp
    · have hne : y ≠ x := fun h ↦ hp (by rw [h])
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : (lcuSplitEquiv a c n y).1 = p
      · have h2 : (lcuSplitEquiv a c n x).1 ≠ p := fun h ↦ hp (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]⟩

/-- Entry formula for `selectGate`. -/
theorem selectGate_apply (a c n : ℕ) (V : (Fin c → Bool) → Gate (a + n))
    (y x : Fin (a + c + n) → Bool) :
    (selectGate a c n V : Matrix _ _ ℂ) y x =
      if (lcuSplitEquiv a c n y).1 = (lcuSplitEquiv a c n x).1 then
        (V (lcuSplitEquiv a c n x).1 : Matrix _ _ ℂ)
          (lcuSplitEquiv a c n y).2 (lcuSplitEquiv a c n x).2
      else 0 := by
  rfl

/-- Composition of block-diagonal `selectGate` unitaries multiplies branch-by-branch. -/
theorem selectGate_mul (a c n : ℕ) (V₁ V₂ : (Fin c → Bool) → Gate (a + n)) :
    selectGate a c n V₁ * selectGate a c n V₂ = selectGate a c n (fun p ↦ V₁ p * V₂ p) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, selectGate_apply]
  rw [← (lcuSplitEquiv a c n).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases hp : (lcuSplitEquiv a c n y).1 = (lcuSplitEquiv a c n x).1
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single (lcuSplitEquiv a c n x).1]
    · simp only [↓reduceIte]
    · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hpx]
    · simp
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : (lcuSplitEquiv a c n y).1 = p
    · have h2 : p ≠ (lcuSplitEquiv a c n x).1 := fun h ↦ hp (h1.trans h)
      simp [h1, h2]
    · simp [h1]

/-- A branch-independent `selectGate` equals `place (innerWire a c n) W`. -/
theorem selectGate_const (a c n : ℕ) (W : Gate (a + n)) :
    selectGate a c n (fun _ ↦ W) = place (innerWire a c n) W := by
  apply Subtype.ext
  ext y x
  simp only [selectGate_apply, place_apply]
  have hiff : (lcuSplitEquiv a c n y).1 = (lcuSplitEquiv a c n x).1 ↔
      ∀ j, (¬∃ i : Fin (a + n), innerWire a c n i = j) → y j = x j := by
    constructor
    · intro hp j hj
      have hj1 : ¬(j.1 < a) := fun h ↦ hj ⟨⟨j.1, by omega⟩, Fin.ext (by simp [h])⟩
      have hj2 : j.1 < a + c := by
        by_contra hge
        have hnot : ¬(j.1 - c < a) := by omega
        exact hj ⟨⟨j.1 - c, by omega⟩, Fin.ext (by simp [hnot]; omega)⟩
      have hjeq : j = lcuWire a c n ⟨j.1 - a, by omega⟩ := Fin.ext (by simp; omega)
      rw [hjeq]
      exact congrFun hp ⟨j.1 - a, by omega⟩
    · intro hoff
      ext i
      exact hoff (lcuWire a c n i) (fun ⟨j, hj⟩ ↦ innerWire_ne_lcuWire a c n j i hj)
  by_cases hp : (lcuSplitEquiv a c n y).1 = (lcuSplitEquiv a c n x).1
  · have h2 := hiff.mp hp
    simp only [hp, eq_true h2, ↓reduceIte]
    rfl
  · have h2 := hiff.not.mp hp
    simp only [hp, eq_false h2, ↓reduceIte]

theorem selectGate_single_projPhase (a c n : ℕ) (pat : Fin c → Bool) (φ : ℝ) :
    selectGate a c n (fun p ↦ if p = pat then projPhaseGate a n φ else 1) =
      place (ctrlProjWireEmb a c n) (ctrlProjPhaseGate c a n pat φ) := by
  apply Subtype.ext
  have hket : ∀ x : Fin (a + c + n) → Bool,
      unitaryEquiv (selectGate a c n (fun p ↦ if p = pat then projPhaseGate a n φ else 1))
        (ket x) =
      unitaryEquiv (place (ctrlProjWireEmb a c n) (ctrlProjPhaseGate c a n pat φ)) (ket x) := by
    intro x
    have hcomp_c : (splitBitsEquiv c (a + n) (x ∘ ctrlProjWireEmb a c n)).1 =
        (lcuSplitEquiv a c n x).1 := by
      ext i; simp [lcuSplitEquiv]
    have hcomp_an : (splitBitsEquiv c (a + n) (x ∘ ctrlProjWireEmb a c n)).2 =
        (lcuSplitEquiv a c n x).2 := by
      ext j; simp [lcuSplitEquiv]
    have hplace_ket : unitaryEquiv (place (ctrlProjWireEmb a c n) (ctrlProjPhaseGate c a n pat φ))
        (ket x) =
        (if (lcuSplitEquiv a c n x).1 = pat then
          if (splitBitsEquiv a n (lcuSplitEquiv a c n x).2).1 = zeroBits a then
            Complex.exp (Complex.I * (φ : ℂ))
          else Complex.exp (-(Complex.I * (φ : ℂ)))
        else 1) • ket x := by
      have h1 := eval_ctrlProjPhaseGate_ket c a n pat φ (x ∘ ctrlProjWireEmb a c n)
      ext y
      rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
      · simp only [ket_apply, ↓reduceIte, mul_one, place_apply, PiLp.smul_apply, smul_eq_mul]
        have hsurj : Function.Surjective (ctrlProjWireEmb a c n) := by
          intro j
          by_cases h1 : j.1 < a
          · exact ⟨Fin.natAdd c ⟨j.1, by omega⟩, by
              rw [ctrlProjWireEmb_natAdd]; exact Fin.ext (by simp [h1])⟩
          · by_cases h2 : j.1 < a + c
            · exact ⟨Fin.castAdd (a + n) ⟨j.1 - a, by omega⟩, by
                rw [ctrlProjWireEmb_castAdd]; exact Fin.ext (by simp; omega)⟩
            · exact ⟨Fin.natAdd c ⟨j.1 - c, by omega⟩, by
                rw [ctrlProjWireEmb_natAdd]
                have hnot : ¬(j.1 - c < a) := by omega
                exact Fin.ext (by simp [hnot]; omega)⟩
        have hall : ∀ j, (¬∃ i, ctrlProjWireEmb a c n i = j) → y j = x j :=
          fun j hj ↦ absurd (hsurj j) hj
        simp only [eq_true hall, ↓reduceIte]
        have hy := congrFun (congrArg WithLp.ofLp h1) (y ∘ ctrlProjWireEmb a c n)
        rw [unitaryEquiv_apply, mulVec, dotProduct,
          Finset.sum_eq_single (x ∘ ctrlProjWireEmb a c n)] at hy
        · simp only [ket_apply, ↓reduceIte, mul_one, PiLp.smul_apply, smul_eq_mul, hcomp_c,
            hcomp_an] at hy
          rw [hy]
          have heq_iff : y ∘ ctrlProjWireEmb a c n = x ∘ ctrlProjWireEmb a c n ↔ y = x :=
            ⟨fun h ↦ funext fun j ↦ by obtain ⟨i, rfl⟩ := hsurj j; exact congrFun h i,
             fun h ↦ by rw [h]⟩
          simp [heq_iff]
        · intro b _ hb; simp [ket_apply, hb]
        · simp
      · intro b _ hb; simp [ket_apply, hb]
      · simp
    rw [hplace_ket]
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [ket_apply, ↓reduceIte, mul_one, selectGate_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, mul_one]
        by_cases hp : (lcuSplitEquiv a c n y).1 = pat
        · simp only [hp, ↓reduceIte, projPhaseGate_apply]
        · simp only [hp, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply]
      · simp only [hyx, ↓reduceIte, mul_zero]
        by_cases hp1 : (lcuSplitEquiv a c n y).1 = (lcuSplitEquiv a c n x).1
        · simp only [hp1, ↓reduceIte]
          have hne2 : (lcuSplitEquiv a c n y).2 ≠ (lcuSplitEquiv a c n x).2 :=
            fun h ↦ hyx ((lcuSplitEquiv a c n).injective (Prod.ext hp1 h))
          by_cases hp2 : (lcuSplitEquiv a c n x).1 = pat
          · simp only [hp2, ↓reduceIte, projPhaseGate_apply, hne2]
          · simp only [hp2, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply, hne2]
        · simp only [hp1, ↓reduceIte]
    · intro b _ hb; simp [ket_apply, hb]
    · simp
  ext y x
  have h := congrFun (congrArg WithLp.ofLp (hket x)) y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Hadamard layer on all `c` LCU ancilla wires `a .. a + c - 1` inside `a + c + n` qubits. -/
noncomputable def lcuHadamardCircuit {k : ℕ} (a c n : ℕ) : OracleCircuit k (a + c + n) :=
  (List.finRange c).map fun i ↦ elemGate1 Gate.hadamard (lcuWire a c n i)

theorem eval_lcuHadamard_ket {k : ℕ} (U : Gate k) (a c n : ℕ)
    (y : Fin (a + n) → Bool) :
    (OracleCircuit.toCircuit U (lcuHadamardCircuit (k := k) a c n)).eval
        (ket ((lcuSplitEquiv a c n).symm (zeroBits c, y))) =
      (((Real.sqrt 2 : ℝ) ^ c : ℂ)⁻¹) •
        ∑ p : Fin c → Bool, ket ((lcuSplitEquiv a c n).symm (p, y)) := by
  have hsymm_lcu : ∀ (p : Fin c → Bool) (i : Fin c),
      (lcuSplitEquiv a c n).symm (p, y) (lcuWire a c n i) = p i := fun p i ↦
    congrFun (congrArg Prod.fst ((lcuSplitEquiv a c n).apply_symm_apply (p, y))) i
  have hsymm_in : ∀ (p : Fin c → Bool) (j : Fin (a + n)),
      (lcuSplitEquiv a c n).symm (p, y) (innerWire a c n j) = y j := fun p j ↦
    congrFun (congrArg Prod.snd ((lcuSplitEquiv a c n).apply_symm_apply (p, y))) j
  have hupd_symm : ∀ (p : Fin c → Bool) (i : Fin c) (b : Bool),
      Function.update ((lcuSplitEquiv a c n).symm (p, y)) (lcuWire a c n i) b =
        (lcuSplitEquiv a c n).symm (Function.update p i b, y) := fun p i b ↦ by
    apply (lcuSplitEquiv a c n).injective
    rw [Equiv.apply_symm_apply]
    ext j
    · change Function.update ((lcuSplitEquiv a c n).symm (p, y)) (lcuWire a c n i) b
        (lcuWire a c n j) = Function.update p i b j
      by_cases hji : j = i
      · subst hji; simp
      · have hne : lcuWire a c n j ≠ lcuWire a c n i := fun h ↦
          hji (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        simp [Function.update, hne, hji, hsymm_lcu]
    · change Function.update ((lcuSplitEquiv a c n).symm (p, y)) (lcuWire a c n i) b
        (innerWire a c n j) = y j
      simp [Function.update, innerWire_ne_lcuWire, hsymm_in]
  have haux : ∀ (l : List (Fin c)), l.Nodup →
      (OracleCircuit.toCircuit U
        (l.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i))).eval
        (ket ((lcuSplitEquiv a c n).symm (zeroBits c, y))) =
      (((Real.sqrt 2 : ℝ) ^ l.length : ℂ)⁻¹) •
        ∑ p ∈ Finset.univ.filter (fun p : Fin c → Bool ↦ ∀ i, i ∉ l → p i = false),
          ket ((lcuSplitEquiv a c n).symm (p, y)) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, OracleCircuit.toCircuit_nil, Circuit.eval_nil, List.length_nil,
        pow_zero, inv_one, one_smul]
      symm
      refine Finset.sum_eq_single (zeroBits c) ?_ ?_
      · intro p hp hne
        have h0 : ∀ i, p i = false := fun i ↦ (Finset.mem_filter.mp hp).2 i (by simp)
        exact absurd (funext h0) hne
      · intro hnot; exfalso; apply hnot; simp [Finset.mem_filter]
    | cons i₀ rest ih =>
      intro hnd
      obtain ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, OracleCircuit.toCircuit_cons, Circuit.eval_cons,
        toPlacedGate_elemGate1, PlacedGate.eval, PlacedGate.matrix]
      rw [eval_place_hadamard_ket, hsymm_lcu, hupd_symm, hupd_symm]
      simp only [zeroBits_apply, Bool.false_eq_true, ↓reduceIte, one_mul]
      have hupd0 : Function.update (zeroBits c) i₀ false = zeroBits c := by
        ext j; by_cases h : j = i₀ <;> simp [Function.update, h]
      rw [hupd0, map_add, map_smul, map_smul, ih hnd']
      have hnot_flip : ∀ p : Fin c → Bool,
          ket ((lcuSplitEquiv a c n).symm (Function.update p i₀ true, y)) =
            unitaryEquiv (place (wire1 (lcuWire a c n i₀)) Gate.not)
              (ket ((lcuSplitEquiv a c n).symm (Function.update p i₀ false, y))) := fun p ↦ by
        rw [eval_place_not_ket, hsymm_lcu, Function.update_self, Bool.not_false, hupd_symm]
        simp
      have hcomm_C : ∀ (C_l : List (Fin c)), i₀ ∉ C_l →
          Circuit.matrix (OracleCircuit.toCircuit U
            (C_l.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i))) *
            place (wire1 (lcuWire a c n i₀)) Gate.not =
          place (wire1 (lcuWire a c n i₀)) Gate.not *
          Circuit.matrix (OracleCircuit.toCircuit U
            (C_l.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i))) := by
        intro C_l hni
        induction C_l with
        | nil => simp
        | cons r rs ihr =>
          have hr_ne : r ≠ i₀ := fun h ↦ hni (h ▸ List.mem_cons_self)
          have hdisj : ∀ a₁ a₂ : Fin 1, wire1 (lcuWire a c n r) a₁ ≠
              wire1 (lcuWire a c n i₀) a₂ := fun _ _ h ↦
            hr_ne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          have hcr := place_comm_of_disjoint hdisj Gate.hadamard Gate.not
          simp only [List.map_cons, OracleCircuit.toCircuit_cons, Circuit.matrix_cons,
            toPlacedGate_elemGate1, PlacedGate.matrix]
          rw [mul_assoc, hcr, ← mul_assoc, ihr (fun h ↦ hni (List.mem_cons_of_mem _ h)), mul_assoc]
      have hright : (OracleCircuit.toCircuit U
          (rest.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i))).eval
          (ket ((lcuSplitEquiv a c n).symm (Function.update (zeroBits c) i₀ true, y))) =
          unitaryEquiv (place (wire1 (lcuWire a c n i₀)) Gate.not)
            ((OracleCircuit.toCircuit U
              (rest.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i))).eval
              (ket ((lcuSplitEquiv a c n).symm (zeroBits c, y)))) := by
        rw [hnot_flip, hupd0]
        change unitaryEquiv (Circuit.matrix _) (unitaryEquiv _ _) =
          unitaryEquiv _ (unitaryEquiv (Circuit.matrix _) _)
        rw [← unitaryEquiv_mul, ← unitaryEquiv_mul, hcomm_C rest hnotmem]
      rw [hright, ih hnd', map_smul, map_sum]
      have hpow_c : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ) ^ rest.length : ℂ)⁻¹) =
          (((Real.sqrt 2 : ℝ) ^ (i₀ :: rest).length : ℂ)⁻¹) := by
        simp only [List.length_cons, pow_succ', mul_inv]
      rw [smul_smul, smul_smul, hpow_c, ← smul_add]
      congr 1
      have hS1 : Finset.univ.filter (fun p : Fin c → Bool ↦ ∀ i, i ∉ i₀ :: rest → p i = false) =
          Finset.univ.filter (fun p : Fin c → Bool ↦ ∀ i, i ∉ rest → p i = false) ∪
          (Finset.univ.filter (fun p : Fin c → Bool ↦ ∀ i, i ∉ rest → p i = false)).image
            (fun p ↦ Function.update p i₀ true) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, List.mem_cons, not_or]
        constructor
        · intro hp
          cases hpi : p i₀
          · left
            intro i hi
            by_cases hii : i = i₀
            · subst hii; exact hpi
            · exact hp i ⟨hii, hi⟩
          · right
            refine ⟨Function.update p i₀ false, ?_, ?_⟩
            · intro i hi
              by_cases hii : i = i₀
              · subst hii; simp
              · simp [Function.update, hii, hp i ⟨hii, hi⟩]
            · ext j
              by_cases hji : j = i₀
              · subst hji; simp [hpi]
              · simp [Function.update, hji]
        · rintro (hp | ⟨q, hq, rfl⟩)
          · intro i ⟨_, hi⟩; exact hp i hi
          · intro i ⟨hii, hi⟩; simp [Function.update, hii, hq i hi]
      have hdisj_S : Disjoint
          (Finset.univ.filter (fun p : Fin c → Bool ↦ ∀ i, i ∉ rest → p i = false))
          ((Finset.univ.filter (fun p : Fin c → Bool ↦ ∀ i, i ∉ rest → p i = false)).image
            (fun p ↦ Function.update p i₀ true)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp2
        have hfalse := (Finset.mem_filter.mp hp1).2 i₀ hnotmem
        simp at hfalse
      rw [hS1, Finset.sum_union hdisj_S]
      congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpi : p i₀ = false := (Finset.mem_filter.mp hp).2 i₀ hnotmem
        rw [eval_place_not_ket, hsymm_lcu, hpi, Bool.not_false, hupd_symm]
      · intro p₁ hp₁ p₂ hp₂ heq
        ext j
        by_cases hji : j = i₀
        · subst j
          rw [(Finset.mem_filter.mp hp₁).2 i₀ hnotmem, (Finset.mem_filter.mp hp₂).2 i₀ hnotmem]
        · have := congrFun heq j
          simpa [Function.update, hji] using this
  have h := haux (List.finRange c) (List.nodup_finRange c)
  have hfilt : Finset.univ.filter (fun p : Fin c → Bool ↦ ∀ i, i ∉ List.finRange c → p i = false) =
      Finset.univ := by
    ext p; simp [List.mem_finRange]
  simpa [lcuHadamardCircuit, List.length_finRange, hfilt] using h

/-- Hadamard unitary layer on the `c` LCU wires. -/
noncomputable def lcuHadamardGate (a c n : ℕ) : Gate (a + c + n) :=
  Circuit.matrix (OracleCircuit.toCircuit (1 : Gate 0) (lcuHadamardCircuit a c n))

/-- The matrix of `lcuHadamardCircuit` equals `lcuHadamardGate` for any oracle `U`. -/
theorem matrix_lcuHadamardCircuit {k : ℕ} (U : Gate k) (a c n : ℕ) :
    (OracleCircuit.toCircuit U (lcuHadamardCircuit (k := k) a c n)).matrix =
      lcuHadamardGate a c n := by
  have h : ∀ l : List (Fin c), OracleCircuit.toCircuit U
      (l.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i)) =
      OracleCircuit.toCircuit (1 : Gate 0)
        (l.map fun i ↦ elemGate1 (k := 0) Gate.hadamard (lcuWire a c n i)) := fun l ↦ by
    induction l with
    | nil => simp
    | cons i r ih => simp [toPlacedGate_elemGate1, ih]
  exact congrArg Circuit.matrix (h (List.finRange c))

/-- `lcuHadamardCircuit` uses zero direct oracle calls. -/
@[simp] theorem oracleCount_lcuHadamardCircuit {k : ℕ} (a c n : ℕ) :
    OracleCircuit.oracleCount (lcuHadamardCircuit (k := k) a c n) = 0 := by
  have h : ∀ l : List (Fin c), OracleCircuit.oracleCount
      (l.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i)) = 0 := fun l ↦ by
    induction l with | nil => simp | cons i r ih => simp [ih]
  exact h (List.finRange c)

/-- `lcuHadamardCircuit` uses zero controlled oracle calls. -/
@[simp] theorem ctrlOracleCount_lcuHadamardCircuit {k : ℕ} (a c n : ℕ) :
    OracleCircuit.ctrlOracleCount (lcuHadamardCircuit (k := k) a c n) = 0 := by
  have h : ∀ l : List (Fin c), OracleCircuit.ctrlOracleCount
      (l.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i)) = 0 := fun l ↦ by
    induction l with | nil => simp | cons i r ih => simp [ih]
  exact h (List.finRange c)

/-- `lcuHadamardCircuit` uses exactly `c` elementary Hadamard gates. -/
@[simp] theorem elemCount_lcuHadamardCircuit {k : ℕ} (a c n : ℕ) :
    OracleCircuit.elemCount (lcuHadamardCircuit (k := k) a c n) = c := by
  have h : ∀ l : List (Fin c), OracleCircuit.elemCount
      (l.map fun i ↦ elemGate1 (k := k) Gate.hadamard (lcuWire a c n i)) = l.length := fun l ↦ by
    induction l with | nil => simp | cons i r ih => simp [ih]
  simpa [lcuHadamardCircuit] using h (List.finRange c)

/-- Diagonal phase-weighting unitary `∑_p w(p) |p⟩⟨p|_LCU ⊗ I` on `a + c + n` qubits. -/
noncomputable def lcuWeightGate (a c n : ℕ) (w : (Fin c → Bool) → ℂ) (hw : ∀ p, ‖w p‖ = 1) :
    Gate (a + c + n) :=
  diagGate (fun z ↦ w (lcuSplitEquiv a c n z).1) (fun _ ↦ hw _)

/-- Matrix entries of `lcuWeightGate`. -/
theorem lcuWeightGate_apply (a c n : ℕ) (w : (Fin c → Bool) → ℂ) (hw : ∀ p, ‖w p‖ = 1)
    (y x : Fin (a + c + n) → Bool) :
    (lcuWeightGate a c n w hw : Matrix _ _ ℂ) y x =
      if y = x then w (lcuSplitEquiv a c n x).1 else 0 := by
  simp only [lcuWeightGate, diagGate_apply]
  split_ifs with h <;> simp [h]

/-- Master LCU block-extraction identity: sandwiching `selectGate a c n V * lcuWeightGate` between
`lcuHadamardGate` layers block-encodes `2^{-c} ∑_p w(p) • blockExtract a n (V p)` using `a + c`
block-encoding ancillas. -/
theorem blockExtract_lcuGate (a c n : ℕ) (w : (Fin c → Bool) → ℂ) (hw : ∀ p, ‖w p‖ = 1)
    (V : (Fin c → Bool) → Gate (a + n)) :
    blockExtract (a + c) n
      ((lcuHadamardGate a c n * selectGate a c n V * lcuWeightGate a c n w hw *
        lcuHadamardGate a c n : Gate (a + c + n)) : Matrix _ _ ℂ) =
      ((2 ^ c : ℂ)⁻¹) • ∑ p : Fin c → Bool, w p • blockExtract a n (V p : Matrix _ _ ℂ) := by
  have hH_herm : star (lcuHadamardGate a c n) = lcuHadamardGate a c n := by
    have haux : ∀ (l : List (Fin c)), l.Nodup →
        star (Circuit.matrix (OracleCircuit.toCircuit (1 : Gate 0)
          (l.map fun i ↦ elemGate1 (k := 0) Gate.hadamard (lcuWire a c n i)))) =
        Circuit.matrix (OracleCircuit.toCircuit (1 : Gate 0)
          (l.map fun i ↦ elemGate1 (k := 0) Gate.hadamard (lcuWire a c n i))) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons i₀ rest ih =>
        intro hnd
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        have hHstar : star (place (wire1 (lcuWire a c n i₀)) Gate.hadamard) =
            place (wire1 (lcuWire a c n i₀)) Gate.hadamard := by
          apply Subtype.ext; ext y x
          simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            place_apply]
          have hiff : (∀ j, (¬∃ i, wire1 (lcuWire a c n i₀) i = j) → x j = y j) ↔
              ∀ j, (¬∃ i, wire1 (lcuWire a c n i₀) i = j) → y j = x j :=
            ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
          by_cases h : ∀ j, (¬∃ i, wire1 (lcuWire a c n i₀) i = j) → y j = x j
          · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte, Gate.hadamard_apply,
              Function.comp_apply, Bool.and_comm, RCLike.star_def, map_mul, Complex.conj_ofReal]
            split_ifs <;> simp
          · simp only [eq_false h, eq_false (hiff.not.mpr h), ↓reduceIte, star_zero]
        have hcomm : place (wire1 (lcuWire a c n i₀)) Gate.hadamard *
            Circuit.matrix (OracleCircuit.toCircuit (1 : Gate 0)
              (rest.map fun i ↦ elemGate1 (k := 0) Gate.hadamard (lcuWire a c n i))) =
            Circuit.matrix (OracleCircuit.toCircuit (1 : Gate 0)
              (rest.map fun i ↦ elemGate1 (k := 0) Gate.hadamard (lcuWire a c n i))) *
            place (wire1 (lcuWire a c n i₀)) Gate.hadamard := by
          clear ih hnd hnd'
          induction rest with
          | nil => simp
          | cons r rs ihr =>
            have hr_ne : i₀ ≠ r := fun h ↦ hnot (h ▸ List.mem_cons_self)
            have hdisj : ∀ a₁ a₂ : Fin 1, wire1 (lcuWire a c n i₀) a₁ ≠
                wire1 (lcuWire a c n r) a₂ := fun _ _ h ↦
              hr_ne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            have hcr := place_comm_of_disjoint hdisj Gate.hadamard Gate.hadamard
            simp only [List.map_cons, OracleCircuit.toCircuit_cons, Circuit.matrix_cons,
              toPlacedGate_elemGate1, PlacedGate.matrix]
            rw [← mul_assoc, ihr (fun h ↦ hnot (List.mem_cons_of_mem _ h)), mul_assoc, hcr,
              ← mul_assoc]
        simp only [List.map_cons, OracleCircuit.toCircuit_cons, Circuit.matrix_cons,
          toPlacedGate_elemGate1, PlacedGate.matrix]
        rw [star_mul, ih hnd', hHstar, hcomm]
    exact haux (List.finRange c) (List.nodup_finRange c)
  ext y x
  have hentry : ∀ (M : Gate (a + c + n)) (z₁ z₂ : Fin (a + c + n) → Bool),
      (M : Matrix _ _ ℂ) z₁ z₂ = inner ℂ (ket z₁) (unitaryEquiv M (ket z₂)) := fun M z₁ z₂ ↦ by
    rw [← dotProduct_star_eq_inner, unitaryEquiv_apply]
    simp only [dotProduct, Pi.star_apply, ket_apply, mulVec, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single z₁]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp only [blockExtract_apply, hentry, mul_assoc, unitaryEquiv_mul]
  have hadj : ∀ ψ φ : Qubits (a + c + n),
      inner ℂ ψ (unitaryEquiv (lcuHadamardGate a c n) φ) =
        inner ℂ (unitaryEquiv (lcuHadamardGate a c n) ψ) φ := fun ψ φ ↦ by
    have h1 := (unitaryEquiv (lcuHadamardGate a c n)).inner_map_map
      (unitaryEquiv (lcuHadamardGate a c n) ψ) φ
    have hsq : lcuHadamardGate a c n * lcuHadamardGate a c n = 1 := by
      conv_lhs => arg 1; rw [← hH_herm]
      exact Unitary.star_mul_self _
    rw [← unitaryEquiv_mul, hsq, unitaryEquiv_one] at h1
    exact h1
  rw [hadj]
  have hx_eq : zeroAncEmbed (a + c) n x =
      (lcuSplitEquiv a c n).symm (zeroBits c, zeroAncEmbed a n x) := by
    apply (lcuSplitEquiv a c n).injective
    rw [Equiv.apply_symm_apply, lcuSplitEquiv_zeroAncEmbed]
  have hy_eq : zeroAncEmbed (a + c) n y =
      (lcuSplitEquiv a c n).symm (zeroBits c, zeroAncEmbed a n y) := by
    apply (lcuSplitEquiv a c n).injective
    rw [Equiv.apply_symm_apply, lcuSplitEquiv_zeroAncEmbed]
  rw [hx_eq, hy_eq]
  have hHx : unitaryEquiv (lcuHadamardGate a c n)
      (ket ((lcuSplitEquiv a c n).symm (zeroBits c, zeroAncEmbed a n x))) =
      (((Real.sqrt 2 : ℝ) ^ c : ℂ)⁻¹) •
        ∑ p : Fin c → Bool, ket ((lcuSplitEquiv a c n).symm (p, zeroAncEmbed a n x)) :=
    eval_lcuHadamard_ket (1 : Gate 0) a c n (zeroAncEmbed a n x)
  have hHy : unitaryEquiv (lcuHadamardGate a c n)
      (ket ((lcuSplitEquiv a c n).symm (zeroBits c, zeroAncEmbed a n y))) =
      (((Real.sqrt 2 : ℝ) ^ c : ℂ)⁻¹) •
        ∑ p : Fin c → Bool, ket ((lcuSplitEquiv a c n).symm (p, zeroAncEmbed a n y)) :=
    eval_lcuHadamard_ket (1 : Gate 0) a c n (zeroAncEmbed a n y)
  rw [hHx, hHy, map_smul, map_smul, inner_smul_left, inner_smul_right]
  have hscale : (starRingEnd ℂ) ((((Real.sqrt 2 : ℝ) ^ c : ℂ)⁻¹)) *
      ((((Real.sqrt 2 : ℝ) ^ c : ℂ)⁻¹)) = ((2 ^ c : ℂ)⁻¹) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  rw [← mul_assoc, hscale]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  rw [map_sum, map_sum, sum_inner]
  have hplace_refl : place (Function.Embedding.refl (Fin (a + c + n)))
      (lcuWeightGate a c n w hw) = lcuWeightGate a c n w hw := by
    apply Subtype.ext; ext r s
    have hall : ∀ j, (¬∃ i, Function.Embedding.refl (Fin (a + c + n)) i = j) → r j = s j :=
      fun j hj ↦ absurd ⟨j, rfl⟩ hj
    simp only [place_apply, eq_true hall, ↓reduceIte]; rfl
  have hrefl : ∀ z : Fin (a + c + n) → Bool,
      z ∘ Function.Embedding.refl (Fin (a + c + n)) = z := fun _ ↦ rfl
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single p]
  · have hW : unitaryEquiv (lcuWeightGate a c n w hw)
        (ket ((lcuSplitEquiv a c n).symm (p, zeroAncEmbed a n x))) =
        w p • ket ((lcuSplitEquiv a c n).symm (p, zeroAncEmbed a n x)) := by
      have h := eval_place_diagGate_ket (Function.Embedding.refl (Fin (a + c + n)))
        (fun z ↦ w (lcuSplitEquiv a c n z).1) (fun _ ↦ hw _)
        ((lcuSplitEquiv a c n).symm (p, zeroAncEmbed a n x))
      rw [← hplace_refl]
      simpa only [lcuWeightGate, hrefl, Equiv.apply_symm_apply] using h
    rw [hW, map_smul, inner_smul_right, ← hentry, selectGate_apply]
    simp [blockExtract_apply]
  · intro q _ hqp
    have hW : unitaryEquiv (lcuWeightGate a c n w hw)
        (ket ((lcuSplitEquiv a c n).symm (q, zeroAncEmbed a n x))) =
        w q • ket ((lcuSplitEquiv a c n).symm (q, zeroAncEmbed a n x)) := by
      have h := eval_place_diagGate_ket (Function.Embedding.refl (Fin (a + c + n)))
        (fun z ↦ w (lcuSplitEquiv a c n z).1) (fun _ ↦ hw _)
        ((lcuSplitEquiv a c n).symm (q, zeroAncEmbed a n x))
      rw [← hplace_refl]
      simpa only [lcuWeightGate, hrefl, Equiv.apply_symm_apply] using h
    rw [hW, map_smul, inner_smul_right, ← hentry, selectGate_apply]
    simp [Ne.symm hqp]
  · simp

/-! ### Shared-`U` Select-QSVT Circuit Compiler -/

/-- Layer of multi-controlled projector phase gates implementing
`selectGate a c n (fun p ↦ projPhaseGate a n (φ p))` using `c + a + 1` clean work ancillas. -/
noncomputable def selectProjPhaseCircuit {k : ℕ} (a c n : ℕ) (φ : (Fin c → Bool) → ℝ) :
    OracleCircuit k ((a + c + n) + (c + a + 1)) :=
  (Finset.univ : Finset (Fin c → Bool)).toList.flatMap fun p ↦
    OracleCircuit.mapWires (liftWorkAncEmb (ctrlProjWireEmb a c n))
      (ctrlProjPhaseOracleCircuit (k := k) c a n p (φ p))

theorem elemCount_selectProjPhaseCircuit {k : ℕ} (a c n : ℕ) (φ : (Fin c → Bool) → ℝ) :
    OracleCircuit.elemCount (selectProjPhaseCircuit (k := k) a c n φ) ≤
      2 ^ c * (68 * c + 34 * a + 6) := by
  have hflat : ∀ (l : List (Fin c → Bool)),
      OracleCircuit.elemCount (l.flatMap fun p ↦
        OracleCircuit.mapWires (liftWorkAncEmb (ctrlProjWireEmb a c n))
          (ctrlProjPhaseOracleCircuit (k := k) c a n p (φ p))) ≤
      l.length * (68 * c + 34 * a + 6) := by
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, OracleCircuit.elemCount_append,
        OracleCircuit.elemCount_mapWires, List.length_cons]
      have h1 := elemCount_ctrlProjPhaseOracleCircuit (k := k) c a n p (φ p)
      linarith
  have hlen : (Finset.univ : Finset (Fin c → Bool)).toList.length = 2 ^ c := by
    simp [Finset.length_toList]
  simpa [selectProjPhaseCircuit, hlen] using hflat (Finset.univ : Finset (Fin c → Bool)).toList

theorem oracleCount_selectProjPhaseCircuit {k : ℕ} (a c n : ℕ) (φ : (Fin c → Bool) → ℝ) :
    OracleCircuit.oracleCount (selectProjPhaseCircuit (k := k) a c n φ) = 0 := by
  have hflat : ∀ (l : List (Fin c → Bool)),
      OracleCircuit.oracleCount (l.flatMap fun p ↦
        OracleCircuit.mapWires (liftWorkAncEmb (ctrlProjWireEmb a c n))
          (ctrlProjPhaseOracleCircuit (k := k) c a n p (φ p))) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, OracleCircuit.oracleCount_append,
        OracleCircuit.oracleCount_mapWires, oracleCount_ctrlProjPhaseOracleCircuit, ih]
  exact hflat _

theorem ctrlOracleCount_selectProjPhaseCircuit {k : ℕ} (a c n : ℕ)
    (φ : (Fin c → Bool) → ℝ) :
    OracleCircuit.ctrlOracleCount (selectProjPhaseCircuit (k := k) a c n φ) = 0 := by
  have hflat : ∀ (l : List (Fin c → Bool)),
      OracleCircuit.ctrlOracleCount (l.flatMap fun p ↦
        OracleCircuit.mapWires (liftWorkAncEmb (ctrlProjWireEmb a c n))
          (ctrlProjPhaseOracleCircuit (k := k) c a n p (φ p))) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, OracleCircuit.ctrlOracleCount_append,
        OracleCircuit.ctrlOracleCount_mapWires, ctrlOracleCount_ctrlProjPhaseOracleCircuit, ih]
  exact hflat _

theorem implements_selectProjPhaseCircuit {k : ℕ} (U : Gate k) (a c n : ℕ)
    (φ : (Fin c → Bool) → ℝ) :
    ImplementsWithAncillas
      (OracleCircuit.toCircuit U (selectProjPhaseCircuit (k := k) a c n φ))
      (selectGate a c n (fun p ↦ projPhaseGate a n (φ p))) := by
  have haux : ∀ (l : List (Fin c → Bool)), l.Nodup →
      ImplementsWithAncillas
        (OracleCircuit.toCircuit U (l.flatMap fun p ↦
          OracleCircuit.mapWires (liftWorkAncEmb (ctrlProjWireEmb a c n))
            (ctrlProjPhaseOracleCircuit (k := k) c a n p (φ p))))
        (selectGate a c n (fun p ↦ if p ∈ l then projPhaseGate a n (φ p) else 1)) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h1 : selectGate a c n (fun p ↦ if p ∈ ([] : List _) then projPhaseGate a n (φ p) else 1)
          = 1 := by
        apply Subtype.ext; ext y x
        simp only [List.not_mem_nil, ↓reduceIte, selectGate_apply, OneMemClass.coe_one,
          Matrix.one_apply]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [hyx, ↓reduceIte]
          split_ifs with hp h2
          · exact absurd ((lcuSplitEquiv a c n).injective (Prod.ext hp h2)) hyx
          · rfl
          · rfl
      simp only [List.flatMap_nil, OracleCircuit.toCircuit_nil, h1]
      exact implementsWithAncillas_nil (a + c + n) (c + a + 1)
    | cons q rest ih =>
      intro hnd
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, OracleCircuit.toCircuit_append,
        OracleCircuit.toCircuit_mapWires]
      have hq : ImplementsWithAncillas
          (Circuit.mapWires (liftWorkAncEmb (ctrlProjWireEmb a c n))
            (OracleCircuit.toCircuit U (ctrlProjPhaseOracleCircuit (k := k) c a n q (φ q))))
          (selectGate a c n (fun p ↦ if p = q then projPhaseGate a n (φ q) else 1)) := by
        rw [selectGate_single_projPhase]
        exact (implements_ctrlProjPhaseOracleCircuit U c a n q (φ q)).placeLift
          (ctrlProjWireEmb a c n)
      have hcomp := hq.append (ih hnd')
      rw [selectGate_mul] at hcomp
      convert hcomp using 2
      ext p
      by_cases hpq : p = q
      · subst hpq; simp [hnot]
      · simp [hpq]
  have h := haux (Finset.univ : Finset (Fin c → Bool)).toList (Finset.nodup_toList _)
  have hmem : ∀ p : Fin c → Bool, p ∈ (Finset.univ : Finset (Fin c → Bool)).toList :=
    fun p ↦ Finset.mem_toList.mpr (Finset.mem_univ p)
  simpa [selectProjPhaseCircuit, hmem] using h

/-- Shared alternating `m`-step definite-parity QSVT loop on `star U` across all `2^c` LCU
branches, using `m` uncontrolled oracle calls, `0` controlled oracle calls, and
`≤ (m + 1) * 2^c * (68 * c + 34 * a + 6)` elementary gates. -/
noncomputable def qsvtSharedLoop (a c n : ℕ) :
    ∀ (m : ℕ), ((Fin c → Bool) → Fin (m + 1) → ℝ) →
      OracleCircuit (a + n) ((a + c + n) + (c + a + 1))
  | 0, Ψ => selectProjPhaseCircuit a c n (fun p ↦ Ψ p 0)
  | m + 1, Ψ =>
      qsvtSharedLoop a c n m (fun p i ↦ Ψ p i.succ) ++
      [.oracle (decide (m % 2 = 0))
        ((innerWire a c n).trans (Fin.castAddEmb (c + a + 1)))] ++
      selectProjPhaseCircuit a c n (fun p ↦ Ψ p 0)

theorem elemCount_qsvtSharedLoop (a c n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin c → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.elemCount (qsvtSharedLoop a c n m Ψ) ≤
        (m + 1) * (2 ^ c * (68 * c + 34 * a + 6))
  | 0, Ψ => by
    simpa [qsvtSharedLoop] using elemCount_selectProjPhaseCircuit (k := a + n) a c n (fun p ↦ Ψ p 0)
  | m + 1, Ψ => by
    simp only [qsvtSharedLoop, OracleCircuit.elemCount_append, OracleCircuit.elemCount_cons_oracle,
      OracleCircuit.elemCount_nil, add_zero]
    have h1 := elemCount_qsvtSharedLoop a c n m (fun p i ↦ Ψ p i.succ)
    have h2 := elemCount_selectProjPhaseCircuit (k := a + n) a c n (fun p ↦ Ψ p 0)
    linarith

theorem oracleCount_qsvtSharedLoop (a c n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin c → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.oracleCount (qsvtSharedLoop a c n m Ψ) = m
  | 0, Ψ => oracleCount_selectProjPhaseCircuit a c n _
  | m + 1, Ψ => by
    simp only [qsvtSharedLoop, OracleCircuit.oracleCount_append,
      OracleCircuit.oracleCount_cons_oracle, OracleCircuit.oracleCount_nil,
      oracleCount_selectProjPhaseCircuit, add_zero]
    rw [oracleCount_qsvtSharedLoop a c n m]

theorem ctrlOracleCount_qsvtSharedLoop (a c n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin c → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.ctrlOracleCount (qsvtSharedLoop a c n m Ψ) = 0
  | 0, Ψ => ctrlOracleCount_selectProjPhaseCircuit a c n _
  | m + 1, Ψ => by
    simp only [qsvtSharedLoop, OracleCircuit.ctrlOracleCount_append,
      OracleCircuit.ctrlOracleCount_cons_oracle, OracleCircuit.ctrlOracleCount_nil,
      ctrlOracleCount_selectProjPhaseCircuit, add_zero]
    rw [ctrlOracleCount_qsvtSharedLoop a c n m]

theorem implements_qsvtSharedLoop (a c n : ℕ) (U : Gate (a + n)) :
    ∀ (m : ℕ) (Ψ : (Fin c → Bool) → Fin (m + 1) → ℝ),
      ImplementsWithAncillas
        (OracleCircuit.toCircuit U (qsvtSharedLoop a c n m Ψ))
        (selectGate a c n (fun p ↦ qsvtDefParityGate a n (star U) (Ψ p)))
  | 0, Ψ => by
    simpa [qsvtSharedLoop, qsvtDefParityGate_zero] using
      implements_selectProjPhaseCircuit U a c n (fun p ↦ Ψ p 0)
  | m + 1, Ψ => by
    simp only [qsvtSharedLoop, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_cons,
      OracleCircuit.toCircuit_nil]
    have h1 := implements_qsvtSharedLoop a c n U m (fun p i ↦ Ψ p i.succ)
    have hmid : ImplementsWithAncillas
        ([(OracleOp.oracle (decide (m % 2 = 0))
            ((innerWire a c n).trans (Fin.castAddEmb (c + a + 1)))).toPlacedGate U])
        (selectGate a c n (fun _ ↦ if m % 2 = 0 then star U else U)) := by
      rw [selectGate_const]
      have h0 : ImplementsWithAncillas (s := c + a + 1)
          (Circuit.mapWires (liftWorkAncEmb (innerWire a c n))
            [⟨a + n, if m % 2 = 0 then star U else U, Fin.castAddEmb (c + a + 1)⟩])
          (place (innerWire a c n) (if m % 2 = 0 then star U else U)) := by
        refine (implementsWithAncillas_of_ket fun x ↦ ?_).placeLift (innerWire a c n)
        simp only [Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix]
        ext y
        rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (rightZeroAncEmbed _ _ x)]
        · simp only [ket_apply, ↓reduceIte, mul_one, place_apply, rightZeroAncState_apply,
            unitaryEquiv_apply, mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ]
          have hiff : (∀ j : Fin ((a + n) + (c + a + 1)),
              (¬∃ i : Fin (a + n), Fin.castAddEmb (c + a + 1) i = j) →
              y j = rightZeroAncEmbed (a + n) (c + a + 1) x j) ↔
              (splitBitsEquiv (a + n) (c + a + 1) y).2 = zeroBits (c + a + 1) := by
            constructor
            · intro h; ext t
              have hnot : ¬∃ i : Fin (a + n),
                  Fin.castAddEmb (c + a + 1) i = Fin.natAdd (a + n) t := by
                rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
              simpa using h (Fin.natAdd (a + n) t) hnot
            · intro h j hj
              have hge : a + n ≤ j.1 := by
                by_contra hlt
                exact hj ⟨⟨j.1, Nat.lt_of_not_le hlt⟩, Fin.ext rfl⟩
              have hj' : j = Fin.natAdd (a + n) ⟨j.1 - (a + n), by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hj']
              have h1 := congrFun h ⟨j.1 - (a + n), by omega⟩
              simp only [splitBitsEquiv_snd, rightZeroAncEmbed_natAdd, zeroBits_apply] at h1 ⊢
              exact h1
          have hcomp_x : rightZeroAncEmbed (a + n) (c + a + 1) x ∘ Fin.castAddEmb (c + a + 1) =
              x := by
            ext i; simp
          have hcomp_y : y ∘ Fin.castAddEmb (c + a + 1) =
              (splitBitsEquiv (a + n) (c + a + 1) y).1 := by
            ext i; simp
          rw [hcomp_x, hcomp_y]
          by_cases h2 : (splitBitsEquiv (a + n) (c + a + 1) y).2 = zeroBits (c + a + 1)
          · simp only [h2, eq_true (hiff.mpr h2), ↓reduceIte]
          · simp only [h2, eq_false (hiff.not.mpr h2), ↓reduceIte]
        · intro b _ hb; simp [ket_apply, hb]
        · simp
      have hmap_eq : Circuit.mapWires (liftWorkAncEmb (innerWire a c n))
          [⟨a + n, if m % 2 = 0 then star U else U, Fin.castAddEmb (c + a + 1)⟩] =
          [(OracleOp.oracle (decide (m % 2 = 0))
            ((innerWire a c n).trans (Fin.castAddEmb (c + a + 1)))).toPlacedGate U] := by
        have hemb : (Fin.castAddEmb (c + a + 1)).trans (liftWorkAncEmb (innerWire a c n)) =
            (innerWire a c n).trans (Fin.castAddEmb (c + a + 1)) := by
          ext i; simp [liftWorkAncEmb_castAdd]
        by_cases hm : m % 2 = 0
        · simp [hm, Circuit.mapWires, PlacedGate.mapWires, hemb]
        · simp [hm, Circuit.mapWires, PlacedGate.mapWires, hemb]
      rwa [← hmap_eq]
    have h3 := implements_selectProjPhaseCircuit U a c n (fun p ↦ Ψ p 0)
    have hcomp := (h1.append hmid).append h3
    rw [selectGate_mul, selectGate_mul] at hcomp
    convert hcomp using 2
    ext p
    rw [qsvtDefParityGate_succ]
    simp only [star_star, mul_assoc]

/-- Wire embedding for `1`-controlled `U` controlled on LCU wire `parWire` targeting `innerWire`. -/
def ctrlOracleWireEmb (a c n : ℕ) (parWire : Fin c) :
    Fin ((a + n) + 1) ↪ Fin ((a + c + n) + (c + a + 1)) where
  toFun := Fin.cases (Fin.castAdd (c + a + 1) (lcuWire a c n parWire))
    (fun j ↦ Fin.castAdd (c + a + 1) (innerWire a c n j))
  inj' x y hxy := by
    revert hxy
    refine Fin.cases ?_ (fun i₁ ↦ ?_) x
    · refine Fin.cases (fun _ ↦ rfl) (fun j₂ h ↦ ?_) y
      simp only [Fin.cases_zero, Fin.cases_succ] at h
      exact absurd (Fin.castAdd_injective _ _ h).symm (innerWire_ne_lcuWire a c n j₂ parWire)
    · refine Fin.cases (fun h ↦ ?_) (fun j₂ h ↦ ?_) y
      · simp only [Fin.cases_zero, Fin.cases_succ] at h
        exact absurd (Fin.castAdd_injective _ _ h) (innerWire_ne_lcuWire a c n i₁ parWire)
      · simp only [Fin.cases_succ] at h
        exact congrArg Fin.succ ((innerWire a c n).injective (Fin.castAdd_injective _ _ h))

@[simp] theorem ctrlOracleWireEmb_zero (a c n : ℕ) (parWire : Fin c) :
    ctrlOracleWireEmb a c n parWire 0 = Fin.castAdd (c + a + 1) (lcuWire a c n parWire) := by
  change Fin.cases (motive := fun _ ↦ Fin ((a + c + n) + (c + a + 1)))
    (Fin.castAdd (c + a + 1) (lcuWire a c n parWire))
    (fun j ↦ Fin.castAdd (c + a + 1) (innerWire a c n j)) 0 = _
  exact Fin.cases_zero

@[simp] theorem ctrlOracleWireEmb_succ (a c n : ℕ) (parWire : Fin c) (j : Fin (a + n)) :
    ctrlOracleWireEmb a c n parWire j.succ = Fin.castAdd (c + a + 1) (innerWire a c n j) := by
  change Fin.cases (motive := fun _ ↦ Fin ((a + c + n) + (c + a + 1)))
    (Fin.castAdd (c + a + 1) (lcuWire a c n parWire))
    (fun r ↦ Fin.castAdd (c + a + 1) (innerWire a c n r)) j.succ = _
  exact Fin.cases_succ j

/-- Shared controlled-`U` step on wire `parWire = bigBit`, using exact `1` `ctrl-U` call and
`≤ 2` `X` gates. -/
noncomputable def sharedCtrlUStep (a c n : ℕ) (parWire : Fin c) (bigBit : Bool) :
    OracleCircuit (a + n) ((a + c + n) + (c + a + 1)) :=
  let ctrlOp : OracleOp (a + n) ((a + c + n) + (c + a + 1)) :=
    .ctrlOracle false (ctrlOracleWireEmb a c n parWire)
  if bigBit then [ctrlOp]
  else [elemGate1 Gate.not (Fin.castAdd (c + a + 1) (lcuWire a c n parWire)),
        ctrlOp,
        elemGate1 Gate.not (Fin.castAdd (c + a + 1) (lcuWire a c n parWire))]

/-- `sharedCtrlUStep` uses zero direct oracle calls. -/
@[simp] theorem oracleCount_sharedCtrlUStep (a c n : ℕ) (parWire : Fin c) (bigBit : Bool) :
    OracleCircuit.oracleCount (sharedCtrlUStep a c n parWire bigBit) = 0 := by
  cases bigBit <;> simp [sharedCtrlUStep]

/-- `sharedCtrlUStep` uses exactly `1` controlled oracle call. -/
@[simp] theorem ctrlOracleCount_sharedCtrlUStep (a c n : ℕ) (parWire : Fin c) (bigBit : Bool) :
    OracleCircuit.ctrlOracleCount (sharedCtrlUStep a c n parWire bigBit) = 1 := by
  cases bigBit <;> simp [sharedCtrlUStep]

/-- `sharedCtrlUStep` uses at most `2` elementary `X` gates. -/
theorem elemCount_sharedCtrlUStep (a c n : ℕ) (parWire : Fin c) (bigBit : Bool) :
    OracleCircuit.elemCount (sharedCtrlUStep a c n parWire bigBit) ≤ 2 := by
  cases bigBit <;> simp [sharedCtrlUStep]

theorem implements_sharedCtrlUStep (a c n : ℕ) (U : Gate (a + n))
    (parWire : Fin c) (bigBit : Bool) :
    ImplementsWithAncillas
      (OracleCircuit.toCircuit U (sharedCtrlUStep a c n parWire bigBit))
      (selectGate a c n (fun p ↦ if p parWire = bigBit then U else 1)) := by
  have hctrl1 : ImplementsWithAncillas
      ([(OracleOp.ctrlOracle false (ctrlOracleWireEmb a c n parWire)).toPlacedGate U])
      (selectGate a c n (fun p ↦ if p parWire = true then U else 1)) := by
    refine implementsWithAncillas_of_ket fun x ↦ ?_
    ext y
    simp only [Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix,
      OracleCircuit.toPlacedGate_ctrlOracle_false, unitaryEquiv_apply, mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      place_apply, rightZeroAncState_apply, selectGate_apply]
    have hcomp_x : (rightZeroAncEmbed (a + c + n) (c + a + 1) x ∘
        ctrlOracleWireEmb a c n parWire) 0 = x (lcuWire a c n parWire) := by
      simp
    have hcomp_xs : (fun j : Fin (a + n) ↦
        (rightZeroAncEmbed (a + c + n) (c + a + 1) x ∘ ctrlOracleWireEmb a c n parWire) j.succ) =
        (lcuSplitEquiv a c n x).2 := by
      ext j; simp [lcuSplitEquiv]
    have hcomp_y0 : (y ∘ ctrlOracleWireEmb a c n parWire) 0 =
        (splitBitsEquiv (a + c + n) (c + a + 1) y).1 (lcuWire a c n parWire) := by
      simp
    have hcomp_ys : (fun j : Fin (a + n) ↦ (y ∘ ctrlOracleWireEmb a c n parWire) j.succ) =
        (lcuSplitEquiv a c n (splitBitsEquiv (a + c + n) (c + a + 1) y).1).2 := by
      ext j; simp [lcuSplitEquiv]
    have hiff : (∀ j : Fin ((a + c + n) + (c + a + 1)),
        (¬∃ i : Fin ((a + n) + 1), ctrlOracleWireEmb a c n parWire i = j) →
        y j = rightZeroAncEmbed (a + c + n) (c + a + 1) x j) ∧
        (y ∘ ctrlOracleWireEmb a c n parWire) 0 =
          (rightZeroAncEmbed (a + c + n) (c + a + 1) x ∘ ctrlOracleWireEmb a c n parWire) 0 ↔
        (splitBitsEquiv (a + c + n) (c + a + 1) y).2 = zeroBits (c + a + 1) ∧
        (lcuSplitEquiv a c n (splitBitsEquiv (a + c + n) (c + a + 1) y).1).1 =
          (lcuSplitEquiv a c n x).1 := by
      constructor
      · rintro ⟨hoff, h0⟩
        refine ⟨?_, ?_⟩
        · ext t
          have hnot : ¬∃ i, ctrlOracleWireEmb a c n parWire i = Fin.natAdd (a + c + n) t := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi
            revert hv
            refine Fin.cases (fun h ↦ ?_) (fun r h ↦ ?_) i
            · simp only [ctrlOracleWireEmb_zero, Fin.val_castAdd, Fin.val_natAdd] at h; omega
            · simp only [ctrlOracleWireEmb_succ, Fin.val_castAdd, Fin.val_natAdd] at h; omega
          simpa using hoff (Fin.natAdd (a + c + n) t) hnot
        · ext i
          by_cases hip : i = parWire
          · subst i
            rw [hcomp_y0, hcomp_x] at h0
            exact h0
          · have hnot : ¬∃ r, ctrlOracleWireEmb a c n parWire r =
                Fin.castAdd (c + a + 1) (lcuWire a c n i) := by
              rintro ⟨r, hr⟩
              revert hr
              refine Fin.cases (fun h ↦ ?_) (fun j h ↦ ?_) r
              · simp only [ctrlOracleWireEmb_zero] at h
                have hv := congrArg Fin.val (Fin.castAdd_injective _ _ h)
                simp only [lcuWire_val] at hv
                exact hip (Fin.ext (by omega))
              · simp only [ctrlOracleWireEmb_succ] at h
                exact innerWire_ne_lcuWire a c n j i (Fin.castAdd_injective _ _ h)
            simpa [lcuSplitEquiv] using hoff (Fin.castAdd (c + a + 1) (lcuWire a c n i)) hnot
      · rintro ⟨hanc, hlcu⟩
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · refine Fin.addCases (fun r hr ↦ ?_) (fun t _ ↦ ?_) j hj
          · have hr1 : ¬(r.1 < a) := fun h ↦ hr ⟨Fin.succ ⟨r.1, by omega⟩, by
              rw [ctrlOracleWireEmb_succ]; exact congrArg (Fin.castAdd _) (Fin.ext (by simp [h]))⟩
            have hr2 : r.1 < a + c := by
              by_contra hge
              have hnot : ¬(r.1 - c < a) := by omega
              exact hr ⟨Fin.succ ⟨r.1 - c, by omega⟩, by
                rw [ctrlOracleWireEmb_succ]
                exact congrArg (Fin.castAdd _) (Fin.ext (by simp [hnot]; omega))⟩
            have hreq : r = lcuWire a c n ⟨r.1 - a, by omega⟩ := Fin.ext (by simp; omega)
            rw [hreq]
            have h1 := congrFun hlcu ⟨r.1 - a, by omega⟩
            simpa [lcuSplitEquiv] using h1
          · have h1 := congrFun hanc t
            simpa using h1
        · rw [hcomp_y0, hcomp_x]
          have h1 := congrFun hlcu parWire
          simpa [lcuSplitEquiv] using h1
    rw [controlledGate_apply]
    by_cases hcond : (splitBitsEquiv (a + c + n) (c + a + 1) y).2 = zeroBits (c + a + 1) ∧
        (lcuSplitEquiv a c n (splitBitsEquiv (a + c + n) (c + a + 1) y).1).1 =
          (lcuSplitEquiv a c n x).1
    · obtain ⟨hoff, h0⟩ := hiff.mpr hcond
      simp only [eq_true hoff, h0, hcond.1, hcond.2, hcomp_x, hcomp_xs, hcomp_ys, ↓reduceIte]
      cases hx : x (lcuWire a c n parWire)
      · simp only [lcuSplitEquiv, Equiv.coe_fn_mk, hx, Bool.false_eq_true, ↓reduceIte,
          OneMemClass.coe_one, Matrix.one_apply]
        by_cases he : (fun j ↦ (splitBitsEquiv (a + c + n) (c + a + 1) y).1 (innerWire a c n j)) =
            (fun j ↦ x (innerWire a c n j)) <;> simp only [he, ↓reduceIte]
      · simp only [lcuSplitEquiv, Equiv.coe_fn_mk, hx, ↓reduceIte]
    · have hnot := hiff.not.mpr hcond
      have hrhs : (if (splitBitsEquiv (a + c + n) (c + a + 1) y).2 = zeroBits (c + a + 1) then
          if (lcuSplitEquiv a c n (splitBitsEquiv (a + c + n) (c + a + 1) y).1).1 =
              (lcuSplitEquiv a c n x).1 then
            ((if (lcuSplitEquiv a c n x).1 parWire = true then U else 1 : Gate (a + n)) :
              Matrix _ _ ℂ)
              (lcuSplitEquiv a c n (splitBitsEquiv (a + c + n) (c + a + 1) y).1).2
              (lcuSplitEquiv a c n x).2
          else 0 else 0) = 0 := by
        rcases not_and_or.mp hcond with hanc | hlcu
        · simp only [hanc, ↓reduceIte]
        · simp only [hlcu, ↓reduceIte, ite_self]
      rw [hrhs]
      by_cases h1 : ∀ j, (¬∃ i, ctrlOracleWireEmb a c n parWire i = j) →
          y j = rightZeroAncEmbed (a + c + n) (c + a + 1) x j
      · by_cases h2 : (y ∘ ctrlOracleWireEmb a c n parWire) 0 =
            (rightZeroAncEmbed (a + c + n) (c + a + 1) x ∘ ctrlOracleWireEmb a c n parWire) 0
        · exact absurd ⟨h1, h2⟩ hnot
        · simp only [eq_true h1, h2, ↓reduceIte]
      · simp only [eq_false h1, ↓reduceIte]
  cases bigBit
  · simp only [sharedCtrlUStep, Bool.false_eq_true, ↓reduceIte]
    have hx_gate : ImplementsWithAncillas (s := c + a + 1)
        (OracleCircuit.toCircuit U
          [elemGate1 Gate.not (Fin.castAdd (c + a + 1) (lcuWire a c n parWire))])
        (place (wire1 (lcuWire a c n parWire)) Gate.not) := by
      refine implementsWithAncillas_of_ket fun x ↦ ?_
      simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1,
        Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix,
        eval_place_not_ket, rightZeroAncState_ket]
      congr 1; ext j
      refine Fin.addCases (fun r ↦ ?_) (fun t ↦ ?_) j
      · by_cases hr : r = lcuWire a c n parWire
        · subst hr; simp
        · have hne : Fin.castAdd (c + a + 1) r ≠ Fin.castAdd _ (lcuWire a c n parWire) :=
            fun h ↦ hr (Fin.castAdd_injective _ _ h)
          simp [Function.update, hr, hne]
      · have hne : Fin.natAdd (a + c + n) t ≠ Fin.castAdd _ (lcuWire a c n parWire) :=
          fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        simp [Function.update, hne]
    have hcomp : ImplementsWithAncillas
        (OracleCircuit.toCircuit U
          ([elemGate1 Gate.not (Fin.castAdd (c + a + 1) (lcuWire a c n parWire))] ++
           [.ctrlOracle false (ctrlOracleWireEmb a c n parWire)] ++
           [elemGate1 Gate.not (Fin.castAdd (c + a + 1) (lcuWire a c n parWire))]))
        (place (wire1 (lcuWire a c n parWire)) Gate.not *
          selectGate a c n (fun p ↦ if p parWire = true then U else 1) *
          place (wire1 (lcuWire a c n parWire)) Gate.not) := by
      simp only [OracleCircuit.toCircuit_append]
      simpa only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil, mul_assoc] using
        (hx_gate.append hctrl1).append hx_gate
    have hmat : place (wire1 (lcuWire a c n parWire)) Gate.not *
        selectGate a c n (fun p ↦ if p parWire = true then U else 1) *
        place (wire1 (lcuWire a c n parWire)) Gate.not =
        selectGate a c n (fun p ↦ if p parWire = false then U else 1) := by
      apply Subtype.ext; ext y x
      have hket : unitaryEquiv (place (wire1 (lcuWire a c n parWire)) Gate.not *
            selectGate a c n (fun p ↦ if p parWire = true then U else 1) *
            place (wire1 (lcuWire a c n parWire)) Gate.not) (ket x) =
          unitaryEquiv (selectGate a c n (fun p ↦ if p parWire = false then U else 1)) (ket x) := by
        rw [unitaryEquiv_mul, unitaryEquiv_mul, eval_place_not_ket]; ext z
        have hz_flip : ∀ (ψ : Qubits (a + c + n)),
            (unitaryEquiv (place (wire1 (lcuWire a c n parWire)) Gate.not) ψ).ofLp z =
              ψ.ofLp (Function.update z (lcuWire a c n parWire) (!z (lcuWire a c n parWire))) :=
          fun ψ ↦ PlacedGate.eval_apply_of_involutive ⟨1, Gate.not, wire1 (lcuWire a c n parWire)⟩
            (fun u ↦ by ext j; by_cases h : j = lcuWire a c n parWire <;> simp [Function.update, h])
            (fun u ↦ eval_place_not_ket (lcuWire a c n parWire) u) ψ z
        rw [hz_flip, unitaryEquiv_apply, unitaryEquiv_apply, mulVec, dotProduct,
          Finset.sum_eq_single
            (Function.update x (lcuWire a c n parWire) (!x (lcuWire a c n parWire)))
            (fun _ _ hb ↦ by simp [ket_apply, hb]) (by simp),
          mulVec, dotProduct, Finset.sum_eq_single x (fun _ _ hb ↦ by simp [ket_apply, hb])
            (by simp)]
        simp only [ket_apply, ↓reduceIte, mul_one, selectGate_apply]
        have hsnd : ∀ u, (lcuSplitEquiv a c n
            (Function.update u (lcuWire a c n parWire) (!u (lcuWire a c n parWire)))).2 =
            (lcuSplitEquiv a c n u).2 := fun u ↦ by
          ext j; simp [lcuSplitEquiv, Function.update, innerWire_ne_lcuWire]
        have hfst : ∀ u, (lcuSplitEquiv a c n
            (Function.update u (lcuWire a c n parWire) (!u (lcuWire a c n parWire)))).1 =
            Function.update (lcuSplitEquiv a c n u).1 parWire
              (!(lcuSplitEquiv a c n u).1 parWire) := fun u ↦ by
          ext i; by_cases hip : i = parWire
          · subst hip; simp [lcuSplitEquiv]
          · have hne : lcuWire a c n i ≠ lcuWire a c n parWire := fun h ↦
              hip (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            simp [lcuSplitEquiv, Function.update, hip, hne]
        rw [hfst z, hfst x, hsnd z, hsnd x]
        have heq_iff : Function.update (lcuSplitEquiv a c n z).1 parWire
              (!(lcuSplitEquiv a c n z).1 parWire) =
            Function.update (lcuSplitEquiv a c n x).1 parWire
              (!(lcuSplitEquiv a c n x).1 parWire) ↔
            (lcuSplitEquiv a c n z).1 = (lcuSplitEquiv a c n x).1 :=
          ⟨fun h ↦ funext fun i ↦ by
            by_cases hip : i = parWire
            · subst i; have := congrFun h parWire; simpa using this
            · have := congrFun h i; simpa [Function.update, hip] using this,
           fun h ↦ by rw [h]⟩
        by_cases hp : (lcuSplitEquiv a c n z).1 = (lcuSplitEquiv a c n x).1
        · simp only [hp, ↓reduceIte, Function.update_self]
          cases hx : (lcuSplitEquiv a c n x).1 parWire <;> simp
        · simp [hp, heq_iff.not.mpr hp]
      have h := congrFun (congrArg WithLp.ofLp hket) y
      simpa only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h
    simpa [hmat] using hcomp
  · simpa [sharedCtrlUStep] using hctrl1

end Papers.arxiv_2107_10764
