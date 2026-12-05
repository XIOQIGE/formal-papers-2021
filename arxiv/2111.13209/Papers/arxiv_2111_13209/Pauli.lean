module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anbang Wu, Gushu Li, Yufei Ding, Yuan Xie,
   "Mitigating Noise-Induced Gradient Vanishing in Variational Quantum Algorithm Training",
   arXiv:2111.13209, https://arxiv.org/abs/2111.13209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Representation and Local Pauli Channels

This module formalizes the foundational objects from Section 2
(`main.tex`, lines 197–251) of *Mitigating Noise-Induced Gradient
Vanishing in Variational Quantum Algorithm Training* (`arXiv:2111.13209`):

* `hermPauliString`: Hermitian $n$-qubit Pauli strings in
  $\{I, \sigma_X, \sigma_Y, \sigma_Z\}^{\otimes n}$, built from `Cslib.Quantum.pauliString` with
  the Hermitian phase factor `i^{yCount}`.
* `pauliCoeff` and `pauliWeight`: the non-identity Pauli representation (Definition 2.1,
  `main.tex:212-215`), together with reconstruction (`pauli_representation`), Parseval/trace
  inner-product identities (including `ofReal_trace_mul_re`), and the density-matrix purity bound
  `‖pauliCoeffVec ρ‖ ≤ √(2^n - 1)`.
* `observableRank`: the Pauli rank of an observable (Definition 2.2, `main.tex:217-219`).
* `singlePauliChannel` and `localPauliChannel`: the single-qubit and $n$-qubit tensor-product
  local Pauli noise channels (Definition 2.3, `main.tex:236-240`), proving density-matrix
  preservation, exact diagonal action on Pauli strings, and the $\ell_2$-contraction bound.
-/

public section

namespace Papers.arxiv_2111_13209

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-- Index set of computational basis states of an `n`-qubit Hilbert space, of cardinality `2^n`. -/
abbrev QubitBasis (n : ℕ) : Type := Fin n → Bool

/-- Cardinality of the `n`-qubit computational basis `QubitBasis n` is `2^n`. -/
theorem card_qubitBasis (n : ℕ) : Fintype.card (QubitBasis n) = 2 ^ n := by
  simp [QubitBasis]

/-- Trace of the `n`-qubit identity matrix equals `2^n`. -/
theorem trace_one_qubitBasis (n : ℕ) :
    (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ).trace = (2 ^ n : ℂ) := by
  rw [Matrix.trace_one, card_qubitBasis]
  norm_cast

/-- Index set of `4^n` Pauli strings on `n` qubits, encoded as `(X-mask, Z-mask)`. -/
abbrev PauliIndex (n : ℕ) : Type := (Fin n → Bool) × (Fin n → Bool)

/-- Index set of `4^n - 1` non-identity Pauli strings on `n` qubits. -/
abbrev NonIdPauli (n : ℕ) : Type := { p : PauliIndex n // p ≠ (0, 0) }

/-- Single-qubit Hermitian Pauli matrix indexed by `(a, b) : Bool × Bool`:
`(false, false) ↦ I`, `(true, false) ↦ σ_X`, `(false, true) ↦ σ_Z`, `(true, true) ↦ σ_Y`. -/
noncomputable def singlePauli (a b : Bool) : Matrix Bool Bool ℂ :=
  match a, b with
  | false, false => 1
  | true, false => pauliX
  | false, true => pauliZ
  | true, true => pauliY

@[simp]
theorem singlePauli_ff : singlePauli false false = 1 := by unfold singlePauli; rfl

@[simp]
theorem singlePauli_tf : singlePauli true false = pauliX := by unfold singlePauli; rfl

@[simp]
theorem singlePauli_ft : singlePauli false true = pauliZ := by unfold singlePauli; rfl

@[simp]
theorem singlePauli_tt : singlePauli true true = pauliY := by unfold singlePauli; rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem singlePauli_isHermitian (a b : Bool) : (singlePauli a b).IsHermitian := by
  cases a <;> cases b
  · exact isHermitian_one
  · exact pauliZ_isHermitian
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
theorem singlePauli_mul_self (a b : Bool) : singlePauli a b * singlePauli a b = 1 := by
  cases a <;> cases b
  · simp
  · exact pauliZ_mul_self
  · exact pauliX_mul_self
  · exact pauliY_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem singlePauli_mem_unitaryGroup (a b : Bool) :
    singlePauli a b ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (singlePauli_isHermitian a b).eq]
  exact singlePauli_mul_self a b

/-- Entrywise characterization of `singlePauli a b`. -/
theorem singlePauli_apply (a b y z : Bool) :
    singlePauli a b y z =
      if z = y + a then
        (if a && b then Complex.I else 1) * (signVal (b && z) : ℂ)
      else 0 := by
  cases a <;> cases b <;> cases y <;> cases z <;>
    simp [singlePauli, pauliX_apply, pauliY_apply, pauliZ_apply, signVal_false, signVal_true] <;>
    rfl

/-- Single-qubit Pauli trace orthogonality. -/
theorem trace_singlePauli_mul (a b a' b' : Bool) :
    (singlePauli a b * singlePauli a' b').trace =
      if a = a' ∧ b = b' then 2 else 0 := by
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [singlePauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply] <;> ring

/-- Single-qubit completeness identity for the Pauli basis. -/
theorem sum_singlePauli_mul_apply (u v y z : Bool) :
    ∑ a : Bool, ∑ b : Bool, singlePauli a b v u * singlePauli a b y z =
      if v = z ∧ u = y then 2 else 0 := by
  cases u <;> cases v <;> cases y <;> cases z <;>
    simp [singlePauli, pauliX_apply, pauliY_apply, pauliZ_apply] <;> ring

/-- Commutation sign for single-qubit Pauli matrices:
`σ_{ab} σ_{a'b'} σ_{ab} = signVal ((a && b') ^^ (b && a')) • σ_{a'b'}`. -/
theorem singlePauli_conj_singlePauli (a b a' b' : Bool) :
    singlePauli a b * singlePauli a' b' * singlePauli a b =
      (signVal ((a && b') ^^ (b && a')) : ℂ) • singlePauli a' b' := by
  ext y z
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases y <;> cases z <;>
    simp [singlePauli, Matrix.mul_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      signVal_false, signVal_true]

/-- Number of `σ_Y` factors in the Pauli string indexed by `(a, b)`. -/
def yCount {n : ℕ} (p : PauliIndex n) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ p.1 k && p.2 k).card

/-- Hermitian `n`-qubit Pauli string `σ_n^p ∈ {I, σ_X, σ_Y, σ_Z}^{⊗ n}`, constructed from
`Cslib.Quantum.pauliString` by multiplying by `i^{yCount p}` so that each `σ_Y = i σ_X σ_Z`
factor is Hermitian. -/
noncomputable def hermPauliString (n : ℕ) (p : PauliIndex n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (Complex.I ^ yCount p) • Cslib.Quantum.pauliString p.1 p.2

/-- Entrywise tensor-product formula for `hermPauliString`. -/
theorem hermPauliString_apply (n : ℕ) (p : PauliIndex n) (y z : QubitBasis n) :
    hermPauliString n p y z = ∏ k : Fin n, singlePauli (p.1 k) (p.2 k) (y k) (z k) := by
  rw [hermPauliString, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  have hprod :
      ∏ k : Fin n, singlePauli (p.1 k) (p.2 k) (y k) (z k) =
        ∏ k : Fin n,
          if z k = y k + p.1 k then
            (if p.1 k && p.2 k then Complex.I else 1) * (signVal (p.2 k && z k) : ℂ)
          else 0 := by
    refine Finset.prod_congr rfl fun k _ ↦ singlePauli_apply _ _ _ _
  rw [hprod]
  by_cases hzy : z = y + p.1
  · simp only [hzy, ↓reduceIte, Pi.add_apply]
    rw [Finset.prod_mul_distrib]
    have hI :
        (∏ k : Fin n, if p.1 k && p.2 k then (Complex.I : ℂ) else 1) =
          Complex.I ^ yCount p := by
      rw [yCount, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hsign :
        (∏ k : Fin n, (signVal (p.2 k && (y k + p.1 k)) : ℂ)) =
          (signVal (p.2 ⬝ᵥ (y + p.1)) : ℂ) := by
      rw [← Complex.ofReal_prod]
      congr 1
      have hdot : ∀ (s : Finset (Fin n)),
          ∏ k ∈ s, signVal (p.2 k && (y k + p.1 k)) =
            signVal (∑ k ∈ s, p.2 k * (y k + p.1 k)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          exact signVal_false.symm
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih]
          change signVal _ * signVal _ = signVal (_ ^^ _)
          rw [signVal_xor]
          rfl
      exact hdot Finset.univ
    rw [hI, hsign]
  · simp only [hzy, ↓reduceIte, mul_zero]
    have hne : ∃ k : Fin n, z k ≠ y k + p.1 k := by
      by_contra hall
      push Not at hall
      exact hzy (funext hall)
    rcases hne with ⟨k, hk⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- The zero Pauli index yields the `n`-qubit identity matrix. -/
@[simp]
theorem hermPauliString_zero (n : ℕ) : hermPauliString n (0, 0) = 1 := by
  ext y z
  rw [hermPauliString_apply]
  have hzero : singlePauli (0 : Bool) (0 : Bool) = 1 := singlePauli_ff
  by_cases h : y = z
  · subst h
    simp [hzero]
  · have hne : ∃ k : Fin n, y k ≠ z k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨k, hk⟩
    rw [Matrix.one_apply_ne h]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    change singlePauli (0 : Bool) (0 : Bool) (y k) (z k) = 0
    rw [hzero]
    exact Matrix.one_apply_ne hk

/-- Every `hermPauliString` is Hermitian. -/
theorem hermPauliString_isHermitian (n : ℕ) (p : PauliIndex n) :
    (hermPauliString n p).IsHermitian := by
  ext y z
  rw [conjTranspose_apply, hermPauliString_apply, hermPauliString_apply, Complex.star_def,
    map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have h := congrFun (congrFun (singlePauli_isHermitian (p.1 k) (p.2 k)) (y k)) (z k)
  simpa [conjTranspose_apply, Complex.star_def] using h

/-- Entrywise product of two tensor-product matrices factors coordinatewise. -/
private theorem mul_prod_single (n : ℕ) (A B : Fin n → Matrix Bool Bool ℂ)
    (y z : QubitBasis n) :
    ((Matrix.of fun u v : QubitBasis n ↦ ∏ k, A k (u k) (v k)) *
      (Matrix.of fun u v : QubitBasis n ↦ ∏ k, B k (u k) (v k))) y z =
      ∏ k : Fin n, (A k * B k) (y k) (z k) := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have h :
      ∑ w : Fin n → Bool, (∏ k, A k (y k) (w k)) * (∏ k, B k (w k) (z k)) =
        ∑ w : Fin n → Bool, ∏ k, (A k (y k) (w k) * B k (w k) (z k)) := by
    refine Finset.sum_congr rfl fun w _ ↦ (Finset.prod_mul_distrib).symm
  rw [h]
  exact (Fintype.prod_sum (fun (k : Fin n) (b : Bool) ↦ A k (y k) b * B k b (z k))).symm

/-- Every Hermitian Pauli string squares to the identity matrix. -/
theorem hermPauliString_mul_self (n : ℕ) (p : PauliIndex n) :
    hermPauliString n p * hermPauliString n p = 1 := by
  ext y z
  have h1 : hermPauliString n p =
      Matrix.of fun u v : QubitBasis n ↦ ∏ k, singlePauli (p.1 k) (p.2 k) (u k) (v k) := by
    ext u v; exact hermPauliString_apply n p u v
  rw [h1, mul_prod_single]
  have hsq : ∀ k, singlePauli (p.1 k) (p.2 k) * singlePauli (p.1 k) (p.2 k) = 1 :=
    fun k ↦ singlePauli_mul_self _ _
  simp only [hsq]
  by_cases h : y = z
  · subst h; simp
  · have hne : ∃ k : Fin n, y k ≠ z k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨k, hk⟩
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- Every Hermitian Pauli string is unitary. -/
theorem hermPauliString_mem_unitaryGroup (n : ℕ) (p : PauliIndex n) :
    hermPauliString n p ∈ unitaryGroup (QubitBasis n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (hermPauliString_isHermitian n p).eq]
  exact hermPauliString_mul_self n p

/-- Trace orthogonality of Hermitian Pauli strings:
`Tr(σ_n^p σ_n^q) = 2^n` if `p = q`, and `0` otherwise. -/
theorem trace_hermPauliString_mul (n : ℕ) (p q : PauliIndex n) :
    (hermPauliString n p * hermPauliString n q).trace =
      if p = q then (2 ^ n : ℂ) else 0 := by
  have hp : hermPauliString n p =
      Matrix.of fun u v : QubitBasis n ↦ ∏ k, singlePauli (p.1 k) (p.2 k) (u k) (v k) := by
    ext u v; exact hermPauliString_apply n p u v
  have hq : hermPauliString n q =
      Matrix.of fun u v : QubitBasis n ↦ ∏ k, singlePauli (q.1 k) (q.2 k) (u k) (v k) := by
    ext u v; exact hermPauliString_apply n q u v
  rw [Matrix.trace, hp, hq]
  simp only [Matrix.diag_apply, mul_prod_single]
  rw [← Fintype.prod_sum
    (fun (k : Fin n) (x : Bool) ↦ (singlePauli (p.1 k) (p.2 k) * singlePauli (q.1 k) (q.2 k)) x x)]
  have htr : ∀ k : Fin n,
      (∑ x : Bool, (singlePauli (p.1 k) (p.2 k) * singlePauli (q.1 k) (q.2 k)) x x) =
        if p.1 k = q.1 k ∧ p.2 k = q.2 k then (2 : ℂ) else 0 :=
    fun k ↦ trace_singlePauli_mul (p.1 k) (p.2 k) (q.1 k) (q.2 k)
  simp only [htr]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp only [hpq, ↓reduceIte]
    have hne : ∃ k : Fin n, ¬(p.1 k = q.1 k ∧ p.2 k = q.2 k) := by
      by_contra hall
      push Not at hall
      apply hpq
      ext k
      · exact (hall k).1
      · exact (hall k).2
    rcases hne with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Trace of a single Hermitian Pauli string: `2^n` for identity, `0` for non-identity. -/
theorem trace_hermPauliString (n : ℕ) (p : PauliIndex n) :
    (hermPauliString n p).trace = if p = (0, 0) then (2 ^ n : ℂ) else 0 := by
  simpa [hermPauliString_zero] using trace_hermPauliString_mul n p (0, 0)

/-- Conjugation of one Pauli string by another yields `±1` times the original Pauli string. -/
theorem hermPauliString_conj_hermPauliString (n : ℕ) (p q : PauliIndex n) :
    hermPauliString n p * hermPauliString n q * hermPauliString n p =
      (∏ k : Fin n, (signVal ((p.1 k && q.2 k) ^^ (p.2 k && q.1 k)) : ℂ)) •
        hermPauliString n q := by
  have hp : hermPauliString n p =
      Matrix.of fun u v : QubitBasis n ↦ ∏ k, singlePauli (p.1 k) (p.2 k) (u k) (v k) := by
    ext u v; exact hermPauliString_apply n p u v
  have hq : hermPauliString n q =
      Matrix.of fun u v : QubitBasis n ↦ ∏ k, singlePauli (q.1 k) (q.2 k) (u k) (v k) := by
    ext u v; exact hermPauliString_apply n q u v
  ext y z
  have h1 : hermPauliString n p * hermPauliString n q =
      Matrix.of fun u v : QubitBasis n ↦
        ∏ k, (singlePauli (p.1 k) (p.2 k) * singlePauli (q.1 k) (q.2 k)) (u k) (v k) := by
    ext u v; rw [hp, hq, mul_prod_single]; rfl
  rw [h1, hp, mul_prod_single, Matrix.smul_apply, smul_eq_mul, hermPauliString_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk := congrFun (congrFun (singlePauli_conj_singlePauli (p.1 k) (p.2 k) (q.1 k) (q.2 k))
    (y k)) (z k)
  simpa [Matrix.smul_apply, smul_eq_mul] using hk

/-- Completeness of the Hermitian Pauli basis over `ℂ`: every `2^n × 2^n` complex matrix `M`
satisfies `M = (1 / 2^n) • ∑ p, Tr(M σ_n^p) • σ_n^p`. -/
theorem pauli_completeness (n : ℕ) (M : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    M = ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliIndex n,
      (M * hermPauliString n p).trace • hermPauliString n p := by
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  ext y z
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  have hsum :
      ∑ p : PauliIndex n, ((M * hermPauliString n p).trace • hermPauliString n p) y z =
        (2 ^ n : ℂ) * M y z := by
    calc
      ∑ p : PauliIndex n, ((M * hermPauliString n p).trace • hermPauliString n p) y z
        = ∑ p : PauliIndex n, ∑ u : QubitBasis n, ∑ v : QubitBasis n,
            M u v * (hermPauliString n p v u * hermPauliString n p y z) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
            Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      _ = ∑ u : QubitBasis n, ∑ v : QubitBasis n, M u v *
            ∑ p : PauliIndex n, hermPauliString n p v u * hermPauliString n p y z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ u : QubitBasis n, ∑ v : QubitBasis n, M u v *
            (if v = z ∧ u = y then (2 ^ n : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          congr 1
          have hpair :
              ∑ p : PauliIndex n, hermPauliString n p v u * hermPauliString n p y z =
                ∑ f : Fin n → Bool × Bool,
                  ∏ k : Fin n, singlePauli (f k).1 (f k).2 (v k) (u k) *
                    singlePauli (f k).1 (f k).2 (y k) (z k) := by
            let e : (Fin n → Bool × Bool) ≃ PauliIndex n := Equiv.arrowProdEquivProdArrow _ _ _
            rw [← e.sum_comp]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [hermPauliString_apply, hermPauliString_apply, ← Finset.prod_mul_distrib]
            rfl
          rw [hpair, ← Fintype.prod_sum (fun (k : Fin n) (ab : Bool × Bool) ↦
            singlePauli ab.1 ab.2 (v k) (u k) * singlePauli ab.1 ab.2 (y k) (z k))]
          have hcoord : ∀ k : Fin n,
              (∑ ab : Bool × Bool,
                singlePauli ab.1 ab.2 (v k) (u k) * singlePauli ab.1 ab.2 (y k) (z k)) =
                if v k = z k ∧ u k = y k then (2 : ℂ) else 0 := by
            intro k
            rw [Fintype.sum_prod_type]
            exact sum_singlePauli_mul_apply (u k) (v k) (y k) (z k)
          simp only [hcoord]
          by_cases huv : v = z ∧ u = y
          · rcases huv with ⟨rfl, rfl⟩
            simp
          · simp only [huv, ↓reduceIte]
            have hne : ∃ k : Fin n, ¬(v k = z k ∧ u k = y k) := by
              by_contra hall
              push Not at hall
              exact huv ⟨funext fun k ↦ (hall k).1, funext fun k ↦ (hall k).2⟩
            rcases hne with ⟨k, hk⟩
            exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      _ = (2 ^ n : ℂ) * M y z := by
          rw [Finset.sum_eq_single y _ (by simp)]
          · rw [Finset.sum_eq_single z _ (by simp)]
            · simp [mul_comm]
            · intro v _ hv
              simp [hv]
          · intro u _ hu
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            simp [hu]
  rw [hsum, inv_mul_cancel_left₀ h2ne]

/-- The product of two Hermitian matrices has real trace. -/
theorem trace_mul_im_eq_zero {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For Hermitian `A, B`, `((A * B).trace.re : ℂ) = (A * B).trace`. -/
theorem ofReal_trace_mul_re {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace :=
  Complex.ext rfl (by simp [trace_mul_im_eq_zero hA hB])

/-- For a Hermitian matrix `H`, its trace is real. -/
theorem ofReal_trace_re {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H.trace.re : ℂ) = H.trace := by
  classical
  simpa using ofReal_trace_mul_re hH isHermitian_one

/-- Real Pauli coefficient `Tr(H σ_n^p).re` on non-identity Pauli strings `p ≠ (0, 0)`
(corresponding to `2^n η` in Definition 2.1, and to `a^l` for states `ρ_l` in Section 2.2). -/
noncomputable def pauliCoeff {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (p : NonIdPauli n) : ℝ :=
  (H * hermPauliString n p.1).trace.re

/-- Pauli expansion weight `η_p = Tr(H σ_n^p).re / 2^n` on non-identity Pauli strings
(corresponding to `η` in Definition 2.1 and `w`, `w_1`, `w_2` for observables). -/
noncomputable def pauliWeight {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (p : NonIdPauli n) : ℝ :=
  pauliCoeff H p / (2 ^ n : ℝ)

/-- Euclidean vector of Pauli coefficients `a ∈ ℝ^{4^n - 1}` equipped with the `ℓ_2`-norm. -/
noncomputable def pauliCoeffVec {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    EuclideanSpace ℝ (NonIdPauli n) :=
  WithLp.toLp 2 (pauliCoeff H)

/-- Euclidean vector of Pauli weights `w ∈ ℝ^{4^n - 1}` equipped with the `ℓ_2`-norm. -/
noncomputable def pauliWeightVec {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    EuclideanSpace ℝ (NonIdPauli n) :=
  WithLp.toLp 2 (pauliWeight H)

/-- Definitional trace formula for `pauliCoeff`. -/
theorem pauliCoeff_apply {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (p : NonIdPauli n) :
    pauliCoeff H p = (H * hermPauliString n p.1).trace.re := by
  unfold pauliCoeff; rfl

/-- Relation between `pauliWeight` and `pauliCoeff`. -/
theorem pauliWeight_apply {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (p : NonIdPauli n) :
    pauliWeight H p = pauliCoeff H p / (2 ^ n : ℝ) := by
  unfold pauliWeight; rfl

/-- Real scaling of `pauliWeight`. -/
theorem pauliWeight_real_smul {n : ℕ} (c : ℝ) (H : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (p : NonIdPauli n) :
    pauliWeight ((c : ℂ) • H) p = c * pauliWeight H p := by
  simp only [pauliWeight, pauliCoeff, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Pauli weight of a Hermitian Pauli string `σ_n^q` on non-identity index `p`. -/
theorem pauliWeight_hermPauliString {n : ℕ} (q : PauliIndex n) (p : NonIdPauli n) :
    pauliWeight (hermPauliString n q) p = if q = p.1 then 1 else 0 := by
  simp only [pauliWeight, pauliCoeff, trace_hermPauliString_mul]
  by_cases h : q = p.1
  · subst h
    have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
    have h2re : (2 ^ n : ℂ).re = (2 ^ n : ℝ) := by norm_cast
    simp only [↓reduceIte, h2re, div_self h2]
  · simp [h]

/-- Coordinate access for `pauliCoeffVec`. -/
theorem pauliCoeffVec_apply {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (p : NonIdPauli n) :
    (pauliCoeffVec H).ofLp p = pauliCoeff H p := by
  unfold pauliCoeffVec; rfl

/-- Coordinate access for `pauliWeightVec`. -/
theorem pauliWeightVec_apply {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (p : NonIdPauli n) :
    (pauliWeightVec H).ofLp p = pauliWeight H p := by
  unfold pauliWeightVec; rfl

/-- The `ℓ_∞`-norm of a Pauli vector is at most its `ℓ_2`-norm. -/
theorem norm_le_norm_toLp_two {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro p
  simpa using PiLp.norm_apply_le (WithLp.toLp 2 v) p

/-- The `ℓ_∞`-norm of `pauliCoeff H` is at most the `ℓ_2`-norm of `pauliCoeffVec H`. -/
theorem norm_pauliCoeff_le_norm_pauliCoeffVec {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    ‖pauliCoeff H‖ ≤ ‖pauliCoeffVec H‖ := by
  unfold pauliCoeffVec
  exact norm_le_norm_toLp_two (pauliCoeff H)

/-- Squared `ℓ_2`-norm of `WithLp.toLp 2 v` equals the sum of squares of its coordinates. -/
theorem norm_toLp_two_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ p : ι, (v p) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- **Definition 2.1 (Pauli representation, `main.tex:212-215`)**:
Every `2^n × 2^n` Hermitian matrix `H` decomposes as
`H = (Tr(H) / 2^n) • I + ∑_{p ≠ 0} (pauliWeight H p : ℂ) • σ_n^p`. -/
theorem pauli_representation {n : ℕ} {H : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hH : H.IsHermitian) :
    H = (H.trace / (2 ^ n : ℂ)) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) +
      ∑ p : NonIdPauli n, (pauliWeight H p : ℂ) • hermPauliString n p.1 := by
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  have hcomp := pauli_completeness n H
  have hsplit :
      ∑ p : PauliIndex n, (H * hermPauliString n p).trace • hermPauliString n p =
        H.trace • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) +
          ∑ p : NonIdPauli n, (H * hermPauliString n p.1).trace • hermPauliString n p.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : PauliIndex n))]
    congr 1
    · simp [hermPauliString_zero]
    · refine (Finset.sum_bij (fun (p : NonIdPauli n) _ ↦ p.1) ?_ ?_ ?_ ?_).symm
      · intro p _
        exact Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext h
      · intro q hq
        exact ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _, rfl⟩
      · intro p _
        rfl
  calc
    H = ((2 ^ n : ℂ)⁻¹) •
          (H.trace • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) +
            ∑ p : NonIdPauli n,
              (H * hermPauliString n p.1).trace • hermPauliString n p.1) := by
        rw [← hsplit]; exact hcomp
    _ = (H.trace / (2 ^ n : ℂ)) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) +
          ∑ p : NonIdPauli n, (pauliWeight H p : ℂ) • hermPauliString n p.1 := by
        rw [smul_add, smul_smul, div_eq_inv_mul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [smul_smul, pauliWeight, pauliCoeff, Complex.ofReal_div,
          ofReal_trace_mul_re hH (hermPauliString_isHermitian n p.1)]
        simp [div_eq_inv_mul]

/-- Pauli representation of a density matrix (`main.tex:249`):
`ρ = (1 / 2^n) • (I + ∑_{p ≠ 0} (pauliCoeff ρ p : ℂ) • σ_n^p)`. -/
theorem pauli_representation_density {n : ℕ} {ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ρ = ((2 ^ n : ℂ)⁻¹) • ((1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) +
      ∑ p : NonIdPauli n, (pauliCoeff ρ p : ℂ) • hermPauliString n p.1) := by
  have hrep := pauli_representation hρ.posSemidef.isHermitian
  rw [hρ.trace_eq_one] at hrep
  conv_lhs => rw [hrep]
  rw [smul_add, Finset.smul_sum]
  congr 1
  · simp [div_eq_inv_mul]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul, pauliWeight, Complex.ofReal_div]
    simp [div_eq_inv_mul]

/-- Pauli representation of a traceless Hermitian matrix (`main.tex:657`):
`X = (1 / 2^n) • ∑_{p ≠ 0} (pauliCoeff X p : ℂ) • σ_n^p`. -/
theorem pauli_representation_traceless {n : ℕ} {X : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    X = ((2 ^ n : ℂ)⁻¹) • ∑ p : NonIdPauli n,
      (pauliCoeff X p : ℂ) • hermPauliString n p.1 := by
  have hrep := pauli_representation hX
  rw [htr, zero_div, zero_smul, zero_add] at hrep
  conv_lhs => rw [hrep]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_smul, pauliWeight, Complex.ofReal_div]
  simp [div_eq_inv_mul]

/-- **Definition 2.2 (Rank of observable, `main.tex:217-219`)**:
The Pauli rank of an observable `O` is the number of non-zero non-identity Pauli coefficients
in its Pauli representation (denoted `N_{lm}` for `H_{lm}` in Lemma 2.1, `main.tex:271`). -/
noncomputable def observableRank {n : ℕ}
    (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) : ℕ :=
  (Finset.univ.filter fun p : NonIdPauli n ↦
    @decide (pauliWeight O p ≠ 0) (Classical.propDecidable _)).card

/-- `observableRank O` equals the cardinality of the support of `pauliCoeff O`. -/
theorem observableRank_eq_card_pauliCoeff {n : ℕ}
    (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    observableRank O =
      (Finset.univ.filter fun p : NonIdPauli n ↦
        @decide (pauliCoeff O p ≠ 0) (Classical.propDecidable _)).card := by
  unfold observableRank
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, pauliWeight]
  have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
  simp [h2]

/-- Scaling by a nonzero real number preserves `observableRank`. -/
theorem observableRank_real_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    observableRank ((c : ℂ) • O) = observableRank O := by
  unfold observableRank
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    pauliWeight_real_smul, mul_ne_zero_iff]
  exact and_iff_right hc

/-- Every non-identity Hermitian Pauli string has Pauli rank `1`. -/
theorem observableRank_hermPauliString {n : ℕ} {q : PauliIndex n} (hq : q ≠ (0, 0)) :
    observableRank (hermPauliString n q) = 1 := by
  unfold observableRank
  have hfil :
      (Finset.univ.filter fun p : NonIdPauli n ↦
        @decide (pauliWeight (hermPauliString n q) p ≠ 0) (Classical.propDecidable _)) =
        {⟨q, hq⟩} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_singleton, pauliWeight_hermPauliString]
    constructor
    · intro h
      by_contra hne
      have hp : q ≠ p.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      simp [hp] at h
    · intro h; subst h; simp
  simpa using congrArg Finset.card hfil

/-- Every non-identity Hermitian Pauli string has `ℓ_∞` Pauli weight norm `1`. -/
theorem norm_pauliWeight_hermPauliString {n : ℕ} {q : PauliIndex n} (hq : q ≠ (0, 0)) :
    ‖pauliWeight (hermPauliString n q)‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    rw [pauliWeight_hermPauliString]
    split_ifs <;> simp
  · have h := norm_le_pi_norm (pauliWeight (hermPauliString n q)) ⟨q, hq⟩
    simpa [pauliWeight_hermPauliString] using h

/-- `∑_{p ≠ 0} |pauliWeight O p| ≤ observableRank O * ‖pauliWeight O‖`. -/
theorem sum_abs_pauliWeight_le {n : ℕ}
    (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    ∑ p : NonIdPauli n, |pauliWeight O p| ≤
      (observableRank O : ℝ) * ‖pauliWeight O‖ := by
  classical
  have hfilter :
      ∑ p : NonIdPauli n, |pauliWeight O p| =
        ∑ p ∈ Finset.univ.filter (fun p : NonIdPauli n ↦ pauliWeight O p ≠ 0),
          |pauliWeight O p| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : pauliWeight O p = 0 <;> simp [h]
  rw [hfilter]
  calc
    ∑ p ∈ Finset.univ.filter (fun p : NonIdPauli n ↦ pauliWeight O p ≠ 0),
        |pauliWeight O p|
      ≤ ∑ _p ∈ Finset.univ.filter (fun p : NonIdPauli n ↦ pauliWeight O p ≠ 0),
          ‖pauliWeight O‖ := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (pauliWeight O) p
    _ = ((Finset.univ.filter (fun p : NonIdPauli n ↦ pauliWeight O p ≠ 0)).card : ℝ) *
          ‖pauliWeight O‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (observableRank O : ℝ) * ‖pauliWeight O‖ := by
        unfold observableRank
        congr 2
        congr 1
        ext p
        simp

/-- Trace inner-product formula for two Hermitian matrices in Pauli representation:
`Tr(A B).re = Tr(A).re * Tr(B).re / 2^n + ∑_{p ≠ 0} pauliCoeff A p * pauliWeight B p`. -/
theorem trace_mul_re_eq_pauli_dot {n : ℕ}
    {A B : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.re =
      A.trace.re * B.trace.re / (2 ^ n : ℝ) +
        ∑ p : NonIdPauli n, pauliCoeff A p * pauliWeight B p := by
  have hBrep := pauli_representation hB
  have htr : (A * B).trace =
      A.trace * (B.trace / (2 ^ n : ℂ)) +
        ∑ p : NonIdPauli n, (pauliWeight B p : ℂ) * (A * hermPauliString n p.1).trace := by
    conv_lhs => rw [hBrep]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hre := congrArg Complex.re htr
  rw [Complex.add_re, Complex.re_sum] at hre
  rw [hre]
  congr 1
  · rw [← ofReal_trace_re hA, ← ofReal_trace_re hB]
    have h2 : (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by norm_cast
    rw [h2, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_re]
    ring
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← ofReal_trace_mul_re hA (hermPauliString_isHermitian n p.1),
      ← Complex.ofReal_mul, Complex.ofReal_re, pauliCoeff, mul_comm]

/-- Trace of a product with a density matrix in Pauli representation:
`Tr(ρ O).re = Tr(O).re / 2^n + ∑_{p ≠ 0} pauliCoeff ρ p * pauliWeight O p`. -/
theorem trace_density_mul_re_eq {n : ℕ}
    {ρ O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (ρ * O).trace.re =
      O.trace.re / (2 ^ n : ℝ) + ∑ p : NonIdPauli n, pauliCoeff ρ p * pauliWeight O p := by
  have h := trace_mul_re_eq_pauli_dot hρ.posSemidef.isHermitian hO
  rw [hρ.trace_eq_one, Complex.one_re, one_mul] at h
  exact h

/-- Trace of a product of a traceless Hermitian matrix `X` with a Hermitian observable `O`:
`Tr(X O).re = ∑_{p ≠ 0} pauliCoeff X p * pauliWeight O p`. -/
theorem trace_traceless_mul_re_eq {n : ℕ}
    {X O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hX : X.IsHermitian) (htr : X.trace = 0) (hO : O.IsHermitian) :
    (X * O).trace.re = ∑ p : NonIdPauli n, pauliCoeff X p * pauliWeight O p := by
  have h := trace_mul_re_eq_pauli_dot hX hO
  rw [htr, Complex.zero_re, zero_mul, zero_div, zero_add] at h
  exact h

/-- Hilbert-Schmidt / Parseval identity for a Hermitian matrix `H`:
`Tr(H * H).re = ((Tr H).re^2 + ‖pauliCoeffVec H‖^2) / 2^n`. -/
theorem trace_sq_re_eq_pauliCoeff {n : ℕ}
    {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hH : H.IsHermitian) :
    (H * H).trace.re = (H.trace.re ^ 2 + ‖pauliCoeffVec H‖ ^ 2) / (2 ^ n : ℝ) := by
  have h := trace_mul_re_eq_pauli_dot hH hH
  rw [pauliCoeffVec, norm_toLp_two_sq, add_div, sq, h]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pauliWeight, sq, mul_div_assoc]

/-- Unitary conjugation preserves the trace and hence the `ℓ_2`-norm of the Pauli coefficient
vector. -/
theorem norm_pauliCoeffVec_conj_unitary {n : ℕ}
    {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hH : H.IsHermitian)
    {U : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hU : U ∈ unitaryGroup (QubitBasis n) ℂ) :
    ‖pauliCoeffVec (U * H * Uᴴ)‖ = ‖pauliCoeffVec H‖ := by
  have hUH : (U * H * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have htr : (U * H * Uᴴ).trace = H.trace := by
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have hsq : ((U * H * Uᴴ) * (U * H * Uᴴ)).trace = (H * H).trace := by
    calc
      ((U * H * Uᴴ) * (U * H * Uᴴ)).trace
        = (U * H * (Uᴴ * U) * H * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (H * H) * Uᴴ).trace := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (H * H).trace := by rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have h1 := trace_sq_re_eq_pauliCoeff hUH
  have h2 := trace_sq_re_eq_pauliCoeff hH
  rw [hsq, htr] at h1
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hnormsq : ‖pauliCoeffVec (U * H * Uᴴ)‖ ^ 2 = ‖pauliCoeffVec H‖ ^ 2 := by
    have heq : (H.trace.re ^ 2 + ‖pauliCoeffVec (U * H * Uᴴ)‖ ^ 2) / (2 ^ n : ℝ) =
        (H.trace.re ^ 2 + ‖pauliCoeffVec H‖ ^ 2) / (2 ^ n : ℝ) := h1.symm.trans h2
    have heq' := (div_left_inj₀ h2pos.ne').mp heq
    linarith
  nlinarith [norm_nonneg (pauliCoeffVec (U * H * Uᴴ)), norm_nonneg (pauliCoeffVec H)]

/-- For any positive semidefinite matrix `ρ`, `Tr(ρ^2).re ≤ (Tr ρ).re^2`. -/
theorem trace_sq_le_sq_trace_of_posSemidef {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (ρ * ρ).trace.re ≤ (ρ.trace.re) ^ 2 := by
  classical
  have hH := hρ.isHermitian
  have hspec := hH.spectral_theorem
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU : U ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hρeq : ρ = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
  have htr : ρ.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) := by
    conv_lhs => rw [hρeq]
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  have hsq : (ρ * ρ).trace = ∑ i : ι, ((hH.eigenvalues i) ^ 2 : ℂ) := by
    calc
      (ρ * ρ).trace = (U * D * (Uᴴ * U) * D * Uᴴ).trace := by
        conv_lhs => rw [hρeq]
        simp only [Matrix.mul_assoc]
      _ = (U * (D * D) * Uᴴ).trace := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (D * D).trace := by rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
      _ = ∑ i : ι, ((hH.eigenvalues i) ^ 2 : ℂ) := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [sq]
  have htr_re : ρ.trace.re = ∑ i : ι, hH.eigenvalues i := by
    rw [htr, Complex.re_sum]
    simp
  have hsq_re : (ρ * ρ).trace.re = ∑ i : ι, (hH.eigenvalues i) ^ 2 := by
    rw [hsq, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    norm_cast
  rw [hsq_re, htr_re]
  have heig_nonneg : ∀ i : ι, 0 ≤ hH.eigenvalues i := hρ.eigenvalues_nonneg
  have hdiff :
      (∑ i : ι, hH.eigenvalues i) ^ 2 - ∑ i : ι, (hH.eigenvalues i) ^ 2 =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, hH.eigenvalues i * hH.eigenvalues j := by
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ i : ι,
        hH.eigenvalues i * ∑ j : ι, hH.eigenvalues j =
          (hH.eigenvalues i) ^ 2 +
            ∑ j ∈ Finset.univ.erase i, hH.eigenvalues i * hH.eigenvalues j := by
      intro i
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    ring
  have hnonneg :
      0 ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, hH.eigenvalues i * hH.eigenvalues j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (heig_nonneg i) (heig_nonneg j)
  linarith

/-- Purity bound for density matrices: for any `n`-qubit density matrix `ρ`,
`‖pauliCoeffVec ρ‖ ≤ √(2^n - 1)`. -/
theorem norm_pauliCoeffVec_le_of_isDensityMatrix {n : ℕ}
    {ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hρ : IsDensityMatrix ρ) :
    ‖pauliCoeffVec ρ‖ ≤ Real.sqrt ((2 ^ n : ℝ) - 1) := by
  have hsq := trace_sq_le_sq_trace_of_posSemidef hρ.posSemidef
  have hparseval := trace_sq_re_eq_pauliCoeff hρ.posSemidef.isHermitian
  rw [hρ.trace_eq_one, Complex.one_re, one_pow] at hsq hparseval
  rw [hparseval] at hsq
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hbound : ‖pauliCoeffVec ρ‖ ^ 2 ≤ (2 ^ n : ℝ) - 1 := by
    have hmul := (div_le_iff₀ h2pos).mp hsq
    linarith
  exact Real.le_sqrt_of_sq_le hbound

/-! ### Local Pauli Channel (Definition 2.3, `main.tex:236-240`) -/

/-- Parameters `(q_X, q_Y, q_Z)` of a single-qubit local Pauli noise channel (`main.tex:236-240`).
The probability weights `q_X, q_Y, q_Z ≥ 0` satisfy `q_X + q_Y + q_Z ≤ 1`. -/
@[ext]
structure LocalPauliParams where
  /-- Probability of a `σ_X` bit-flip error. -/
  qX : ℝ
  /-- Probability of a `σ_Y` bit-phase-flip error. -/
  qY : ℝ
  /-- Probability of a `σ_Z` phase-flip error. -/
  qZ : ℝ
  /-- Nonnegativity of `q_X`. -/
  qX_nonneg : 0 ≤ qX
  /-- Nonnegativity of `q_Y`. -/
  qY_nonneg : 0 ≤ qY
  /-- Nonnegativity of `q_Z`. -/
  qZ_nonneg : 0 ≤ qZ
  /-- Total error probability is at most `1`. -/
  sum_le_one : qX + qY + qZ ≤ 1

/-- Weight of the single-qubit Pauli operator indexed by `(a, b) : Bool × Bool` in the local
Pauli channel: `1 - q_X - q_Y - q_Z` for `I`, `q_X` for `X`, `q_Z` for `Z`, `q_Y` for `Y`. -/
def LocalPauliParams.weight (p : LocalPauliParams) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => 1 - p.qX - p.qY - p.qZ
  | true, false => p.qX
  | false, true => p.qZ
  | true, true => p.qY

/-- Every single-qubit Pauli channel weight is nonnegative. -/
theorem LocalPauliParams.weight_nonneg (p : LocalPauliParams) (a b : Bool) :
    0 ≤ p.weight a b := by
  cases a <;> cases b
  · dsimp [LocalPauliParams.weight]; linarith [p.sum_le_one]
  · exact p.qZ_nonneg
  · exact p.qX_nonneg
  · exact p.qY_nonneg

/-- The four single-qubit Pauli channel weights sum to `1`. -/
theorem LocalPauliParams.sum_weight (p : LocalPauliParams) :
    ∑ a : Bool, ∑ b : Bool, p.weight a b = 1 := by
  simp [LocalPauliParams.weight]
  ring

/-- Eigenvalue of the single-qubit local Pauli channel on the Pauli operator `(a, b)`:
`1` on `I`, `1 - 2 q_Y - 2 q_Z` on `X`, `1 - 2 q_X - 2 q_Z` on `Y`, `1 - 2 q_X - 2 q_Y` on `Z`. -/
def LocalPauliParams.eigenval (p : LocalPauliParams) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => 1
  | true, false => 1 - 2 * p.qY - 2 * p.qZ
  | false, true => 1 - 2 * p.qX - 2 * p.qY
  | true, true => 1 - 2 * p.qX - 2 * p.qZ

@[simp]
theorem LocalPauliParams.eigenval_ff (p : LocalPauliParams) : p.eigenval false false = 1 := by
  unfold LocalPauliParams.eigenval; rfl

@[simp]
theorem LocalPauliParams.eigenval_tf (p : LocalPauliParams) :
    p.eigenval true false = 1 - 2 * p.qY - 2 * p.qZ := by
  unfold LocalPauliParams.eigenval; rfl

@[simp]
theorem LocalPauliParams.eigenval_ft (p : LocalPauliParams) :
    p.eigenval false true = 1 - 2 * p.qX - 2 * p.qY := by
  unfold LocalPauliParams.eigenval; rfl

@[simp]
theorem LocalPauliParams.eigenval_tt (p : LocalPauliParams) :
    p.eigenval true true = 1 - 2 * p.qX - 2 * p.qZ := by
  unfold LocalPauliParams.eigenval; rfl

/-- The single-qubit Pauli-noise parameter
`q = max {1 - 2q_Y - 2q_Z, 1 - 2q_X - 2q_Z, 1 - 2q_X - 2q_Y}` as literally defined in
`main.tex:264`. -/
def LocalPauliParams.noiseParam (p : LocalPauliParams) : ℝ :=
  max (1 - 2 * p.qY - 2 * p.qZ) (max (1 - 2 * p.qX - 2 * p.qZ) (1 - 2 * p.qX - 2 * p.qY))

/-- Explicit formula for `LocalPauliParams.noiseParam`. -/
theorem LocalPauliParams.noiseParam_eq (p : LocalPauliParams) :
    p.noiseParam =
      max (1 - 2 * p.qY - 2 * p.qZ) (max (1 - 2 * p.qX - 2 * p.qZ) (1 - 2 * p.qX - 2 * p.qY)) := by
  unfold LocalPauliParams.noiseParam; rfl

/-- The absolute-value contraction factor `q_abs = max {|λ_X|, |λ_Y|, |λ_Z|}`, which always lies
in `[0, 1]` and agrees with `noiseParam` whenever the single-qubit eigenvalues are nonnegative
(i.e. `q_Y + q_Z, q_X + q_Z, q_X + q_Y ≤ 1/2`). -/
def LocalPauliParams.contractionParam (p : LocalPauliParams) : ℝ :=
  max |1 - 2 * p.qY - 2 * p.qZ| (max |1 - 2 * p.qX - 2 * p.qZ| |1 - 2 * p.qX - 2 * p.qY|)

/-- Condition that all single-qubit Pauli eigenvalues are nonnegative (equivalently, each pair of
Pauli error probabilities sums to at most `1/2`, which holds in the physical noise regime). -/
def LocalPauliParams.IsPhysical (p : LocalPauliParams) : Prop :=
  p.qY + p.qZ ≤ 1 / 2 ∧ p.qX + p.qZ ≤ 1 / 2 ∧ p.qX + p.qY ≤ 1 / 2

/-- Characterization of `LocalPauliParams.IsPhysical`. -/
theorem LocalPauliParams.isPhysical_iff (p : LocalPauliParams) :
    p.IsPhysical ↔ p.qY + p.qZ ≤ 1 / 2 ∧ p.qX + p.qZ ≤ 1 / 2 ∧ p.qX + p.qY ≤ 1 / 2 := by
  unfold LocalPauliParams.IsPhysical; exact Iff.rfl

/-- Every single-qubit Pauli eigenvalue has absolute value at most `1`. -/
theorem LocalPauliParams.abs_eigenval_le_one (p : LocalPauliParams) (a b : Bool) :
    |p.eigenval a b| ≤ 1 := by
  cases a <;> cases b <;> dsimp [LocalPauliParams.eigenval] <;>
    rw [abs_le] <;> constructor <;>
    linarith [p.qX_nonneg, p.qY_nonneg, p.qZ_nonneg, p.sum_le_one]

/-- The contraction parameter `contractionParam p` lies in `[0, 1]`. -/
theorem LocalPauliParams.contractionParam_nonneg (p : LocalPauliParams) :
    0 ≤ p.contractionParam := by
  unfold LocalPauliParams.contractionParam
  exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- The contraction parameter `contractionParam p` is at most `1`. -/
theorem LocalPauliParams.contractionParam_le_one (p : LocalPauliParams) :
    p.contractionParam ≤ 1 := by
  unfold LocalPauliParams.contractionParam
  refine max_le ?_ (max_le ?_ ?_)
  · exact p.abs_eigenval_le_one true false
  · exact p.abs_eigenval_le_one true true
  · exact p.abs_eigenval_le_one false true

/-- Under `IsPhysical`, `contractionParam p = noiseParam p`. -/
theorem LocalPauliParams.contractionParam_eq_noiseParam {p : LocalPauliParams}
    (hp : p.IsPhysical) : p.contractionParam = p.noiseParam := by
  rcases hp with ⟨h1, h2, h3⟩
  unfold LocalPauliParams.contractionParam LocalPauliParams.noiseParam
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]

/-- Every non-identity single-qubit eigenvalue satisfies `|λ_{ab}| ≤ contractionParam p`. -/
theorem LocalPauliParams.abs_eigenval_le_contractionParam (p : LocalPauliParams)
    {a b : Bool} (hab : ¬(a = false ∧ b = false)) :
    |p.eigenval a b| ≤ p.contractionParam := by
  cases a <;> cases b
  · exact absurd ⟨rfl, rfl⟩ hab
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- **Definition 2.3 (Local Pauli channel, `main.tex:236-240`)** on a single qubit:
`𝒫(ρ) = q_X σ_X ρ σ_X + q_Y σ_Y ρ σ_Y + q_Z σ_Z ρ σ_Z + (1 - q_X - q_Y - q_Z) ρ`. -/
noncomputable def singlePauliChannel (p : LocalPauliParams) (ρ : Matrix Bool Bool ℂ) :
    Matrix Bool Bool ℂ :=
  (p.qX : ℂ) • (pauliX * ρ * pauliX) +
  (p.qY : ℂ) • (pauliY * ρ * pauliY) +
  (p.qZ : ℂ) • (pauliZ * ρ * pauliZ) +
  ((1 - p.qX - p.qY - p.qZ : ℝ) : ℂ) • ρ

/-- The single-qubit local Pauli channel expressed as the weighted sum over all four Pauli
operators. -/
theorem singlePauliChannel_eq_sum (p : LocalPauliParams) (ρ : Matrix Bool Bool ℂ) :
    singlePauliChannel p ρ =
      ∑ a : Bool, ∑ b : Bool, (p.weight a b : ℂ) • (singlePauli a b * ρ * singlePauli a b) := by
  ext y z
  simp [singlePauliChannel, LocalPauliParams.weight]
  ring

/-- The `n`-qubit tensor-product local Pauli channel `𝒫^{⊗ n}` (`main.tex:244`):
`𝒫^{⊗ n}(ρ) = ∑_{r ∈ PauliIndex n} (∏_{k=1}^n w(r_k)) • (σ_n^r ρ σ_n^r)`. -/
noncomputable def localPauliChannel (n : ℕ) (p : LocalPauliParams)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  ∑ r : PauliIndex n,
    ((∏ k : Fin n, p.weight (r.1 k) (r.2 k) : ℝ) : ℂ) •
      (hermPauliString n r * ρ * hermPauliString n r)

/-- Action of `localPauliChannel` on a Hermitian Pauli string: each `σ_n^s` is an eigenvector
with eigenvalue `∏_k λ_{s_k}`. -/
theorem localPauliChannel_hermPauliString (n : ℕ) (p : LocalPauliParams) (s : PauliIndex n) :
    localPauliChannel n p (hermPauliString n s) =
      ((∏ k : Fin n, p.eigenval (s.1 k) (s.2 k) : ℝ) : ℂ) • hermPauliString n s := by
  unfold localPauliChannel
  have hconj : ∀ r : PauliIndex n,
      ((∏ k : Fin n, p.weight (r.1 k) (r.2 k) : ℝ) : ℂ) •
        (hermPauliString n r * hermPauliString n s * hermPauliString n r) =
        (∏ k : Fin n,
          ((p.weight (r.1 k) (r.2 k) : ℂ) *
            (signVal ((r.1 k && s.2 k) ^^ (r.2 k && s.1 k)) : ℂ))) •
          hermPauliString n s := by
    intro r
    rw [hermPauliString_conj_hermPauliString, smul_smul, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
  simp_rw [hconj, ← Finset.sum_smul]
  congr 1
  let e : (Fin n → Bool × Bool) ≃ PauliIndex n := Equiv.arrowProdEquivProdArrow _ _ _
  rw [← e.sum_comp]
  have hfactor :
      ∑ f : Fin n → Bool × Bool,
        ∏ k : Fin n, ((p.weight (f k).1 (f k).2 : ℂ) *
          (signVal (((f k).1 && s.2 k) ^^ ((f k).2 && s.1 k)) : ℂ)) =
        ∏ k : Fin n, ∑ ab : Bool × Bool,
          ((p.weight ab.1 ab.2 : ℂ) *
            (signVal ((ab.1 && s.2 k) ^^ (ab.2 && s.1 k)) : ℂ)) :=
    (Fintype.prod_sum (fun (k : Fin n) (ab : Bool × Bool) ↦
      (p.weight ab.1 ab.2 : ℂ) *
        (signVal ((ab.1 && s.2 k) ^^ (ab.2 && s.1 k)) : ℂ))).symm
  change ∑ f : Fin n → Bool × Bool,
      ∏ k : Fin n, ((p.weight (f k).1 (f k).2 : ℂ) *
        (signVal (((f k).1 && s.2 k) ^^ ((f k).2 && s.1 k)) : ℂ)) = _
  rw [hfactor, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  cases h1 : s.1 k <;> cases h2 : s.2 k <;>
    simp [LocalPauliParams.weight, LocalPauliParams.eigenval, signVal_false, signVal_true] <;> ring

/-- `localPauliChannel` is additive. -/
theorem localPauliChannel_add (n : ℕ) (p : LocalPauliParams)
    (A B : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    localPauliChannel n p (A + B) = localPauliChannel n p A + localPauliChannel n p B := by
  simp [localPauliChannel, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

/-- `localPauliChannel` is `ℂ`-homogeneous. -/
theorem localPauliChannel_smul (n : ℕ) (p : LocalPauliParams) (c : ℂ)
    (A : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    localPauliChannel n p (c • A) = c • localPauliChannel n p A := by
  simp only [localPauliChannel, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm c]

/-- `localPauliChannel` as a `ℂ`-linear map. -/
noncomputable def localPauliChannelLinearMap (n : ℕ) (p : LocalPauliParams) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ where
  toFun := localPauliChannel n p
  map_add' := localPauliChannel_add n p
  map_smul' := localPauliChannel_smul n p

/-- `localPauliChannel` preserves trace. -/
theorem trace_localPauliChannel (n : ℕ) (p : LocalPauliParams)
    (M : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (localPauliChannel n p M).trace = M.trace := by
  unfold localPauliChannel
  rw [Matrix.trace_sum]
  have hterm : ∀ r : PauliIndex n,
      (((∏ k : Fin n, p.weight (r.1 k) (r.2 k) : ℝ) : ℂ) •
        (hermPauliString n r * M * hermPauliString n r)).trace =
        ((∏ k : Fin n, p.weight (r.1 k) (r.2 k) : ℝ) : ℂ) * M.trace := by
    intro r
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, hermPauliString_mul_self,
      Matrix.one_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : ∑ r : PauliIndex n, ((∏ k : Fin n, p.weight (r.1 k) (r.2 k) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]
    norm_cast
    let e : (Fin n → Bool × Bool) ≃ PauliIndex n := Equiv.arrowProdEquivProdArrow _ _ _
    rw [← e.sum_comp]
    have hfac : ∑ f : Fin n → Bool × Bool, ∏ k : Fin n, p.weight (f k).1 (f k).2 =
        ∏ _k : Fin n, ∑ ab : Bool × Bool, p.weight ab.1 ab.2 :=
      (Fintype.prod_sum (fun (_ : Fin n) (ab : Bool × Bool) ↦ p.weight ab.1 ab.2)).symm
    change ∑ f : Fin n → Bool × Bool, ∏ k : Fin n, p.weight (f k).1 (f k).2 = 1
    rw [hfac]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact p.sum_weight
  rw [hsum, one_mul]

/-- `localPauliChannel` preserves Hermiticity. -/
theorem localPauliChannel_isHermitian (n : ℕ) (p : LocalPauliParams)
    {M : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hM : M.IsHermitian) :
    (localPauliChannel n p M).IsHermitian := by
  unfold localPauliChannel
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (hermPauliString_isHermitian n r).eq, hM.eq, Matrix.mul_assoc]

/-- `localPauliChannel` preserves density matrices. -/
theorem localPauliChannel_isDensityMatrix (n : ℕ) (p : LocalPauliParams)
    {ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (localPauliChannel n p ρ) where
  posSemidef := by
    unfold localPauliChannel
    refine Finset.sum_induction _
      (fun M : Matrix (QubitBasis n) (QubitBasis n) ℂ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun r _ ↦ ?_
    have hw : (0 : ℝ) ≤ ∏ k : Fin n, p.weight (r.1 k) (r.2 k) :=
      Finset.prod_nonneg fun k _ ↦ p.weight_nonneg _ _
    have hconj : (hermPauliString n r * ρ * hermPauliString n r).PosSemidef := by
      have hH := (hermPauliString_isHermitian n r).eq
      simpa [hH] using
        (hρ.conj_unitary (hermPauliString_mem_unitaryGroup n r)).posSemidef
    exact hconj.smul (by
      rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨hw, rfl⟩)
  trace_eq_one := by
    rw [trace_localPauliChannel, hρ.trace_eq_one]

/-- Exact action of `localPauliChannel` on each non-identity Pauli coefficient:
`pauliCoeff (𝒫^{⊗ n}(M)) s = (∏_k λ_{s_k}) * pauliCoeff M s`. -/
theorem pauliCoeff_localPauliChannel (n : ℕ) (p : LocalPauliParams)
    {M : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hM : M.IsHermitian) (s : NonIdPauli n) :
    pauliCoeff (localPauliChannel n p M) s =
      (∏ k : Fin n, p.eigenval (s.1.1 k) (s.1.2 k)) * pauliCoeff M s := by
  have hselfadj :
      (localPauliChannel n p M * hermPauliString n s.1).trace =
        (M * localPauliChannel n p (hermPauliString n s.1)).trace := by
    unfold localPauliChannel
    rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    congr 1
    calc
      (hermPauliString n r * M * hermPauliString n r * hermPauliString n s.1).trace
        = (hermPauliString n r * (M * (hermPauliString n r * hermPauliString n s.1))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (M * (hermPauliString n r * hermPauliString n s.1) * hermPauliString n r).trace :=
          Matrix.trace_mul_comm _ _
      _ = (M * (hermPauliString n r * hermPauliString n s.1 * hermPauliString n r)).trace := by
          simp only [Matrix.mul_assoc]
  rw [pauliCoeff, hselfadj, localPauliChannel_hermPauliString, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, ← ofReal_trace_mul_re hM (hermPauliString_isHermitian n s.1),
    ← Complex.ofReal_mul, Complex.ofReal_re, pauliCoeff]

/-- Contraction of the `ℓ_2`-norm of Pauli coefficients under `localPauliChannel`:
`‖pauliCoeffVec (𝒫^{⊗ n}(M))‖ ≤ contractionParam p * ‖pauliCoeffVec M‖`. -/
theorem norm_pauliCoeffVec_localPauliChannel_le (n : ℕ) (p : LocalPauliParams)
    {M : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hM : M.IsHermitian) :
    ‖pauliCoeffVec (localPauliChannel n p M)‖ ≤ p.contractionParam * ‖pauliCoeffVec M‖ := by
  have hq0 : 0 ≤ p.contractionParam := p.contractionParam_nonneg
  have hsq : ‖pauliCoeffVec (localPauliChannel n p M)‖ ^ 2 ≤
      (p.contractionParam * ‖pauliCoeffVec M‖) ^ 2 := by
    rw [mul_pow, pauliCoeffVec, pauliCoeffVec, norm_toLp_two_sq, norm_toLp_two_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [pauliCoeff_localPauliChannel n p hM s, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hex : ∃ k : Fin n, ¬(s.1.1 k = false ∧ s.1.2 k = false) := by
      by_contra hall
      push Not at hall
      apply s.2
      ext k
      · exact (hall k).1
      · exact (hall k).2
    rcases hex with ⟨k₀, hk₀⟩
    have habs : |∏ k : Fin n, p.eigenval (s.1.1 k) (s.1.2 k)| ≤ p.contractionParam := by
      rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
      calc
        |p.eigenval (s.1.1 k₀) (s.1.2 k₀)| *
            ∏ k ∈ Finset.univ.erase k₀, |p.eigenval (s.1.1 k) (s.1.2 k)|
          ≤ p.contractionParam * 1 := by
            refine mul_le_mul (p.abs_eigenval_le_contractionParam hk₀) ?_
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hq0
            exact (Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
              (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
              ⟨zero_le_one, le_refl 1⟩
              fun k _ ↦ ⟨abs_nonneg _, p.abs_eigenval_le_one _ _⟩).2
        _ = p.contractionParam := mul_one _
    nlinarith [sq_abs (∏ k : Fin n, p.eigenval (s.1.1 k) (s.1.2 k)),
      abs_nonneg (∏ k : Fin n, p.eigenval (s.1.1 k) (s.1.2 k))]
  nlinarith [norm_nonneg (pauliCoeffVec (localPauliChannel n p M)),
    mul_nonneg hq0 (norm_nonneg (pauliCoeffVec M))]

/-- Commutator bound for a single Hermitian Pauli string `σ_n^p` acting on a Hermitian matrix `H`:
`‖pauliCoeffVec (-i • (σ_n^p * H - H * σ_n^p))‖ ≤ 2 * ‖pauliCoeffVec H‖`. -/
theorem norm_pauliCoeffVec_commutator_pauliString_le {n : ℕ}
    (p : PauliIndex n) {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hH : H.IsHermitian) :
    ‖pauliCoeffVec (-Complex.I • (hermPauliString n p * H - H * hermPauliString n p))‖ ≤
      2 * ‖pauliCoeffVec H‖ := by
  let X := -Complex.I • (hermPauliString n p * H - H * hermPauliString n p)
  have hP := hermPauliString_isHermitian n p
  have hP2 := hermPauliString_mul_self n p
  have hX : X.IsHermitian := by
    change (-Complex.I • (hermPauliString n p * H - H * hermPauliString n p)).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hH.eq]
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg, smul_sub, neg_smul]
    abel
  have hXtr : X.trace = 0 := by
    change (-Complex.I • (hermPauliString n p * H - H * hermPauliString n p)).trace = 0
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
  have hH' : (H - (H.trace / (2 ^ n : ℂ)) • 1).IsHermitian := by
    have htr_re := ofReal_trace_re hH
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hH.eq,
      Matrix.conjTranspose_one]
    congr 2
    rw [← htr_re]
    have h2 : (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by norm_cast
    rw [h2, ← Complex.ofReal_div, Complex.star_def, Complex.conj_ofReal]
  let H₀ := H - (H.trace / (2 ^ n : ℂ)) • 1
  have hH₀_tr : H₀.trace = 0 := by
    change (H - (H.trace / (2 ^ n : ℂ)) • 1).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul]
    have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
    push_cast
    rw [div_mul_cancel₀ _ h2ne, sub_self]
  have hH₀_pauli : pauliCoeffVec H₀ = pauliCoeffVec H := by
    ext s
    change pauliCoeff H₀ s = pauliCoeff H s
    simp only [pauliCoeff, H₀, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, trace_hermPauliString n s.1, ite_eq_right_iff.mpr (fun h ↦ absurd h s.2),
      smul_zero, sub_zero]
  have hXeq : X = -Complex.I • (hermPauliString n p * H₀ - H₀ * hermPauliString n p) := by
    change _ = -Complex.I • (hermPauliString n p * (H - (H.trace / (2 ^ n : ℂ)) • 1) -
      (H - (H.trace / (2 ^ n : ℂ)) • 1) * hermPauliString n p)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, X]
    congr 1
    abel
  have hXX : (X * X).trace =
      2 * (H₀ * H₀).trace -
        2 * (hermPauliString n p * H₀ * hermPauliString n p * H₀).trace := by
    rw [hXeq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hi : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
      rw [neg_mul_neg, Complex.I_mul_I]
    rw [hi, neg_one_smul, Matrix.trace_neg]
    have hexp :
        (hermPauliString n p * H₀ - H₀ * hermPauliString n p) *
          (hermPauliString n p * H₀ - H₀ * hermPauliString n p) =
          hermPauliString n p * H₀ * hermPauliString n p * H₀ -
          hermPauliString n p * H₀ * H₀ * hermPauliString n p -
          H₀ * hermPauliString n p * hermPauliString n p * H₀ +
          H₀ * hermPauliString n p * H₀ * hermPauliString n p := by
      noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have ht1 : (hermPauliString n p * H₀ * H₀ * hermPauliString n p).trace = (H₀ * H₀).trace := by
      calc
        (hermPauliString n p * H₀ * H₀ * hermPauliString n p).trace
          = (hermPauliString n p * (hermPauliString n p * H₀) * H₀).trace := by
            rw [Matrix.trace_mul_cycle]
        _ = (H₀ * H₀).trace := by
            rw [← Matrix.mul_assoc, hP2, Matrix.one_mul]
    have ht2 : (H₀ * hermPauliString n p * hermPauliString n p * H₀).trace = (H₀ * H₀).trace := by
      calc
        (H₀ * hermPauliString n p * hermPauliString n p * H₀).trace
          = (H₀ * (hermPauliString n p * hermPauliString n p) * H₀).trace := by
            simp only [Matrix.mul_assoc]
        _ = (H₀ * H₀).trace := by rw [hP2, Matrix.mul_one]
    have ht3 : (H₀ * hermPauliString n p * H₀ * hermPauliString n p).trace =
        (hermPauliString n p * H₀ * hermPauliString n p * H₀).trace := by
      rw [Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [ht1, ht2, ht3]
    ring
  have hY : (hermPauliString n p * H₀ * hermPauliString n p + H₀).IsHermitian := by
    refine Matrix.IsHermitian.add ?_ hH'
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hH'.eq,
      Matrix.mul_assoc]
  have hYsq : 0 ≤ ((hermPauliString n p * H₀ * hermPauliString n p + H₀) *
      (hermPauliString n p * H₀ * hermPauliString n p + H₀)).trace.re := by
    have hpos : ((hermPauliString n p * H₀ * hermPauliString n p + H₀) *
        (hermPauliString n p * H₀ * hermPauliString n p + H₀)).PosSemidef := by
      simpa [hY.eq] using
        Matrix.posSemidef_conjTranspose_mul_self
          (hermPauliString n p * H₀ * hermPauliString n p + H₀)
    exact (Complex.nonneg_iff.mp hpos.trace_nonneg).1
  have hYexp :
      ((hermPauliString n p * H₀ * hermPauliString n p + H₀) *
        (hermPauliString n p * H₀ * hermPauliString n p + H₀)).trace =
        2 * (H₀ * H₀).trace +
          2 * (hermPauliString n p * H₀ * hermPauliString n p * H₀).trace := by
    have he :
        (hermPauliString n p * H₀ * hermPauliString n p + H₀) *
          (hermPauliString n p * H₀ * hermPauliString n p + H₀) =
          hermPauliString n p * H₀ * hermPauliString n p * hermPauliString n p * H₀ *
            hermPauliString n p +
          hermPauliString n p * H₀ * hermPauliString n p * H₀ +
          H₀ * hermPauliString n p * H₀ * hermPauliString n p +
          H₀ * H₀ := by noncomm_ring
    rw [he, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have ha : (hermPauliString n p * H₀ * hermPauliString n p * hermPauliString n p * H₀ *
        hermPauliString n p).trace = (H₀ * H₀).trace := by
      calc
        (hermPauliString n p * H₀ * hermPauliString n p * hermPauliString n p * H₀ *
            hermPauliString n p).trace
          = (hermPauliString n p * (H₀ * (hermPauliString n p * hermPauliString n p) * H₀) *
              hermPauliString n p).trace := by simp only [Matrix.mul_assoc]
        _ = (hermPauliString n p * (H₀ * H₀) * hermPauliString n p).trace := by
              rw [hP2, Matrix.mul_one]
        _ = (H₀ * H₀).trace := by
              rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
    have hb : (H₀ * hermPauliString n p * H₀ * hermPauliString n p).trace =
        (hermPauliString n p * H₀ * hermPauliString n p * H₀).trace := by
      rw [Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [ha, hb]
    ring
  have htr_le : (X * X).trace.re ≤ 4 * (H₀ * H₀).trace.re := by
    have hre1 := congrArg Complex.re hXX
    have hre2 := congrArg Complex.re hYexp
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at hre1 hre2
    linarith
  have hparse1 := trace_sq_re_eq_pauliCoeff hX
  have hparse2 := trace_sq_re_eq_pauliCoeff hH'
  rw [hXtr, Complex.zero_re, zero_pow two_ne_zero, zero_add] at hparse1
  rw [hH₀_tr, Complex.zero_re, zero_pow two_ne_zero, zero_add, hH₀_pauli] at hparse2
  rw [hparse1, hparse2] at htr_le
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hsq_le : ‖pauliCoeffVec X‖ ^ 2 ≤ (2 * ‖pauliCoeffVec H‖) ^ 2 := by
    have hmul : ‖pauliCoeffVec X‖ ^ 2 ≤ 4 * ‖pauliCoeffVec H‖ ^ 2 := by
      have h' : ‖pauliCoeffVec X‖ ^ 2 / (2 ^ n : ℝ) ≤
          (4 * ‖pauliCoeffVec H‖ ^ 2) / (2 ^ n : ℝ) := by
        rw [mul_div_assoc]; exact htr_le
      exact (div_le_div_iff_of_pos_right h2pos).mp h'
    linarith
  nlinarith [norm_nonneg (pauliCoeffVec X), norm_nonneg (pauliCoeffVec H)]

/-- `pauliCoeffVec` is additive. -/
theorem pauliCoeffVec_add {n : ℕ} (A B : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    pauliCoeffVec (A + B) = pauliCoeffVec A + pauliCoeffVec B := by
  ext p
  change pauliCoeff (A + B) p = pauliCoeff A p + pauliCoeff B p
  simp [pauliCoeff, Matrix.add_mul, Matrix.trace_add]

/-- `pauliCoeffVec` is `ℝ`-homogeneous. -/
theorem pauliCoeffVec_real_smul {n : ℕ} (c : ℝ)
    (A : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    pauliCoeffVec ((c : ℂ) • A) = c • pauliCoeffVec A := by
  ext p
  change pauliCoeff ((c : ℂ) • A) p = c * pauliCoeff A p
  simp [pauliCoeff, Matrix.trace_smul]

/-- `pauliCoeffVec` distributes over finite sums. -/
theorem pauliCoeffVec_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    pauliCoeffVec (∑ i ∈ s, f i) = ∑ i ∈ s, pauliCoeffVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p
    change pauliCoeff 0 p = 0
    simp [pauliCoeff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pauliCoeffVec_add, ih]

/-- General commutator Pauli-norm bound for any Hermitian generator `A` and Hermitian `H`:
`‖pauliCoeffVec (-i • [A, H])‖ ≤ 2 * observableRank A * ‖pauliWeight A‖ * ‖pauliCoeffVec H‖`. -/
theorem norm_pauliCoeffVec_commutator_le {n : ℕ}
    {A H : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) :
    ‖pauliCoeffVec (-Complex.I • (A * H - H * A))‖ ≤
      2 * (observableRank A : ℝ) * ‖pauliWeight A‖ * ‖pauliCoeffVec H‖ := by
  have hcomm :
      -Complex.I • (A * H - H * A) =
        ∑ p : NonIdPauli n, (pauliWeight A p : ℂ) •
          (-Complex.I • (hermPauliString n p.1 * H - H * hermPauliString n p.1)) := by
    conv_lhs => rw [pauli_representation hA]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, add_sub_add_left_eq_sub, Matrix.sum_mul, Matrix.mul_sum,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← smul_sub, smul_comm]
  rw [hcomm, pauliCoeffVec_sum]
  calc
    ‖∑ p : NonIdPauli n, pauliCoeffVec ((pauliWeight A p : ℂ) •
        (-Complex.I • (hermPauliString n p.1 * H - H * hermPauliString n p.1)))‖
      ≤ ∑ p : NonIdPauli n, ‖pauliCoeffVec ((pauliWeight A p : ℂ) •
          (-Complex.I • (hermPauliString n p.1 * H - H * hermPauliString n p.1)))‖ :=
        norm_sum_le _ _
    _ = ∑ p : NonIdPauli n, |pauliWeight A p| *
          ‖pauliCoeffVec
            (-Complex.I • (hermPauliString n p.1 * H - H * hermPauliString n p.1))‖ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [pauliCoeffVec_real_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ p : NonIdPauli n, |pauliWeight A p| * (2 * ‖pauliCoeffVec H‖) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_pauliCoeffVec_commutator_pauliString_le p.1 hH)
          (abs_nonneg _)
    _ = (∑ p : NonIdPauli n, |pauliWeight A p|) * (2 * ‖pauliCoeffVec H‖) := by
        rw [← Finset.sum_mul]
    _ ≤ ((observableRank A : ℝ) * ‖pauliWeight A‖) * (2 * ‖pauliCoeffVec H‖) := by
        exact mul_le_mul_of_nonneg_right (sum_abs_pauliWeight_le A) (by positivity)
    _ = 2 * (observableRank A : ℝ) * ‖pauliWeight A‖ * ‖pauliCoeffVec H‖ := by ring

end Papers.arxiv_2111_13209
