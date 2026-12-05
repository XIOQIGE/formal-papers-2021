module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of Matrices into Potent and Square-Zero Matrices", arXiv:2102.10460v1,
   https://arxiv.org/abs/2102.10460v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Papers.arxiv_2102_10460.Basic
public import Papers.arxiv_2102_10460.ExamplesAndSharpness
public import Papers.arxiv_2102_10460.FieldDecomposition

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Main Matrix Decomposition Theorem and Prime-Power Corollaries

This module establishes the main decomposition theorem for square matrices over finite commutative
rings whose Jacobson radical has square zero, together with its specializations to
$\mathbb{M}_n(\mathbb{Z}_{p^2})$ and $\mathbb{M}_n(\mathbb{Z}_{p^r})$, formalized in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2102.10460».isPotentAddSquareZero_matrix_of_isLocalRing`,
  `Papers.«arxiv-2102.10460».exists_potent_add_sqZero_matrix_of_isLocalRing`:
  Peirce-lifting decomposition of any square matrix over a finite commutative local ring whose
  maximal ideal has square zero into a potent matrix and a square-zero matrix.
* `Papers.«arxiv-2102.10460».isPotentAddSquareZero_matrix_of_jacobson_sq_eq_bot`,
  `Papers.«arxiv-2102.10460».exists_potent_add_sqZero_matrix_of_jacobson_sq_eq_bot`,
  `Papers.«arxiv-2102.10460».isPotentAddSquareZero_of_jacobson_sq_eq_bot`,
  `Papers.«arxiv-2102.10460».exists_potent_add_sqZero_of_jacobson_sq_eq_bot`:
  decomposition of any square matrix over a finite commutative ring with
  `Ring.jacobson R ^ 2 = ⊥` as `P + N` with `IsPotent P`, `IsNilpotent N`, and `N ^ 2 = 0`.
* `Papers.«arxiv-2102.10460».jacobson_sq_zmod_prime_sq_eq_bot`,
  `Papers.«arxiv-2102.10460».isPotentAddSquareZero_zmod_prime_sq`,
  `Papers.«arxiv-2102.10460».exists_potent_add_sqZero_zmod_prime_sq`,
  `Papers.«arxiv-2102.10460».potentNilpotentBoundConjecture_two`:
  specialization to $\mathbb{M}_n(\mathbb{Z}_{p^2})$ and verification of the $m = 2$ case of
  `PotentNilpotentBoundConjecture`.
* `Papers.«arxiv-2102.10460».exists_potent_add_sq_mem_span_prime_sq`,
  `Papers.«arxiv-2102.10460».span_prime_sq_matrix_zmod_prime_sq_eq_bot`:
  prime-power generalization over $\mathbb{M}_n(\mathbb{Z}_{p^r})$ yielding $A = P + N$ with $P$
  potent and $N^2 \in \mathbb{M}_n(p^2 \mathbb{Z}_{p^r})$.
* `Papers.«arxiv-2102.10460».witness_exists_potent_add_sqZero_of_jacobson_sq_eq_bot`:
  non-vacuity joint-hypothesis witness over the non-local, non-field finite commutative ring
  `ZMod 4 × ZMod 3` and `n = 2`.

## Source correspondence

In `main.tex` (arXiv:2102.10460v1):

* Theorem 2.6 (lines 223–255):
  `isPotentAddSquareZero_matrix_of_isLocalRing`,
  `exists_potent_add_sqZero_matrix_of_isLocalRing`,
  `isPotentAddSquareZero_matrix_of_jacobson_sq_eq_bot`,
  `exists_potent_add_sqZero_matrix_of_jacobson_sq_eq_bot`,
  `isPotentAddSquareZero_of_jacobson_sq_eq_bot`,
  `exists_potent_add_sqZero_of_jacobson_sq_eq_bot`.
* Corollary 2.7 (lines 259–260):
  `jacobson_sq_zmod_prime_sq_eq_bot`, `isPotentAddSquareZero_zmod_prime_sq`,
  `exists_potent_add_sqZero_zmod_prime_sq`.
* Prime-power corollary (Corollary 2.11, lines 476–489):
  `exists_potent_add_sq_mem_span_prime_sq`, `span_prime_sq_matrix_zmod_prime_sq_eq_bot`.
* Conjecture `m = 2` settlement (line 501):
  `potentNilpotentBoundConjecture_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10460

/-! ### Local square-zero decomposition via Peirce lifting -/

section LocalSquareZeroMain

private lemma matrix_jacobson_eq_maximalIdeal {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] :
    Ring.jacobson (Matrix ι ι R) = (IsLocalRing.maximalIdeal R).matrix ι := by
  have h1 : TwoSidedIdeal.asIdeal (⊥ : TwoSidedIdeal (Matrix ι ι R)).jacobson =
      Ring.jacobson (Matrix ι ι R) := by
    rw [TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot]
  have h2 : TwoSidedIdeal.asIdeal ((⊥ : TwoSidedIdeal R).jacobson.matrix ι) =
      (IsLocalRing.maximalIdeal R).matrix ι := by
    rw [TwoSidedIdeal.asIdeal_matrix, TwoSidedIdeal.asIdeal_jacobson,
      TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal]
  rw [← h1, ← TwoSidedIdeal.matrix_jacobson_bot, h2]

private lemma matrix_jacobson_sq_eq_bot {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι]
    [DecidableEq ι] (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥) :
    Ring.jacobson (Matrix ι ι R) ^ 2 = ⊥ := by
  rw [Submodule.pow_succ, Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
  intro U hU V hV
  rw [matrix_jacobson_eq_maximalIdeal, Ideal.mem_matrix] at hU hV
  rw [Ideal.mem_bot]
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have huv : U i l * V l j ∈ IsLocalRing.maximalIdeal R ^ 2 := by
    rw [Submodule.pow_succ, Submodule.pow_one]
    exact Ideal.mul_mem_mul (hU i l) (hV l j)
  rwa [hM, Ideal.mem_bot] at huv

private lemma mul_eq_zero_of_sq_eq_bot {S : Type*} [Ring S] {J : Ideal S} (hJ2 : J ^ 2 = ⊥)
    {x y : S} (hx : x ∈ J) (hy : y ∈ J) : x * y = 0 := by
  have hxy : x * y ∈ J ^ 2 := by
    rw [Submodule.pow_succ, Submodule.pow_one]
    exact Ideal.mul_mem_mul hx hy
  rwa [hJ2, Ideal.mem_bot] at hxy

private noncomputable def localMatrixQuotJacobsonEquiv {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] :
    (Matrix ι ι R ⧸ Ring.jacobson (Matrix ι ι R)) ≃+*
      Matrix ι ι (R ⧸ IsLocalRing.maximalIdeal R) := by
  let I := IsLocalRing.maximalIdeal R
  let f : Matrix ι ι R →+* Matrix ι ι (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix
  have hf_surj : Function.Surjective f := by
    intro B
    choose a ha using fun i j ↦ Ideal.Quotient.mk_surjective (B i j)
    refine ⟨Matrix.of a, ?_⟩
    ext i j
    exact ha i j
  have hf_ker : Ring.jacobson (Matrix ι ι R) = RingHom.ker f := by
    ext M
    rw [matrix_jacobson_eq_maximalIdeal, Ideal.mem_matrix, RingHom.mem_ker]
    constructor
    · intro hM
      ext i j
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hM i j)
    · intro hM i j
      have hij : (f M) i j = 0 := congrFun (congrFun hM i) j
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hij
  exact (Ideal.quotEquivOfEq hf_ker).trans (RingHom.quotientKerEquivOfSurjective hf_surj)

private lemma localMatrixQuotJacobsonEquiv_mk {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    localMatrixQuotJacobsonEquiv (Ideal.Quotient.mk (Ring.jacobson (Matrix ι ι R)) M) =
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).mapMatrix M :=
  rfl

private lemma peirce_pow_formula {S : Type*} [Ring S] {J : Ideal S} [J.IsTwoSided]
    (hJ2 : J ^ 2 = ⊥) {Q L Rpart : S} (hQL : Q * L = 0) (hRQ : Rpart * Q = 0)
    (hL : L ∈ J) (hR : Rpart ∈ J) :
    ∀ m : ℕ, 1 ≤ m → (Q + L + Rpart) ^ m = Q ^ m + L * Q ^ (m - 1) + Q ^ (m - 1) * Rpart := by
  intro m hm
  have hRL : Rpart * L = 0 := mul_eq_zero_of_sq_eq_bot hJ2 hR hL
  have hRR : Rpart * Rpart = 0 := mul_eq_zero_of_sq_eq_bot hJ2 hR hR
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hQmL : Q ^ m * L = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [pow_succ, mul_assoc, hQL, mul_zero]
    have hLQmL : L * Q ^ (m - 1) * L = 0 := by
      have hLQm : L * Q ^ (m - 1) ∈ J := Ideal.IsTwoSided.mul_mem_of_left _ hL
      exact mul_eq_zero_of_sq_eq_bot hJ2 hLQm hL
    have hLQmR : L * Q ^ (m - 1) * Rpart = 0 := by
      have hLQm : L * Q ^ (m - 1) ∈ J := Ideal.IsTwoSided.mul_mem_of_left _ hL
      exact mul_eq_zero_of_sq_eq_bot hJ2 hLQm hR
    rw [pow_succ, ih]
    calc
      (Q ^ m + L * Q ^ (m - 1) + Q ^ (m - 1) * Rpart) * (Q + L + Rpart)
          = (Q ^ m * Q + Q ^ m * L + Q ^ m * Rpart) +
              (L * Q ^ (m - 1) * Q + L * Q ^ (m - 1) * L + L * Q ^ (m - 1) * Rpart) +
              (Q ^ (m - 1) * (Rpart * Q) + Q ^ (m - 1) * (Rpart * L) +
                Q ^ (m - 1) * (Rpart * Rpart)) := by noncomm_ring
      _ = Q ^ (m + 1) + L * Q ^ m + Q ^ m * Rpart := by
          rw [hQmL, hLQmL, hLQmR, hRQ, hRL, hRR, ← pow_succ, mul_assoc L (Q ^ (m - 1)) Q,
            ← pow_succ, Nat.sub_add_cancel hm]
          noncomm_ring

/-- Over a finite commutative local ring `R` whose maximal ideal has square zero, every finite
square matrix `A : Matrix ι ι R` decomposes as a sum of a potent matrix and a square-zero
matrix. -/
theorem isPotentAddSquareZero_matrix_of_isLocalRing {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [Fintype ι] [DecidableEq ι] (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥)
    (A : Matrix ι ι R) : IsPotentAddSquareZero A := by
  let S := Matrix ι ι R
  let I := IsLocalRing.maximalIdeal R
  let J := Ring.jacobson S
  have hJ2 : J ^ 2 = ⊥ := matrix_jacobson_sq_eq_bot hM
  have hJ_nil : IsNilpotent J := ⟨2, hJ2⟩
  let eqv : S ⧸ J ≃+* Matrix ι ι (R ⧸ I) := localMatrixQuotJacobsonEquiv
  have : Finite (R ⧸ I) := Quotient.finite _
  let _ := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  let Abar_mat : Matrix ι ι (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix A
  obtain ⟨k, Ptilde, Ntilde, hk, hsum_tilde, hN_tilde, _, hE_tilde, hPE_tilde, hEP_tilde,
      hEN_tilde, hNE_tilde⟩ :=
    exists_potent_sqZero_decomp_of_finite_field Abar_mat
  have hreg_tilde : IsVonNeumannRegularElem Ntilde :=
    isVonNeumannRegularElem_matrix_of_field Ntilde
  let Phat : S ⧸ J := eqv.symm Ptilde
  let Nhat : S ⧸ J := eqv.symm Ntilde
  let Ehat : S ⧸ J := Phat ^ (k - 1)
  have hAbar_eq : Ideal.Quotient.mk J A = Phat + Nhat := by
    have heqvA : eqv (Ideal.Quotient.mk J A) = Abar_mat := localMatrixQuotJacobsonEquiv_mk A
    calc
      Ideal.Quotient.mk J A = eqv.symm Abar_mat := by rw [← heqvA, eqv.symm_apply_apply]
      _ = Phat + Nhat := by rw [hsum_tilde, map_add]
  have hNhat_sq : IsSquareZero Nhat := by
    rw [isSquareZero_iff, ← map_pow, hN_tilde, map_zero]
  have hehat : IsIdempotentElem Ehat := by
    change IsIdempotentElem (eqv.symm Ptilde ^ (k - 1))
    rw [← map_pow]
    exact hE_tilde.map eqv.symm
  have hPEhat : Phat * Ehat = Phat := by
    change eqv.symm Ptilde * eqv.symm Ptilde ^ (k - 1) = eqv.symm Ptilde
    rw [← map_pow, ← map_mul, hPE_tilde]
  have hEPhat : Ehat * Phat = Phat := by
    change eqv.symm Ptilde ^ (k - 1) * eqv.symm Ptilde = eqv.symm Ptilde
    rw [← map_pow, ← map_mul, hEP_tilde]
  have hENhat : Ehat * Nhat = Nhat := by
    change eqv.symm Ptilde ^ (k - 1) * eqv.symm Ntilde = eqv.symm Ntilde
    rw [← map_pow, ← map_mul, hEN_tilde]
  have hNEhat : Nhat * Ehat = Nhat := by
    change eqv.symm Ntilde * eqv.symm Ptilde ^ (k - 1) = eqv.symm Ntilde
    rw [← map_pow, ← map_mul, hNE_tilde]
  have hreg_Nhat : IsVonNeumannRegularElem Nhat :=
    eqv.symm.isVonNeumannRegularElem_iff.mpr hreg_tilde
  obtain ⟨E, he, hmkE⟩ := exists_isIdempotentElem_mk_eq_of_isNilpotent J hJ_nil hehat
  obtain ⟨P₀, hmkP₀⟩ := Ideal.Quotient.mk_surjective Phat
  let P : S := E * P₀ * E
  have hEP : E * P = P := by simp only [P, ← mul_assoc, he.eq]
  have hPE : P * E = P := by simp only [P, mul_assoc, he.eq]
  have hmkP : Ideal.Quotient.mk J P = Phat := by
    calc
      Ideal.Quotient.mk J P =
          Ideal.Quotient.mk J E * Ideal.Quotient.mk J P₀ * Ideal.Quotient.mk J E := by
        simp only [P, map_mul]
      _ = Ehat * Phat * Ehat := by rw [hmkE, hmkP₀]
      _ = Phat := by rw [hEPhat, hPEhat]
  obtain ⟨N₀, hN₀_sq, hmkN₀⟩ :=
    exists_isSquareZero_mk_eq_of_isVonNeumannRegularElem J hJ_nil hNhat_sq hreg_Nhat
  let N : S := E * N₀ * E
  have hEN : E * N = N := by simp only [N, ← mul_assoc, he.eq]
  have hNE : N * E = N := by simp only [N, mul_assoc, he.eq]
  have hmkN : Ideal.Quotient.mk J N = Nhat := by
    calc
      Ideal.Quotient.mk J N =
          Ideal.Quotient.mk J E * Ideal.Quotient.mk J N₀ * Ideal.Quotient.mk J E := by
        simp only [N, map_mul]
      _ = Ehat * Nhat * Ehat := by rw [hmkE, hmkN₀]
      _ = Nhat := by rw [hENhat, hNEhat]
  have hN_sq : N * N = 0 := by
    have hX_mem : N₀ * (1 - E) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, hmkN₀, hmkE, mul_sub,
        mul_one, hNEhat, sub_self]
    have hY_mem : (1 - E) * N₀ ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, hmkN₀, hmkE, sub_mul,
        one_mul, hENhat, sub_self]
    have hXY : N₀ * (1 - E) * ((1 - E) * N₀) = 0 :=
      mul_eq_zero_of_sq_eq_bot hJ2 hX_mem hY_mem
    have hN₀EN₀ : N₀ * E * N₀ = 0 := by
      have h1E_idem : (1 - E) * (1 - E) = 1 - E := he.one_sub.eq
      have hdiff : N₀ * N₀ - N₀ * E * N₀ = 0 := by
        calc
          N₀ * N₀ - N₀ * E * N₀ = N₀ * (1 - E) * N₀ := by noncomm_ring
          _ = N₀ * ((1 - E) * (1 - E)) * N₀ := by rw [h1E_idem]
          _ = N₀ * (1 - E) * ((1 - E) * N₀) := by noncomm_ring
          _ = 0 := hXY
      rw [hN₀_sq.mul_self, zero_sub, neg_eq_zero] at hdiff
      exact hdiff
    calc
      N * N = E * (N₀ * (E * E) * N₀) * E := by
        simp only [N]
        noncomm_ring
      _ = E * (N₀ * E * N₀) * E := by rw [he.eq]
      _ = 0 := by rw [hN₀EN₀, mul_zero, zero_mul]
  let V : S := A - P - N
  have hV_mem : V ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hAbar_eq, hmkP, hmkN,
      add_sub_cancel_left, sub_self]
  let Q : S := P + E * V * E
  let L : S := (1 - E) * V * E
  let Rpart : S := E * V * (1 - E)
  let W : S := (1 - E) * V * (1 - E)
  let P_final : S := Q + L + Rpart
  let N_final : S := N + W
  have hEQ : E * Q = Q := by
    calc
      E * Q = E * P + (E * E) * V * E := by
        simp only [Q, mul_add]
        noncomm_ring
      _ = Q := by rw [hEP, he.eq]
  have hQE : Q * E = Q := by
    calc
      Q * E = P * E + E * V * (E * E) := by
        simp only [Q, add_mul]
        noncomm_ring
      _ = Q := by rw [hPE, he.eq]
  have hEQE : E * Q * E = Q := by rw [hEQ, hQE]
  have hmodQ : (Ideal.Quotient.mk J Q) ^ (k - 1) = Ideal.Quotient.mk J E := by
    have hEVE : E * V * E ∈ J := Ideal.IsTwoSided.mul_mem_of_left E (Ideal.mul_mem_left J E hV_mem)
    have hmkQ : Ideal.Quotient.mk J Q = Phat := by
      rw [map_add, hmkP, (Ideal.Quotient.eq_zero_iff_mem).mpr hEVE, add_zero]
    rw [hmkQ, hmkE]
  obtain ⟨p, hp, hQ_idem, hQ_pot, _⟩ :=
    exists_prime_pow_mul_eq_idem_of_finite hM he hEQE hk hmodQ
  have hE1E : E * (1 - E) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have h1EE : (1 - E) * E = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have hQL : Q * L = 0 := by
    calc
      Q * L = (Q * E) * ((1 - E) * V * E) := by rw [hQE]
      _ = Q * (E * (1 - E)) * V * E := by noncomm_ring
      _ = 0 := by rw [hE1E, mul_zero, zero_mul, zero_mul]
  have hRQ : Rpart * Q = 0 := by
    calc
      Rpart * Q = (E * V * (1 - E)) * (E * Q) := by rw [hEQ]
      _ = E * V * ((1 - E) * E) * Q := by noncomm_ring
      _ = 0 := by rw [h1EE, mul_zero, zero_mul]
  have hL_mem : L ∈ J := Ideal.IsTwoSided.mul_mem_of_left E (Ideal.mul_mem_left J (1 - E) hV_mem)
  have hR_mem : Rpart ∈ J :=
    Ideal.IsTwoSided.mul_mem_of_left (1 - E) (Ideal.mul_mem_left J E hV_mem)
  have hW_mem : W ∈ J :=
    Ideal.IsTwoSided.mul_mem_of_left (1 - E) (Ideal.mul_mem_left J (1 - E) hV_mem)
  have hP_potent : IsPotent P_final := by
    have hm_ge : 2 ≤ (k - 1) * p + 1 := by
      have hk1 : 1 ≤ k - 1 := by omega
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hLE : L * E = L := by
      calc
        L * E = (1 - E) * V * (E * E) := by
          simp only [L]
          noncomm_ring
        _ = L := by rw [he.eq]
    have hER : E * Rpart = Rpart := by
      calc
        E * Rpart = (E * E) * V * (1 - E) := by
          simp only [Rpart]
          noncomm_ring
        _ = Rpart := by rw [he.eq]
    refine ⟨(k - 1) * p + 1, hm_ge, ?_⟩
    rw [peirce_pow_formula hJ2 hQL hRQ hL_mem hR_mem ((k - 1) * p + 1) (by omega)]
    rw [Nat.add_sub_cancel, hQ_pot, hQ_idem, hLE, hER]
  have hN_final_sq : IsSquareZero N_final := by
    have hNW : N * W = 0 := by
      calc
        N * W = (N * E) * ((1 - E) * V * (1 - E)) := by rw [hNE]
        _ = N * (E * (1 - E)) * V * (1 - E) := by noncomm_ring
        _ = 0 := by rw [hE1E, mul_zero, zero_mul, zero_mul]
    have hWN : W * N = 0 := by
      calc
        W * N = ((1 - E) * V * (1 - E)) * (E * N) := by rw [hEN]
        _ = (1 - E) * V * ((1 - E) * E) * N := by noncomm_ring
        _ = 0 := by rw [h1EE, mul_zero, zero_mul]
    have hWW : W * W = 0 := mul_eq_zero_of_sq_eq_bot hJ2 hW_mem hW_mem
    rw [isSquareZero_iff_mul_self_eq_zero]
    change (N + W) * (N + W) = 0
    rw [add_mul, mul_add, mul_add, hN_sq, hNW, hWN, hWW, add_zero, add_zero]
  have hA_eq : A = P_final + N_final := by
    have hpeirce : E * V * E + L + Rpart + W = V := by
      simp only [L, Rpart, W]
      noncomm_ring
    calc
      A = P + N + V := by
        simp only [V]
        abel
      _ = P + N + (E * V * E + L + Rpart + W) := by rw [hpeirce]
      _ = P_final + N_final := by
        simp only [P_final, Q, N_final]
        abel
  exact ⟨P_final, N_final, hP_potent, hN_final_sq, hA_eq⟩

/-- Over a finite commutative local ring `R` whose maximal ideal has square zero, every finite
square matrix `A : Matrix ι ι R` can be expressed as `P + N` with `P` potent, `N` nilpotent, and
`N ^ 2 = 0`. -/
theorem exists_potent_add_sqZero_matrix_of_isLocalRing {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [Fintype ι] [DecidableEq ι] (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥)
    (A : Matrix ι ι R) :
    ∃ P N : Matrix ι ι R, IsPotent P ∧ IsNilpotent N ∧ N ^ 2 = 0 ∧ A = P + N := by
  obtain ⟨P, N, hP, hN, hsum⟩ := isPotentAddSquareZero_matrix_of_isLocalRing hM A
  exact ⟨P, N, hP, hN.isNilpotent, hN.eq, hsum⟩

end LocalSquareZeroMain

/-! ### Main decomposition theorem for finite commutative rings -/

section GeneralJacobsonMain

private lemma isUnit_mk_of_notMem_maximal {R : Type*} [CommRing R] (I : MaximalSpectrum R)
    {x : R} (hx : x ∉ I.asIdeal) :
    IsUnit (Ideal.Quotient.mk (I.asIdeal ^ 2) x) := by
  have hlt : I.asIdeal < Ideal.span {x} ⊔ I.asIdeal := by
    refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    apply hx
    rw [heq]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  have htop : Ideal.span {x} ⊔ I.asIdeal = ⊤ := by
    by_contra hne
    exact hlt.ne (I.isMaximal.eq_of_le hne le_sup_right)
  have hmem1 : (1 : R) ∈ Ideal.span {x} ⊔ I.asIdeal := htop ▸ Submodule.mem_top
  obtain ⟨u, hu, y, hy, huy⟩ := Submodule.mem_sup.mp hmem1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hu
  have hsub : 1 - x * a = y := by
    rw [← huy, ha]
    ring
  have hsq : (1 - x * a) ^ 2 ∈ I.asIdeal ^ 2 := by
    rw [hsub]
    exact Ideal.pow_mem_pow hy 2
  let b : R := 2 * a - x * a ^ 2
  have hxb : 1 - x * b = (1 - x * a) ^ 2 := by
    simp only [b]
    ring
  have hmul : Ideal.Quotient.mk (I.asIdeal ^ 2) x * Ideal.Quotient.mk (I.asIdeal ^ 2) b = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (I.asIdeal ^ 2)), ← map_sub]
    rw [← neg_eq_zero, ← map_neg, neg_sub, Ideal.Quotient.eq_zero_iff_mem, hxb]
    exact hsq
  exact IsUnit.of_mul_eq_one _ hmul

private lemma isLocalRing_quotient_maximalIdeal_sq {R : Type*} [CommRing R]
    (I : MaximalSpectrum R) :
    IsLocalRing (R ⧸ I.asIdeal ^ 2) := by
  have hne : I.asIdeal ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top I.isMaximal.ne_top (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have _ : Nontrivial (R ⧸ I.asIdeal ^ 2) := Ideal.Quotient.nontrivial_iff.mpr hne
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun xbar ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  by_cases hx : x ∈ I.asIdeal
  · right
    have h1x : 1 - x ∉ I.asIdeal := by
      intro hmem
      have h1 : (1 : R) ∈ I.asIdeal := by
        simpa using I.asIdeal.add_mem hmem hx
      exact I.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    rw [← map_one (Ideal.Quotient.mk (I.asIdeal ^ 2)), ← map_sub]
    exact isUnit_mk_of_notMem_maximal I h1x
  · left
    exact isUnit_mk_of_notMem_maximal I hx

private lemma maximalIdeal_sq_quotient_maximalIdeal_sq {R : Type*} [CommRing R]
    (I : MaximalSpectrum R) :
    @IsLocalRing.maximalIdeal (R ⧸ I.asIdeal ^ 2) _ (isLocalRing_quotient_maximalIdeal_sq I) ^ 2 =
      ⊥ := by
  let _ := isLocalRing_quotient_maximalIdeal_sq I
  rw [Submodule.pow_succ (IsLocalRing.maximalIdeal _), Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
  intro u hu v hv
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hu hv
  have ha : a ∈ I.asIdeal := by
    by_contra hnot
    exact hu (isUnit_mk_of_notMem_maximal I hnot)
  have hb : b ∈ I.asIdeal := by
    by_contra hnot
    exact hv (isUnit_mk_of_notMem_maximal I hnot)
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_succ,
    Submodule.pow_one]
  exact Ideal.mul_mem_mul ha hb

private noncomputable def finiteCommRingEquivPiQuotMaximalSq {R : Type*} [CommRing R] [Finite R]
    (hJ : Ring.jacobson R ^ 2 = ⊥) :
    R ≃+* ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ 2 := by
  have : IsArtinianRing R := isArtinian_of_finite
  have hnil : nilradical R = Ring.jacobson R := by
    rw [nilradical, ← IsArtinianRing.jacobson_eq_radical, Ideal.zero_eq_bot, Ideal.jacobson_bot]
  have hnil2 : nilradical R ^ 2 = ⊥ := by rw [hnil, hJ]
  exact ((AlgEquiv.quotientBot R R).symm.toRingEquiv).trans
    ((Ideal.quotEquivOfEq hnil2.symm).trans
      (IsArtinianRing.quotNilradicalPowEquivPi R 2).toRingEquiv)

/-- Every finite square matrix `A : Matrix ι ι R` over a finite commutative ring `R` whose
Jacobson radical satisfies `Ring.jacobson R ^ 2 = ⊥` is potent plus square-zero. -/
theorem isPotentAddSquareZero_matrix_of_jacobson_sq_eq_bot {R ι : Type*} [CommRing R] [Finite R]
    [Fintype ι] [DecidableEq ι] (hJ : Ring.jacobson R ^ 2 = ⊥) (A : Matrix ι ι R) :
    IsPotentAddSquareZero A := by
  have : IsArtinianRing R := isArtinian_of_finite
  let eR := finiteCommRingEquivPiQuotMaximalSq hJ
  let eqv : Matrix ι ι R ≃+* ∀ I : MaximalSpectrum R, Matrix ι ι (R ⧸ I.asIdeal ^ 2) :=
    eR.mapMatrix.trans Matrix.piRingEquiv
  rw [← ringEquiv_isPotentAddSquareZero_iff eqv, isPotentAddSquareZero_pi_iff]
  intro I
  let _ : IsLocalRing (R ⧸ I.asIdeal ^ 2) := isLocalRing_quotient_maximalIdeal_sq I
  have : Finite (R ⧸ I.asIdeal ^ 2) := Quotient.finite _
  exact isPotentAddSquareZero_matrix_of_isLocalRing (maximalIdeal_sq_quotient_maximalIdeal_sq I)
    (eqv A I)

/-- Over a finite commutative ring `R` whose Jacobson radical has square zero, every matrix
`A : Matrix ι ι R` can be expressed as `P + N`, where `P` is potent, `N` is nilpotent, and
`N ^ 2 = 0`. -/
theorem exists_potent_add_sqZero_matrix_of_jacobson_sq_eq_bot {R ι : Type*} [CommRing R] [Finite R]
    [Fintype ι] [DecidableEq ι] (hJ : Ring.jacobson R ^ 2 = ⊥) (A : Matrix ι ι R) :
    ∃ P N : Matrix ι ι R, IsPotent P ∧ IsNilpotent N ∧ N ^ 2 = 0 ∧ A = P + N := by
  obtain ⟨P, N, hP, hN, hsum⟩ := isPotentAddSquareZero_matrix_of_jacobson_sq_eq_bot hJ A
  exact ⟨P, N, hP, hN.isNilpotent, hN.eq, hsum⟩

/-- Every matrix `A : Matrix (Fin n) (Fin n) R` over a finite commutative ring `R` whose Jacobson
radical satisfies `Ring.jacobson R ^ 2 = ⊥` is potent plus square-zero. -/
theorem isPotentAddSquareZero_of_jacobson_sq_eq_bot {R : Type*} [CommRing R] [Finite R]
    (hJ : Ring.jacobson R ^ 2 = ⊥) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsPotentAddSquareZero A :=
  isPotentAddSquareZero_matrix_of_jacobson_sq_eq_bot hJ A

/-- Over a finite commutative ring `R` whose Jacobson radical has square zero, every matrix
`A : Matrix (Fin n) (Fin n) R` can be expressed as `P + N`, where `P` is a potent matrix and `N` is
a nilpotent matrix with `N ^ 2 = 0`. -/
theorem exists_potent_add_sqZero_of_jacobson_sq_eq_bot {R : Type*} [CommRing R] [Finite R]
    (hJ : Ring.jacobson R ^ 2 = ⊥) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ∃ P N : Matrix (Fin n) (Fin n) R, IsPotent P ∧ IsNilpotent N ∧ N ^ 2 = 0 ∧ A = P + N :=
  exists_potent_add_sqZero_matrix_of_jacobson_sq_eq_bot hJ A

end GeneralJacobsonMain

/-! ### Corollaries over $\mathbb{Z}_{p^2}$ -/

section ZModPrimeSqCorollaries

/-- For every prime `p`, the Jacobson radical of `ZMod (p ^ 2)` has square zero. -/
theorem jacobson_sq_zmod_prime_sq_eq_bot {p : ℕ} (hp : p.Prime) :
    Ring.jacobson (ZMod (p ^ 2)) ^ 2 = ⊥ := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have _ : IsArtinianRing (ZMod (p ^ 2)) := isArtinian_of_finite
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson (ZMod (p ^ 2))
  have hdvd_of_mem : ∀ x : ZMod (p ^ 2), x ∈ Ring.jacobson (ZMod (p ^ 2)) → p ∣ x.val := by
    intro x hx
    have hxk : x ^ k = 0 := Ideal.pow_eq_zero_of_mem hk le_rfl hx
    have hx_cast : ((x.val ^ k : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val, hxk]
    have hdiv_sq : p ^ 2 ∣ x.val ^ k := (ZMod.natCast_eq_zero_iff (x.val ^ k) (p ^ 2)).mp hx_cast
    have hdiv_p : p ∣ x.val ^ k := dvd_trans ⟨p, sq p⟩ hdiv_sq
    exact hp.dvd_of_dvd_pow hdiv_p
  rw [Submodule.pow_succ (Ring.jacobson _), Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨mx, hmx⟩ := hdvd_of_mem x hx
  obtain ⟨my, hmy⟩ := hdvd_of_mem y hy
  rw [Ideal.mem_bot, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hmx, hmy, ← Nat.cast_mul]
  have hcast : p ^ 2 ∣ (p * mx) * (p * my) := ⟨mx * my, by ring⟩
  exact (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hcast

/-- For every prime `p` and finite index type `ι`, every matrix in `Matrix ι ι (ZMod (p ^ 2))`
is potent plus square-zero. -/
theorem isPotentAddSquareZero_zmod_prime_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hp : p.Prime) (A : Matrix ι ι (ZMod (p ^ 2))) : IsPotentAddSquareZero A := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  exact isPotentAddSquareZero_matrix_of_jacobson_sq_eq_bot (jacobson_sq_zmod_prime_sq_eq_bot hp) A

/-- For every `n : ℕ` and prime `p`, every matrix in `Matrix (Fin n) (Fin n) (ZMod (p ^ 2))` can
be expressed as `P + N`, where `P` is a potent matrix and `N` is a matrix with `N ^ 2 = 0`. -/
theorem exists_potent_add_sqZero_zmod_prime_sq (n : ℕ) {p : ℕ} (hp : p.Prime)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    ∃ P N : Matrix (Fin n) (Fin n) (ZMod (p ^ 2)), IsPotent P ∧ N ^ 2 = 0 ∧ A = P + N := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨P, N, hP, _, hN2, hsum⟩ :=
    exists_potent_add_sqZero_of_jacobson_sq_eq_bot (jacobson_sq_zmod_prime_sq_eq_bot hp) A
  exact ⟨P, N, hP, hN2, hsum⟩

/-- Settlement of the `m = 2` case of `PotentNilpotentBoundConjecture`: for every `n : ℕ` and
prime `p`, every matrix `A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))` is potent plus nilpotent of
order at most `2`. -/
theorem potentNilpotentBoundConjecture_two {n p : ℕ} (hp : p.Prime)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    IsPotentAddNilpotentOrderLE 2 A :=
  isPotentAddNilpotentOrderLE_two_iff.mpr (isPotentAddSquareZero_zmod_prime_sq hp A)

end ZModPrimeSqCorollaries

/-! ### Prime-power generalization over $\mathbb{Z}_{p^r}$ -/

section ZModPrimePowGeneralization

private lemma matrix_isTwoSided {R : Type*} (ι : Type*) [CommRing R] [Fintype ι]
    [DecidableEq ι] (I : Ideal R) : (I.matrix ι).IsTwoSided where
  mul_mem_of_left {M} B hM i j := by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun k _ ↦ I.mul_mem_right _ (hM i k)

private lemma matrix_ideal_mul_le {R : Type*} (ι : Type*) [CommRing R] [Fintype ι]
    [DecidableEq ι] (I J : Ideal R) : I.matrix ι * J.matrix ι ≤ (I * J).matrix ι := by
  rw [Ideal.mul_le]
  intro A hA B hB i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_mul (hA i k) (hB k j)

private lemma matrix_ideal_pow_le {R : Type*} (ι : Type*) [CommRing R] [Fintype ι]
    [DecidableEq ι] (I : Ideal R) : ∀ k : ℕ, I.matrix ι ^ k ≤ (I ^ k).matrix ι
  | 0 => by rw [Submodule.pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.matrix_top]
  | k + 1 => by
    rw [Submodule.pow_succ, Submodule.pow_succ]
    exact (Ideal.mul_mono_left (matrix_ideal_pow_le ι I k)).trans
      (matrix_ideal_mul_le ι (I ^ k) I)

private lemma exists_potent_add_sqZero_zmod_of_eq (n : ℕ) {p m : ℕ} (hp : p.Prime)
    (hm : m = p) (A : Matrix (Fin n) (Fin n) (ZMod m)) :
    ∃ P N : Matrix (Fin n) (Fin n) (ZMod m), IsPotent P ∧ N ^ 2 = 0 ∧ A = P + N := by
  have _ : Fact m.Prime := ⟨hm ▸ hp⟩
  obtain ⟨P, N, hP, hN, hsum⟩ := isPotentAddSquareZero_matrix_fin_of_finite_field A
  exact ⟨P, N, hP, hN.eq, hsum⟩

/-- For all natural numbers `n, r` and primes `p`, every matrix `A` in
`Matrix (Fin n) (Fin n) (ZMod (p ^ r))` decomposes as `P + N`, where `P` is potent and `N ^ 2`
has entries in the ideal generated by `p ^ 2`. -/
theorem exists_potent_add_sq_mem_span_prime_sq (n r : ℕ) {p : ℕ} (hp : p.Prime)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ r))) :
    ∃ P N : Matrix (Fin n) (Fin n) (ZMod (p ^ r)),
      IsPotent P ∧
        N ^ 2 ∈ (Ideal.span ({((p : ZMod (p ^ r)) ^ 2)} : Set (ZMod (p ^ r)))).matrix (Fin n) ∧
        A = P + N := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have _ : Subsingleton (ZMod (p ^ 0)) := by
      rw [pow_zero]
      infer_instance
    refine ⟨0, 0, isPotent_zero, ?_, Subsingleton.elim A (0 + 0)⟩
    rw [zero_pow (by decide)]
    exact Ideal.zero_mem _
  · rcases eq_or_ne r 1 with rfl | hr1
    · obtain ⟨P, N, hP, hN, hsum⟩ := exists_potent_add_sqZero_zmod_of_eq n hp (pow_one p) A
      exact ⟨P, N, hP, hN ▸ Ideal.zero_mem _, hsum⟩
    · have hr2 : 2 ≤ r := by omega
      have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
      let I₀ : Ideal (ZMod (p ^ r)) := Ideal.span ({((p : ZMod (p ^ r)) ^ 2)} : Set (ZMod (p ^ r)))
      let I : Ideal (Matrix (Fin n) (Fin n) (ZMod (p ^ r))) := I₀.matrix (Fin n)
      have _ : I.IsTwoSided := matrix_isTwoSided (Fin n) I₀
      have hI_nil : IsNilpotent I := by
        refine ⟨r, ?_⟩
        have hI₀_pow : I₀ ^ r = ⊥ := by
          rw [Ideal.span_singleton_pow, eq_bot_iff, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot]
          have hdvd_pow : p ^ r ∣ p ^ (2 * r) := pow_dvd_pow p (by omega)
          have hpow_eq : (((p : ZMod (p ^ r)) ^ 2) ^ r) = ((p ^ (2 * r) : ℕ) : ZMod (p ^ r)) := by
            rw [← pow_mul]
            norm_cast
          rw [hpow_eq]
          exact (ZMod.natCast_eq_zero_iff (p ^ (2 * r)) (p ^ r)).mpr hdvd_pow
        have hle := matrix_ideal_pow_le (Fin n) I₀ r
        rw [hI₀_pow, Ideal.matrix_bot] at hle
        exact le_bot_iff.mp hle
      have hdvd : p ^ 2 ∣ p ^ r := pow_dvd_pow p hr2
      let φ : ZMod (p ^ r) →+* ZMod (p ^ 2) := ZMod.castHom hdvd (ZMod (p ^ 2))
      let Φ : Matrix (Fin n) (Fin n) (ZMod (p ^ r)) →+*
          Matrix (Fin n) (Fin n) (ZMod (p ^ 2)) :=
        φ.mapMatrix
      have hΦ_surj : Function.Surjective Φ := by
        intro B
        choose a ha using fun i j ↦ ZMod.castHom_surjective hdvd (B i j)
        refine ⟨Matrix.of a, ?_⟩
        ext i j
        exact ha i j
      have hΦ_ker : RingHom.ker Φ = I := by
        ext M
        rw [RingHom.mem_ker, Ideal.mem_matrix]
        constructor
        · intro hM i j
          have hij : φ (M i j) = 0 := congrFun (congrFun hM i) j
          have hcast : ((M i j).val : ZMod (p ^ 2)) = 0 := by
            have hval := ZMod.natCast_zmod_val (M i j)
            rw [← hval, map_natCast] at hij
            exact hij
          obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff (M i j).val (p ^ 2)).mp hcast
          rw [Ideal.mem_span_singleton]
          refine ⟨(m : ZMod (p ^ r)), ?_⟩
          rw [← ZMod.natCast_zmod_val (M i j), hm]
          norm_cast
        · intro hM
          ext i j
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hM i j)
          change φ (M i j) = 0
          rw [hc, map_mul, map_pow, map_natCast]
          have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
            norm_cast
            exact ZMod.natCast_self (p ^ 2)
          rw [hp2, zero_mul]
      let eqv : (Matrix (Fin n) (Fin n) (ZMod (p ^ r))) ⧸ I ≃+*
          Matrix (Fin n) (Fin n) (ZMod (p ^ 2)) :=
        (Ideal.quotEquivOfEq hΦ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hΦ_surj)
      obtain ⟨Pbar, Nbar, hPbar, hNbar, hsum_bar⟩ :=
        exists_potent_add_sqZero_zmod_prime_sq n hp (Φ A)
      obtain ⟨A₀, hA₀⟩ := Ideal.Quotient.mk_surjective (eqv.symm Pbar)
      have hP_quot : IsPotent (Ideal.Quotient.mk I A₀) := by
        rw [hA₀]
        exact (ringEquiv_isPotent_iff eqv.symm).mpr hPbar
      obtain ⟨P, hmkP, hP⟩ := exists_isPotent_mk_eq_of_isNilpotent I hI_nil hP_quot
      have hΦP : Φ P = Pbar := by
        have heqvP : eqv (Ideal.Quotient.mk I P) = Φ P := rfl
        rw [← heqvP, ← hmkP, hA₀, eqv.apply_symm_apply]
      let N : Matrix (Fin n) (Fin n) (ZMod (p ^ r)) := A - P
      have hΦN : Φ N = Nbar := by
        change Φ (A - P) = Nbar
        rw [map_sub, hΦP, hsum_bar, add_sub_cancel_left]
      have hN_sq_mem : N ^ 2 ∈ I := by
        rw [← hΦ_ker, RingHom.mem_ker, map_pow, hΦN, hNbar]
      exact ⟨P, N, hP, hN_sq_mem, (add_sub_cancel P A).symm⟩

/-- For `r = 2`, the ideal of matrices over `ZMod (p ^ 2)` with entries in
`Ideal.span {(p : ZMod (p ^ 2)) ^ 2}` is `⊥`, so membership of `N ^ 2` reduces to `N ^ 2 = 0`. -/
theorem span_prime_sq_matrix_zmod_prime_sq_eq_bot (n p : ℕ) :
    (Ideal.span ({((p : ZMod (p ^ 2)) ^ 2)} : Set (ZMod (p ^ 2)))).matrix (Fin n) = ⊥ := by
  have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    norm_cast
    exact ZMod.natCast_self (p ^ 2)
  rw [hp2, Ideal.span_singleton_zero, Ideal.matrix_bot]

end ZModPrimePowGeneralization

/-! ### Non-vacuity witness over a non-local, non-field finite commutative ring -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for `exists_potent_add_sqZero_of_jacobson_sq_eq_bot` over the
non-local, non-field finite commutative ring `ZMod 4 × ZMod 3` and `n = 2`: `ZMod 4 × ZMod 3` is
not local, has nonzero Jacobson radical with square zero, and a concrete non-diagonal `2 × 2`
matrix decomposes as `P + N` with `P` potent, `N` nilpotent, and `N ^ 2 = 0`. -/
theorem witness_exists_potent_add_sqZero_of_jacobson_sq_eq_bot :
    ¬ IsLocalRing (ZMod 4 × ZMod 3) ∧
      Ring.jacobson (ZMod 4 × ZMod 3) ≠ ⊥ ∧
      Ring.jacobson (ZMod 4 × ZMod 3) ^ 2 = ⊥ ∧
      let A : Matrix (Fin 2) (Fin 2) (ZMod 4 × ZMod 3) :=
        Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => (2, 1)
          | 0, 1 => (1, 1)
          | 1, 0 => (0, 0)
          | _, _ => (2, 0)
      ∃ P N : Matrix (Fin 2) (Fin 2) (ZMod 4 × ZMod 3),
        IsPotent P ∧ IsNilpotent N ∧ N ^ 2 = 0 ∧ A = P + N := by
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  let _ : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  have hnot_local : ¬ IsLocalRing (ZMod 4 × ZMod 3) := by
    intro hloc
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self ((1, 0) : ZMod 4 × ZMod 3) with h1 | h2
    · exact not_isUnit_zero (h1.map (RingHom.snd (ZMod 4) (ZMod 3)))
    · have h0 : (RingHom.fst (ZMod 4) (ZMod 3)) (1 - ((1, 0) : ZMod 4 × ZMod 3)) = 0 := by
        decide
      exact not_isUnit_zero (h0 ▸ h2.map (RingHom.fst (ZMod 4) (ZMod 3)))
  have hmem_J : ((2, 0) : ZMod 4 × ZMod 3) ∈ Ring.jacobson (ZMod 4 × ZMod 3) := by
    refine Ring.mem_jacobson_iff.mpr fun y ↦ IsNilpotent.isUnit_add_one ⟨2, ?_⟩
    have h20 : ((2, 0) : ZMod 4 × ZMod 3) ^ 2 = 0 := by decide
    rw [mul_pow, h20, zero_mul]
  have hJ_ne : Ring.jacobson (ZMod 4 × ZMod 3) ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hmem_J
    exact absurd hmem_J (by decide)
  have hJ_sq : Ring.jacobson (ZMod 4 × ZMod 3) ^ 2 = ⊥ := by
    have hmem_zero :
        ∀ x ∈ Ring.jacobson (ZMod 4 × ZMod 3), (x.1 = 0 ∨ x.1 = 2) ∧ x.2 = 0 := by
      rintro ⟨a, b⟩ hx
      rw [Ring.mem_jacobson_iff] at hx
      have h13 : IsUnit (a * 3 + 1) := (hx (3, 0)).map (RingHom.fst (ZMod 4) (ZMod 3))
      have h11 : IsUnit (a * 1 + 1) := (hx (1, 0)).map (RingHom.fst (ZMod 4) (ZMod 3))
      have h22 : IsUnit (b * 2 + 1) := (hx (0, 2)).map (RingHom.snd (ZMod 4) (ZMod 3))
      have h21 : IsUnit (b * 1 + 1) := (hx (0, 1)).map (RingHom.snd (ZMod 4) (ZMod 3))
      constructor
      · fin_cases a
        · exact Or.inl rfl
        · have hz : (1 : ZMod 4) * 3 + 1 = 0 := by decide
          exact absurd (hz ▸ h13) not_isUnit_zero
        · exact Or.inr rfl
        · have hz : (3 : ZMod 4) * 1 + 1 = 0 := by decide
          exact absurd (hz ▸ h11) not_isUnit_zero
      · fin_cases b
        · rfl
        · have hz : (1 : ZMod 3) * 2 + 1 = 0 := by decide
          exact absurd (hz ▸ h22) not_isUnit_zero
        · have hz : (2 : ZMod 3) * 1 + 1 = 0 := by decide
          exact absurd (hz ▸ h21) not_isUnit_zero
    rw [Submodule.pow_succ, Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rcases hmem_zero x hx with ⟨hx1 | hx1, hx2⟩ <;>
      rcases hmem_zero y hy with ⟨hy1 | hy1, hy2⟩ <;>
      · rw [Ideal.mem_bot]
        ext
        · change (x * y).1 = 0
          rw [Prod.fst_mul, hx1, hy1]
          decide
        · change (x * y).2 = 0
          rw [Prod.snd_mul, hx2, hy2, mul_zero]
  refine ⟨hnot_local, hJ_ne, hJ_sq, ?_⟩
  intro A
  exact exists_potent_add_sqZero_of_jacobson_sq_eq_bot hJ_sq A

end NonVacuityWitnesses

end Papers.arxiv_2102_10460
