module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Genki Shibukawa, "An explicit formula of powers of the 2x2 quantum matrices and its applications",
arXiv:2112.15464 (v1), https://arxiv.org/abs/2112.15464. Original paper copyright (c) 2021 Genki
Shibukawa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2112_15464.Powers

/-!
# Applications: Vokos–Zumino–Wess Power Relations and $q^n$-Quantum Matrix Closure

Formalizes Section 1 (Theorem 1.4) and Section 3 (equations `(3.1)`–`(3.3)` and Corollary 3.1) of
Genki Shibukawa, *An explicit formula of powers of the $2\times 2$ quantum matrices and its
applications* (`arXiv:2112.15464v1`), over an arbitrary commutative ring `R`, a
not-necessarily-commutative `R`-algebra `A`, and an arbitrary unit `q : Rˣ` without assuming `q`
admits a square root in `R`:

1. **Matrix cofactor power identities**: commuting powers of $\delta I_2$, $M^n$, and
   $\hat{M}^m$, together with the piecewise cofactor cancellation law
   $\hat{M}^m M^n = M^n \hat{M}^m = \delta^m M^{n-m}$ ($m < n$) or $\delta^n \hat{M}^{m-n}$
   ($m \ge n$).
2. **Vokos–Zumino–Wess noncommutative power relations**: all five mixed-degree entrywise relations
   between the entries of $M^m$ and $M^n$ for arbitrary $m, n \in \mathbb{N}$, deriving the fifth
   off-diagonal relation $b_n c_m = q^{n-m} c_n b_m$ square-root-freely via `QuantumSqrtExt`.
3. **Closure of quantum matrices under powers**: setting $m = n$ proves that $M^n$ is a $2 \times 2$
   $q^n$-quantum matrix with $\det_{q^n}(M^n) = (\det_q M)^n$, instantiated on Manin's coordinate
   algebra `QuantumMatrixTwo R q` and quantum special linear group `QuantumSL2 R q` together with a
   concrete noncommutativity witness at $n = 2$.

## Main declarations

* `Matrix.IsQuantumMatrix.quantumAdjoint_pow_mul_pow`,
  `Matrix.IsQuantumMatrix.pow_mul_quantumAdjoint_pow_eq`,
  `Matrix.IsQuantumMatrix.pow_mul_quantumAdjoint_pow`: matrix cofactor power identities.
* `Matrix.IsQuantumMatrix.vzw_rel1_left`, `Matrix.IsQuantumMatrix.vzw_rel1_right`,
  `Matrix.IsQuantumMatrix.vzw_rel1_eq`, `Matrix.IsQuantumMatrix.vzw_rel2_left`,
  `Matrix.IsQuantumMatrix.vzw_rel2_right`, `Matrix.IsQuantumMatrix.vzw_rel2_eq`,
  `Matrix.IsQuantumMatrix.vzw_rel3_left`, `Matrix.IsQuantumMatrix.vzw_rel3_right`,
  `Matrix.IsQuantumMatrix.vzw_rel3_eq`, `Matrix.IsQuantumMatrix.vzw_rel4_left`,
  `Matrix.IsQuantumMatrix.vzw_rel4_right`, `Matrix.IsQuantumMatrix.vzw_rel4_eq`,
  `Matrix.IsQuantumMatrix.vzw_rel5`, `Matrix.IsQuantumMatrix.vzw_rel5_sub_eq_zero`:
  Vokos–Zumino–Wess noncommutative relations for entries of $M^m$ and $M^n$.
* `QuantumTorus.vzw_rel3_two_one_ne_neg_sub_exp`: counterexample refuting the $q^{n-m}$ exponent
  typo in the $m \ge n$ branch of `(1.18)`.
* `Matrix.IsQuantumMatrix.pow`, `Matrix.IsQuantumMatrix.quantumDet_pow`,
  `Matrix.IsQuantumMatrix.pow_11_mul_00_sub`: $q^n$-quantum matrix structure and quantum determinant
  multiplicativity for $M^n$.
* `QuantumMatrixTwo.isQuantumMatrix_genMatrix_pow`,
  `QuantumMatrixTwo.quantumDet_genMatrix_pow`,
  `QuantumMatrixTwo.genMatrix_sq_00_mul_01_ne_01_mul_00`,
  `QuantumSL2.isQuantumMatrix_genMatrix_pow`, `QuantumSL2.quantumDet_genMatrix_pow`: canonical
  instantiations on $M_q(2; R)$ and $\mathrm{SL}_q(2; R)$ and noncommutativity witness for $M^2$.

## Source correspondence

* Section 3, `\label{eq:VZW1}`, `\label{eq:VZW2}`, `\label{eq:VZW3}` (`main.tex` lines 455–513):
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_mul_pow`,
  `Matrix.IsQuantumMatrix.pow_mul_quantumAdjoint_pow_eq`,
  `Matrix.IsQuantumMatrix.pow_mul_quantumAdjoint_pow`.
* Section 1 & Section 3, Theorem 1.4, `\label{thm:VZW}` (`main.tex` lines 295–340, 454–533):
  * `\label{eq:quantum rel1}` (lines 299–307): `Matrix.IsQuantumMatrix.vzw_rel1_left`,
    `Matrix.IsQuantumMatrix.vzw_rel1_right`, `Matrix.IsQuantumMatrix.vzw_rel1_eq`.
  * `\label{eq:quantum rel2}` (lines 308–316): `Matrix.IsQuantumMatrix.vzw_rel2_left`,
    `Matrix.IsQuantumMatrix.vzw_rel2_right`, `Matrix.IsQuantumMatrix.vzw_rel2_eq`.
  * `\label{eq:quantum rel3}` (lines 317–325 & line 509): `Matrix.IsQuantumMatrix.vzw_rel3_left`,
    `Matrix.IsQuantumMatrix.vzw_rel3_right`, `Matrix.IsQuantumMatrix.vzw_rel3_eq`,
    `QuantumTorus.vzw_rel3_two_one_ne_neg_sub_exp`.
  * `\label{eq:quantum rel4}` (lines 326–334): `Matrix.IsQuantumMatrix.vzw_rel4_left`,
    `Matrix.IsQuantumMatrix.vzw_rel4_right`, `Matrix.IsQuantumMatrix.vzw_rel4_eq`.
  * `\label{eq:quantum rel5}` (lines 335–339, 517–532): `Matrix.IsQuantumMatrix.vzw_rel5`,
    `Matrix.IsQuantumMatrix.vzw_rel5_sub_eq_zero`.
* Section 3, Corollary 3.1, `\label{thm:cor q-rel}` (`main.tex` lines 537–584):
  `Matrix.IsQuantumMatrix.pow`, `Matrix.IsQuantumMatrix.quantumDet_pow`,
  `Matrix.IsQuantumMatrix.pow_11_mul_00_sub`, `QuantumMatrixTwo.isQuantumMatrix_genMatrix_pow`,
  `QuantumMatrixTwo.quantumDet_genMatrix_pow`,
  `QuantumMatrixTwo.genMatrix_sq_00_mul_01_ne_01_mul_00`,
  `QuantumSL2.isQuantumMatrix_genMatrix_pow`, `QuantumSL2.quantumDet_genMatrix_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2112_15464

open _root_.Papers.arxiv_2112_15464.Polynomial.Chebyshev

namespace Matrix

/-! ### 1. Matrix cofactor power identities -/

section CofactorPowerIdentities

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma scalar_eq_smul_one (z : A) :
    Matrix.scalar (Fin 2) z = z • (1 : Matrix (Fin 2) (Fin 2) A) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma scalar_pow_mul (z : A) (k : ℕ) (N : Matrix (Fin 2) (Fin 2) A) :
    Matrix.scalar (Fin 2) z ^ k * N = z ^ k • N := by
  rw [← map_pow, scalar_eq_smul_one, smul_mul_assoc, one_mul]

namespace IsQuantumMatrix

variable {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}

private lemma commute_scalar_quantumDet_quantumAdjoint (hM : IsQuantumMatrix q M) :
    Commute (Matrix.scalar (Fin 2) (quantumDet q M)) (Matrix.quantumAdjoint q M) := by
  have h := hM.quantumAdjoint.commute_scalar_quantumDet
  rwa [hM.quantumDet_quantumAdjoint] at h

private lemma commute_quantumAdjoint_self (hM : IsQuantumMatrix q M) :
    Commute (Matrix.quantumAdjoint q M) M := by
  rw [Commute, SemiconjBy, hM.quantumAdjoint_mul, hM.mul_quantumAdjoint]

private lemma quantumAdjoint_pow_mul_pow_self (hM : IsQuantumMatrix q M) (k : ℕ) :
    Matrix.quantumAdjoint q M ^ k * M ^ k = Matrix.scalar (Fin 2) (quantumDet q M) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc Matrix.quantumAdjoint q M ^ (k + 1) * M ^ (k + 1)
        = Matrix.quantumAdjoint q M ^ k * (Matrix.quantumAdjoint q M * M) * M ^ k := by
          rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = Matrix.quantumAdjoint q M ^ k *
            (Matrix.scalar (Fin 2) (quantumDet q M) * M ^ k) := by
          rw [hM.quantumAdjoint_mul_eq_scalar, mul_assoc]
      _ = Matrix.scalar (Fin 2) (quantumDet q M) ^ (k + 1) := by
          rw [← mul_assoc, (hM.commute_scalar_quantumDet_quantumAdjoint.pow_right k).symm.eq,
            mul_assoc, ih, ← pow_succ']

/-- Left piecewise cofactor power product formula: for every $q$-quantum matrix `M` and all
$m, n \in \mathbb{N}$, $\hat{M}^m M^n = \delta^m M^{n-m}$ if $m < n$ and $\delta^n \hat{M}^{m-n}$
if $m \ge n$. -/
theorem quantumAdjoint_pow_mul_pow (hM : IsQuantumMatrix q M) (m n : ℕ) :
    Matrix.quantumAdjoint q M ^ m * M ^ n =
      if m < n then quantumDet q M ^ m • M ^ (n - m)
      else quantumDet q M ^ n • Matrix.quantumAdjoint q M ^ (m - n) := by
  split_ifs with hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, hM.quantumAdjoint_pow_mul_pow_self m,
      scalar_pow_mul]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [Nat.add_sub_cancel_left, add_comm n k, pow_add, mul_assoc,
      hM.quantumAdjoint_pow_mul_pow_self n,
      ((hM.commute_scalar_quantumDet_quantumAdjoint.pow_left n).pow_right k).symm.eq,
      scalar_pow_mul]

/-- Every power $M^n$ commutes with every power $\hat{M}^m$ of its quantum adjoint. -/
theorem pow_mul_quantumAdjoint_pow_eq (hM : IsQuantumMatrix q M) (m n : ℕ) :
    M ^ n * Matrix.quantumAdjoint q M ^ m = Matrix.quantumAdjoint q M ^ m * M ^ n :=
  ((hM.commute_quantumAdjoint_self.symm.pow_left n).pow_right m).eq

/-- Right piecewise cofactor power product formula: for every $q$-quantum matrix `M` and all
$m, n \in \mathbb{N}$, $M^n \hat{M}^m = \delta^m M^{n-m}$ if $m < n$ and $\delta^n \hat{M}^{m-n}$
if $m \ge n$. -/
theorem pow_mul_quantumAdjoint_pow (hM : IsQuantumMatrix q M) (m n : ℕ) :
    M ^ n * Matrix.quantumAdjoint q M ^ m =
      if m < n then quantumDet q M ^ m • M ^ (n - m)
      else quantumDet q M ^ n • Matrix.quantumAdjoint q M ^ (m - n) := by
  rw [hM.pow_mul_quantumAdjoint_pow_eq, hM.quantumAdjoint_pow_mul_pow]

/-! ### 2. Vokos–Zumino–Wess noncommutative power relations -/

/-- First Vokos–Zumino–Wess relation (left form) for the $(0, 0)$ entry of $\hat{M}^m M^n$. -/
theorem vzw_rel1_left (hM : IsQuantumMatrix q M) (m n : ℕ) :
    (M ^ m) 1 1 * (M ^ n) 0 0 - ((q ^ (-(m : ℤ)) : Rˣ) : R) • ((M ^ m) 0 1 * (M ^ n) 1 0) =
      if m < n then quantumDet q M ^ m * (M ^ (n - m)) 0 0
      else quantumDet q M ^ n * (M ^ (m - n)) 1 1 := by
  have h := congrArg (fun N ↦ N 0 0) (hM.quantumAdjoint_pow_mul_pow m n)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hM.quantumAdjoint_pow_apply_00 m,
    hM.quantumAdjoint_pow_apply_01 m, neg_mul, smul_mul_assoc, ← sub_eq_add_neg] at h
  refine h.trans ?_
  split_ifs
  · rfl
  · rw [Matrix.smul_apply, smul_eq_mul, hM.quantumAdjoint_pow_apply_00 (m - n)]

/-- First Vokos–Zumino–Wess relation (right form) for the $(0, 0)$ entry of $M^n \hat{M}^m$. -/
theorem vzw_rel1_right (hM : IsQuantumMatrix q M) (m n : ℕ) :
    (M ^ n) 0 0 * (M ^ m) 1 1 - ((q ^ (m : ℤ) : Rˣ) : R) • ((M ^ n) 0 1 * (M ^ m) 1 0) =
      if m < n then quantumDet q M ^ m * (M ^ (n - m)) 0 0
      else quantumDet q M ^ n * (M ^ (m - n)) 1 1 := by
  have h := congrArg (fun N ↦ N 0 0) (hM.pow_mul_quantumAdjoint_pow m n)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hM.quantumAdjoint_pow_apply_00 m,
    hM.quantumAdjoint_pow_apply_10 m, mul_neg, mul_smul_comm, ← sub_eq_add_neg] at h
  refine h.trans ?_
  split_ifs
  · rfl
  · rw [Matrix.smul_apply, smul_eq_mul, hM.quantumAdjoint_pow_apply_00 (m - n)]

/-- Equality between the left and right forms of the first Vokos–Zumino–Wess relation:
$d_m a_n - q^{-m} b_m c_n = a_n d_m - q^m b_n c_m$. -/
theorem vzw_rel1_eq (hM : IsQuantumMatrix q M) (m n : ℕ) :
    (M ^ m) 1 1 * (M ^ n) 0 0 - ((q ^ (-(m : ℤ)) : Rˣ) : R) • ((M ^ m) 0 1 * (M ^ n) 1 0) =
      (M ^ n) 0 0 * (M ^ m) 1 1 - ((q ^ (m : ℤ) : Rˣ) : R) • ((M ^ n) 0 1 * (M ^ m) 1 0) :=
  (hM.vzw_rel1_left m n).trans (hM.vzw_rel1_right m n).symm

/-- Second Vokos–Zumino–Wess relation (left form) for the $(0, 1)$ entry of $\hat{M}^m M^n$. -/
theorem vzw_rel2_left (hM : IsQuantumMatrix q M) (m n : ℕ) :
    (M ^ m) 1 1 * (M ^ n) 0 1 - ((q ^ (-(m : ℤ)) : Rˣ) : R) • ((M ^ m) 0 1 * (M ^ n) 1 1) =
      if m < n then quantumDet q M ^ m * (M ^ (n - m)) 0 1
      else -(((q ^ ((n : ℤ) - (m : ℤ)) : Rˣ) : R) •
        (quantumDet q M ^ n * (M ^ (m - n)) 0 1)) := by
  have h := congrArg (fun N ↦ N 0 1) (hM.quantumAdjoint_pow_mul_pow m n)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hM.quantumAdjoint_pow_apply_00 m,
    hM.quantumAdjoint_pow_apply_01 m, neg_mul, smul_mul_assoc, ← sub_eq_add_neg] at h
  refine h.trans ?_
  split_ifs with hlt
  · rfl
  · have hexp : -(((m - n : ℕ) : ℤ)) = (n : ℤ) - (m : ℤ) := by omega
    rw [Matrix.smul_apply, smul_eq_mul, hM.quantumAdjoint_pow_apply_01 (m - n), hexp, mul_neg,
      mul_smul_comm]

/-- Second Vokos–Zumino–Wess relation (right form) for the $(0, 1)$ entry of $M^n \hat{M}^m$. -/
theorem vzw_rel2_right (hM : IsQuantumMatrix q M) (m n : ℕ) :
    -(((q ^ (-(m : ℤ)) : Rˣ) : R) • ((M ^ n) 0 0 * (M ^ m) 0 1)) + (M ^ n) 0 1 * (M ^ m) 0 0 =
      if m < n then quantumDet q M ^ m * (M ^ (n - m)) 0 1
      else -(((q ^ ((n : ℤ) - (m : ℤ)) : Rˣ) : R) •
        (quantumDet q M ^ n * (M ^ (m - n)) 0 1)) := by
  have h := congrArg (fun N ↦ N 0 1) (hM.pow_mul_quantumAdjoint_pow m n)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hM.quantumAdjoint_pow_apply_01 m,
    hM.quantumAdjoint_pow_apply_11 m, mul_neg, mul_smul_comm] at h
  refine h.trans ?_
  split_ifs with hlt
  · rfl
  · have hexp : -(((m - n : ℕ) : ℤ)) = (n : ℤ) - (m : ℤ) := by omega
    rw [Matrix.smul_apply, smul_eq_mul, hM.quantumAdjoint_pow_apply_01 (m - n), hexp, mul_neg,
      mul_smul_comm]

/-- Equality between the left and right forms of the second Vokos–Zumino–Wess relation:
$d_m b_n - q^{-m} b_m d_n = -q^{-m} a_n b_m + b_n a_m$. -/
theorem vzw_rel2_eq (hM : IsQuantumMatrix q M) (m n : ℕ) :
    (M ^ m) 1 1 * (M ^ n) 0 1 - ((q ^ (-(m : ℤ)) : Rˣ) : R) • ((M ^ m) 0 1 * (M ^ n) 1 1) =
      -(((q ^ (-(m : ℤ)) : Rˣ) : R) • ((M ^ n) 0 0 * (M ^ m) 0 1)) + (M ^ n) 0 1 * (M ^ m) 0 0 :=
  (hM.vzw_rel2_left m n).trans (hM.vzw_rel2_right m n).symm

/-- Third Vokos–Zumino–Wess relation (left form) for the $(1, 0)$ entry of $\hat{M}^m M^n$, with
exponent $q^{m-n}$ in the $m \ge n$ branch. -/
theorem vzw_rel3_left (hM : IsQuantumMatrix q M) (m n : ℕ) :
    -(((q ^ (m : ℤ) : Rˣ) : R) • ((M ^ m) 1 0 * (M ^ n) 0 0)) + (M ^ m) 0 0 * (M ^ n) 1 0 =
      if m < n then quantumDet q M ^ m * (M ^ (n - m)) 1 0
      else -(((q ^ ((m : ℤ) - (n : ℤ)) : Rˣ) : R) •
        (quantumDet q M ^ n * (M ^ (m - n)) 1 0)) := by
  have h := congrArg (fun N ↦ N 1 0) (hM.quantumAdjoint_pow_mul_pow m n)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hM.quantumAdjoint_pow_apply_10 m,
    hM.quantumAdjoint_pow_apply_11 m, neg_mul, smul_mul_assoc] at h
  refine h.trans ?_
  split_ifs with hlt
  · rfl
  · have hexp : ((m - n : ℕ) : ℤ) = (m : ℤ) - (n : ℤ) := by omega
    rw [Matrix.smul_apply, smul_eq_mul, hM.quantumAdjoint_pow_apply_10 (m - n), hexp, mul_neg,
      mul_smul_comm]

/-- Third Vokos–Zumino–Wess relation (right form) for the $(1, 0)$ entry of $M^n \hat{M}^m$, with
exponent $q^{m-n}$ in the $m \ge n$ branch. -/
theorem vzw_rel3_right (hM : IsQuantumMatrix q M) (m n : ℕ) :
    (M ^ n) 1 0 * (M ^ m) 1 1 - ((q ^ (m : ℤ) : Rˣ) : R) • ((M ^ n) 1 1 * (M ^ m) 1 0) =
      if m < n then quantumDet q M ^ m * (M ^ (n - m)) 1 0
      else -(((q ^ ((m : ℤ) - (n : ℤ)) : Rˣ) : R) •
        (quantumDet q M ^ n * (M ^ (m - n)) 1 0)) := by
  have h := congrArg (fun N ↦ N 1 0) (hM.pow_mul_quantumAdjoint_pow m n)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hM.quantumAdjoint_pow_apply_00 m,
    hM.quantumAdjoint_pow_apply_10 m, mul_neg, mul_smul_comm, ← sub_eq_add_neg] at h
  refine h.trans ?_
  split_ifs with hlt
  · rfl
  · have hexp : ((m - n : ℕ) : ℤ) = (m : ℤ) - (n : ℤ) := by omega
    rw [Matrix.smul_apply, smul_eq_mul, hM.quantumAdjoint_pow_apply_10 (m - n), hexp, mul_neg,
      mul_smul_comm]

/-- Equality between the left and right forms of the third Vokos–Zumino–Wess relation:
$-q^m c_m a_n + a_m c_n = c_n d_m - q^m d_n c_m$. -/
theorem vzw_rel3_eq (hM : IsQuantumMatrix q M) (m n : ℕ) :
    -(((q ^ (m : ℤ) : Rˣ) : R) • ((M ^ m) 1 0 * (M ^ n) 0 0)) + (M ^ m) 0 0 * (M ^ n) 1 0 =
      (M ^ n) 1 0 * (M ^ m) 1 1 - ((q ^ (m : ℤ) : Rˣ) : R) • ((M ^ n) 1 1 * (M ^ m) 1 0) :=
  (hM.vzw_rel3_left m n).trans (hM.vzw_rel3_right m n).symm

/-- Fourth Vokos–Zumino–Wess relation (left form) for the $(1, 1)$ entry of $\hat{M}^m M^n$. -/
theorem vzw_rel4_left (hM : IsQuantumMatrix q M) (m n : ℕ) :
    -(((q ^ (m : ℤ) : Rˣ) : R) • ((M ^ m) 1 0 * (M ^ n) 0 1)) + (M ^ m) 0 0 * (M ^ n) 1 1 =
      if m < n then quantumDet q M ^ m * (M ^ (n - m)) 1 1
      else quantumDet q M ^ n * (M ^ (m - n)) 0 0 := by
  have h := congrArg (fun N ↦ N 1 1) (hM.quantumAdjoint_pow_mul_pow m n)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hM.quantumAdjoint_pow_apply_10 m,
    hM.quantumAdjoint_pow_apply_11 m, neg_mul, smul_mul_assoc] at h
  refine h.trans ?_
  split_ifs
  · rfl
  · rw [Matrix.smul_apply, smul_eq_mul, hM.quantumAdjoint_pow_apply_11 (m - n)]

/-- Fourth Vokos–Zumino–Wess relation (right form) for the $(1, 1)$ entry of $M^n \hat{M}^m$. -/
theorem vzw_rel4_right (hM : IsQuantumMatrix q M) (m n : ℕ) :
    -(((q ^ (-(m : ℤ)) : Rˣ) : R) • ((M ^ n) 1 0 * (M ^ m) 0 1)) + (M ^ n) 1 1 * (M ^ m) 0 0 =
      if m < n then quantumDet q M ^ m * (M ^ (n - m)) 1 1
      else quantumDet q M ^ n * (M ^ (m - n)) 0 0 := by
  have h := congrArg (fun N ↦ N 1 1) (hM.pow_mul_quantumAdjoint_pow m n)
  rw [Matrix.mul_apply, Fin.sum_univ_two, hM.quantumAdjoint_pow_apply_01 m,
    hM.quantumAdjoint_pow_apply_11 m, mul_neg, mul_smul_comm] at h
  refine h.trans ?_
  split_ifs
  · rfl
  · rw [Matrix.smul_apply, smul_eq_mul, hM.quantumAdjoint_pow_apply_11 (m - n)]

/-- Equality between the left and right forms of the fourth Vokos–Zumino–Wess relation:
$-q^m c_m b_n + a_m d_n = -q^{-m} c_n b_m + d_n a_m$. -/
theorem vzw_rel4_eq (hM : IsQuantumMatrix q M) (m n : ℕ) :
    -(((q ^ (m : ℤ) : Rˣ) : R) • ((M ^ m) 1 0 * (M ^ n) 0 1)) + (M ^ m) 0 0 * (M ^ n) 1 1 =
      -(((q ^ (-(m : ℤ)) : Rˣ) : R) • ((M ^ n) 1 0 * (M ^ m) 0 1)) +
        (M ^ n) 1 1 * (M ^ m) 0 0 :=
  (hM.vzw_rel4_left m n).trans (hM.vzw_rel4_right m n).symm

private lemma vzw_rel5_v_sq {v : Rˣ} (hM : IsQuantumMatrix (v ^ 2) M) (m n : ℕ) :
    (M ^ n) 0 1 * (M ^ m) 1 0 =
      (((v ^ 2) ^ ((n : ℤ) - (m : ℤ)) : Rˣ) : R) • ((M ^ n) 1 0 * (M ^ m) 0 1) := by
  have hprod :
      bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1) * M 0 1 *
          (M 1 0 *
            bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1)) =
        bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1) * M 1 0 *
          (M 0 1 *
            bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1)) := by
    calc _ = bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1) *
            ((M 0 1 * M 1 0) *
              bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1)) := by
          simp only [mul_assoc]
      _ = _ := by rw [hM.mul_01_10]; simp only [mul_assoc]
  rw [hM.pow_apply_01_eq_left n, hM.pow_apply_10_eq_right m, hM.pow_apply_10_eq_left n,
    hM.pow_apply_01_eq_right m, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, hprod,
    ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    ← zpow_natCast v 2, ← zpow_mul, ← zpow_add]
  have hexp : v ^ (((n : ℤ) - 1) + -((m : ℤ) - 1)) =
      v ^ (((2 : ℕ) : ℤ) * ((n : ℤ) - (m : ℤ)) + (-((n : ℤ) - 1) + ((m : ℤ) - 1))) := by
    congr 1; push_cast; ring
  rw [hexp]

private lemma map_pow_inlRingHom (q : Rˣ) (N : Matrix (Fin 2) (Fin 2) A) (k : ℕ) :
    (N.map (QuantumSqrtExt.inlRingHom q A)) ^ k = (N ^ k).map (QuantumSqrtExt.inlRingHom q A) := by
  induction k with
  | zero =>
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    apply Matrix.ext; intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Fifth Vokos–Zumino–Wess off-diagonal scaling relation: for every $q$-quantum matrix `M` and all
$m, n \in \mathbb{N}$, $(M^n)_{0,1} (M^m)_{1,0} = q^{n-m} (M^n)_{1,0} (M^m)_{0,1}$. -/
theorem vzw_rel5 (hM : IsQuantumMatrix q M) (m n : ℕ) :
    (M ^ n) 0 1 * (M ^ m) 1 0 =
      ((q ^ ((n : ℤ) - (m : ℤ)) : Rˣ) : R) • ((M ^ n) 1 0 * (M ^ m) 0 1) := by
  have hExt := hM.map_quantumSqrtExt.vzw_rel5_v_sq m n
  rw [map_pow_inlRingHom, map_pow_inlRingHom, QuantumSqrtExt.sqrtUnit_sq] at hExt
  simp only [Matrix.map_apply, ← map_mul (QuantumSqrtExt.inlRingHom q A),
    ← QuantumSqrtExt.inlRingHom_zpow_smul] at hExt
  exact QuantumSqrtExt.inlRingHom_injective hExt

/-- Subtraction form of the fifth Vokos–Zumino–Wess relation:
$(M^n)_{0,1} (M^m)_{1,0} - q^{n-m} (M^n)_{1,0} (M^m)_{0,1} = 0$. -/
theorem vzw_rel5_sub_eq_zero (hM : IsQuantumMatrix q M) (m n : ℕ) :
    (M ^ n) 0 1 * (M ^ m) 1 0 -
      ((q ^ ((n : ℤ) - (m : ℤ)) : Rˣ) : R) • ((M ^ n) 1 0 * (M ^ m) 0 1) = 0 :=
  sub_eq_zero.mpr (hM.vzw_rel5 m n)

/-! ### 3. $q^n$-quantum matrix structure and determinant of $M^n$ -/

/-- For every $q$-quantum matrix `M` and every $n \in \mathbb{N}$, $M^n$ is a $q^n$-quantum
matrix. -/
theorem pow (hM : IsQuantumMatrix q M) (n : ℕ) : IsQuantumMatrix (q ^ n) (M ^ n) := by
  rw [isQuantumMatrix_iff_mul_quantumAdjoint]
  have hbc : (M ^ n) 0 1 * (M ^ n) 1 0 = (M ^ n) 1 0 * (M ^ n) 0 1 := by
    simpa using hM.vzw_rel5 n n
  have hdet : quantumDet (q ^ n) (M ^ n) = quantumDet q M ^ n := by
    simpa [quantumDet_def, zpow_natCast] using hM.vzw_rel1_right n n
  refine ⟨hbc, ?_, ?_⟩
  · rw [← hM.quantumAdjoint_pow n, hM.pow_mul_quantumAdjoint_pow n n,
      ite_eq_right_iff.mpr (fun h ↦ (Nat.lt_irrefl n h).elim), Nat.sub_self, pow_zero, hdet]
  · rw [← hM.quantumAdjoint_pow n, hM.quantumAdjoint_pow_mul_pow n n,
      ite_eq_right_iff.mpr (fun h ↦ (Nat.lt_irrefl n h).elim), Nat.sub_self, pow_zero, hdet]

/-- The $q^n$-quantum determinant of $M^n$ equals $(\det_q M)^n$ for every $q$-quantum matrix `M`
and all $n \in \mathbb{N}$. -/
theorem quantumDet_pow (hM : IsQuantumMatrix q M) (n : ℕ) :
    quantumDet (q ^ n) (M ^ n) = quantumDet q M ^ n := by
  simpa [quantumDet_def, zpow_natCast] using hM.vzw_rel1_right n n

/-- Reordered diagonal determinant identity
$(M^n)_{1,1} (M^n)_{0,0} - q^{-n} (M^n)_{0,1} (M^n)_{1,0} = (\det_q M)^n$ for every $q$-quantum
matrix `M` and all $n \in \mathbb{N}$. -/
theorem pow_11_mul_00_sub (hM : IsQuantumMatrix q M) (n : ℕ) :
    (M ^ n) 1 1 * (M ^ n) 0 0 - (((q ^ n)⁻¹ : Rˣ) : R) • ((M ^ n) 0 1 * (M ^ n) 1 0) =
      quantumDet q M ^ n := by
  rw [← (hM.pow n).quantumDet_eq_d_mul_a_sub, hM.quantumDet_pow n]

end IsQuantumMatrix

end CofactorPowerIdentities

end Matrix

/-! ### 4. Canonical quantum-group instantiations and concrete counterexample -/

namespace QuantumMatrixTwo

open _root_.QuantumMatrixTwo

section GenMatrixPowers

variable {R : Type*} [CommRing R]

/-- Every power `QuantumMatrixTwo.genMatrix q ^ n` over Manin's coordinate algebra
`QuantumMatrixTwo R q` is a $q^n$-quantum matrix. -/
theorem isQuantumMatrix_genMatrix_pow (q : Rˣ) (n : ℕ) :
    Matrix.IsQuantumMatrix (q ^ n) (QuantumMatrixTwo.genMatrix (R := R) q ^ n) :=
  (isQuantumMatrix_genMatrix q).pow n

/-- The $q^n$-quantum determinant of `QuantumMatrixTwo.genMatrix q ^ n` equals `qDet q ^ n`. -/
@[simp, grind =]
theorem quantumDet_genMatrix_pow (q : Rˣ) (n : ℕ) :
    Matrix.quantumDet (q ^ n) (QuantumMatrixTwo.genMatrix (R := R) q ^ n) =
      QuantumMatrixTwo.qDet q ^ n := by
  rw [(isQuantumMatrix_genMatrix q).quantumDet_pow n, quantumDet_genMatrix]

end GenMatrixPowers

/-- Non-vacuity and genuine noncommutativity witness at $n = 2$ over `ℚ` ($q = 2$): the $(0, 0)$
and $(0, 1)$ entries of `QuantumMatrixTwo.genMatrix QuantumTorus.twoUnit ^ 2` do not commute. -/
theorem genMatrix_sq_00_mul_01_ne_01_mul_00 :
    (genMatrix QuantumTorus.twoUnit ^ 2) 0 0 * (genMatrix QuantumTorus.twoUnit ^ 2) 0 1 ≠
      (genMatrix QuantumTorus.twoUnit ^ 2) 0 1 * (genMatrix QuantumTorus.twoUnit ^ 2) 0 0 := by
  intro h
  have hquad : IsQuantumMatrixQuadruple QuantumTorus.twoUnit
      (QuantumTorus.basis (q := QuantumTorus.twoUnit) 0 1)
      (QuantumTorus.basis (q := QuantumTorus.twoUnit) 1 0) 0 0 := by
    refine ⟨?_, by simp, by simp, by simp, by simp, by simp⟩
    simp [QuantumTorus.basis_mul_basis]
  have h00 : (genMatrix QuantumTorus.twoUnit ^ 2) 0 0 =
      a QuantumTorus.twoUnit * a QuantumTorus.twoUnit +
        b QuantumTorus.twoUnit * c QuantumTorus.twoUnit := by
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (genMatrix QuantumTorus.twoUnit ^ 2) 0 1 =
      a QuantumTorus.twoUnit * b QuantumTorus.twoUnit +
        b QuantumTorus.twoUnit * d QuantumTorus.twoUnit := by
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hc := congrArg (fun x ↦ QuantumTorus.coeff 1 3 (lift _ _ _ _ hquad x)) h
  rw [h00, h01] at hc
  simp [QuantumTorus.basis_mul_basis] at hc
  norm_num at hc

end QuantumMatrixTwo

namespace QuantumSL2

variable {R : Type*} [CommRing R]

/-- Every power `QuantumSL2.genMatrix q ^ n` over `QuantumSL2 R q` is a $q^n$-quantum matrix. -/
theorem isQuantumMatrix_genMatrix_pow (q : Rˣ) (n : ℕ) :
    Matrix.IsQuantumMatrix (q ^ n) (QuantumSL2.genMatrix (R := R) q ^ n) :=
  (isQuantumMatrix_genMatrix q).pow n

/-- Every power `QuantumSL2.genMatrix q ^ n` over `QuantumSL2 R q` has $q^n$-quantum determinant
`1`. -/
@[simp, grind =]
theorem quantumDet_genMatrix_pow (q : Rˣ) (n : ℕ) :
    Matrix.quantumDet (q ^ n) (QuantumSL2.genMatrix (R := R) q ^ n) = 1 := by
  rw [(isQuantumMatrix_genMatrix q).quantumDet_pow n, quantumDet_genMatrix, one_pow]

end QuantumSL2

namespace QuantumTorus

open _root_.QuantumTorus

/-- At strictly positive integers $m = 2, n = 1$ ($m \ge n$) on
`QuantumTorus.witnessQuantumMatrix` ($q = 4$ over $\mathbb{Q}$),
$-q^2 c_2 a_1 + a_2 c_1 \ne -q^{1-2} \delta^1 c_{2-1}$. -/
theorem vzw_rel3_two_one_ne_neg_sub_exp :
    -((((twoUnit ^ 2 : ℚˣ) ^ (2 : ℤ) : ℚˣ) : ℚ) •
        ((witnessQuantumMatrix ^ 2) 1 0 * (witnessQuantumMatrix ^ 1) 0 0)) +
      (witnessQuantumMatrix ^ 2) 0 0 * (witnessQuantumMatrix ^ 1) 1 0 ≠
      -((((twoUnit ^ 2 : ℚˣ) ^ ((1 : ℤ) - (2 : ℤ)) : ℚˣ) : ℚ) •
        (Matrix.quantumDet (twoUnit ^ 2) witnessQuantumMatrix ^ 1 *
          (witnessQuantumMatrix ^ (2 - 1)) 1 0)) := by
  intro h
  have hlhs := isQuantumMatrix_witnessQuantumMatrix.vzw_rel3_left 2 1
  dsimp only [Nat.cast_ofNat, Nat.cast_one] at hlhs
  have heq := hlhs.symm.trans h
  rw [ite_eq_right_iff.mpr (fun hlt ↦ (by decide : ¬ 2 < 1) hlt |>.elim)] at heq
  have hc := congrArg (coeff 1 0) heq
  have hp2 : (((twoUnit ^ 2 : ℚˣ) ^ ((1 : ℤ) - 2) : ℚˣ) : ℚ) = 4⁻¹ := by
    rw [show (1 : ℤ) - 2 = -1 by decide, zpow_neg_one, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, val_twoUnit]
    norm_num
  simp only [quantumDet_witnessQuantumMatrix, pow_one, show 2 - 1 = 1 by decide, one_mul,
    witnessQuantumMatrix_10, hp2, map_neg, map_smul, coeff_basis, and_self, ↓reduceIte,
    smul_eq_mul, mul_one] at hc
  norm_num at hc

end QuantumTorus

end Papers.arxiv_2112_15464

end
