module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Open Banded Determinants, Exclusion Matrices, and the Jacobi Trace Identity

This module establishes the determinantal, characteristic-polynomial, and Jacobi trace identities
for open `g`-exclusion transfer matrices in `arXiv:2110.09394v3` (`OuvryPolychronakos.tex`),
together with combinatorial lemmas used in the bijective proof:

* `det_openBandedSecularMatrix`, `openBandedMatrixN_charpolyRev`: exact expansion of
  `det(I_N - z H_N^{open})` and `charpolyRev (openBandedMatrixN g f gfn N)` in terms of `kreftZ`,
  proved via the upper-Hessenberg column recurrence (`UpperHessenberg`) on the transpose.
* `det_one_sub_smul_openExclusionMatrix`, `openExclusionMatrix_charpolyRev`,
  `coeff_openExclusionMatrix_charpolyRev`: specialization to `openExclusionMatrix g s m`.
* `logOf_charpolyRev`: Jacobi identity `log det(I - X M) = -∑_{r ≥ 1} (Tr M^r / r) X^r` for any
  square matrix `M` over a commutative `ℚ`-algebra.
* `logOf_openExclusionMatrix_charpolyRev`, `trace_openExclusionMatrix_pow`,
  `trace_openExclusionMatrix_pow_eq_zero_of_not_dvd`: equating Newton/logarithmic-derivative
  recurrences yields `Tr((openExclusionMatrix g s q) ^ (g * n)) = g * n * b(n)` and vanishing
  traces for exponents not divisible by `g`.
* `card_weakCompositions`, `clusterCoeffC_insertGaps_cons`, `trace_pow_eq_sum_closed`,
  `cyclic_shift_double_count`: weak-composition cardinality, `clusterCoeffC` telescoping,
  cyclic matrix-power trace expansion, and cyclic-shift double counting.
-/

public section

namespace Papers.arxiv_2110_09394

open Finset

/-! ### Map naturality and Kreft partition function lemmas -/

/-- Ring-homomorphism naturality of `openBandedMatrixN` under `Matrix.map`. -/
@[simp, grind =]
theorem openBandedMatrixN_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (g : ℕ) (f gfn : ℕ → R) (N : ℕ) :
    (openBandedMatrixN g f gfn N).map φ =
      openBandedMatrixN g (fun k ↦ φ (f k)) (fun k ↦ φ (gfn k)) N := by
  ext i j
  rw [Matrix.map_apply, openBandedMatrixN_apply, openBandedMatrixN_apply]
  split_ifs <;> simp

/-- Ring-homomorphism naturality of `openExclusionMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem openExclusionMatrix_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (g : ℕ) (s : ℕ → R) (m : ℕ) :
    (openExclusionMatrix g s m).map φ = openExclusionMatrix g (fun k ↦ φ (s k)) m := by
  rw [openExclusionMatrix_def, openExclusionMatrix_def, openBandedMatrixN_map]
  simp

private theorem kreftZ_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (g : ℕ) (s : ℕ → R) (q n : ℕ) :
    φ (kreftZ g s q n) = kreftZ g (fun k ↦ φ (s k)) q n := by
  rw [kreftZ_def, kreftZ_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_prod]

/-! ### Open banded and exclusion matrix determinants -/

private theorem openBandedSecularMatrix_transpose_eq_hessenbergColMatrix {R : Type*} [CommRing R]
    {g : ℕ} (hg : 2 ≤ g) (f gfn : ℕ → R) (N : ℕ) (z : R) :
    (openBandedSecularMatrix g f gfn N z).transpose =
      Matrix.hessenbergColMatrix
        (fun j i ↦ if i = j then 1 else if j = i + (g - 1) then -z * gfn (i + 1) else 0)
        (fun j ↦ z * f (j + 1)) N := by
  ext i j
  rw [Matrix.transpose_apply, openBandedSecularMatrix_def, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, openBandedMatrixN_apply, Matrix.hessenbergColMatrix_apply]
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · have hji : j ≠ i := Fin.ne_of_gt hij
    have h1 : (j : ℕ) + 1 ≠ i := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hij.le).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hij.ne h).elim)]
    by_cases hband : (j : ℕ) = (i : ℕ) + (g - 1)
    · have hband' : 2 ≤ g ∧ (j : ℕ) = (i : ℕ) + (g - 1) := ⟨hg, hband⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hband').elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hband).elim)]
      simp [smul_eq_mul]
    · have hband' : ¬(2 ≤ g ∧ (j : ℕ) = (i : ℕ) + (g - 1)) := fun h ↦ hband h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ (hband' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hband h).elim)]
      simp
  · have hji : j = i := Fin.ext hij.symm
    have h1 : (j : ℕ) + 1 ≠ i := by omega
    have h2 : ¬(2 ≤ g ∧ (j : ℕ) = (i : ℕ) + (g - 1)) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hji).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hij.le).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hij).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
    simp
  · have hji : j ≠ i := Fin.ne_of_lt hij
    have hnotle : ¬(i : ℕ) ≤ j := by omega
    have h2 : ¬(2 ≤ g ∧ (j : ℕ) = (i : ℕ) + (g - 1)) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hnotle h).elim)]
    by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · have hsub' : (j : ℕ) + 1 = i := hsub.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hsub').elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hsub).elim)]
      simp [smul_eq_mul]
    · have hsub' : (j : ℕ) + 1 ≠ i := fun h ↦ hsub h.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ (hsub' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hsub h).elim)]
      simp

private theorem det_openBandedSecularMatrix_lt {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (f gfn : ℕ → R) (z : R) :
    ∀ k, k < g → (openBandedSecularMatrix g f gfn k z).det = 1
  | 0, _ => by rw [openBandedSecularMatrix_def, Matrix.det_isEmpty]
  | k + 1, hk => by
    rw [← Matrix.det_transpose, openBandedSecularMatrix_transpose_eq_hessenbergColMatrix hg,
      Matrix.det_hessenbergColMatrix_succ_eq_add]
    have hdiag :
        (if k = k then (1 : R) else if k = k + (g - 1) then -z * gfn (k + 1) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    have hzero :
        ∑ i ∈ Finset.range k,
          (∏ r ∈ Finset.Ico i k, z * f (r + 1)) *
            (if i = k then (1 : R) else if k = i + (g - 1) then -z * gfn (i + 1) else 0) *
            (Matrix.hessenbergColMatrix
              (fun j i ↦ if i = j then 1 else if j = i + (g - 1) then -z * gfn (i + 1) else 0)
              (fun j ↦ z * f (j + 1)) i).det = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hne : i ≠ k := by omega
      have hband : k ≠ i + (g - 1) := by omega
      simp [hne, hband]
    rw [hdiag, one_mul, hzero, add_zero,
      ← openBandedSecularMatrix_transpose_eq_hessenbergColMatrix hg, Matrix.det_transpose]
    exact det_openBandedSecularMatrix_lt hg f gfn z k (by omega)

private theorem det_openBandedSecularMatrix_add {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (f gfn : ℕ → R) (q : ℕ) (z : R) :
    (openBandedSecularMatrix g f gfn (q + g) z).det =
      (openBandedSecularMatrix g f gfn (q + g - 1) z).det -
        (gfn (q + 1) * ∏ r ∈ Finset.range (g - 1), f (q + 1 + r)) * z ^ g *
          (openBandedSecularMatrix g f gfn q z).det := by
  let p : ℕ → ℕ → R := fun j i ↦
    if i = j then 1 else if j = i + (g - 1) then -z * gfn (i + 1) else 0
  let d : ℕ → R := fun j ↦ z * f (j + 1)
  have htr :
      ∀ N, (openBandedSecularMatrix g f gfn N z).det = (Matrix.hessenbergColMatrix p d N).det :=
    fun N ↦ by
      rw [← Matrix.det_transpose, openBandedSecularMatrix_transpose_eq_hessenbergColMatrix hg]
  rw [htr (q + g), htr (q + g - 1), htr q]
  have hsucc : q + g = (q + g - 1) + 1 := by omega
  rw [hsucc, Matrix.det_hessenbergColMatrix_succ_eq_add]
  have hdiag : p (q + g - 1) (q + g - 1) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hsum :
      ∑ i ∈ Finset.range (q + g - 1),
        (∏ r ∈ Finset.Ico i (q + g - 1), d r) * p (q + g - 1) i *
          (Matrix.hessenbergColMatrix p d i).det =
        (∏ r ∈ Finset.Ico q (q + g - 1), d r) * p (q + g - 1) q *
          (Matrix.hessenbergColMatrix p d q).det := by
    refine Finset.sum_eq_single q ?_ ?_
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have hne1 : i ≠ q + g - 1 := by omega
      have hne2 : q + g - 1 ≠ i + (g - 1) := by omega
      simp [p, hne1, hne2]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega : q < q + g - 1)) hmem
  have hpq : p (q + g - 1) q = -z * gfn (q + 1) := by
    simp only [p]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hprod : ∏ r ∈ Finset.Ico q (q + g - 1), d r =
      z ^ (g - 1) * ∏ r ∈ Finset.range (g - 1), f (q + 1 + r) := by
    have hbij : ∏ r ∈ Finset.Ico q (q + g - 1), d r =
        ∏ r ∈ Finset.range (g - 1), d (q + r) := by
      refine Finset.prod_bij (fun r _ ↦ r - q) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨q + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Ico] at hr; congr 1; omega
    rw [hbij]
    simp only [d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    congr 1
    omega
  have hzg : z ^ (g - 1) * z = z ^ g := by
    conv_rhs => rw [show g = (g - 1) + 1 by omega, pow_succ]
  have hsub : q + g - 1 + 1 - 1 = q + g - 1 := by omega
  rw [hdiag, one_mul, hsum, hpq, hprod, hsub]
  linear_combination -(gfn (q + 1) * ∏ r ∈ Finset.range (g - 1), f (q + 1 + r)) *
    (Matrix.hessenbergColMatrix p d q).det * hzg

private theorem openBandedSecularSum_extend {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (s : ℕ → R) (N : ℕ) (z : R) (M : ℕ) (hM : N / g + 1 ≤ M) :
    (∑ n ∈ Finset.range (N / g + 1), (-1 : R) ^ n * kreftZ g s (N + 1 - g) n * z ^ (g * n)) =
      ∑ n ∈ Finset.range M, (-1 : R) ^ n * kreftZ g s (N + 1 - g) n * z ^ (g * n) := by
  refine Finset.sum_subset (Finset.range_mono hM) fun n hn hnot ↦ ?_
  have hle : N / g + 1 ≤ n := by simpa using hnot
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.succ_pos _) hle
  have hgt : N < g * n := by
    have hdiv := Nat.div_add_mod N g
    have hmod := Nat.mod_lt N (by omega : 0 < g)
    nlinarith
  have hlt : N + 1 - g < 1 + g * (n - 1) := by
    have hmul : g * n = g * (n - 1) + g := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, mul_add, mul_one]
    omega
  rw [kreftZ_eq_zero_of_lt s hn1 hlt]
  simp

private theorem openBandedSecularSum_add {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (s : ℕ → R) (q : ℕ) (z : R) :
    (∑ n ∈ Finset.range ((q + g) / g + 1),
        (-1 : R) ^ n * kreftZ g s (q + g + 1 - g) n * z ^ (g * n)) =
      (∑ n ∈ Finset.range ((q + g - 1) / g + 1),
        (-1 : R) ^ n * kreftZ g s ((q + g - 1) + 1 - g) n * z ^ (g * n)) -
      s (q + 1) * z ^ g *
        ∑ n ∈ Finset.range (q / g + 1), (-1 : R) ^ n * kreftZ g s (q + 1 - g) n * z ^ (g * n) := by
  let M : ℕ := (q + g) / g + 1
  have h1 : q / g + 1 ≤ M := Nat.succ_le_succ (Nat.div_le_div_right (by omega))
  have h2 : (q + g - 1) / g + 1 ≤ M + 1 :=
    Nat.le_trans (Nat.succ_le_succ (Nat.div_le_div_right (by omega))) (Nat.le_succ M)
  have h3 : (q + g) / g + 1 ≤ M + 1 := Nat.le_succ M
  rw [openBandedSecularSum_extend hg s q z M h1,
    openBandedSecularSum_extend hg s (q + g - 1) z (M + 1) h2,
    openBandedSecularSum_extend hg s (q + g) z (M + 1) h3]
  have hsub1 : (q + g - 1) + 1 - g = q := by omega
  have hsub2 : q + g + 1 - g = q + 1 := by omega
  rw [hsub1, hsub2]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => lhs; rw [Finset.sum_range_succ']
  simp only [pow_zero, kreftZ_zero, mul_zero, mul_one]
  have hsplit :
      ∑ n ∈ Finset.range M,
          (-1 : R) ^ (n + 1) * kreftZ g s (q + 1) (n + 1) * z ^ (g * (n + 1)) =
        (∑ n ∈ Finset.range M,
          (-1 : R) ^ (n + 1) * kreftZ g s q (n + 1) * z ^ (g * (n + 1))) -
        s (q + 1) * z ^ g *
          ∑ n ∈ Finset.range M, (-1 : R) ^ n * kreftZ g s (q + 1 - g) n * z ^ (g * n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hzg : z ^ (g * (n + 1)) = z ^ g * z ^ (g * n) := by
      rw [show g * (n + 1) = g + g * n by ring, pow_add]
    rw [kreftZ_succ_site, hzg]
    ring
  rw [hsplit]
  ring

/-- Closed determinant formula for `openBandedSecularMatrix g f gfn N z` (`g ≥ 2`) in terms of
the `g`-exclusion partition function `kreftZ`. -/
theorem det_openBandedSecularMatrix {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (f gfn : ℕ → R) (N : ℕ) (z : R) :
    (openBandedSecularMatrix g f gfn N z).det =
      ∑ n ∈ Finset.range (N / g + 1),
        (-1 : R) ^ n *
          kreftZ g (fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)) (N + 1 - g) n *
            z ^ (g * n) := by
  let s : ℕ → R := fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hlt : N < g
    · rw [det_openBandedSecularMatrix_lt hg f gfn z N hlt]
      have hdiv : N / g = 0 := Nat.div_eq_of_lt hlt
      simp [hdiv]
    · have hge : g ≤ N := Nat.le_of_not_lt hlt
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rw [det_openBandedSecularMatrix_add hg f gfn q z,
        ih (q + g - 1) (by omega), ih q (by omega)]
      exact (openBandedSecularSum_add hg s q z).symm

/-- Reversed characteristic polynomial `det(1 - X H_N^{open})` of `openBandedMatrixN g f gfn N`
for `g ≥ 2`. -/
theorem openBandedMatrixN_charpolyRev {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (f gfn : ℕ → R) (N : ℕ) :
    (openBandedMatrixN g f gfn N).charpolyRev =
      ∑ n ∈ Finset.range (N / g + 1),
        Polynomial.C
          ((-1 : R) ^ n *
            kreftZ g (fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)) (N + 1 - g) n) *
          Polynomial.X ^ (g * n) := by
  rw [Matrix.charpolyRev, openBandedMatrixN_map, ← openBandedSecularMatrix_def,
    det_openBandedSecularMatrix hg]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hC :
      kreftZ g (fun k ↦ Polynomial.C (gfn k) * ∏ r ∈ Finset.range (g - 1), Polynomial.C (f (k + r)))
        (N + 1 - g) n =
      Polynomial.C
        (kreftZ g (fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)) (N + 1 - g) n) := by
    rw [kreftZ_map (Polynomial.C (R := R)), kreftZ_def, kreftZ_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_prod]
  rw [hC, map_mul, map_pow, map_neg, map_one]

/-- Secular determinant `det(1 - z openExclusionMatrix g s m)` for `g ≥ 2`. -/
theorem det_one_sub_smul_openExclusionMatrix {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (s : ℕ → R) (m : ℕ) (z : R) :
    (1 - z • openExclusionMatrix g s m).det =
      ∑ n ∈ Finset.range ((m + g - 1) / g + 1), (-1 : R) ^ n * kreftZ g s m n * z ^ (g * n) := by
  rw [openExclusionMatrix_def, ← openBandedSecularMatrix_def, det_openBandedSecularMatrix hg]
  have hsub : m + g - 1 + 1 - g = m := by omega
  simp [hsub]

/-- Reversed characteristic polynomial `det(1 - X openExclusionMatrix g s m)` for `g ≥ 2`. -/
theorem openExclusionMatrix_charpolyRev {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (s : ℕ → R) (m : ℕ) :
    (openExclusionMatrix g s m).charpolyRev =
      ∑ n ∈ Finset.range ((m + g - 1) / g + 1),
        Polynomial.C ((-1 : R) ^ n * kreftZ g s m n) * Polynomial.X ^ (g * n) := by
  rw [openExclusionMatrix_def, openBandedMatrixN_charpolyRev hg]
  have hsub : m + g - 1 + 1 - g = m := by omega
  simp [hsub]

/-- Coefficient formula for `(openExclusionMatrix g s m).charpolyRev` for `g ≥ 2`. -/
theorem coeff_openExclusionMatrix_charpolyRev {R : Type*} [CommRing R] {g : ℕ} (hg : 2 ≤ g)
    (s : ℕ → R) (m r : ℕ) :
    (openExclusionMatrix g s m).charpolyRev.coeff r =
      if g ∣ r then (-1 : R) ^ (r / g) * kreftZ g s m (r / g) else 0 := by
  rw [openExclusionMatrix_charpolyRev hg, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hdvd : g ∣ r
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hdvd).elim)]
    obtain ⟨k, rfl⟩ := hdvd
    have hdiv : g * k / g = k := Nat.mul_div_cancel_left k (by omega)
    rw [hdiv]
    by_cases hk : k < (m + g - 1) / g + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hne
        have hneq : g * k ≠ g * n := fun h ↦ hne (Nat.mul_left_cancel (by omega) h).symm
        rw [ite_eq_right_iff.mpr (fun h ↦ (hneq h).elim)]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hk) hmem
    · have hzero :
          ∑ n ∈ Finset.range ((m + g - 1) / g + 1),
            (if g * k = g * n then (-1 : R) ^ n * kreftZ g s m n else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [Finset.mem_range] at hn
        have hneq : g * k ≠ g * n := fun h ↦ by
          have : k = n := Nat.mul_left_cancel (by omega) h
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hneq h).elim)]
      rw [hzero]
      have hle : (m + g - 1) / g + 1 ≤ k := Nat.le_of_not_lt hk
      have hk1 : 1 ≤ k := Nat.le_trans (Nat.succ_pos _) hle
      have hgt : m + g - 1 < g * k := by
        have hdiv' := Nat.div_add_mod (m + g - 1) g
        have hmod := Nat.mod_lt (m + g - 1) (by omega : 0 < g)
        nlinarith
      have hlt : m < 1 + g * (k - 1) := by
        have hmul : g * k = g * (k - 1) + g := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [kreftZ_eq_zero_of_lt s hk1 hlt, mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hdvd h).elim)]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hneq : r ≠ g * n := fun h ↦ hdvd ⟨n, h⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ (hneq h).elim)]

/-! ### Jacobi identity `log det(I - X M) = Tr log(I - X M)` and exclusion matrix traces -/

/-- **Jacobi identity** (`log det = Tr log`) for the formal logarithm of the reversed
characteristic polynomial `M.charpolyRev = det(1 - X M)` over any commutative `ℚ`-algebra. -/
theorem logOf_charpolyRev {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
    (M : Matrix ι ι A) :
    PowerSeries.logOf M.charpolyRev.toPowerSeries =
      PowerSeries.mk fun r ↦ if r = 0 then 0 else -((r : ℚ)⁻¹ • (M ^ r).trace) := by
  let t : ℕ → A := fun r ↦ if r = 0 then 0 else -(M ^ r).trace
  have hmk :
      (PowerSeries.mk fun r ↦ (r : ℚ)⁻¹ • t r) =
        PowerSeries.mk fun r ↦ if r = 0 then 0 else -((r : ℚ)⁻¹ • (M ^ r).trace) := by
    ext r
    cases r with
    | zero => simp [t]
    | succ k => simp [t, smul_neg]
  rw [← hmk]
  have hconst : PowerSeries.constantCoeff (M.charpolyRev : PowerSeries A) = 1 := by
    rw [Polynomial.constantCoeff_coe, Matrix.coeff_charpolyRev_zero]
  refine (PowerSeries.logOf_eq_mk_iff hconst t).mpr ?_
  ext k
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative]
  change (∑ p ∈ Finset.antidiagonal k,
      PowerSeries.coeff p.1 (PowerSeries.mk fun n ↦ t (n + 1)) *
        PowerSeries.coeff p.2 (M.charpolyRev : PowerSeries A)) =
    PowerSeries.coeff (k + 1) (M.charpolyRev : PowerSeries A) * ((k : A) + 1)
  simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ t (i + 1) * M.charpolyRev.coeff j)]
  have hsum :
      ∑ j ∈ Finset.range (k + 1), t (j + 1) * M.charpolyRev.coeff (k - j) =
        -∑ j ∈ Finset.range (k + 1),
          M.charpolyRev.coeff (k + 1 - (j + 1)) * (M ^ (j + 1)).trace := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [t, Nat.succ_ne_zero, ↓reduceIte, neg_mul,
      show k + 1 - (j + 1) = k - j by omega, mul_comm]
  rw [hsum, ← Matrix.mul_coeff_charpolyRev_eq_neg_sum]
  push_cast
  ring

private theorem kreftZ_deriv_eq_sum {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ) (s : ℕ → A) (q n : ℕ) (hn : 1 ≤ n) :
    ((n : ℕ) : A) * kreftZ g s q n =
      ∑ k ∈ Finset.Icc 1 n,
        ((k : ℕ) : A) * ((-1 : A) ^ (k + 1) * clusterCoeffB g s q k) * kreftZ g s q (n - k) := by
  let F : PowerSeries A := PowerSeries.mk fun k ↦ kreftZ g s q k
  have hF0 : PowerSeries.constantCoeff F = 1 := by simp [F]
  have hmul := PowerSeries.logDeriv_mul F hF0
  have hcoeff := congrArg (PowerSeries.coeff (n - 1)) hmul
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
    show n - 1 + 1 = n by omega] at hcoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.logDeriv F) * PowerSeries.coeff j F)] at hcoeff
  have hbij :
      ∑ j ∈ Finset.range (n - 1 + 1),
          PowerSeries.coeff j (PowerSeries.logDeriv F) * PowerSeries.coeff (n - 1 - j) F =
        ∑ k ∈ Finset.Icc 1 n,
          ((k : ℕ) : A) * ((-1 : A) ^ (k + 1) * clusterCoeffB g s q k) *
            kreftZ g s q (n - k) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have hlogF :
          (-1 : A) ^ (j + 1 + 1) * clusterCoeffB g s q (j + 1) =
            PowerSeries.coeff (j + 1) (PowerSeries.logOf F) := by
        rw [clusterCoeffB_eq_neg_one_pow_mul_logOf, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
          one_pow, one_mul]
      rw [PowerSeries.coeff_logDeriv, ← hlogF]
      dsimp only [F]
      rw [PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one, show n - 1 - j = n - (j + 1) by omega]
      ring
  rw [hbij] at hcoeff
  have hsub : ((n - 1 : ℕ) : A) + 1 = ((n : ℕ) : A) := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  rw [hsub, mul_comm] at hcoeff
  exact hcoeff.symm

/-- Formal logarithm of `(openExclusionMatrix g s q).charpolyRev.toPowerSeries` for `g ≥ 2`. -/
theorem logOf_openExclusionMatrix_charpolyRev {A : Type*} [CommRing A] [Algebra ℚ A]
    {g : ℕ} (hg : 2 ≤ g) (s : ℕ → A) (q : ℕ) :
    PowerSeries.logOf (openExclusionMatrix g s q).charpolyRev.toPowerSeries =
      PowerSeries.mk fun r ↦
        if r = 0 then 0
        else if g ∣ r then -clusterCoeffB g s q (r / g)
        else 0 := by
  let σ : ℕ → A := fun r ↦
    if g ∣ r then -((r : ℕ) : A) * clusterCoeffB g s q (r / g) else 0
  have hrhs :
      (PowerSeries.mk fun r ↦ (r : ℚ)⁻¹ • σ r) =
        PowerSeries.mk fun r ↦
          if r = 0 then 0
          else if g ∣ r then -clusterCoeffB g s q (r / g)
          else 0 := by
    ext r
    simp only [PowerSeries.coeff_mk]
    by_cases hr0 : r = 0
    · subst hr0; simp [σ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim)]
      by_cases hdvd : g ∣ r
      · simp only [σ, hdvd, ↓reduceIte]
        rw [neg_mul, smul_neg, Algebra.smul_def]
        have hinv : (algebraMap ℚ A (r : ℚ)⁻¹) * ((r : ℕ) : A) = 1 := by
          rw [← map_natCast (algebraMap ℚ A), ← map_mul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr0), map_one]
        rw [← mul_assoc, hinv, one_mul]
      · simp [σ, hdvd]
  rw [← hrhs]
  have hconst :
      PowerSeries.constantCoeff ((openExclusionMatrix g s q).charpolyRev : PowerSeries A) = 1 := by
    rw [Polynomial.constantCoeff_coe, Matrix.coeff_charpolyRev_zero]
  refine (PowerSeries.logOf_eq_mk_iff hconst σ).mpr ?_
  ext m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative]
  change (∑ p ∈ Finset.antidiagonal m,
      PowerSeries.coeff p.1 (PowerSeries.mk fun n ↦ σ (n + 1)) *
        PowerSeries.coeff p.2 ((openExclusionMatrix g s q).charpolyRev : PowerSeries A)) =
    PowerSeries.coeff (m + 1) ((openExclusionMatrix g s q).charpolyRev : PowerSeries A) *
      ((m : A) + 1)
  simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ σ (i + 1) * (openExclusionMatrix g s q).charpolyRev.coeff j)]
  simp_rw [coeff_openExclusionMatrix_charpolyRev hg s q]
  by_cases hdvd : g ∣ m + 1
  · obtain ⟨n, hn_eq⟩ := hdvd
    have hn : 1 ≤ n := by
      cases n with
      | zero => simp at hn_eq
      | succ k => exact Nat.succ_pos k
    have hdiv_top : (m + 1) / g = n := by rw [hn_eq, Nat.mul_div_cancel_left n (by omega)]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨n, hn_eq⟩).elim), hdiv_top]
    have hfilt :
        ∑ j ∈ Finset.range (m + 1),
            σ (j + 1) *
              (if g ∣ m - j then (-1 : A) ^ ((m - j) / g) * kreftZ g s q ((m - j) / g) else 0) =
          ∑ j ∈ (Finset.range (m + 1)).filter (fun j ↦ g ∣ j + 1),
            σ (j + 1) *
              (if g ∣ m - j then (-1 : A) ^ ((m - j) / g) * kreftZ g s q ((m - j) / g) else 0) := by
      symm
      refine Finset.sum_filter_of_ne fun j _ hne ↦ ?_
      by_contra hnd
      exact hne (by simp [σ, hnd])
    have himg :
        (Finset.range (m + 1)).filter (fun j ↦ g ∣ j + 1) =
          (Finset.Icc 1 n).image (fun k ↦ g * k - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨hj, ⟨k, hk⟩⟩
        have hk1 : 1 ≤ k := by cases k with | zero => simp at hk | succ _ => omega
        have hkn : k ≤ n := by nlinarith
        exact ⟨k, ⟨hk1, hkn⟩, by omega⟩
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        have hgk : 1 ≤ g * k := by nlinarith
        have hle : g * k ≤ m + 1 := by nlinarith
        refine ⟨by omega, ⟨k, by omega⟩⟩
    rw [hfilt, himg, Finset.sum_image]
    · have hterm :
          ∑ k ∈ Finset.Icc 1 n,
              σ (g * k - 1 + 1) *
                (if g ∣ m - (g * k - 1) then
                  (-1 : A) ^ ((m - (g * k - 1)) / g) * kreftZ g s q ((m - (g * k - 1)) / g)
                else 0) =
            (g : A) * (-1 : A) ^ n *
              ∑ k ∈ Finset.Icc 1 n,
                ((k : ℕ) : A) * ((-1 : A) ^ (k + 1) * clusterCoeffB g s q k) *
                  kreftZ g s q (n - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hgk : 1 ≤ g * k := by nlinarith [hk.1]
        have hadd : g * k - 1 + 1 = g * k := Nat.sub_add_cancel hgk
        have hsub : m - (g * k - 1) = g * (n - k) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        have hdk : g ∣ g * k := ⟨k, rfl⟩
        have hdnk : g ∣ g * (n - k) := ⟨n - k, rfl⟩
        have hd1 : g * k / g = k := Nat.mul_div_cancel_left k (by omega)
        have hd2 : g * (n - k) / g = n - k := Nat.mul_div_cancel_left (n - k) (by omega)
        rw [hadd, hsub]
        simp only [σ, hdk, hdnk, ↓reduceIte, hd1, hd2]
        have hsign : (-1 : A) ^ (n - k) = -((-1 : A) ^ n * (-1 : A) ^ (k + 1)) := by
          have h1 : (-1 : A) ^ n = (-1 : A) ^ (n - k) * (-1 : A) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk.2]
          have h2 : (-1 : A) ^ k * (-1 : A) ^ k = 1 := by
            rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
          rw [h1, pow_succ, mul_assoc ((-1 : A) ^ (n - k)), ← mul_assoc ((-1 : A) ^ k), h2,
            one_mul]
          ring
        rw [hsign, Nat.cast_mul]
        ring
      rw [hterm, ← kreftZ_deriv_eq_sum g s q n hn]
      have hm1 : ((m : A) + 1) = ((g : A) * (n : A)) := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hn_eq, Nat.cast_mul]
      rw [hm1]
      ring
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at heq
      have h1 : 1 ≤ g * k₁ := by nlinarith [hk₁.1]
      have h2 : 1 ≤ g * k₂ := by nlinarith [hk₂.1]
      have hmul : g * k₁ = g * k₂ := by omega
      exact Nat.mul_left_cancel (by omega) hmul
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hdvd h).elim), zero_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    by_cases hjd : g ∣ j + 1
    · have hnd : ¬g ∣ m - j := by
        intro h
        apply hdvd
        have hsum : (j + 1) + (m - j) = m + 1 := by omega
        rw [← hsum]
        exact dvd_add hjd h
      simp [σ, hjd, hnd]
    · simp [σ, hjd]

private theorem smul_rat_inv_cancel_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    {r : ℕ} (hr : r ≠ 0) {x y : A} (h : -((r : ℚ)⁻¹ • x) = y) :
    x = -(((r : ℕ) : A) * y) := by
  have h1 := congrArg (fun z : A ↦ -((r : ℚ) • z)) h
  rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr), one_smul] at h1
  rw [h1, Algebra.smul_def, map_natCast]

/-- Trace of the `(g * n)`-th power of `openExclusionMatrix g s q` (`g ≥ 2`, `n ≥ 1`):
`Tr(M ^ (g * n)) = (g * n) * clusterCoeffB g s q n`. -/
theorem trace_openExclusionMatrix_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    {g : ℕ} (hg : 2 ≤ g) (s : ℕ → A) (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (openExclusionMatrix g s q ^ (g * n)).trace =
      ((g * n : ℕ) : A) * clusterCoeffB g s q n := by
  have hlog := (logOf_charpolyRev (openExclusionMatrix g s q)).symm.trans
    (logOf_openExclusionMatrix_charpolyRev hg s q)
  have hcoeff := congrArg (PowerSeries.coeff (g * n)) hlog
  have hgn0 : g * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hdvd : g ∣ g * n := ⟨n, rfl⟩
  have hdiv : g * n / g = n := Nat.mul_div_cancel_left n (by omega)
  simp only [PowerSeries.coeff_mk, hgn0, ↓reduceIte, hdvd, hdiv] at hcoeff
  have htr := smul_rat_inv_cancel_eq hgn0 hcoeff
  rw [htr]
  ring

/-- Vanishing of `Tr((openExclusionMatrix g s q) ^ r)` whenever `¬ g ∣ r` (`g ≥ 2`). -/
theorem trace_openExclusionMatrix_pow_eq_zero_of_not_dvd {A : Type*} [CommRing A] [Algebra ℚ A]
    {g : ℕ} (hg : 2 ≤ g) (s : ℕ → A) (q r : ℕ) (hr : ¬g ∣ r) :
    (openExclusionMatrix g s q ^ r).trace = 0 := by
  have hr0 : r ≠ 0 := fun h ↦ hr (h ▸ dvd_zero g)
  have hlog := (logOf_charpolyRev (openExclusionMatrix g s q)).symm.trans
    (logOf_openExclusionMatrix_charpolyRev hg s q)
  have hcoeff := congrArg (PowerSeries.coeff r) hlog
  simp only [PowerSeries.coeff_mk, hr0, ↓reduceIte, hr] at hcoeff
  have htr := smul_rat_inv_cancel_eq hr0 hcoeff
  simpa using htr

/-! ### Weak composition cardinality and `clusterCoeffC` telescoping -/

/-- Cardinality of weak compositions of `m` into `S` parts (`S ≥ 1`): `(S + m - 1).choose m`. -/
theorem card_weakCompositions {S m : ℕ} (hS : 1 ≤ S) :
    (Combinatorics.weakCompositions S m).card = (S + m - 1).choose m := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hS
  induction s generalizing m with
  | zero => simp [Combinatorics.weakCompositions_one_left]
  | succ s ih =>
    rw [show s + 1 + 1 = (s + 1) + 1 from rfl, Combinatorics.weakCompositions_succ_left]
    rw [Finset.card_biUnion]
    · have hcard : ∀ k ∈ Finset.range (m + 1),
          ((Combinatorics.weakCompositions (s + 1) (m - k)).image (List.cons k)).card =
            (s + (m - k)).choose (m - k) := by
        intro k _
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
          ih (Nat.succ_pos s)]
        congr 1; omega
      rw [Finset.sum_congr rfl hcard]
      have hflip :
          ∑ k ∈ Finset.range (m + 1), (s + (m - k)).choose (m - k) =
            ∑ j ∈ Finset.range (m + 1), (j + s).choose s := by
        refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rw [add_comm s (m - k), Nat.choose_symm_add]
      rw [hflip, Nat.sum_range_add_choose]
      have hadd : s + 1 + 1 + m - 1 = m + s + 1 := by omega
      rw [hadd, show m + s + 1 = m + (s + 1) by omega, Nat.choose_symm_add]
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro L hL₁ hL₂
      simp only [Finset.mem_image] at hL₁ hL₂
      rcases hL₁ with ⟨_, _, rfl⟩
      rcases hL₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private theorem getD_insertGaps_cons {l₀ z : ℕ} (l' : List ℕ) (i : ℕ) :
    (l₀ :: (List.replicate z 0 ++ l')).getD i 0 =
      if i = 0 then l₀ else if i < z + 1 then 0 else l'.getD (i - (z + 1)) 0 := by
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD]
    by_cases hj : j < z
    · have hlt : j + 1 < z + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
        List.getElem?_append_left (by simp [hj]), List.getElem?_replicate]
      simp [hj]
    · have hnot : ¬j + 1 < z + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
        List.getElem?_append_right (by simp; omega), List.length_replicate,
        ← List.getD_eq_getElem?_getD]
      congr 1; omega

private theorem prefSum_eq_of_le {l' : List ℕ} {K : ℕ} (hK : l'.length ≤ K) :
    ∑ r ∈ Finset.range K, l'.getD r 0 = l'.sum := by
  have hsplit : Finset.range K = Finset.range l'.length ∪ Finset.Ico l'.length K := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have hzero : ∑ r ∈ Finset.Ico l'.length K, l'.getD r 0 = 0 :=
    Finset.sum_eq_zero fun r hr ↦ List.getD_eq_default _ _ (Finset.mem_Ico.mp hr).1
  rw [hzero, add_zero, ← Fin.sum_univ_eq_sum_range (fun r ↦ l'.getD r 0), ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ _; simp

private theorem prefFac_eq_of_le {l' : List ℕ} {K : ℕ} (hK : l'.length ≤ K) :
    (∏ r ∈ Finset.range K, ((l'.getD r 0).factorial : ℚ)) =
      ∏ r ∈ Finset.range l'.length, ((l'.getD r 0).factorial : ℚ) := by
  have hsplit : Finset.range K = Finset.range l'.length ∪ Finset.Ico l'.length K := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have hone : ∏ r ∈ Finset.Ico l'.length K, ((l'.getD r 0).factorial : ℚ) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      rw [List.getD_eq_default _ _ (Finset.mem_Ico.mp hr).1]; simp
  rw [hone, mul_one]

private theorem factorial_choose_step (A b : ℕ) (hA : 1 ≤ A) :
    ((A - 1).factorial : ℚ) * (((A + b - 1).choose b : ℕ) : ℚ) =
      ((A + b - 1).factorial : ℚ) / (b.factorial : ℚ) := by
  have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : b ≤ A + b - 1)
  rw [show A + b - 1 - b = A - 1 by omega] at hnat
  have hq : (((A + b - 1).choose b : ℕ) : ℚ) * (b.factorial : ℚ) * ((A - 1).factorial : ℚ) =
      ((A + b - 1).factorial : ℚ) := by exact_mod_cast hnat
  have hb0 : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp; linarith

private theorem choose_head_absorb (l₀ S : ℕ) (hS : 1 ≤ S) :
    ((l₀ + S - 1).factorial : ℚ) / ((l₀.factorial : ℚ) * (S.factorial : ℚ)) =
      (((S + l₀ - 1).choose l₀ : ℕ) : ℚ) * ((S - 1).factorial : ℚ) / (S.factorial : ℚ) := by
  have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : l₀ ≤ S + l₀ - 1)
  rw [show S + l₀ - 1 - l₀ = S - 1 by omega] at hnat
  have hq : (((S + l₀ - 1).choose l₀ : ℕ) : ℚ) * (l₀.factorial : ℚ) * ((S - 1).factorial : ℚ) =
      ((S + l₀ - 1).factorial : ℚ) := by exact_mod_cast hnat
  have hl0ne : (l₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hSne : (S.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [add_comm l₀ S]; field_simp; linarith

private theorem sum_Ico_shift_insertGaps {l₀ z m A B : ℕ} (l' : List ℕ) (hm : m = z + 1)
    (hmA : m ≤ A) (hAB : A ≤ B) :
    ∑ r ∈ Finset.Ico A B, (l₀ :: (List.replicate z 0 ++ l')).getD r 0 =
      ∑ r ∈ Finset.Ico (A - m) (B - m), l'.getD r 0 := by
  refine Finset.sum_bij (fun r _ ↦ r - m) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
  · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
  · intro t ht; rw [Finset.mem_Ico] at ht
    exact ⟨m + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr; rw [Finset.mem_Ico] at hr
    rw [getD_insertGaps_cons]
    simp [show r ≠ 0 by omega, show ¬r < z + 1 by omega, hm]

/-- Telescoping binomial identity for `clusterCoeffC` when prepending `l₀` followed by `z`
zeroes to a `g`-composition `l'` (`z < g - 1`). -/
theorem clusterCoeffC_insertGaps_cons {g n' l₀ z : ℕ} (hg : 2 ≤ g) (hl₀ : 1 ≤ l₀)
    (hz : z < g - 1) {l' : List ℕ} (hl' : IsGComposition g n' l') :
    let l := l₀ :: (List.replicate z 0 ++ l')
    let S := ∑ r ∈ Finset.Ico 1 g, l.getD r 0
    1 ≤ S ∧ clusterCoeffC g l = (((S + l₀ - 1).choose l₀ : ℕ) : ℚ) * clusterCoeffC g l' := by
  intro l S
  let m := z + 1
  have hm1 : 1 ≤ m := Nat.succ_pos z
  have hmg : m ≤ g - 1 := by omega
  obtain ⟨hl'_ne, hl'_head, _, _, _⟩ := (IsGComposition_def g n' l').mp hl'
  have hl'_pos0 : 1 ≤ l'.getD 0 0 := by
    rcases List.exists_cons_of_ne_nil hl'_ne with ⟨b, bs, hbeq⟩
    rw [hbeq, List.head?_cons] at hl'_head
    have hb0 : b ≠ 0 := fun h ↦ hl'_head (congrArg some h)
    rw [hbeq]; simp; omega
  have hl'_len : 1 ≤ l'.length := List.length_pos_of_ne_nil hl'_ne
  have hS_eq : S = ∑ r ∈ Finset.range (g - m), l'.getD r 0 := by
    dsimp only [S]
    have hsplit : Finset.Ico 1 g = Finset.Ico 1 m ∪ Finset.Ico m g := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1 h2; omega)]
    have hzero : ∑ r ∈ Finset.Ico 1 m, l.getD r 0 = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      dsimp only [l]; rw [getD_insertGaps_cons]
      simp [show r ≠ 0 by omega, show r < z + 1 by omega]
    rw [hzero, zero_add, show l = l₀ :: (List.replicate z 0 ++ l') from rfl,
      sum_Ico_shift_insertGaps l' rfl (le_refl _) (by omega), Nat.sub_self, Nat.Ico_zero_eq_range]
  have hS_pos : 1 ≤ S := by
    rw [hS_eq]
    have h0mem : 0 ∈ Finset.range (g - m) := Finset.mem_range.mpr (by omega)
    exact le_trans hl'_pos0 (Finset.single_le_sum (f := fun r ↦ l'.getD r 0)
      (fun _ _ ↦ Nat.zero_le _) h0mem)
  refine ⟨hS_pos, ?_⟩
  have hl_len : l.length = m + l'.length := by dsimp only [l]; simp [m]; omega
  have hsum_pre : ∑ r ∈ Finset.range (g - 1), l.getD r 0 =
      l₀ + ∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0 := by
    have hrg : Finset.range (g - 1) = insert 0 (Finset.Ico 1 m ∪ Finset.Ico m (g - 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hrg, Finset.sum_insert (by simp)]
    have h0val : l.getD 0 0 = l₀ := by dsimp only [l]; rw [getD_insertGaps_cons]; simp
    rw [h0val, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1 h2; omega)]
    have hzero : ∑ r ∈ Finset.Ico 1 m, l.getD r 0 = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      dsimp only [l]; rw [getD_insertGaps_cons]
      simp [show r ≠ 0 by omega, show r < z + 1 by omega]
    rw [hzero, zero_add, show l = l₀ :: (List.replicate z 0 ++ l') from rfl,
      sum_Ico_shift_insertGaps l' rfl (le_refl _) hmg, Nat.sub_self, Nat.Ico_zero_eq_range]
  have hfac_pre :
      (∏ r ∈ Finset.range (g - 1), ((l.getD r 0).factorial : ℚ)) =
        (l₀.factorial : ℚ) *
          ∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ) := by
    have hrg : Finset.range (g - 1) = insert 0 (Finset.Ico 1 m ∪ Finset.Ico m (g - 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hrg, Finset.prod_insert (by simp)]
    have h0val : l.getD 0 0 = l₀ := by dsimp only [l]; rw [getD_insertGaps_cons]; simp
    rw [h0val, Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1 h2; omega)]
    have hone : ∏ r ∈ Finset.Ico 1 m, ((l.getD r 0).factorial : ℚ) = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      dsimp only [l]; rw [getD_insertGaps_cons]
      simp [show r ≠ 0 by omega, show r < z + 1 by omega]
    rw [hone, one_mul]
    congr 1
    refine Finset.prod_bij (fun r _ ↦ r - m) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨m + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Ico] at hr
      dsimp only [l]; rw [getD_insertGaps_cons]
      simp [show r ≠ 0 by omega, show ¬r < z + 1 by omega, m]
  by_cases hshort : l'.length ≤ g - 1 - m
  · have hl_sub : l.length + 1 - g = 0 := by omega
    have hl'_sub : l'.length + 1 - g = 0 := by omega
    have hS_sum : S = l'.sum := by rw [hS_eq, prefSum_eq_of_le (by omega)]
    have hpre_sum : ∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0 = l'.sum :=
      prefSum_eq_of_le hshort
    have hpre_sum' : ∑ r ∈ Finset.range (g - 1), l'.getD r 0 = l'.sum :=
      prefSum_eq_of_le (by omega)
    have hpre_fac : (∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ)) =
        ∏ r ∈ Finset.range (g - 1), ((l'.getD r 0).factorial : ℚ) :=
      (prefFac_eq_of_le hshort).trans (prefFac_eq_of_le (by omega)).symm
    rw [clusterCoeffC_def, clusterCoeffC_def]
    simp only [hl_sub, hl'_sub, Finset.range_zero, Finset.prod_empty, mul_one]
    rw [hsum_pre, hfac_pre, hpre_sum, ← hS_sum, hpre_fac, hpre_sum', ← hS_sum]
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : l₀ ≤ S + l₀ - 1)
    rw [show S + l₀ - 1 - l₀ = S - 1 by omega] at hnat
    have hq : (((S + l₀ - 1).choose l₀ : ℕ) : ℚ) * (l₀.factorial : ℚ) * ((S - 1).factorial : ℚ) =
        ((S + l₀ - 1).factorial : ℚ) := by exact_mod_cast hnat
    have hl0ne : (l₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hPne : (∏ r ∈ Finset.range (g - 1), ((l'.getD r 0).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [add_comm l₀ S]; field_simp; linarith
  · have hlong : g - 1 - m < l'.length := Nat.lt_of_not_ge hshort
    let K := min m (l.length + 1 - g)
    have hK1 : 1 ≤ K := by dsimp [K]; omega
    have hKm : K ≤ m := min_le_left _ _
    have hKlen : K ≤ l.length + 1 - g := min_le_right _ _
    have hsplit_prod :
        (∏ i ∈ Finset.range (l.length + 1 - g),
            ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
              (l.getD (i + g - 1) 0) : ℕ) : ℚ)) =
          (((((∑ r ∈ Finset.range g, l.getD r 0) - 1).choose (l.getD (g - 1) 0) : ℕ) : ℚ)) *
            (∏ i ∈ Finset.Ico 1 K,
              ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
                (l.getD (i + g - 1) 0) : ℕ) : ℚ)) *
            (∏ i ∈ Finset.Ico K (l.length + 1 - g),
              ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
                (l.getD (i + g - 1) 0) : ℕ) : ℚ)) := by
      have hr1 : Finset.range (l.length + 1 - g) =
          Finset.range K ∪ Finset.Ico K (l.length + 1 - g) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hr2 : Finset.range K = insert 0 (Finset.Ico 1 K) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr1, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega),
        hr2, Finset.prod_insert (by simp)]
      simp only [zero_add]
    have hi0_sum : ∑ r ∈ Finset.range g, l.getD r 0 = l₀ + S := by
      have hrg : Finset.range g = insert 0 (Finset.Ico 1 g) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrg, Finset.sum_insert (by simp)]
      have h0val : l.getD 0 0 = l₀ := by dsimp only [l]; rw [getD_insertGaps_cons]; simp
      rw [h0val]
    have hi0_last : l.getD (g - 1) 0 = l'.getD (g - 1 - m) 0 := by
      dsimp only [l]; rw [getD_insertGaps_cons]
      simp [show g - 1 ≠ 0 by omega, show ¬g - 1 < z + 1 by omega, m]
    have hS_split :
        S = (∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0) + l'.getD (g - 1 - m) 0 := by
      rw [hS_eq, show g - m = (g - 1 - m) + 1 by omega, Finset.sum_range_succ]
    have hfac_split :
        (∏ r ∈ Finset.range (g - m), ((l'.getD r 0).factorial : ℚ)) =
          (∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ)) *
            ((l'.getD (g - 1 - m) 0).factorial : ℚ) := by
      rw [show g - m = (g - 1 - m) + 1 by omega, Finset.prod_range_succ]
    have hstep0 :
        (((l₀ + ∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0 - 1).factorial : ℚ) /
            ((l₀.factorial : ℚ) *
              ∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ))) *
          ((((l₀ + S - 1).choose (l'.getD (g - 1 - m) 0) : ℕ) : ℚ)) =
        (((S + l₀ - 1).choose l₀ : ℕ) : ℚ) *
          (((S - 1).factorial : ℚ) /
            ∏ r ∈ Finset.range (g - m), ((l'.getD r 0).factorial : ℚ)) := by
      have habs := factorial_choose_step (l₀ + ∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0)
        (l'.getD (g - 1 - m) 0) (by omega)
      rw [add_assoc, ← hS_split] at habs
      have hP0 : (∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hl0ne : (l₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hSne : (S.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch := choose_head_absorb l₀ S hS_pos
      rw [hfac_split]
      calc
        (((l₀ + ∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0 - 1).factorial : ℚ) /
            ((l₀.factorial : ℚ) *
              ∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ))) *
          ((((l₀ + S - 1).choose (l'.getD (g - 1 - m) 0) : ℕ) : ℚ))
            = (((l₀ + ∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0 - 1).factorial : ℚ) *
                ((((l₀ + S - 1).choose (l'.getD (g - 1 - m) 0) : ℕ) : ℚ))) /
                ((l₀.factorial : ℚ) *
                  ∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ)) := by ring
        _ = ((l₀ + S - 1).factorial : ℚ) / ((l'.getD (g - 1 - m) 0).factorial : ℚ) /
              ((l₀.factorial : ℚ) *
                ∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ)) := by rw [habs]
        _ = ((l₀ + S - 1).factorial : ℚ) / ((l₀.factorial : ℚ) * (S.factorial : ℚ)) *
              ((S.factorial : ℚ) /
                ((∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ)) *
                  ((l'.getD (g - 1 - m) 0).factorial : ℚ))) := by field_simp
        _ = (((S + l₀ - 1).choose l₀ : ℕ) : ℚ) *
              (((S - 1).factorial : ℚ) /
                ((∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ)) *
                  ((l'.getD (g - 1 - m) 0).factorial : ℚ))) := by rw [hch]; field_simp
    have htele :
        ∀ j, 1 ≤ j → j ≤ K →
          (((S - 1).factorial : ℚ) /
              ∏ r ∈ Finset.range (g - m), ((l'.getD r 0).factorial : ℚ)) *
            (∏ i ∈ Finset.Ico 1 j,
              ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
                (l.getD (i + g - 1) 0) : ℕ) : ℚ)) =
          (((∑ r ∈ Finset.range (j + g - 1 - m), l'.getD r 0) - 1).factorial : ℚ) /
            ∏ r ∈ Finset.range (j + g - 1 - m), ((l'.getD r 0).factorial : ℚ) := by
      intro j hj1 hjK
      induction j with
      | zero => omega
      | succ j ihj =>
        rcases eq_or_lt_of_le hj1 with hj_eq | hj_gt
        · cases hj_eq
          have hsub : 1 + g - 1 - m = g - m := by omega
          rw [Finset.Ico_self, Finset.prod_empty, mul_one, hsub, hS_eq]
        · have hj1' : 1 ≤ j := by omega
          have hIco : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.prod_insert (by simp)]
          have hreassoc :
              (((S - 1).factorial : ℚ) /
                  ∏ r ∈ Finset.range (g - m), ((l'.getD r 0).factorial : ℚ)) *
                (((((∑ r ∈ Finset.range g, l.getD (j + r) 0) - 1).choose
                  (l.getD (j + g - 1) 0) : ℕ) : ℚ) *
                ∏ i ∈ Finset.Ico 1 j,
                  ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
                    (l.getD (i + g - 1) 0) : ℕ) : ℚ)) =
              ((((S - 1).factorial : ℚ) /
                  ∏ r ∈ Finset.range (g - m), ((l'.getD r 0).factorial : ℚ)) *
                ∏ i ∈ Finset.Ico 1 j,
                  ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
                    (l.getD (i + g - 1) 0) : ℕ) : ℚ)) *
                ((((∑ r ∈ Finset.range g, l.getD (j + r) 0) - 1).choose
                  (l.getD (j + g - 1) 0) : ℕ) : ℚ) := by ring
          rw [hreassoc, ihj hj1' (by omega)]
          have hjlt : j < m := by omega
          have hwin_sum : ∑ r ∈ Finset.range g, l.getD (j + r) 0 =
              ∑ r ∈ Finset.range (j + g - m), l'.getD r 0 := by
            have hsplit_r : Finset.range g = Finset.range (m - j) ∪ Finset.Ico (m - j) g := by
              ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            rw [hsplit_r, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
            have hz0 : ∑ r ∈ Finset.range (m - j), l.getD (j + r) 0 = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              rw [Finset.mem_range] at hr
              dsimp only [l]; rw [getD_insertGaps_cons]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
            rw [hz0, zero_add]
            refine Finset.sum_bij (fun r _ ↦ j + r - m) ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
            · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
            · intro t ht; rw [Finset.mem_range] at ht
              exact ⟨m + t - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro r hr; rw [Finset.mem_Ico] at hr
              dsimp only [l]; rw [getD_insertGaps_cons]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          have hwin_last : l.getD (j + g - 1) 0 = l'.getD (j + g - 1 - m) 0 := by
            dsimp only [l]; rw [getD_insertGaps_cons]
            simp [show j + g - 1 ≠ 0 by omega, show ¬j + g - 1 < z + 1 by omega, m]
          have hidx_succ : j + g - m = (j + g - 1 - m) + 1 := by omega
          have hsum_step :
              ∑ r ∈ Finset.range (j + g - m), l'.getD r 0 =
                (∑ r ∈ Finset.range (j + g - 1 - m), l'.getD r 0) +
                  l'.getD (j + g - 1 - m) 0 := by
            rw [hidx_succ, Finset.sum_range_succ]
          have hA_pos : 1 ≤ ∑ r ∈ Finset.range (j + g - 1 - m), l'.getD r 0 := by
            have h0mem : 0 ∈ Finset.range (j + g - 1 - m) := Finset.mem_range.mpr (by omega)
            exact le_trans hl'_pos0 (Finset.single_le_sum (f := fun r ↦ l'.getD r 0)
              (fun _ _ ↦ Nat.zero_le _) h0mem)
          have hstep := factorial_choose_step (∑ r ∈ Finset.range (j + g - 1 - m), l'.getD r 0)
            (l'.getD (j + g - 1 - m) 0) hA_pos
          rw [← hsum_step] at hstep
          have hidx_eq : j + 1 + g - 1 - m = j + g - m := by omega
          rw [hwin_sum, hwin_last, hidx_eq]
          have hprod_succ :
              ∏ r ∈ Finset.range (j + g - m), ((l'.getD r 0).factorial : ℚ) =
                (∏ r ∈ Finset.range (j + g - 1 - m), ((l'.getD r 0).factorial : ℚ)) *
                  ((l'.getD (j + g - 1 - m) 0).factorial : ℚ) := by
            rw [hidx_succ, Finset.prod_range_succ]
          rw [hprod_succ]
          have hPne : (∏ r ∈ Finset.range (j + g - 1 - m), ((l'.getD r 0).factorial : ℚ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          calc
            (((∑ r ∈ Finset.range (j + g - 1 - m), l'.getD r 0 - 1).factorial : ℚ) /
                ∏ r ∈ Finset.range (j + g - 1 - m), ((l'.getD r 0).factorial : ℚ)) *
              ((((∑ r ∈ Finset.range (j + g - m), l'.getD r 0 - 1).choose
                (l'.getD (j + g - 1 - m) 0) : ℕ) : ℚ))
              = (((∑ r ∈ Finset.range (j + g - 1 - m), l'.getD r 0 - 1).factorial : ℚ) *
                  ((((∑ r ∈ Finset.range (j + g - m), l'.getD r 0 - 1).choose
                    (l'.getD (j + g - 1 - m) 0) : ℕ) : ℚ))) /
                  ∏ r ∈ Finset.range (j + g - 1 - m), ((l'.getD r 0).factorial : ℚ) := by ring
            _ = ((∑ r ∈ Finset.range (j + g - m), l'.getD r 0 - 1).factorial : ℚ) /
                  ((l'.getD (j + g - 1 - m) 0).factorial : ℚ) /
                  ∏ r ∈ Finset.range (j + g - 1 - m), ((l'.getD r 0).factorial : ℚ) := by
                rw [hstep]
            _ = _ := by field_simp
    rw [clusterCoeffC_def, hsum_pre, hfac_pre, hsplit_prod, hi0_sum, hi0_last]
    have hK_eq := htele K hK1 le_rfl
    have hassoc :
        (((l₀ + ∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0 - 1).factorial : ℚ) /
            ((l₀.factorial : ℚ) *
              ∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ))) *
          ((((l₀ + S - 1).choose (l'.getD (g - 1 - m) 0) : ℕ) : ℚ) *
            (∏ i ∈ Finset.Ico 1 K,
              ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
                (l.getD (i + g - 1) 0) : ℕ) : ℚ)) *
            (∏ i ∈ Finset.Ico K (l.length + 1 - g),
              ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
                (l.getD (i + g - 1) 0) : ℕ) : ℚ))) =
        ((((l₀ + ∑ r ∈ Finset.range (g - 1 - m), l'.getD r 0 - 1).factorial : ℚ) /
            ((l₀.factorial : ℚ) *
              ∏ r ∈ Finset.range (g - 1 - m), ((l'.getD r 0).factorial : ℚ))) *
          ((((l₀ + S - 1).choose (l'.getD (g - 1 - m) 0) : ℕ) : ℚ))) *
          (∏ i ∈ Finset.Ico 1 K,
            ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
              (l.getD (i + g - 1) 0) : ℕ) : ℚ)) *
          (∏ i ∈ Finset.Ico K (l.length + 1 - g),
            ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
              (l.getD (i + g - 1) 0) : ℕ) : ℚ)) := by ring
    rw [hassoc, hstep0, mul_assoc (((S + l₀ - 1).choose l₀ : ℕ) : ℚ),
      mul_assoc (((S + l₀ - 1).choose l₀ : ℕ) : ℚ), hK_eq]
    congr 1
    by_cases hl'_short : l'.length + 1 < g
    · have hK_val : K = l.length + 1 - g := min_eq_right (by omega)
      have hK_idx : K + g - 1 - m = l'.length := by omega
      have hl'_sub : l'.length + 1 - g = 0 := by omega
      have hrem_empty : Finset.Ico K (l.length + 1 - g) = ∅ := by rw [hK_val, Finset.Ico_self]
      rw [hK_idx, hrem_empty, Finset.prod_empty, mul_one, clusterCoeffC_def, hl'_sub,
        Finset.range_zero, Finset.prod_empty, mul_one,
        prefSum_eq_of_le (le_refl _), prefSum_eq_of_le (by omega),
        prefFac_eq_of_le (le_refl _), (prefFac_eq_of_le (by omega : l'.length ≤ g - 1)).symm]
    · have hl'_long : g ≤ l'.length + 1 := Nat.le_of_not_lt hl'_short
      have hK_val : K = m := min_eq_left (by omega)
      have hK_idx : K + g - 1 - m = g - 1 := by omega
      rw [hK_idx, hK_val, clusterCoeffC_def]
      congr 1
      refine Finset.prod_bij (fun i _ ↦ i - m) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨m + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have hsum_shift : ∑ r ∈ Finset.range g, l.getD (i + r) 0 =
            ∑ r ∈ Finset.range g, l'.getD ((i - m) + r) 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [l]; rw [getD_insertGaps_cons]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          congr 1; omega
        have hlast_shift : l.getD (i + g - 1) 0 = l'.getD ((i - m) + g - 1) 0 := by
          dsimp only [l]; rw [getD_insertGaps_cons]
          simp [show i + g - 1 ≠ 0 by omega, show ¬i + g - 1 < z + 1 by omega, m,
            show i + g - 1 - m = i - m + g - 1 by omega]
        rw [hsum_shift, hlast_shift]

/-! ### Cyclic indices, matrix power traces, and double counting -/

/-- Cyclic successor `t ↦ (t + 1) mod L` on `Fin L`. -/
def stepSucc {L : ℕ} (t : Fin L) : Fin L :=
  ⟨(t.val + 1) % L, Nat.mod_lt _ t.pos⟩

/-- Value of `stepSucc t`. -/
@[simp]
theorem stepSucc_val {L : ℕ} (t : Fin L) : (stepSucc t).val = (t.val + 1) % L := by rfl

/-- Cyclic shift `t ↦ (t + c) mod L` on `Fin L`. -/
def shiftIdx {L : ℕ} (c t : Fin L) : Fin L :=
  ⟨(t.val + c.val) % L, Nat.mod_lt _ t.pos⟩

/-- Value of `shiftIdx c t`. -/
@[simp]
theorem shiftIdx_val {L : ℕ} (c t : Fin L) : (shiftIdx c t).val = (t.val + c.val) % L := by rfl

/-- `stepSucc` is a bijection on `Fin L`. -/
theorem stepSucc_bijective (L : ℕ) : Function.Bijective (stepSucc (L := L)) := by
  cases L with
  | zero => exact ⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ k =>
    let e : Fin (k + 1) ≃ Fin (k + 1) :=
      Equiv.addRight ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    have heq : (stepSucc (L := k + 1)) = e := by
      funext t; apply Fin.ext
      change (stepSucc t).val = (t.val + 1 % (k + 1)) % (k + 1)
      rw [stepSucc_val, Nat.add_mod t.val 1, Nat.mod_eq_of_lt t.isLt]
    rw [heq]; exact e.bijective

/-- `stepSucc` commutes with `shiftIdx`. -/
theorem stepSucc_shiftIdx {L : ℕ} (c t : Fin L) :
    stepSucc (shiftIdx c t) = shiftIdx c (stepSucc t) := by
  apply Fin.ext
  simp only [stepSucc_val, shiftIdx_val]
  rw [Nat.add_mod ((t.val + c.val) % L) 1, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((t.val + 1) % L) c.val, Nat.mod_mod, ← Nat.add_mod]
  ring_nf

/-- Composition law for `shiftIdx`. -/
theorem shiftIdx_add {L : ℕ} (c₁ c₂ t : Fin L) :
    shiftIdx c₁ (shiftIdx c₂ t) = shiftIdx (c₁ + c₂) t := by
  apply Fin.ext
  simp only [shiftIdx_val, Fin.val_add]
  rw [Nat.add_mod ((t.val + c₂.val) % L) c₁.val, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod t.val ((c₁.val + c₂.val) % L), Nat.mod_mod, ← Nat.add_mod]
  ring_nf

/-- Left inverse cancellation for `shiftIdx`. -/
theorem shiftIdx_neg {L : ℕ} (c t : Fin L) :
    shiftIdx (-c) (shiftIdx c t) = t := by
  have : NeZero L := ⟨Nat.ne_of_gt c.pos⟩
  apply Fin.ext
  simp only [shiftIdx_val]
  rw [Fin.val_neg, Nat.add_mod ((t.val + c.val) % L), Nat.mod_mod, ← Nat.add_mod]
  by_cases hc : c = 0
  · subst hc; simp [Nat.mod_eq_of_lt t.isLt]
  · simp only [hc, ↓reduceIte]
    rw [add_assoc, Nat.add_sub_cancel' c.isLt.le, Nat.add_mod, Nat.mod_self, add_zero,
      Nat.mod_mod, Nat.mod_eq_of_lt t.isLt]

/-- Right inverse cancellation for `shiftIdx`. -/
theorem shiftIdx_add_neg {L : ℕ} (c t : Fin L) :
    shiftIdx c (shiftIdx (-c) t) = t := by
  have h := shiftIdx_neg (-c) t
  rwa [neg_neg] at h

/-- `shiftIdx c` is a bijection on `Fin L`. -/
theorem shiftIdx_bijective {L : ℕ} (c : Fin L) : Function.Bijective (shiftIdx c) :=
  ⟨fun _ _ h ↦ by have := congrArg (shiftIdx (-c)) h; rwa [shiftIdx_neg, shiftIdx_neg] at this,
    fun t ↦ ⟨shiftIdx (-c) t, shiftIdx_add_neg c t⟩⟩

private theorem matrix_pow_apply_eq_sum {R : Type*} [CommSemiring R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) : ∀ (L : ℕ) (a b : Fin N),
    (M ^ L) a b =
      ∑ w ∈ (Finset.univ : Finset (Fin (L + 1) → Fin N)).filter
          (fun w ↦ w 0 = a ∧ w (Fin.last L) = b),
        ∏ t : Fin L, M (w t.castSucc) (w t.succ)
  | 0, a, b => by
    rw [pow_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have hset :
          ((Finset.univ : Finset (Fin 1 → Fin N)).filter
              (fun w ↦ w 0 = a ∧ w (Fin.last 0) = a)) = {fun _ ↦ a} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact hw.1,
          fun hw ↦ hw ▸ ⟨rfl, rfl⟩⟩
      rw [hset]; simp
    · have hset :
          ((Finset.univ : Finset (Fin 1 → Fin N)).filter
              (fun w ↦ w 0 = a ∧ w (Fin.last 0) = b)) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun hw ↦ hab (hw.1.symm.trans hw.2)
      rw [hset]; simp [hab]
  | L + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    have hIH := fun c ↦ matrix_pow_apply_eq_sum M L a c
    simp_rw [hIH, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 b) ?_ ?_ ?_ ?_
    · rintro ⟨c, w⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact ⟨by simp [hp.1], Fin.snoc_last _ _⟩
    · rintro ⟨c₁, w₁⟩ hp₁ ⟨c₂, w₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
      have hw : w₁ = w₂ := funext fun i ↦ by simpa [Fin.snoc_castSucc] using congrFun heq i.castSucc
      have hc : c₁ = c₂ := by rw [← hp₁.2, ← hp₂.2, hw]
      subst hc; subst hw; rfl
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨u (Fin.last L).castSucc, fun i ↦ u i.castSucc⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨hu.1, trivial⟩
      · funext i; refine Fin.lastCases (by simp [hu.2]) (fun j ↦ by simp [Fin.snoc_castSucc]) i
    · rintro ⟨c, w⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      · simp [Fin.snoc_castSucc, Fin.snoc_last, hp.2]

/-- Trace of `M ^ L` (`L ≥ 1`) expanded as a sum over all closed index sequences `Fin L → Fin N`. -/
theorem trace_pow_eq_sum_closed {R : Type*} [CommSemiring R] {N L : ℕ} (hL : 1 ≤ L)
    (M : Matrix (Fin N) (Fin N) R) :
    (M ^ L).trace = ∑ w : Fin L → Fin N, ∏ t : Fin L, M (w t) (w (stepSucc t)) := by
  rw [Matrix.trace]
  have hdiag : ∀ a : Fin N,
      (M ^ L) a a =
        ∑ w ∈ (Finset.univ : Finset (Fin (L + 1) → Fin N)).filter
            (fun w ↦ w 0 = a ∧ w (Fin.last L) = a),
          ∏ t : Fin L, M (w t.castSucc) (w t.succ) :=
    fun a ↦ matrix_pow_apply_eq_sum M L a a
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ t ↦ p.2 t.castSucc) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨a₁, w₁⟩ hp₁ ⟨a₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
    have ha : a₁ = a₂ := by
      have h0 := congrFun heq ⟨0, hL⟩
      simpa [← hp₁.1, ← hp₂.1] using h0
    have hw : w₁ = w₂ := funext fun i ↦ Fin.lastCases (by rw [hp₁.2, hp₂.2, ha])
      (fun j ↦ congrFun heq j) i
    subst ha; subst hw; rfl
  · intro w _
    let t0 : Fin L := ⟨0, hL⟩
    refine ⟨⟨w t0, Fin.snoc w (w t0)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.snoc_last,
        and_true]
      change (Fin.snoc (α := fun _ ↦ Fin N) w (w t0)) t0.castSucc = w t0
      rw [Fin.snoc_castSucc]
    · funext t; simp [Fin.snoc_castSucc]
  · rintro ⟨a, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    congr 1
    by_cases hlt : t.val + 1 < L
    · have hsucc : t.succ = (⟨t.val + 1, hlt⟩ : Fin L).castSucc := Fin.ext rfl
      have hadd : stepSucc t = ⟨t.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hsucc, hadd]
    · have heq : t.val + 1 = L := by omega
      have hsucc : t.succ = Fin.last L := Fin.ext heq
      have hadd : stepSucc t = ⟨0, hL⟩ := Fin.ext (by simp [heq])
      have h0eq : (⟨0, hL⟩ : Fin L).castSucc = 0 := Fin.ext rfl
      change w t.succ = w (stepSucc t).castSucc
      rw [hsucc, hp.2, ← hp.1, ← h0eq, hadd]

/-- Cyclic-shift double counting: if `P` is shift-invariant and every `w` in `P` has `S` cyclic
shifts satisfying `Q`, then `S * #{w | P w} = L * #{w | P w ∧ Q w}`. -/
theorem cyclic_shift_double_count {L : ℕ} {α : Type*} [Fintype α]
    (S : ℕ) (P Q : (Fin L → α) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ c w, P w → P (fun t ↦ w (shiftIdx c t)))
    (hQ : ∀ w, P w →
      (Finset.univ.filter fun c : Fin L ↦ Q (fun t ↦ w (shiftIdx c t))).card = S) :
    S * (Finset.univ.filter P).card = L * (Finset.univ.filter fun w ↦ P w ∧ Q w).card := by
  let A := (Finset.univ.filter P).sigma fun w ↦
    Finset.univ.filter fun c : Fin L ↦ Q (fun t ↦ w (shiftIdx c t))
  let B := (Finset.univ.filter fun w ↦ P w ∧ Q w) ×ˢ (Finset.univ : Finset (Fin L))
  have hA : A.card = S * (Finset.univ.filter P).card := by
    dsimp [A]; rw [Finset.card_sigma]
    have hcon : ∀ w ∈ Finset.univ.filter P,
        (Finset.univ.filter fun c : Fin L ↦ Q (fun t ↦ w (shiftIdx c t))).card = S :=
      fun w hw ↦ hQ w (Finset.mem_filter.mp hw).2
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul, mul_comm]
  have hB : B.card = L * (Finset.univ.filter fun w ↦ P w ∧ Q w).card := by
    dsimp [B]; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [← hA, ← hB]
  refine Finset.card_bij (fun p _ ↦ (fun t ↦ p.1 (shiftIdx p.2 t), p.2)) ?_ ?_ ?_
  · rintro ⟨w, c⟩ hp
    simp only [A, B, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    exact ⟨⟨hP c w hp.1, hp.2⟩, trivial⟩
  · rintro ⟨w₁, c₁⟩ _ ⟨w₂, c₂⟩ _ heq
    have hc : c₁ = c₂ := (Prod.mk.inj heq).2
    subst hc
    have hw : w₁ = w₂ := funext fun t ↦ by
      have hfn := congrFun (Prod.mk.inj heq).1 (shiftIdx (-c₁) t)
      dsimp only at hfn
      rwa [shiftIdx_add_neg] at hfn
    subst hw; rfl
  · rintro ⟨w', c⟩ hp
    simp only [B, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨⟨fun t ↦ w' (shiftIdx (-c) t), c⟩, ?_, ?_⟩
    · simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hP (-c) w' hp.1.1, ?_⟩
      have hsh : (fun t ↦ w' (shiftIdx (-c) (shiftIdx c t))) = w' :=
        funext fun t ↦ by rw [shiftIdx_neg]
      rw [hsh]; exact hp.1.2
    · ext t
      · dsimp only; rw [shiftIdx_neg]
      · rfl

end Papers.arxiv_2110_09394
