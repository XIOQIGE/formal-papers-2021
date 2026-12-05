module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Integral mixed circulant graph", arXiv:2106.01261, https://arxiv.org/abs/2106.01261. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_01261.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Spectrum of Oriented and Mixed Circulant Graphs

Formalization of Section 2 of Monu Kadyan and Bikash Bhattacharjya, *Integral mixed circulant
graphs* (`arXiv:2106.01261`):

1. **Eigenvalue formulas and symmetries**: definitions and symmetry properties of
   `simpleCirculantEig`, `orientedCirculantEig`, and `mixedCirculantEig`, linkage between
   `orientedCirculantEig` and `sineSum`, characteristic polynomial factorization and Hermitian
   spectrum / integrality characterizations for mixed, simple, and oriented circulant graphs,
   including the root-of-unity criterion for oriented circulant graphs.
2. **Wasin So's divisor lemmas and integral circulant graph theorem**: disjoint union decomposition
   of `M_n(d)` into `G_n(hd)`, integrality of root-of-unity sums over `G_n(d)` via Ramanujan
   exponential sums, and a full proof of Wasin So's characterization of integral simple circulant
   graphs via cyclotomic irreducibility and Vandermonde invertibility.
3. **Splitting lemma**: a mixed circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian
   integral if and only if both its symmetric part `\mathrm{Circ}(\mathbb{Z}_n,
   C \setminus \overline{C})` and its skew-symmetric part `\mathrm{Circ}(\mathbb{Z}_n,
   \overline{C})` are Hermitian integral.

## Main declarations

- `Papers.arxiv_2106_01261.simpleCirculantEig`,
  `Papers.arxiv_2106_01261.orientedCirculantEig`,
  `Papers.arxiv_2106_01261.mixedCirculantEig`
- `Papers.arxiv_2106_01261.charpoly_hermitianAdjMatrix_mixedCirculantGraph`,
  `Papers.arxiv_2106_01261.hermitianSpectrum_mixedCirculantGraph_map_ofReal`,
  `Papers.arxiv_2106_01261.isHermitianIntegral_mixedCirculantGraph_iff`
- `Papers.arxiv_2106_01261.charpoly_hermitianAdjMatrix_simpleCirculantGraph`,
  `Papers.arxiv_2106_01261.isHermitianIntegral_simpleCirculantGraph_iff`
- `Papers.arxiv_2106_01261.charpoly_hermitianAdjMatrix_orientedCirculantGraph`,
  `Papers.arxiv_2106_01261.isHermitianIntegral_orientedCirculantGraph_iff`,
  `Papers.arxiv_2106_01261.orientedCirculant_integral_iff_roots_of_unity`
- `Papers.arxiv_2106_01261.mSet_eq_biUnion_gSet`,
  `Papers.arxiv_2106_01261.pairwiseDisjoint_gSet_mul`
- `Papers.arxiv_2106_01261.sum_gSet_primRoot_pow_eq_ramanujanExpSum`,
  `Papers.arxiv_2106_01261.sum_gSet_pow_mem_range_intCast`
- `Papers.arxiv_2106_01261.isHermitianIntegral_simpleCirculant_iff`
- `Papers.arxiv_2106_01261.isHermitianIntegral_mixedCirculant_iff_parts`

## Source correspondence

- `Mixed_circulant_20May.tex` (Section 2, lines 106–178):
  - `\label{iocg03}`: `charpoly_hermitianAdjMatrix_mixedCirculantGraph`,
    `hermitianSpectrum_mixedCirculantGraph_map_ofReal`,
    `isHermitianIntegral_mixedCirculantGraph_iff`.
  - Symmetry remarks (line 138): `simpleCirculantEig_sub`, `orientedCirculantEig_sub`,
    `mixedCirculantEig_sub`.
  - `\label{iocg01}`: `charpoly_hermitianAdjMatrix_simpleCirculantGraph`,
    `hermitianSpectrum_simpleCirculantGraph_map_ofReal`,
    `isHermitianIntegral_simpleCirculantGraph_iff`.
  - `\label{iocg02}` and root-of-unity remark (line 175):
    `charpoly_hermitianAdjMatrix_orientedCirculantGraph`,
    `hermitianSpectrum_orientedCirculantGraph_map_ofReal`,
    `isHermitianIntegral_orientedCirculantGraph_iff`,
    `orientedCirculant_integral_iff_roots_of_unity`.
  - `\label{icg1}`: `mSet_eq_biUnion_gSet`, `pairwiseDisjoint_gSet_mul`.
  - `\label{icg2}`: `sum_gSet_primRoot_pow_eq_ramanujanExpSum`, `sum_gSet_pow_mem_range_intCast`.
  - `\label{2006integral}`: `isHermitianIntegral_simpleCirculant_iff`.
  - `\label{iocg24}`: `isHermitianIntegral_mixedCirculant_iff_parts`.

## Formalization Notes

None for Section 2.
-/

public section

open scoped BigOperators Polynomial ComplexConjugate

namespace Papers.arxiv_2106_01261

/-! ### 1. Eigenvalue Formulas and Symmetries -/

section EigenvalueDefs

private lemma primRoot_pow_mul_sub {n j m : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    primRoot n ^ ((n - j) * m) = (primRoot n ^ (j * m))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, ← add_mul, Nat.sub_add_cancel hj, pow_mul, primRoot_pow_self hn, one_pow]

private lemma primRoot_pow_mul_val_neg {n : ℕ} (hn : 0 < n) (j : ℕ) (k : ZMod n) :
    primRoot n ^ (j * (-k).val) = (primRoot n ^ (j * k.val))⁻¹ := by
  have : NeZero n := ⟨hn.ne'⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, ← mul_add, primRoot_pow_eq_one_iff hn]
  have h0 : (((-k).val + k.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
  exact dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ n).mp h0) j

private lemma primRoot_zero_eq_one : primRoot 0 = 1 := by
  simp [primRoot_def]

/-- The `j`-th eigenvalue `\lambda_j = \sum_{k \in C} w_n^{j k}` of a simple circulant graph with
symbol set `C ⊆ ZMod n`. -/
noncomputable def simpleCirculantEig (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) : ℂ :=
  ∑ k ∈ C, primRoot n ^ (j * k.val)

theorem simpleCirculantEig_def (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    simpleCirculantEig n C j = ∑ k ∈ C, primRoot n ^ (j * k.val) := by
  unfold simpleCirculantEig; rfl

@[simp]
theorem simpleCirculantEig_empty (n j : ℕ) : simpleCirculantEig n ∅ j = 0 := by
  simp [simpleCirculantEig_def]

/-- Periodicity of `simpleCirculantEig` modulo `n`. -/
theorem simpleCirculantEig_mod (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    simpleCirculantEig n C (j % n) = simpleCirculantEig n C j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  rw [simpleCirculantEig_def, simpleCirculantEig_def]
  exact Finset.sum_congr rfl fun k _ ↦
    primRoot_pow_eq_of_modEq hn ((Nat.mod_modEq j n).mul_right k.val)

/-- For a symmetric symbol set `C ⊆ ZMod n`, `simpleCirculantEig n C j` is fixed by complex
conjugation. -/
theorem conj_simpleCirculantEig {n : ℕ} {C : Finset (ZMod n)} (hC : IsSymmZMod C) (j : ℕ) :
    starRingEnd ℂ (simpleCirculantEig n C j) = simpleCirculantEig n C j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [simpleCirculantEig_def, primRoot_zero_eq_one]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  rw [isSymmZMod_iff] at hC
  rw [simpleCirculantEig_def, map_sum]
  refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hC k hk)
    (fun _ _ _ _ h ↦ neg_injective h) (fun k hk ↦ ⟨-k, hC k hk, neg_neg k⟩) (fun k _ ↦ ?_)
  rw [conj_primRoot_pow, primRoot_pow_mul_val_neg hn j k]

/-- For a symmetric symbol set `C ⊆ ZMod n`, `simpleCirculantEig n C j` is real. -/
theorem simpleCirculantEig_real {n : ℕ} {C : Finset (ZMod n)} (hC : IsSymmZMod C) (j : ℕ) :
    (simpleCirculantEig n C j).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_simpleCirculantEig hC j)

/-- Symmetry `\lambda_{n - j} = \lambda_j` for a symmetric symbol set `C ⊆ ZMod n` and `j ≤ n`. -/
theorem simpleCirculantEig_sub {n : ℕ} {C : Finset (ZMod n)} (hC : IsSymmZMod C)
    {j : ℕ} (hj : j ≤ n) :
    simpleCirculantEig n C (n - j) = simpleCirculantEig n C j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; rfl
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  rw [isSymmZMod_iff] at hC
  rw [simpleCirculantEig_def, simpleCirculantEig_def]
  refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hC k hk)
    (fun _ _ _ _ h ↦ neg_injective h) (fun k hk ↦ ⟨-k, hC k hk, neg_neg k⟩) (fun k _ ↦ ?_)
  rw [primRoot_pow_mul_sub hn hj, primRoot_pow_mul_val_neg hn j k]

/-- The `j`-th eigenvalue `\mu_j = i \sum_{k \in C} (w_n^{j k} - w_n^{-j k})` of an oriented
circulant graph with symbol set `C ⊆ ZMod n`. -/
noncomputable def orientedCirculantEig (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) : ℂ :=
  Complex.I * ∑ k ∈ C, (primRoot n ^ (j * k.val) - (primRoot n ^ (j * k.val))⁻¹)

theorem orientedCirculantEig_def (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    orientedCirculantEig n C j =
      Complex.I * ∑ k ∈ C, (primRoot n ^ (j * k.val) - (primRoot n ^ (j * k.val))⁻¹) := by
  unfold orientedCirculantEig; rfl

@[simp]
theorem orientedCirculantEig_empty (n j : ℕ) : orientedCirculantEig n ∅ j = 0 := by
  simp [orientedCirculantEig_def]

@[simp]
theorem orientedCirculantEig_zero (n : ℕ) (C : Finset (ZMod n)) :
    orientedCirculantEig n C 0 = 0 := by
  simp [orientedCirculantEig_def]

/-- Periodicity of `orientedCirculantEig` modulo `n`. -/
theorem orientedCirculantEig_mod (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    orientedCirculantEig n C (j % n) = orientedCirculantEig n C j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  rw [orientedCirculantEig_def, orientedCirculantEig_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [primRoot_pow_eq_of_modEq hn ((Nat.mod_modEq j n).mul_right k.val)]

/-- Antisymmetry `\mu_{n - j} = -\mu_j` of oriented circulant eigenvalues for `j ≤ n`. -/
theorem orientedCirculantEig_sub {n : ℕ} (C : Finset (ZMod n)) {j : ℕ} (hj : j ≤ n) :
    orientedCirculantEig n C (n - j) = -orientedCirculantEig n C j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  rw [orientedCirculantEig_def, orientedCirculantEig_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [primRoot_pow_mul_sub hn hj, inv_inv, neg_sub]

/-- Relation `\mu_j = -s_n^{C}(j)` linking `orientedCirculantEig` with the Ramanujan-type sine sum
`sineSum`. -/
theorem orientedCirculantEig_eq_neg_sineSum (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    orientedCirculantEig n C j = -(sineSum n C j : ℂ) := by
  rw [orientedCirculantEig_def, ofReal_sineSum_eq_sum_primRoot, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm j k.val, div_eq_mul_inv, Complex.inv_I]
  ring

/-- The `j`-th eigenvalue `\gamma_j = \lambda_j + \mu_j` of the mixed circulant graph
`\mathrm{Circ}(\mathbb{Z}_n, C)`. -/
noncomputable def mixedCirculantEig (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) : ℂ :=
  simpleCirculantEig n (symmPart C) j + orientedCirculantEig n (skewPart C) j

theorem mixedCirculantEig_def (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    mixedCirculantEig n C j =
      simpleCirculantEig n (symmPart C) j + orientedCirculantEig n (skewPart C) j := by
  unfold mixedCirculantEig; rfl

/-- For a symmetric symbol set `C`, `mixedCirculantEig n C j` reduces to `simpleCirculantEig`. -/
theorem mixedCirculantEig_eq_simpleCirculantEig {n : ℕ} {C : Finset (ZMod n)}
    (hC : IsSymmZMod C) (j : ℕ) :
    mixedCirculantEig n C j = simpleCirculantEig n C j := by
  rw [mixedCirculantEig_def, symmPart_eq_self_of_isSymmZMod hC,
    skewPart_eq_empty_of_isSymmZMod hC, orientedCirculantEig_empty, add_zero]

/-- For a skew-symmetric symbol set `C`, `mixedCirculantEig n C j` reduces to
`orientedCirculantEig`. -/
theorem mixedCirculantEig_eq_orientedCirculantEig {n : ℕ} {C : Finset (ZMod n)}
    (hC : IsSkewSymmZMod C) (j : ℕ) :
    mixedCirculantEig n C j = orientedCirculantEig n C j := by
  rw [mixedCirculantEig_def, symmPart_eq_empty_of_isSkewSymmZMod hC,
    skewPart_eq_self_of_isSkewSymmZMod hC, simpleCirculantEig_empty, zero_add]

/-- Periodicity of `mixedCirculantEig` modulo `n`. -/
theorem mixedCirculantEig_mod (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    mixedCirculantEig n C (j % n) = mixedCirculantEig n C j := by
  rw [mixedCirculantEig_def, mixedCirculantEig_def, simpleCirculantEig_mod,
    orientedCirculantEig_mod]

/-- Reflection identity `\gamma_{n - j} = \lambda_j - \mu_j` for `j ≤ n`. -/
theorem mixedCirculantEig_sub {n : ℕ} (C : Finset (ZMod n)) {j : ℕ} (hj : j ≤ n) :
    mixedCirculantEig n C (n - j) =
      simpleCirculantEig n (symmPart C) j - orientedCirculantEig n (skewPart C) j := by
  rw [mixedCirculantEig_def, simpleCirculantEig_sub (isSymmZMod_symmPart C) hj,
    orientedCirculantEig_sub (skewPart C) hj, sub_eq_add_neg]

end EigenvalueDefs

/-! ### 2. Characteristic Polynomial and Spectrum of Mixed, Simple, and Oriented Circulants -/

section CirculantSpectrum

private lemma circulantCoeff_split {n : ℕ} (C : Finset (ZMod n)) (x : ZMod n) :
    circulantCoeff n C x =
      (if x ∈ symmPart C then (1 : ℂ) else 0) +
      (if x ∈ skewPart C then Complex.I else 0) +
      (if -x ∈ skewPart C then -Complex.I else 0) := by
  rw [circulantCoeff_def]
  simp only [mem_symmPart, mem_skewPart, neg_neg]
  by_cases hx : x ∈ C <;> by_cases hnx : -x ∈ C <;> simp [hx, hnx]

private lemma sum_circulantCoeff_primRoot_pow {n : ℕ} [NeZero n] (C : Finset (ZMod n)) (j : ℕ) :
    ∑ l : Fin n, circulantCoeff n C (l : ZMod n) * (primRoot n ^ j) ^ (l : ℕ) =
      mixedCirculantEig n C j := by
  have hn : 0 < n := NeZero.pos n
  have hsum_zmod :
      ∑ l : Fin n, circulantCoeff n C (l : ZMod n) * (primRoot n ^ j) ^ (l : ℕ) =
        ∑ x : ZMod n, circulantCoeff n C x * primRoot n ^ (j * x.val) := by
    refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun l ↦ ?_
    have hl : (ZMod.finEquiv n).toEquiv l = ((l : ℕ) : ZMod n) := by
      cases n with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        apply ZMod.val_injective (m + 1)
        rw [ZMod.val_natCast_of_lt l.isLt]
        rfl
    rw [hl, ZMod.val_natCast_of_lt l.isLt, pow_mul]
  rw [hsum_zmod]
  simp_rw [circulantCoeff_split C, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ x : ZMod n, (if x ∈ symmPart C then (1 : ℂ) else 0) * primRoot n ^ (j * x.val) =
      simpleCirculantEig n (symmPart C) j := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
      simpleCirculantEig_def]
  have h2 : ∑ x : ZMod n, (if x ∈ skewPart C then Complex.I else 0) * primRoot n ^ (j * x.val) =
      Complex.I * ∑ x ∈ skewPart C, primRoot n ^ (j * x.val) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have h3 : ∑ x : ZMod n,
        (if -x ∈ skewPart C then -Complex.I else 0) * primRoot n ^ (j * x.val) =
      -(Complex.I * ∑ x ∈ skewPart C, (primRoot n ^ (j * x.val))⁻¹) := by
    have hreidx :
        ∑ x : ZMod n, (if -x ∈ skewPart C then -Complex.I else 0) * primRoot n ^ (j * x.val) =
          ∑ x : ZMod n, (if x ∈ skewPart C then -Complex.I else 0) * primRoot n ^ (j * (-x).val) :=
      Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun x ↦ by simp
    rw [hreidx]
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun x _ ↦ primRoot_pow_mul_val_neg hn j x
  rw [h1, h2, h3, mixedCirculantEig_def, orientedCirculantEig_def, add_assoc]
  congr 1
  rw [Finset.sum_sub_distrib, mul_sub, sub_eq_add_neg]

/-- Characteristic polynomial factorization of the Hermitian adjacency matrix of a mixed circulant
graph `\mathrm{Circ}(\mathbb{Z}_n, C)`. -/
theorem charpoly_hermitianAdjMatrix_mixedCirculantGraph {n : ℕ} [NeZero n]
    (C : Finset (ZMod n)) :
    (hermitianAdjMatrix (mixedCirculantGraph n C)).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (mixedCirculantEig n C j.val)) := by
  let a : Fin n → ℂ := fun l ↦ circulantCoeff n C (l : ZMod n)
  let b : Fin n → ℂ[X] := fun l ↦ (if l = 0 then Polynomial.X else 0) - Polynomial.C (a l)
  have hre : (hermitianAdjMatrix (mixedCirculantGraph n C)).charpoly =
      (Matrix.rowCirculant a).charpoly := by
    rw [← hermitianAdjMatrix_mixedCirculantGraph_reindex C, Matrix.charpoly_reindex]
  have hcharmat : (Matrix.rowCirculant a).charmatrix = Matrix.rowCirculant b := by
    ext i j
    simp only [Matrix.charmatrix_apply, Matrix.rowCirculant_apply, Matrix.diagonal_apply, b,
      sub_eq_zero, eq_comm]
  have hε : IsPrimitiveRoot (Polynomial.C (primRoot n)) n :=
    (isPrimitiveRoot_primRoot (NeZero.ne n)).map_of_injective Polynomial.C_injective
  rw [hre, Matrix.charpoly, hcharmat, Matrix.det_rowCirculant_eq_prod_eval hε b]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Matrix.eval_circulantPoly]
  have hsplit : ∑ l : Fin n, b l * (Polynomial.C (primRoot n) ^ (j : ℕ)) ^ (l : ℕ) =
      (∑ l : Fin n, (if l = 0 then Polynomial.X else 0) *
        Polynomial.C ((primRoot n ^ (j : ℕ)) ^ (l : ℕ))) -
      (∑ l : Fin n, Polynomial.C (a l * (primRoot n ^ (j : ℕ)) ^ (l : ℕ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [b, ← map_pow, map_mul, sub_mul]
  rw [hsplit]
  have hX : ∑ l : Fin n, (if l = 0 then Polynomial.X else 0) *
      Polynomial.C ((primRoot n ^ (j : ℕ)) ^ (l : ℕ)) = Polynomial.X := by
    rw [Finset.sum_eq_single (0 : Fin n)]
    · simp
    · intro l _ hl; simp [hl]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hX, ← map_sum, sum_circulantCoeff_primRoot_pow C j.val]

/-- The complexified Hermitian spectrum of `\mathrm{Circ}(\mathbb{Z}_n, C)` equals the multiset of
`mixedCirculantEig n C j` over `j : Fin n`. -/
theorem hermitianSpectrum_mixedCirculantGraph_map_ofReal {n : ℕ} [NeZero n]
    (C : Finset (ZMod n)) :
    (hermitianSpectrum (mixedCirculantGraph n C)).map Complex.ofReal =
      (Finset.univ : Finset (Fin n)).val.map (fun j ↦ mixedCirculantEig n C j.val) := by
  rw [← charpoly_roots_hermitianAdjMatrix, charpoly_hermitianAdjMatrix_mixedCirculantGraph]
  have hne : (∏ j : Fin n, (Polynomial.X - Polynomial.C (mixedCirculantEig n C j.val))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]
  simp

/-- A mixed circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian integral if and only if
every `mixedCirculantEig n C j` is an integer. -/
theorem isHermitianIntegral_mixedCirculantGraph_iff {n : ℕ} [NeZero n] (C : Finset (ZMod n)) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔
      ∀ j : Fin n, ∃ m : ℤ, mixedCirculantEig n C j.val = (m : ℂ) := by
  rw [isHermitianIntegral_iff_roots_charpoly, charpoly_roots_hermitianAdjMatrix,
    hermitianSpectrum_mixedCirculantGraph_map_ofReal]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  exact ⟨fun h j ↦ h _ ⟨j, rfl⟩, fun h _ ⟨j, hj⟩ ↦ hj ▸ h j⟩

/-- Characteristic polynomial factorization of a simple circulant graph `\mathrm{Circ}(\mathbb{Z}_n,
C)` with symmetric symbol set `C`. -/
theorem charpoly_hermitianAdjMatrix_simpleCirculantGraph {n : ℕ} [NeZero n]
    {C : Finset (ZMod n)} (hC : IsSymmZMod C) :
    (hermitianAdjMatrix (mixedCirculantGraph n C)).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (simpleCirculantEig n C j.val)) := by
  rw [charpoly_hermitianAdjMatrix_mixedCirculantGraph]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [mixedCirculantEig_eq_simpleCirculantEig hC]

/-- The complexified Hermitian spectrum of a simple circulant graph equals the multiset of
`simpleCirculantEig n C j` over `j : Fin n`. -/
theorem hermitianSpectrum_simpleCirculantGraph_map_ofReal {n : ℕ} [NeZero n]
    {C : Finset (ZMod n)} (hC : IsSymmZMod C) :
    (hermitianSpectrum (mixedCirculantGraph n C)).map Complex.ofReal =
      (Finset.univ : Finset (Fin n)).val.map (fun j ↦ simpleCirculantEig n C j.val) := by
  rw [hermitianSpectrum_mixedCirculantGraph_map_ofReal]
  exact Multiset.map_congr rfl fun j _ ↦ mixedCirculantEig_eq_simpleCirculantEig hC j.val

/-- A simple circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian integral if and only if
every `simpleCirculantEig n C j` is an integer. -/
theorem isHermitianIntegral_simpleCirculantGraph_iff {n : ℕ} [NeZero n]
    {C : Finset (ZMod n)} (hC : IsSymmZMod C) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔
      ∀ j : Fin n, ∃ m : ℤ, simpleCirculantEig n C j.val = (m : ℂ) := by
  rw [isHermitianIntegral_mixedCirculantGraph_iff]
  simp_rw [mixedCirculantEig_eq_simpleCirculantEig hC]

/-- Characteristic polynomial factorization of an oriented circulant graph
`\mathrm{Circ}(\mathbb{Z}_n, C)` with skew-symmetric symbol set `C`. -/
theorem charpoly_hermitianAdjMatrix_orientedCirculantGraph {n : ℕ} [NeZero n]
    {C : Finset (ZMod n)} (hC : IsSkewSymmZMod C) :
    (hermitianAdjMatrix (mixedCirculantGraph n C)).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (orientedCirculantEig n C j.val)) := by
  rw [charpoly_hermitianAdjMatrix_mixedCirculantGraph]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [mixedCirculantEig_eq_orientedCirculantEig hC]

/-- The complexified Hermitian spectrum of an oriented circulant graph equals the multiset of
`orientedCirculantEig n C j` over `j : Fin n`. -/
theorem hermitianSpectrum_orientedCirculantGraph_map_ofReal {n : ℕ} [NeZero n]
    {C : Finset (ZMod n)} (hC : IsSkewSymmZMod C) :
    (hermitianSpectrum (mixedCirculantGraph n C)).map Complex.ofReal =
      (Finset.univ : Finset (Fin n)).val.map (fun j ↦ orientedCirculantEig n C j.val) := by
  rw [hermitianSpectrum_mixedCirculantGraph_map_ofReal]
  exact Multiset.map_congr rfl fun j _ ↦ mixedCirculantEig_eq_orientedCirculantEig hC j.val

/-- An oriented circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian integral if and only
if every `orientedCirculantEig n C j` is an integer. -/
theorem isHermitianIntegral_orientedCirculantGraph_iff {n : ℕ} [NeZero n]
    {C : Finset (ZMod n)} (hC : IsSkewSymmZMod C) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔
      ∀ j : Fin n, ∃ m : ℤ, orientedCirculantEig n C j.val = (m : ℂ) := by
  rw [isHermitianIntegral_mixedCirculantGraph_iff]
  simp_rw [mixedCirculantEig_eq_orientedCirculantEig hC]

/-- Root-of-unity characterization of Hermitian integrality for an oriented circulant graph:
`\mathrm{Circ}(\mathbb{Z}_n, C)` is integral iff `i \sum_{k \in C} (x^k - x^{n - k}) \in \mathbb{Z}`
for every `n`-th root of unity `x` (`x ^ n = 1`). -/
theorem orientedCirculant_integral_iff_roots_of_unity {n : ℕ} [NeZero n]
    {C : Finset (ZMod n)} (hC : IsSkewSymmZMod C) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔
      ∀ x : ℂ, x ^ n = 1 →
        ∃ m : ℤ, Complex.I * ∑ k ∈ C, (x ^ k.val - x ^ (n - k.val)) = (m : ℂ) := by
  rw [isHermitianIntegral_orientedCirculantGraph_iff hC]
  have hinv : ∀ {x : ℂ}, x ^ n = 1 → ∀ k : ZMod n, x ^ (n - k.val) = (x ^ k.val)⁻¹ := by
    intro x hx k
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel (ZMod.val_lt k).le, hx]
  constructor
  · intro h x hx
    obtain ⟨t, ht_lt, rfl⟩ :=
      (isPrimitiveRoot_primRoot (NeZero.ne n)).eq_pow_of_pow_eq_one hx
    obtain ⟨m, hm⟩ := h ⟨t, ht_lt⟩
    refine ⟨m, ?_⟩
    rw [← hm, orientedCirculantEig_def]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hinv hx k, ← pow_mul]
  · intro h j
    have hpow : (primRoot n ^ j.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, primRoot_pow_self (NeZero.pos n), one_pow]
    obtain ⟨m, hm⟩ := h (primRoot n ^ j.val) hpow
    refine ⟨m, ?_⟩
    rw [orientedCirculantEig_def, ← hm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hinv hpow k, ← pow_mul]

end CirculantSpectrum

/-! ### 3. Wasin So's Divisor Lemmas and Integral Circulant Graph Theorem -/

section WasinSo

/-- Decomposition `M_n(d) = \bigcup_{h \mid g} G_n(h d)` whenever `n = d * g`. -/
theorem mSet_eq_biUnion_gSet {n d g : ℕ} (hn : n = d * g) :
    mSet n d = g.divisors.biUnion (fun h ↦ gSet n (h * d)) := by
  ext k
  simp only [mem_mSet, Finset.mem_biUnion, Nat.mem_divisors, mem_gSet]
  constructor
  · rintro ⟨hk0, hkn, hdk⟩
    have hg0 : g ≠ 0 := by intro h; rw [h, mul_zero] at hn; omega
    obtain ⟨m, rfl⟩ := hdk
    refine ⟨Nat.gcd m g, ⟨Nat.gcd_dvd_right m g, hg0⟩, hk0, hkn, ?_⟩
    rw [hn, Nat.gcd_mul_left, mul_comm]
  · rintro ⟨h, ⟨_, _⟩, hk0, hkn, hgcd⟩
    exact ⟨hk0, hkn, dvd_trans (dvd_mul_left d h) (hgcd ▸ Nat.gcd_dvd_left k n)⟩

/-- The sets `G_n(h d)` for `h \in g.\mathrm{divisors}` are pairwise disjoint. -/
theorem pairwiseDisjoint_gSet_mul (n d g : ℕ) :
    Set.PairwiseDisjoint (g.divisors : Set ℕ) (fun h ↦ gSet n (h * d)) := by
  intro h₁ _ h₂ _ hne
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [mul_zero]
    have hempty : gSet n 0 = ∅ := by
      ext k
      simp only [mem_gSet, Finset.notMem_empty, iff_false, not_and]
      intro hk _ hgcd
      exact Nat.ne_of_gt hk (Nat.gcd_eq_zero_iff.mp hgcd).1
    rw [hempty]
    exact Finset.disjoint_empty_left ∅
  · exact disjoint_gSet fun heq ↦ hne (mul_left_injective₀ hd0 heq)

/-- For a proper divisor `d` of `n` and any `t : ℕ`, the root-of-unity sum over `G_n(d)` equals
the exponential Ramanujan sum `c_{n / d}(t)`. -/
theorem sum_gSet_primRoot_pow_eq_ramanujanExpSum {n d : ℕ} (hd : d ∣ n) (hd_lt : d < n) (t : ℕ) :
    ∑ q ∈ gSet n d, (primRoot n ^ t) ^ q = Complex.ramanujanExpSum (n / d) t := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le d) hd_lt
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn0
  have hnd2 : 2 ≤ n / d := by
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    by_contra hlt
    have := Nat.mul_le_mul_left d (show n / d ≤ 1 by omega)
    omega
  rw [gSet_eq_image_mul hd hd0, Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hd0.ne' h),
    gSet_one_eq_Icc_filter hnd2, Complex.ramanujanExpSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hexp : (primRoot n ^ t) ^ (d * a) = (primRoot n ^ d) ^ (a * t) := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [hexp, primRoot_pow_mul_div hn0 hd, primRoot_def]

/-- For a proper divisor `d` of `n` and any complex `n`-th root of unity `x`, the sum
`\sum_{q \in G_n(d)} x^q` lies in the range of `\mathbb{Z} \to \mathbb{C}`. -/
theorem sum_gSet_pow_mem_range_intCast {n d : ℕ} (hd : d ∣ n) (hd_lt : d < n)
    {x : ℂ} (hx : x ^ n = 1) :
    (∑ q ∈ gSet n d, x ^ q) ∈ (Int.castRingHom ℂ).range := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨t, _, rfl⟩ := (isPrimitiveRoot_primRoot (NeZero.ne n)).eq_pow_of_pow_eq_one hx
  rw [sum_gSet_primRoot_pow_eq_ramanujanExpSum hd hd_lt t]
  exact Complex.ramanujanExpSum_mem_range_intCast (n / d) t

private noncomputable def dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vandermonde (fun s : Fin n ↦ primRoot n ^ (s : ℕ))

private lemma det_dftMatrix_ne_zero {n : ℕ} [NeZero n] : (dftMatrix n).det ≠ 0 := by
  rw [dftMatrix, Matrix.det_vandermonde_ne_zero_iff]
  intro s₁ s₂ h
  exact Fin.ext ((isPrimitiveRoot_primRoot (NeZero.ne n)).pow_inj s₁.isLt s₂.isLt h)

private lemma dftMatrix_mulVec_injective {n : ℕ} [NeZero n] :
    Function.Injective (dftMatrix n).mulVec := by
  intro x y hxy
  have hdet : IsUnit (dftMatrix n).det := isUnit_iff_ne_zero.mpr det_dftMatrix_ne_zero
  have h := congrArg (dftMatrix n)⁻¹.mulVec hxy
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using h

private def ratDftSubmodule (n : ℕ) : Submodule ℚ (Fin n → ℚ) where
  carrier := { x | ∀ s : Fin n,
    (dftMatrix n).mulVec (fun t ↦ (x t : ℂ)) s ∈ (algebraMap ℚ ℂ).range }
  add_mem' {x y} hx hy s := by
    have hadd : (fun t : Fin n ↦ ((x + y) t : ℂ)) =
        (fun t ↦ (x t : ℂ)) + (fun t ↦ (y t : ℂ)) := by ext t; simp
    rw [hadd, Matrix.mulVec_add, Pi.add_apply]
    exact (algebraMap ℚ ℂ).range.add_mem (hx s) (hy s)
  zero_mem' s := by
    have hzero : (fun t : Fin n ↦ ((0 : Fin n → ℚ) t : ℂ)) = 0 := by ext t; simp
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
    exact (algebraMap ℚ ℂ).range.zero_mem
  smul_mem' c {x} hx s := by
    have hsmul : (fun t : Fin n ↦ ((c • x) t : ℂ)) = (c : ℂ) • (fun t ↦ (x t : ℂ)) := by
      ext t; simp
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (algebraMap ℚ ℂ).range.mul_mem ⟨c, rfl⟩ (hx s)

private def gcdConstSubmodule (n : ℕ) : Submodule ℚ (Fin n → ℚ) where
  carrier := { v | ∀ s₁ s₂ : Fin n, Nat.gcd s₁.val n = Nat.gcd s₂.val n → v s₁ = v s₂ }
  add_mem' {x y} hx hy s₁ s₂ h := by simp [hx s₁ s₂ h, hy s₁ s₂ h]
  zero_mem' _ _ _ := rfl
  smul_mem' c {x} hx s₁ s₂ h := by simp [hx s₁ s₂ h]

private def gcdIndicator (n d : ℕ) : Fin n → ℚ :=
  fun t ↦ if Nat.gcd t.val n = d then 1 else 0

private lemma gcdIndicator_mem_ratDftSubmodule {n d : ℕ} [NeZero n] (hd : d ∈ n.divisors) :
    gcdIndicator n d ∈ ratDftSubmodule n := by
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_le : d ≤ n := Nat.le_of_dvd (NeZero.pos n) hdvd
  intro s
  have hmul : (dftMatrix n).mulVec (fun t ↦ (gcdIndicator n d t : ℂ)) s =
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ Nat.gcd t.val n = d),
        (primRoot n ^ (s : ℕ)) ^ (t : ℕ) := by
    simp only [Matrix.mulVec, dotProduct, dftMatrix, Matrix.vandermonde_apply, gcdIndicator,
      apply_ite (Rat.cast (K := ℂ)), Rat.cast_one, Rat.cast_zero, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
  rw [hmul]
  rcases eq_or_lt_of_le hd_le with hd_eq | hd_lt
  · subst hd_eq
    have hfilt : Finset.univ.filter (fun t : Fin d ↦ Nat.gcd t.val d = d) = {0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hgcd ↦ Fin.ext (Nat.eq_zero_of_dvd_of_lt
          (Nat.gcd_eq_right_iff_dvd.mp hgcd) t.isLt),
        fun h ↦ by subst h; simp⟩
    rw [hfilt, Finset.sum_singleton]
    exact ⟨1, by simp⟩
  · have hsum_gSet :
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ Nat.gcd t.val n = d),
          (primRoot n ^ (s : ℕ)) ^ (t : ℕ) =
        ∑ q ∈ gSet n d, (primRoot n ^ (s : ℕ)) ^ q := by
      refine Finset.sum_bij (fun t _ ↦ t.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
      · intro t ht
        have hgcd : Nat.gcd t.val n = d := (Finset.mem_filter.mp ht).2
        have ht_pos : 0 < t.val := by
          by_contra h0
          have ht0 : t.val = 0 := by omega
          rw [ht0, Nat.gcd_zero_left] at hgcd
          omega
        exact mem_gSet.mpr ⟨ht_pos, t.isLt, hgcd⟩
      · intro q hq
        rcases mem_gSet.mp hq with ⟨_, hqn, hgcd⟩
        exact ⟨⟨q, hqn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgcd⟩, rfl⟩
    rw [hsum_gSet]
    have hpow : (primRoot n ^ (s : ℕ)) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, primRoot_pow_self (NeZero.pos n), one_pow]
    obtain ⟨m, hm⟩ := sum_gSet_pow_mem_range_intCast hdvd hd_lt hpow
    exact ⟨(m : ℚ), by simpa using hm⟩

private lemma gcdConstSubmodule_le_ratDftSubmodule {n : ℕ} [NeZero n] :
    gcdConstSubmodule n ≤ ratDftSubmodule n := by
  intro v hv
  have hdecomp : v = ∑ d ∈ n.divisors,
      v ⟨d % n, Nat.mod_lt d (NeZero.pos n)⟩ • gcdIndicator n d := by
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gcdIndicator]
    have hg_mem : Nat.gcd t.val n ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right t.val n, NeZero.ne n⟩
    rw [Finset.sum_eq_single (Nat.gcd t.val n)]
    · simp only [↓reduceIte, mul_one]
      apply hv
      rw [← Nat.gcd_rec, Nat.gcd_eq_right (Nat.gcd_dvd_right t.val n)]
    · intro d _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hg_mem hnot
  rw [hdecomp]
  exact Submodule.sum_mem _ fun d hd ↦
    Submodule.smul_mem _ _ (gcdIndicator_mem_ratDftSubmodule hd)

private lemma dft_rat_const_on_gcd {n : ℕ} [NeZero n] {x y : Fin n → ℚ}
    (hxy : ∀ s : Fin n, (dftMatrix n).mulVec (fun t ↦ (x t : ℂ)) s = (y s : ℂ))
    {s₁ s₂ : Fin n} (hgcd : Nat.gcd s₁.val n = Nat.gcd s₂.val n) :
    y s₁ = y s₂ := by
  set d := Nat.gcd s₁.val n
  have hd_dvd : d ∣ n := Nat.gcd_dvd_right s₁.val n
  have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd_dvd)
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (NeZero.ne n)))
  have hprim : IsPrimitiveRoot (primRoot n) n := isPrimitiveRoot_primRoot (NeZero.ne n)
  have hζ₁ : IsPrimitiveRoot (primRoot n ^ s₁.val) (n / d) := by
    have h := hprim.pow_div_gcd s₁.val (Nat.gcd_ne_zero_left (NeZero.ne n))
    rwa [Nat.gcd_comm] at h
  have hζ₂ : IsPrimitiveRoot (primRoot n ^ s₂.val) (n / d) := by
    have h := hprim.pow_div_gcd s₂.val (Nat.gcd_ne_zero_left (NeZero.ne n))
    rwa [Nat.gcd_comm, ← hgcd] at h
  let P : ℚ[X] :=
    (∑ t : Fin n, Polynomial.C (x t) * Polynomial.X ^ (t : ℕ)) - Polynomial.C (y s₁)
  have haeval : ∀ s : Fin n, Polynomial.aeval (primRoot n ^ s.val) P = (y s : ℂ) - (y s₁ : ℂ) := by
    intro s
    have hsum : Polynomial.aeval (primRoot n ^ s.val)
        (∑ t : Fin n, Polynomial.C (x t) * Polynomial.X ^ (t : ℕ)) =
        (dftMatrix n).mulVec (fun t ↦ (x t : ℂ)) s := by
      simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Matrix.mulVec, dotProduct, dftMatrix, Matrix.vandermonde_apply, eq_ratCast]
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    simp only [P, map_sub, hsum, hxy s, Polynomial.aeval_C, eq_ratCast]
  have hP₁ : Polynomial.aeval (primRoot n ^ s₁.val) P = 0 := by rw [haeval s₁, sub_self]
  have hmin₁ : Polynomial.cyclotomic (n / d) ℚ = minpoly ℚ (primRoot n ^ s₁.val) :=
    Polynomial.cyclotomic_eq_minpoly_rat hζ₁ hm_pos
  have hmin₂ : Polynomial.cyclotomic (n / d) ℚ = minpoly ℚ (primRoot n ^ s₂.val) :=
    Polynomial.cyclotomic_eq_minpoly_rat hζ₂ hm_pos
  obtain ⟨Q, hQ⟩ := hmin₁ ▸ minpoly.dvd ℚ (primRoot n ^ s₁.val) hP₁
  have hP₂ : Polynomial.aeval (primRoot n ^ s₂.val) P = 0 := by
    rw [hQ, map_mul, hmin₂, minpoly.aeval, zero_mul]
  rw [haeval s₂, sub_eq_zero] at hP₂
  exact (Rat.cast_injective hP₂).symm

private noncomputable def ratDftMap (n : ℕ) [NeZero n] :
    ratDftSubmodule n →ₗ[ℚ] gcdConstSubmodule n where
  toFun x :=
    ⟨fun s ↦ (x.2 s).choose, fun s₁ s₂ hgcd ↦
      dft_rat_const_on_gcd (fun s ↦ ((x.2 s).choose_spec).symm) hgcd⟩
  map_add' x₁ x₂ := by
    ext s
    apply Rat.cast_injective (α := ℂ)
    have h1 : (((x₁.2 s).choose : ℚ) : ℂ) = (dftMatrix n).mulVec (fun t ↦ (x₁.1 t : ℂ)) s :=
      (x₁.2 s).choose_spec
    have h2 : (((x₂.2 s).choose : ℚ) : ℂ) = (dftMatrix n).mulVec (fun t ↦ (x₂.1 t : ℂ)) s :=
      (x₂.2 s).choose_spec
    have h12 : ((((x₁ + x₂).2 s).choose : ℚ) : ℂ) =
        (dftMatrix n).mulVec (fun t ↦ ((x₁.1 + x₂.1) t : ℂ)) s :=
      ((x₁ + x₂).2 s).choose_spec
    have hadd : (fun t : Fin n ↦ ((x₁.1 + x₂.1) t : ℂ)) =
        (fun t ↦ (x₁.1 t : ℂ)) + (fun t ↦ (x₂.1 t : ℂ)) := by ext t; simp
    rw [hadd, Matrix.mulVec_add, Pi.add_apply, ← h1, ← h2] at h12
    simpa [Rat.cast_add] using h12
  map_smul' c x := by
    ext s
    apply Rat.cast_injective (α := ℂ)
    have h1 : (((x.2 s).choose : ℚ) : ℂ) = (dftMatrix n).mulVec (fun t ↦ (x.1 t : ℂ)) s :=
      (x.2 s).choose_spec
    have hc : ((((c • x).2 s).choose : ℚ) : ℂ) =
        (dftMatrix n).mulVec (fun t ↦ ((c • x.1) t : ℂ)) s :=
      ((c • x).2 s).choose_spec
    have hsmul : (fun t : Fin n ↦ ((c • x.1) t : ℂ)) = (c : ℂ) • (fun t ↦ (x.1 t : ℂ)) := by
      ext t; simp
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← h1] at hc
    simpa [Rat.cast_mul] using hc

private lemma ratDftMap_injective (n : ℕ) [NeZero n] : Function.Injective (ratDftMap n) := by
  intro x₁ x₂ h
  have hmul : (dftMatrix n).mulVec (fun t ↦ (x₁.1 t : ℂ)) =
      (dftMatrix n).mulVec (fun t ↦ (x₂.1 t : ℂ)) := by
    ext s
    have hs : (x₁.2 s).choose = (x₂.2 s).choose := congrFun (congrArg Subtype.val h) s
    rw [← (x₁.2 s).choose_spec, ← (x₂.2 s).choose_spec, hs]
  have hcast := dftMatrix_mulVec_injective hmul
  ext t
  exact Rat.cast_injective (congrFun hcast t)

private lemma gcdConstSubmodule_eq_ratDftSubmodule (n : ℕ) [NeZero n] :
    gcdConstSubmodule n = ratDftSubmodule n :=
  Submodule.eq_of_le_of_finrank_eq gcdConstSubmodule_le_ratDftSubmodule
    (le_antisymm (Submodule.finrank_mono gcdConstSubmodule_le_ratDftSubmodule)
      (LinearMap.finrank_le_finrank_of_injective (ratDftMap_injective n)))

/-- **Wasin So's theorem**: a loopless simple circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is
Hermitian integral if and only if `C` is a union of divisor classes `G_n(d)` for some
`D ⊆ n.divisors`. -/
theorem isHermitianIntegral_simpleCirculant_iff {n : ℕ} [NeZero n] {C : Finset (ZMod n)}
    (h0 : (0 : ZMod n) ∉ C) (hC : IsSymmZMod C) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔
      ∃ D ⊆ n.divisors, C = D.biUnion (fun d ↦ gSetZMod n d) := by
  rw [isHermitianIntegral_simpleCirculantGraph_iff hC]
  constructor
  · intro hint
    let u : Fin n → ℚ := fun t ↦ if ((t : ℕ) : ZMod n) ∈ C then 1 else 0
    have hu_dft : ∀ s : Fin n,
        (dftMatrix n).mulVec (fun t ↦ (u t : ℂ)) s = simpleCirculantEig n C s.val := by
      intro s
      simp only [Matrix.mulVec, dotProduct, dftMatrix, Matrix.vandermonde_apply, u,
        simpleCirculantEig_def, apply_ite (Rat.cast (K := ℂ)), Rat.cast_one, Rat.cast_zero,
        mul_ite, mul_one, mul_zero, ← Finset.sum_filter, pow_mul]
      refine Finset.sum_bij (fun t _ ↦ ((t : ℕ) : ZMod n))
        (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ h ↦ by
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt t₁.isLt, ZMod.val_natCast_of_lt t₂.isLt] at hv
          exact Fin.ext hv)
        (fun k hk ↦ ⟨⟨k.val, ZMod.val_lt k⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩,
          ZMod.natCast_zmod_val k⟩)
        (fun t _ ↦ by rw [ZMod.val_natCast_of_lt t.isLt])
    have hu_mem : u ∈ ratDftSubmodule n := by
      intro s
      rw [hu_dft s]
      obtain ⟨m, hm⟩ := hint s
      exact ⟨(m : ℚ), by simpa using hm.symm⟩
    have hu_const : u ∈ gcdConstSubmodule n := by
      rwa [gcdConstSubmodule_eq_ratDftSubmodule n]
    let D : Finset ℕ := n.divisors.filter (fun d ↦ ∃ k ∈ C, Nat.gcd k.val n = d)
    refine ⟨D, Finset.filter_subset _ _, ?_⟩
    ext x
    simp only [Finset.mem_biUnion, D, Finset.mem_filter, Nat.mem_divisors, mem_gSetZMod, mem_gSet]
    constructor
    · intro hx
      have hxne : x ≠ 0 := fun heq ↦ h0 (heq ▸ hx)
      have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hxne ((ZMod.val_eq_zero x).mp h)
      exact ⟨Nat.gcd x.val n, ⟨⟨Nat.gcd_dvd_right x.val n, NeZero.ne n⟩, ⟨x, hx, rfl⟩⟩,
        hxpos, ZMod.val_lt x, rfl⟩
    · rintro ⟨d, ⟨_, y, hyC, hyg⟩, _, _, hxg⟩
      have heq := hu_const ⟨x.val, ZMod.val_lt x⟩ ⟨y.val, ZMod.val_lt y⟩ (hxg.trans hyg.symm)
      simp only [u, ZMod.natCast_zmod_val, hyC, ↓reduceIte] at heq
      by_contra hxC
      simp [hxC] at heq
  · rintro ⟨D, hDsub, rfl⟩ j
    have hdisj : Set.PairwiseDisjoint (D : Set ℕ) (fun d ↦ gSetZMod n d) :=
      fun d₁ _ d₂ _ hne ↦ disjoint_gSetZMod hne
    suffices hmem : simpleCirculantEig n (D.biUnion (fun d ↦ gSetZMod n d)) j.val ∈
        (Int.castRingHom ℂ).range by
      obtain ⟨m, hm⟩ := hmem
      exact ⟨m, hm.symm⟩
    rw [simpleCirculantEig_def, Finset.sum_biUnion hdisj]
    refine Subring.sum_mem _ fun d hd ↦ ?_
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors (hDsub hd)
    have hd_le : d ≤ n := Nat.le_of_dvd (NeZero.pos n) hdvd
    rcases eq_or_lt_of_le hd_le with rfl | hd_lt
    · simp only [gSetZMod_self, Finset.sum_empty]
      exact Subring.zero_mem _
    · have hsum : ∑ k ∈ gSetZMod n d, primRoot n ^ (j.val * k.val) =
          ∑ q ∈ gSet n d, (primRoot n ^ j.val) ^ q := by
        rw [gSetZMod_def, Finset.sum_image]
        · exact Finset.sum_congr rfl fun q hq ↦ by
            rw [ZMod.val_natCast_of_lt (mem_gSet.mp hq).2.1, pow_mul]
        · intro a ha b hb hab
          have hv := congrArg ZMod.val hab
          rwa [ZMod.val_natCast_of_lt (mem_gSet.mp ha).2.1,
            ZMod.val_natCast_of_lt (mem_gSet.mp hb).2.1] at hv
      rw [hsum]
      have hpow : (primRoot n ^ j.val) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, primRoot_pow_self (NeZero.pos n), one_pow]
      exact sum_gSet_pow_mem_range_intCast hdvd hd_lt hpow

end WasinSo

/-! ### 4. Splitting Lemma for Integral Mixed Circulant Graphs -/

section SplittingLemma

private lemma isIntegral_primRoot (n : ℕ) : IsIntegral ℤ (primRoot n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [primRoot_zero_eq_one]; exact isIntegral_one
  · rw [primRoot_def]; exact Complex.isIntegral_exp_two_pi_I_div (Nat.pos_of_ne_zero hn0)

private lemma isIntegral_primRoot_pow_inv (n r : ℕ) : IsIntegral ℤ ((primRoot n ^ r)⁻¹) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [primRoot_zero_eq_one, one_pow, inv_one]; exact isIntegral_one
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [← primRoot_pow_mod hn r, ← primRoot_pow_sub_eq_inv hn (Nat.mod_lt r hn).le]
    exact (isIntegral_primRoot n).pow _

private lemma isIntegral_I : IsIntegral ℤ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, ?_⟩
  simp

/-- Every simple circulant eigenvalue `simpleCirculantEig n C j` is an algebraic integer over `ℤ`.
-/
theorem isIntegral_simpleCirculantEig (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    IsIntegral ℤ (simpleCirculantEig n C j) := by
  rw [simpleCirculantEig_def]
  exact IsIntegral.sum _ fun k _ ↦ (isIntegral_primRoot n).pow (j * k.val)

/-- Every oriented circulant eigenvalue `orientedCirculantEig n C j` is an algebraic integer over
`ℤ`. -/
theorem isIntegral_orientedCirculantEig (n : ℕ) (C : Finset (ZMod n)) (j : ℕ) :
    IsIntegral ℤ (orientedCirculantEig n C j) := by
  rw [orientedCirculantEig_def]
  exact isIntegral_I.mul <| IsIntegral.sum _ fun k _ ↦
    ((isIntegral_primRoot n).pow (j * k.val)).sub (isIntegral_primRoot_pow_inv n (j * k.val))

/-- **Splitting lemma**: a mixed circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian
integral if and only if both its symmetric part `\mathrm{Circ}(\mathbb{Z}_n,
C \setminus \overline{C})` and its skew-symmetric part `\mathrm{Circ}(\mathbb{Z}_n,
\overline{C})` are Hermitian integral. -/
theorem isHermitianIntegral_mixedCirculant_iff_parts {n : ℕ} [NeZero n] (C : Finset (ZMod n)) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔
      IsHermitianIntegral (mixedCirculantGraph n (symmPart C)) ∧
        IsHermitianIntegral (mixedCirculantGraph n (skewPart C)) := by
  rw [isHermitianIntegral_mixedCirculantGraph_iff,
    isHermitianIntegral_simpleCirculantGraph_iff (isSymmZMod_symmPart C),
    isHermitianIntegral_orientedCirculantGraph_iff (isSkewSymmZMod_skewPart C)]
  constructor
  · intro h
    have hpair : ∀ j : Fin n,
        (∃ m : ℤ, simpleCirculantEig n (symmPart C) j.val = (m : ℂ)) ∧
          (∃ m : ℤ, orientedCirculantEig n (skewPart C) j.val = (m : ℂ)) := by
      intro j
      obtain ⟨m₁, hm₁⟩ := h j
      let j' : Fin n := ⟨(n - j.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩
      obtain ⟨m₂, hm₂⟩ := h j'
      have hplus : simpleCirculantEig n (symmPart C) j.val +
          orientedCirculantEig n (skewPart C) j.val = (m₁ : ℂ) := by
        simpa [mixedCirculantEig_def] using hm₁
      have hminus : simpleCirculantEig n (symmPart C) j.val -
          orientedCirculantEig n (skewPart C) j.val = (m₂ : ℂ) := by
        have hmod := mixedCirculantEig_mod n C (n - j.val)
        have hsub := mixedCirculantEig_sub C j.isLt.le
        simpa [j', hmod, hsub] using hm₂
      have hrat_lam : simpleCirculantEig n (symmPart C) j.val ∈ (algebraMap ℚ ℂ).range := by
        refine ⟨((m₁ + m₂ : ℤ) : ℚ) / 2, ?_⟩
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
        push_cast
        linear_combination -(hplus + hminus) / 2
      have hrat_mu : orientedCirculantEig n (skewPart C) j.val ∈ (algebraMap ℚ ℂ).range := by
        refine ⟨((m₁ - m₂ : ℤ) : ℚ) / 2, ?_⟩
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
        push_cast
        linear_combination -(hplus - hminus) / 2
      obtain ⟨k₁, hk₁⟩ := RingHom.mem_range_intCast_of_mem_range_ratCast_of_isIntegral
        hrat_lam (isIntegral_simpleCirculantEig n (symmPart C) j.val)
      obtain ⟨k₂, hk₂⟩ := RingHom.mem_range_intCast_of_mem_range_ratCast_of_isIntegral
        hrat_mu (isIntegral_orientedCirculantEig n (skewPart C) j.val)
      exact ⟨⟨k₁, hk₁.symm⟩, ⟨k₂, hk₂.symm⟩⟩
    exact ⟨fun j ↦ (hpair j).1, fun j ↦ (hpair j).2⟩
  · rintro ⟨hS, hO⟩ j
    obtain ⟨m₁, hm₁⟩ := hS j
    obtain ⟨m₂, hm₂⟩ := hO j
    exact ⟨m₁ + m₂, by rw [mixedCirculantEig_def, hm₁, hm₂]; push_cast; rfl⟩

end SplittingLemma

end Papers.arxiv_2106_01261
