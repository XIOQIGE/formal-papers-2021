module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haradhan Ghosh, Sanjit Bhowmick, Pramod Kumar Maurya, Satya Bagchi, "Linear complementary dual
code-based Multi-secret sharing scheme", arXiv:2112.05469 (v1), https://arxiv.org/abs/2112.05469.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Local Rings, Matrix Rank, Ring-Linear LCD Codes, and Access Structures

This module formalizes Section 2 and Section 2.1 of Haradhan Ghosh, Sanjit Bhowmick,
Pramod Kumar Maurya, and Satya Bagchi, *"Linear complementary dual code-based Multi-secret
sharing scheme"* (`arXiv:2112.05469v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2112_05469.zmod_prime_pow_isLocalRing`,
  `Papers.arxiv_2112_05469.isUnit_or_isNilpotent_of_isLocalRing`,
  `Papers.arxiv_2112_05469.exists_ne_zero_mul_mem_maximalIdeal_eq_zero`: local ring structure of
  `ZMod (p ^ i)` for prime `p` and `1 ≤ i`, unit/nilpotent dichotomy for finite commutative local
  rings, and existence of a nonzero socle element annihilating the maximal ideal.
* `Papers.arxiv_2112_05469.IsFullRowRank`, `Papers.arxiv_2112_05469.isFullRowRank_def`,
  `Papers.arxiv_2112_05469.isFullRowRank_iff_exists_submatrix_isUnit_det`,
  `Papers.arxiv_2112_05469.isFullRowRank_iff_exists_mul_eq_one`,
  `Papers.arxiv_2112_05469.not_isFullRowRank_iff_exists_vecMul_eq_zero`,
  `Papers.arxiv_2112_05469.isFullRowRank_iff_linearIndependent_row`,
  `Papers.arxiv_2112_05469.isFullRowRank_tfae`, `Papers.arxiv_2112_05469.square_isUnit_tfae`,
  `Papers.arxiv_2112_05469.lemma2_3_literal_counterexample`: full row rank over commutative
  local rings via residue-field rank, minor/right-inverse/row linear-independence
  characterizations, square invertibility equivalence, and a counterexample to the literal
  column-vector orientation in Lemma 2.3.
* `Papers.arxiv_2112_05469.rowCode`, `Papers.arxiv_2112_05469.checkCode`,
  `Papers.arxiv_2112_05469.IsGenMatrix`, `Papers.arxiv_2112_05469.IsParCheckMatrix`,
  `Papers.arxiv_2112_05469.rowCode_def`, `Papers.arxiv_2112_05469.checkCode_def`,
  `Papers.arxiv_2112_05469.isGenMatrix_def`, `Papers.arxiv_2112_05469.isParCheckMatrix_def`,
  `Papers.arxiv_2112_05469.mem_rowCode_iff`, `Papers.arxiv_2112_05469.mem_checkCode_iff`,
  `Papers.arxiv_2112_05469.row_mem_rowCode`, `Papers.arxiv_2112_05469.rowCode_le_checkCode_iff`,
  `Papers.arxiv_2112_05469.euclideanDual_rowCode`, `Papers.arxiv_2112_05469.stackMatrices`,
  `Papers.arxiv_2112_05469.stackMatrices_def`, `Papers.arxiv_2112_05469.stackMatrices_apply`,
  `Papers.arxiv_2112_05469.stackMatrices_mulVec_eq_zero_iff`: matrix presentations of ring-linear
  codes and row stacking.
* `Papers.arxiv_2112_05469.isLCD_iff_isUnit_stackMatrices`,
  `Papers.arxiv_2112_05469.isGenMatrix_and_isLCD_of_mul_transpose_eq_zero_of_isUnit_stack`,
  `Papers.arxiv_2112_05469.IsLCD.sup_euclideanDual_eq_top`,
  `Papers.arxiv_2112_05469.IsLCD.euclideanDual`,
  `Papers.arxiv_2112_05469.isLCD_euclideanDual_iff`,
  `Papers.arxiv_2112_05469.IsLCD.exists_gen_parCheck`,
  `Papers.arxiv_2112_05469.IsGenMatrix.existsUnique_leftFactor`,
  `Papers.arxiv_2112_05469.IsGenMatrix.isUnit_leftFactor_of_isFullRowRank`,
  `Papers.arxiv_2112_05469.isUnit_of_mul_eq_isFullRowRank`: stacked-matrix criterion for LCD
  codes over finite commutative rings, duality symmetry, existence of full-row-rank generator and
  parity-check presentations for LCD codes over finite commutative local rings, and unique
  invertible left factorization.
* `Papers.arxiv_2112_05469.IsMonotoneCollection`, `Papers.arxiv_2112_05469.IsAccessStructure`,
  `Papers.arxiv_2112_05469.isMonotoneCollection_def`,
  `Papers.arxiv_2112_05469.isAccessStructure_def`,
  `Papers.arxiv_2112_05469.IsMonotoneCollection.superset`,
  `Papers.arxiv_2112_05469.IsAccessStructure.monotone`,
  `Papers.arxiv_2112_05469.IsAccessStructure.nonempty_of_mem`,
  `Papers.arxiv_2112_05469.IsAccessStructure.notMem_empty`,
  `Papers.arxiv_2112_05469.isAccessStructure_iff_notMem_empty`,
  `Papers.arxiv_2112_05469.isMonotoneCollection_empty`,
  `Papers.arxiv_2112_05469.isAccessStructure_empty`,
  `Papers.arxiv_2112_05469.isMonotoneCollection_univ`,
  `Papers.arxiv_2112_05469.not_isAccessStructure_univ`,
  `Papers.arxiv_2112_05469.isMonotoneCollection_inter`,
  `Papers.arxiv_2112_05469.isMonotoneCollection_union`,
  `Papers.arxiv_2112_05469.isAccessStructure_inter`,
  `Papers.arxiv_2112_05469.isAccessStructure_union`: monotone collections and access structures.

## Source correspondence

* `main.tex` (`arXiv:2112.05469v1`):
  * Section 2, paragraph 1: `zmod_prime_pow_isLocalRing`,
    `isUnit_or_isNilpotent_of_isLocalRing`, `exists_ne_zero_mul_mem_maximalIdeal_eq_zero`.
  * Section 2, paragraph 2: `IsLCD.sup_euclideanDual_eq_top`, `IsLCD.euclideanDual`,
    `isLCD_euclideanDual_iff`, `IsLCD.exists_gen_parCheck`.
  * Section 2, Lemma 2.1: `isFullRowRank_iff_exists_mul_eq_one`, `isFullRowRank_tfae`.
  * Section 2, Lemma 2.2: `square_isUnit_tfae`.
  * Section 2, Lemma 2.3: `not_isFullRowRank_iff_exists_vecMul_eq_zero`,
    `isFullRowRank_iff_linearIndependent_row`, `lemma2_3_literal_counterexample`.
  * Section 2, Lemma 2.4: `isLCD_iff_isUnit_stackMatrices`,
    `isGenMatrix_and_isLCD_of_mul_transpose_eq_zero_of_isUnit_stack`.
  * Section 2.1, item (v): `IsMonotoneCollection`, `IsAccessStructure` and API lemmas.

## Formalization Notes

* In `arXiv:2112.05469v1`, Section 2, Lemma 2.3 states that a `k × n` matrix `A` is not full
  row-rank iff there exists nonzero `x ∈ R^k` with `A xᵀ = 0`. For `k ≠ n`, `A xᵀ` is not
  conformable for `x ∈ R^k`, and for `x ∈ R^n` the condition `A xᵀ = 0` can hold even when `A`
  has full row rank (`lemma2_3_literal_counterexample`). The intended condition is `x A = 0`
  (`x ᵥ* A = 0`), formalized in `not_isFullRowRank_iff_exists_vecMul_eq_zero`.
-/

public section

namespace Papers.arxiv_2112_05469

open scoped Matrix

/-! ### 1. Finite local rings -/

section LocalRingPrelims

/-- For a prime `p` and `1 ≤ i`, the quotient ring `ZMod (p ^ i)` is a local ring. -/
theorem zmod_prime_pow_isLocalRing (p i : ℕ) [Fact p.Prime] (hi : 1 ≤ i) :
    IsLocalRing (ZMod (p ^ i)) := by
  have : NeZero i := ⟨by omega⟩
  infer_instance

/-- In a finite commutative local ring, every element is either a unit or nilpotent. -/
theorem isUnit_or_isNilpotent_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    (x : R) : IsUnit x ∨ IsNilpotent x := by
  by_cases hx : IsUnit x
  · exact Or.inl hx
  · right
    have hx_mem : x ∈ Ring.jacobson R := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hx
    have : IsArtinianRing R := isArtinian_of_finite
    obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson R
    refine ⟨k, ?_⟩
    have hpow : x ^ k ∈ Ring.jacobson R ^ k := Ideal.pow_mem_pow hx_mem k
    rw [hk, Ideal.zero_eq_bot] at hpow
    exact (Submodule.mem_bot R).mp hpow

/-- Every finite commutative local ring has a nonzero element annihilating the maximal ideal. -/
theorem exists_ne_zero_mul_mem_maximalIdeal_eq_zero {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] : ∃ z : R, z ≠ 0 ∧ ∀ m ∈ IsLocalRing.maximalIdeal R, z * m = 0 := by
  classical
  have : IsArtinianRing R := isArtinian_of_finite
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson R
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.zero_eq_bot] at hN
  have hex : ∃ k : ℕ, IsLocalRing.maximalIdeal R ^ k = ⊥ := ⟨N, hN⟩
  let k := Nat.find hex
  have hk : IsLocalRing.maximalIdeal R ^ k = ⊥ := Nat.find_spec hex
  have hk_ne : k ≠ 0 := by
    intro hk0
    simp [hk0] at hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hk_ne)
  have hd_ne : IsLocalRing.maximalIdeal R ^ d ≠ ⊥ := Nat.find_min hex (by omega)
  obtain ⟨z, hz_mem, hz_ne⟩ := (Submodule.ne_bot_iff _).mp hd_ne
  refine ⟨z, hz_ne, fun m hm ↦ ?_⟩
  have hzm : z * m ∈ IsLocalRing.maximalIdeal R ^ d * IsLocalRing.maximalIdeal R :=
    Ideal.mul_mem_mul hz_mem hm
  rw [← pow_succ, ← hd, hk] at hzm
  exact (Submodule.mem_bot R).mp hzm

end LocalRingPrelims

/-! ### 2. Full row rank over commutative local rings -/

section FullRowRank

/-- A matrix `A` over a commutative local ring `R` has *full row rank* if its reduction to the
residue field of `R` has rank equal to the number of rows `k`. -/
def IsFullRowRank {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) : Prop :=
  (A.map (IsLocalRing.residue R)).rank = k

/-- Definitional characterization of `IsFullRowRank`. -/
theorem isFullRowRank_def {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) :
    IsFullRowRank A ↔ (A.map (IsLocalRing.residue R)).rank = k :=
  Iff.rfl

private lemma residue_map_det_submatrix {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (T : Fin k ↪ Fin n) :
    ((A.map (IsLocalRing.residue R)).submatrix id T).det =
      IsLocalRing.residue R (A.submatrix id T).det := by
  change ((IsLocalRing.residue R).mapMatrix (A.submatrix id T)).det = _
  rw [RingHom.map_det]

/-- Over a commutative local ring, a `k × n` matrix has full row rank if and only if it possesses
a `k × k` minor with unit determinant. -/
theorem isFullRowRank_iff_exists_submatrix_isUnit_det {R : Type*} [CommRing R] [IsLocalRing R]
    {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) :
    IsFullRowRank A ↔ ∃ T : Fin k ↪ Fin n, IsUnit (A.submatrix id T).det := by
  have hrank : (A.map (IsLocalRing.residue R)).rank = Fintype.card (Fin k) ↔
      ∃ T : Fin k ↪ Fin n, ((A.map (IsLocalRing.residue R)).submatrix id T).det ≠ 0 := by
    rw [Matrix.rank_eq_card_iff_vecMul_injective, Matrix.vecMul_injective_iff,
      Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  have h1 : IsFullRowRank A ↔ (A.map (IsLocalRing.residue R)).rank = Fintype.card (Fin k) := by
    rw [isFullRowRank_def, Fintype.card_fin]
  rw [h1, hrank]
  refine exists_congr fun T ↦ ?_
  rw [residue_map_det_submatrix, IsLocalRing.residue_ne_zero_iff_isUnit]

/-- **Right-inverse criterion for full row rank**: over a commutative local ring, a `k × n` matrix
`A` has full row rank if and only if there exists `B` such that `A * B = 1`. -/
theorem isFullRowRank_iff_exists_mul_eq_one {R : Type*} [CommRing R] [IsLocalRing R]
    {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) :
    IsFullRowRank A ↔ ∃ B : Matrix (Fin n) (Fin k) R, A * B = 1 := by
  classical
  constructor
  · intro hA
    obtain ⟨T, hT⟩ := (isFullRowRank_iff_exists_submatrix_isUnit_det A).mp hA
    let M : Matrix (Fin k) (Fin k) R := A.submatrix id T
    let B : Matrix (Fin n) (Fin k) R :=
      Matrix.of fun j l ↦ ∑ r : Fin k, if T r = j then M⁻¹ r l else 0
    refine ⟨B, Matrix.ext fun i l ↦ ?_⟩
    calc
      (A * B) i l = ∑ j : Fin n, A i j * ∑ r : Fin k, (if T r = j then M⁻¹ r l else 0) := rfl
      _ = ∑ r : Fin k, ∑ j : Fin n, (if T r = j then A i j * M⁻¹ r l else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ r : Fin k, A i (T r) * M⁻¹ r l := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp
      _ = (M * M⁻¹) i l := rfl
      _ = (1 : Matrix (Fin k) (Fin k) R) i l := by rw [Matrix.mul_nonsing_inv M hT]
  · rintro ⟨B, hB⟩
    have hmap : A.map (IsLocalRing.residue R) * B.map (IsLocalRing.residue R) =
        (1 : Matrix (Fin k) (Fin k) (IsLocalRing.ResidueField R)) := by
      ext i l
      have hil := congrArg (IsLocalRing.residue R) (congrFun (congrFun hB i) l)
      simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite, map_sum, map_mul] using hil
    rw [isFullRowRank_def]
    refine le_antisymm (by simpa using (A.map (IsLocalRing.residue R)).rank_le_card_height) ?_
    calc
      k = (1 : Matrix (Fin k) (Fin k) (IsLocalRing.ResidueField R)).rank := by simp
      _ = (A.map (IsLocalRing.residue R) * B.map (IsLocalRing.residue R)).rank := by rw [hmap]
      _ ≤ (A.map (IsLocalRing.residue R)).rank := Matrix.rank_mul_le_left _ _

/-- Over a finite commutative local ring, a `k × n` matrix `A` fails to have full row rank if and
only if there is a nonzero row vector `x : Fin k → R` with `x ᵥ* A = 0`. -/
theorem not_isFullRowRank_iff_exists_vecMul_eq_zero {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) :
    ¬ IsFullRowRank A ↔ ∃ x : Fin k → R, x ≠ 0 ∧ x ᵥ* A = 0 := by
  constructor
  · intro hA
    have hA' : ¬ (A.map (IsLocalRing.residue R)).rank = Fintype.card (Fin k) := by
      simpa [isFullRowRank_def] using hA
    rw [Matrix.rank_eq_card_iff_vecMul_injective, ← Matrix.coe_vecMulLinear,
      injective_iff_map_eq_zero] at hA'
    push Not at hA'
    obtain ⟨ybar, hybar_zero, hybar_ne⟩ := hA'
    choose y hy using fun i ↦ IsLocalRing.residue_surjective (ybar i)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hybar_ne
    have hy₀_unit : IsUnit (y i₀) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hy i₀]
      exact hi₀
    have hyA_mem : ∀ j : Fin n, (y ᵥ* A) j ∈ IsLocalRing.maximalIdeal R := by
      intro j
      rw [← IsLocalRing.residue_eq_zero_iff]
      have hres : IsLocalRing.residue R ((y ᵥ* A) j) =
          (ybar ᵥ* A.map (IsLocalRing.residue R)) j := by
        simp [Matrix.vecMul, dotProduct, hy]
      rw [hres]
      exact congrFun hybar_zero j
    obtain ⟨z, hz_ne, hz_ann⟩ := exists_ne_zero_mul_mem_maximalIdeal_eq_zero (R := R)
    refine ⟨z • y, ?_, ?_⟩
    · intro hzy
      have hzi₀ : z * y i₀ = 0 := congrFun hzy i₀
      have hz0 : z = 0 := by
        calc
          z = z * (y i₀ * ↑hy₀_unit.unit⁻¹) := by simp
          _ = (z * y i₀) * ↑hy₀_unit.unit⁻¹ := (mul_assoc _ _ _).symm
          _ = 0 := by rw [hzi₀, zero_mul]
      exact hz_ne hz0
    · ext j
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hz_ann _ (hyA_mem j)
  · rintro ⟨x, hx_ne, hxA⟩ hA
    obtain ⟨B, hB⟩ := (isFullRowRank_iff_exists_mul_eq_one A).mp hA
    apply hx_ne
    calc
      x = x ᵥ* (1 : Matrix (Fin k) (Fin k) R) := (Matrix.vecMul_one x).symm
      _ = x ᵥ* (A * B) := by rw [hB]
      _ = (x ᵥ* A) ᵥ* B := (Matrix.vecMul_vecMul x A B).symm
      _ = 0 := by rw [hxA, Matrix.zero_vecMul]

/-- Over a finite commutative local ring, a `k × n` matrix has full row rank if and only if its
rows are linearly independent over `R`. -/
theorem isFullRowRank_iff_linearIndependent_row {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) :
    IsFullRowRank A ↔ LinearIndependent R A.row := by
  rw [← not_iff_not, not_isFullRowRank_iff_exists_vecMul_eq_zero, ← Matrix.vecMul_injective_iff,
    ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
  push Not
  simp [and_comm]

/-- Four-way equivalence for full row rank of a `k × n` matrix over a finite commutative local
ring. -/
theorem isFullRowRank_tfae {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) :
    List.TFAE
      [IsFullRowRank A,
       ∃ B : Matrix (Fin n) (Fin k) R, A * B = 1,
       ∃ T : Fin k ↪ Fin n, IsUnit (A.submatrix id T).det,
       LinearIndependent R A.row] := by
  tfae_have 1 ↔ 2 := isFullRowRank_iff_exists_mul_eq_one A
  tfae_have 1 ↔ 3 := isFullRowRank_iff_exists_submatrix_isUnit_det A
  tfae_have 1 ↔ 4 := isFullRowRank_iff_linearIndependent_row A
  tfae_finish

/-- Five-way equivalence characterizing invertibility of a square matrix over a finite commutative
local ring. -/
theorem square_isUnit_tfae {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) :
    List.TFAE
      [IsUnit A,
       IsUnit A.det,
       IsFullRowRank A,
       LinearIndependent R A.row,
       Function.Injective A.mulVec] := by
  tfae_have 1 ↔ 2 := Matrix.isUnit_iff_isUnit_det A
  tfae_have 1 ↔ 5 := by
    rw [← Matrix.mulVec_surjective_iff_isUnit, Finite.injective_iff_surjective]
  tfae_have 3 ↔ 4 := isFullRowRank_iff_linearIndependent_row A
  tfae_have 1 ↔ 3 := by
    rw [isFullRowRank_iff_exists_mul_eq_one]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨↑u⁻¹, by simp⟩
    · rintro ⟨B, hB⟩
      exact (Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_right_inverse hB)
  tfae_finish

/-- Counterexample showing that the literal column-vector condition `A *ᵥ x = 0` in Lemma 2.3 of
`arXiv:2112.05469v1` can hold for a nonzero vector `x ∈ (ZMod 2)^2` even when the `1 × 2` matrix
`A = [[1, 0]]` has full row rank. -/
theorem lemma2_3_literal_counterexample :
    let A : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of ![![(1 : ZMod 2), 0]]
    IsFullRowRank A ∧ ∃ x : Fin 2 → ZMod 2, x ≠ 0 ∧ A *ᵥ x = 0 := by
  intro A
  refine ⟨?_, ![0, 1], ?_, ?_⟩
  · rw [isFullRowRank_iff_exists_mul_eq_one]
    refine ⟨Matrix.of ![![(1 : ZMod 2)], ![0]], ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply]
  · intro hx
    have h1 := congrFun hx 1
    simp at h1
  · ext i
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct]

end FullRowRank

/-! ### 3. Ring-linear code presentations and stacked matrices -/

section RingCodes

/-- The ring-linear code generated by the rows of `G`. -/
def rowCode {R ρ ι : Type*} [Semiring R] [Fintype ρ] (G : Matrix ρ ι R) :
    TauCeti.LinearCode R ι :=
  LinearMap.range G.vecMulLinear

/-- The ring-linear code checked by `H`, consisting of words `x` with `H *ᵥ x = 0`. -/
def checkCode {R ρ ι : Type*} [CommSemiring R] [Fintype ι] (H : Matrix ρ ι R) :
    TauCeti.LinearCode R ι :=
  LinearMap.ker H.mulVecLin

/-- Predicate stating that `G` is a generator matrix for the ring-linear code `C`. -/
def IsGenMatrix {R ρ ι : Type*} [Semiring R] [Fintype ρ] (C : TauCeti.LinearCode R ι)
    (G : Matrix ρ ι R) : Prop :=
  rowCode G = C

/-- Predicate stating that `H` is a parity-check matrix for the ring-linear code `C`. -/
def IsParCheckMatrix {R ρ ι : Type*} [CommSemiring R] [Fintype ι]
    (C : TauCeti.LinearCode R ι) (H : Matrix ρ ι R) : Prop :=
  checkCode H = C

/-- Definitional characterization of `rowCode`. -/
theorem rowCode_def {R ρ ι : Type*} [Semiring R] [Fintype ρ] (G : Matrix ρ ι R) :
    rowCode G = LinearMap.range G.vecMulLinear := by
  rfl

/-- Definitional characterization of `checkCode`. -/
theorem checkCode_def {R ρ ι : Type*} [CommSemiring R] [Fintype ι] (H : Matrix ρ ι R) :
    checkCode H = LinearMap.ker H.mulVecLin := by
  rfl

/-- Definitional characterization of `IsGenMatrix`. -/
theorem isGenMatrix_def {R ρ ι : Type*} [Semiring R] [Fintype ρ]
    (C : TauCeti.LinearCode R ι) (G : Matrix ρ ι R) :
    IsGenMatrix C G ↔ rowCode G = C :=
  Iff.rfl

/-- Definitional characterization of `IsParCheckMatrix`. -/
theorem isParCheckMatrix_def {R ρ ι : Type*} [CommSemiring R] [Fintype ι]
    (C : TauCeti.LinearCode R ι) (H : Matrix ρ ι R) :
    IsParCheckMatrix C H ↔ checkCode H = C :=
  Iff.rfl

/-- Membership in `rowCode G` is equivalent to being a left linear combination of the rows of
`G`. -/
@[simp]
theorem mem_rowCode_iff {R ρ ι : Type*} [Semiring R] [Fintype ρ] {G : Matrix ρ ι R}
    {x : ι → R} : x ∈ rowCode G ↔ ∃ a : ρ → R, a ᵥ* G = x := by
  simp only [rowCode_def, LinearMap.mem_range, Matrix.vecMulLinear_apply]

/-- Membership in `checkCode H` is equivalent to `H *ᵥ x = 0`. -/
@[simp]
theorem mem_checkCode_iff {R ρ ι : Type*} [CommSemiring R] [Fintype ι] {H : Matrix ρ ι R}
    {x : ι → R} : x ∈ checkCode H ↔ H *ᵥ x = 0 := by
  rw [checkCode_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Every row of `G` lies in `rowCode G`. -/
theorem row_mem_rowCode {R ρ ι : Type*} [Semiring R] [Fintype ρ] (G : Matrix ρ ι R) (r : ρ) :
    G.row r ∈ rowCode G := by
  classical
  refine mem_rowCode_iff.mpr ⟨Pi.single r 1, ?_⟩
  ext j
  simp

/-- The row code of `G` is contained in the code checked by `H` if and only if `G * Hᵀ = 0`. -/
theorem rowCode_le_checkCode_iff {R ρ σ ι : Type*} [CommSemiring R] [Fintype ρ] [Fintype ι]
    (G : Matrix ρ ι R) (H : Matrix σ ι R) :
    rowCode G ≤ checkCode H ↔ G * Hᵀ = 0 := by
  constructor
  · intro h
    ext i j
    have hi : H *ᵥ G.row i = 0 := mem_checkCode_iff.mp (h (row_mem_rowCode G i))
    have hij := congrFun hi j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hij
  · intro hGH x hx
    obtain ⟨a, rfl⟩ := mem_rowCode_iff.mp hx
    rw [mem_checkCode_iff]
    ext j
    calc
      (H *ᵥ (a ᵥ* G)) j = ∑ l : ι, ∑ i : ρ, H j l * (a i * G i l) := by
          simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.mul_sum]
      _ = ∑ i : ρ, a i * (G * Hᵀ) i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
      _ = 0 := by simp [hGH]

/-- The Euclidean dual of the row code of `G` is the code checked by `G`. -/
@[simp]
theorem euclideanDual_rowCode {R ρ ι : Type*} [CommSemiring R] [Fintype ρ] [Fintype ι]
    (G : Matrix ρ ι R) :
    Submodule.euclideanDual (rowCode G) = checkCode G := by
  classical
  ext y
  simp only [Submodule.mem_euclideanDual, mem_rowCode_iff, mem_checkCode_iff, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro hy
    ext i
    simpa [Matrix.mulVec, dotProduct] using hy (Pi.single i 1)
  · intro hy a
    rw [← Matrix.dotProduct_mulVec, hy, dotProduct_zero]

/-- Vertical concatenation of a `k × n` matrix `G` above an `m × n` matrix `H` along `k + m = p`,
returning a `p × n` matrix. -/
def stackMatrices {R : Type*} {k m p n : ℕ} (hkm : k + m = p)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin p) (Fin n) R :=
  (Matrix.fromRows G H).submatrix ((finCongr hkm.symm).trans finSumFinEquiv.symm) id

/-- Definitional characterization of `stackMatrices`. -/
theorem stackMatrices_def {R : Type*} {k m p n : ℕ} (hkm : k + m = p)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R) :
    stackMatrices hkm G H =
      (Matrix.fromRows G H).submatrix ((finCongr hkm.symm).trans finSumFinEquiv.symm) id := by
  rfl

/-- Entrywise formula for `stackMatrices`. -/
theorem stackMatrices_apply {R : Type*} {k m p n : ℕ} (hkm : k + m = p)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R) (i : Fin p) (j : Fin n) :
    stackMatrices hkm G H i j =
      if hi : (i : ℕ) < k then G ⟨i, hi⟩ j else H ⟨i - k, by omega⟩ j := by
  rw [stackMatrices_def, Matrix.submatrix_apply, Equiv.trans_apply, id_eq]
  set i' : Fin (k + m) := finCongr hkm.symm i
  have hi'_val : (i' : ℕ) = (i : ℕ) := rfl
  have hi_lt : (i : ℕ) < k + m := hkm ▸ i.isLt
  by_cases hi : (i : ℕ) < k
  · have hi_eq : i' = Fin.castAdd m ⟨i, hi⟩ := Fin.ext hi'_val
    rw [hi_eq, finSumFinEquiv_symm_apply_castAdd, Matrix.fromRows_apply_inl, dite_eq_left hi]
  · have hi_eq : i' = Fin.natAdd k ⟨i - k, by omega⟩ := by
      rw [Fin.ext_iff, hi'_val]
      dsimp [Fin.natAdd]
      omega
    rw [hi_eq, finSumFinEquiv_symm_apply_natAdd, Matrix.fromRows_apply_inr, dite_eq_right hi]

/-- A vector lies in the right kernel of `stackMatrices hkm G H` if and only if it lies in the
right kernels of both `G` and `H`. -/
theorem stackMatrices_mulVec_eq_zero_iff {R : Type*} [Semiring R] {k m p n : ℕ}
    (hkm : k + m = p) (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R)
    (x : Fin n → R) :
    stackMatrices hkm G H *ᵥ x = 0 ↔ G *ᵥ x = 0 ∧ H *ᵥ x = 0 := by
  let e : Fin p ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
  have hmul : stackMatrices hkm G H *ᵥ x = (Matrix.fromRows G H *ᵥ x) ∘ e := rfl
  have he : (Matrix.fromRows G H *ᵥ x) ∘ e = 0 ↔ Matrix.fromRows G H *ᵥ x = 0 := by
    refine ⟨fun h ↦ funext fun u ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    have hu := congrFun h (e.symm u)
    simpa using hu
  rw [hmul, he, Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
  · rintro ⟨hG, hH⟩
    ext (i | j)
    · exact congrFun hG i
    · exact congrFun hH j

end RingCodes

/-! ### 4. LCD codes over finite commutative local rings -/

section LCDCharacterization

private lemma isLCD_of_isUnit_stackMatrices {R : Type*} [CommRing R] {k m n : ℕ}
    (hkm : k + m = n) {C : TauCeti.LinearCode R (Fin n)} {G : Matrix (Fin k) (Fin n) R}
    {H : Matrix (Fin m) (Fin n) R} (hG : IsGenMatrix C G) (hH : IsParCheckMatrix C H)
    (hU : IsUnit (stackMatrices hkm G H)) : C.IsLCD := by
  rw [Submodule.isLCD_iff_forall]
  intro x hx hdot
  have hxH : H *ᵥ x = 0 := mem_checkCode_iff.mp ((isParCheckMatrix_def C H).mp hH ▸ hx)
  have hx_dual : x ∈ Submodule.euclideanDual C :=
    Submodule.mem_euclideanDual.mpr (fun y hy ↦ hdot y hy)
  rw [← (isGenMatrix_def C G).mp hG, euclideanDual_rowCode, mem_checkCode_iff] at hx_dual
  have hstack : stackMatrices hkm G H *ᵥ x = 0 :=
    (stackMatrices_mulVec_eq_zero_iff hkm G H x).mpr ⟨hx_dual, hxH⟩
  obtain ⟨u, hu⟩ := hU
  calc
    x = (1 : Matrix (Fin n) (Fin n) R) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (↑u⁻¹ * (u : Matrix (Fin n) (Fin n) R)) *ᵥ x := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ (stackMatrices hkm G H *ᵥ x) := by
        rw [hu, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hstack, Matrix.mulVec_zero]

/-- **Stacked-matrix criterion for LCD codes**: over a finite commutative ring `R`, a linear code
`C` with generator matrix `G` (`k × n`) and parity-check matrix `H` (`(n - k) × n`) is LCD if and
only if the stacked `n × n` matrix is a unit. -/
theorem isLCD_iff_isUnit_stackMatrices {R : Type*} [CommRing R] [Finite R] {k n : ℕ}
    (hk : k ≤ n) {C : TauCeti.LinearCode R (Fin n)} {G : Matrix (Fin k) (Fin n) R}
    {H : Matrix (Fin (n - k)) (Fin n) R} (hG : IsGenMatrix C G) (hH : IsParCheckMatrix C H) :
    C.IsLCD ↔ IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H) := by
  constructor
  · intro hLCD
    rw [← Matrix.mulVec_surjective_iff_isUnit, ← Finite.injective_iff_surjective,
      ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro x hx
    rw [Matrix.mulVecLin_apply, stackMatrices_mulVec_eq_zero_iff] at hx
    have hxC : x ∈ C := (isParCheckMatrix_def C H).mp hH ▸ mem_checkCode_iff.mpr hx.2
    have hxDual : x ∈ Submodule.euclideanDual C := by
      rw [← (isGenMatrix_def C G).mp hG, euclideanDual_rowCode, mem_checkCode_iff]
      exact hx.1
    exact hLCD.eq_zero_of_mem_of_mem_euclideanDual hxC hxDual
  · exact isLCD_of_isUnit_stackMatrices (Nat.add_sub_cancel' hk) hG hH

private lemma isUnit_stackMatrices_comm {R : Type*} [CommRing R] {k m n : ℕ} (hkm : k + m = n)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R) :
    IsUnit (stackMatrices ((add_comm m k).trans hkm) H G) ↔
      IsUnit (stackMatrices hkm G H) := by
  let e₁ : Fin n ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
  let e₂ : Fin n ≃ Fin m ⊕ Fin k :=
    (finCongr ((add_comm m k).trans hkm).symm).trans finSumFinEquiv.symm
  let σ : Fin n ≃ Fin n := e₂.trans ((Equiv.sumComm (Fin m) (Fin k)).trans e₁.symm)
  have hsub : stackMatrices ((add_comm m k).trans hkm) H G =
      (stackMatrices hkm G H).submatrix σ id := by
    ext i j
    rw [stackMatrices_def, stackMatrices_def]
    change Matrix.fromRows H G (e₂ i) j = Matrix.fromRows G H (e₁ (σ i)) j
    have hσ : e₁ (σ i) = Equiv.sumComm (Fin m) (Fin k) (e₂ i) := by
      simp [σ]
    rw [hσ]
    rcases e₂ i with a | b <;> rfl
  rw [hsub]
  exact Matrix.isUnit_submatrix_equiv σ (Equiv.refl (Fin n))

private lemma stackMatrices_symm_inl {R : Type*} {k m n : ℕ} (hkm : k + m = n)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R) (i : Fin k) (j : Fin n) :
    stackMatrices hkm G H (((finCongr hkm.symm).trans finSumFinEquiv.symm).symm (Sum.inl i)) j =
      G i j := by
  let e : Fin n ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
  rw [stackMatrices_def, Matrix.submatrix_apply, id_eq]
  change Matrix.fromRows G H (e (e.symm (Sum.inl i))) j = G i j
  rw [e.apply_symm_apply, Matrix.fromRows_apply_inl]

private lemma stackMatrices_symm_inr {R : Type*} {k m n : ℕ} (hkm : k + m = n)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    stackMatrices hkm G H (((finCongr hkm.symm).trans finSumFinEquiv.symm).symm (Sum.inr i)) j =
      H i j := by
  let e : Fin n ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
  rw [stackMatrices_def, Matrix.submatrix_apply, id_eq]
  change Matrix.fromRows G H (e (e.symm (Sum.inr i))) j = H i j
  rw [e.apply_symm_apply, Matrix.fromRows_apply_inr]

private lemma stackMatrices_transpose_mulVec {R : Type*} [CommRing R] {k m n : ℕ}
    (hkm : k + m = n) (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R)
    (w : Fin n → R) :
    let e : Fin n ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
    (stackMatrices hkm G H)ᵀ *ᵥ w =
      (w ∘ e.symm ∘ Sum.inl) ᵥ* G + (w ∘ e.symm ∘ Sum.inr) ᵥ* H := by
  intro e
  ext j
  rw [Matrix.mulVec_transpose]
  calc
    (w ᵥ* stackMatrices hkm G H) j = ∑ i : Fin n, w i * stackMatrices hkm G H i j := rfl
    _ = ∑ u : Fin k ⊕ Fin m, w (e.symm u) * Matrix.fromRows G H u j := by
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rcases u with a | b
        · rw [show e.symm (Sum.inl a) =
              ((finCongr hkm.symm).trans finSumFinEquiv.symm).symm (Sum.inl a) from rfl,
            stackMatrices_symm_inl, Matrix.fromRows_apply_inl]
        · rw [show e.symm (Sum.inr b) =
              ((finCongr hkm.symm).trans finSumFinEquiv.symm).symm (Sum.inr b) from rfl,
            stackMatrices_symm_inr, Matrix.fromRows_apply_inr]
    _ = (∑ i : Fin k, w (e.symm (Sum.inl i)) * G i j) +
          (∑ l : Fin m, w (e.symm (Sum.inr l)) * H l j) := Fintype.sum_sum_type _
    _ = ((w ∘ e.symm ∘ Sum.inl) ᵥ* G + (w ∘ e.symm ∘ Sum.inr) ᵥ* H) j := rfl

private lemma isUnit_mul_transpose_right_of_isUnit_stack {R : Type*} [CommRing R] {k m n : ℕ}
    (hkm : k + m = n) {G : Matrix (Fin k) (Fin n) R} {H : Matrix (Fin m) (Fin n) R}
    (hGH : G * Hᵀ = 0) (hU : IsUnit (stackMatrices hkm G H)) :
    IsUnit (H * Hᵀ) := by
  let M := stackMatrices hkm G H
  let e : Fin n ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hMM : IsUnit (M * Mᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact hM_det.mul hM_det
  let Q := (M * Mᵀ)⁻¹
  let C₂₂ : Matrix (Fin m) (Fin m) R := Q.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)
  have hHG : H * Gᵀ = 0 := by
    rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_transpose, hGH]
  have hmul : (H * Hᵀ) * C₂₂ = 1 := by
    ext i j
    have h1 : ((M * Mᵀ) * Q) (e.symm (Sum.inr i)) (e.symm (Sum.inr j)) =
        (1 : Matrix (Fin n) (Fin n) R) (e.symm (Sum.inr i)) (e.symm (Sum.inr j)) := by
      rw [Matrix.mul_nonsing_inv _ hMM]
    have hlhs : ((M * Mᵀ) * Q) (e.symm (Sum.inr i)) (e.symm (Sum.inr j)) =
        ((H * Hᵀ) * C₂₂) i j := by
      calc
        ((M * Mᵀ) * Q) (e.symm (Sum.inr i)) (e.symm (Sum.inr j)) =
            ∑ r : Fin n, (M * Mᵀ) (e.symm (Sum.inr i)) r * Q r (e.symm (Sum.inr j)) := rfl
        _ = ∑ u : Fin k ⊕ Fin m,
              (M * Mᵀ) (e.symm (Sum.inr i)) (e.symm u) * Q (e.symm u) (e.symm (Sum.inr j)) :=
            (Equiv.sum_comp e.symm _).symm
        _ = (∑ l : Fin k, (M * Mᵀ) (e.symm (Sum.inr i)) (e.symm (Sum.inl l)) *
                Q (e.symm (Sum.inl l)) (e.symm (Sum.inr j))) +
              (∑ l : Fin m, (M * Mᵀ) (e.symm (Sum.inr i)) (e.symm (Sum.inr l)) *
                Q (e.symm (Sum.inr l)) (e.symm (Sum.inr j))) := Fintype.sum_sum_type _
        _ = 0 + ((H * Hᵀ) * C₂₂) i j := by
            congr 1
            · refine Finset.sum_eq_zero fun l _ ↦ ?_
              have h0 : (M * Mᵀ) (e.symm (Sum.inr i)) (e.symm (Sum.inl l)) = (H * Gᵀ) i l := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                dsimp only [M, e]
                rw [stackMatrices_symm_inr, stackMatrices_symm_inl]
              rw [h0, hHG, Matrix.zero_apply, zero_mul]
            · refine Finset.sum_congr rfl fun l _ ↦ ?_
              have h2 : (M * Mᵀ) (e.symm (Sum.inr i)) (e.symm (Sum.inr l)) = (H * Hᵀ) i l := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                dsimp only [M, e]
                rw [stackMatrices_symm_inr, stackMatrices_symm_inr]
              rw [h2]
              rfl
        _ = ((H * Hᵀ) * C₂₂) i j := zero_add _
    have hrhs : (1 : Matrix (Fin n) (Fin n) R) (e.symm (Sum.inr i)) (e.symm (Sum.inr j)) =
        (1 : Matrix (Fin m) (Fin m) R) i j := by
      simp [Matrix.one_apply]
    rw [← hlhs, h1, hrhs]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul)

private lemma rowCode_eq_checkCode_of_mul_transpose_eq_zero_of_isUnit_stack {R : Type*}
    [CommRing R] {k m n : ℕ} (hkm : k + m = n) {G : Matrix (Fin k) (Fin n) R}
    {H : Matrix (Fin m) (Fin n) R} (hGH : G * Hᵀ = 0)
    (hU : IsUnit (stackMatrices hkm G H)) :
    rowCode G = checkCode H := by
  refine le_antisymm ((rowCode_le_checkCode_iff G H).mpr hGH) fun x hx ↦ ?_
  rw [mem_checkCode_iff] at hx
  let M := stackMatrices hkm G H
  let e : Fin n ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
  have hMt_det : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hHH_det : IsUnit (H * Hᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_right_of_isUnit_stack hkm hGH hU)
  let w : Fin n → R := Mᵀ⁻¹ *ᵥ x
  have hw : Mᵀ *ᵥ w = x := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMt_det, Matrix.one_mulVec]
  have hdecomp : x = (w ∘ e.symm ∘ Sum.inl) ᵥ* G + (w ∘ e.symm ∘ Sum.inr) ᵥ* H := by
    rw [← hw]
    exact stackMatrices_transpose_mulVec hkm G H w
  have hHG : H * Gᵀ = 0 := by
    rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_transpose, hGH]
  have hH_mul : (H * Hᵀ) *ᵥ (w ∘ e.symm ∘ Sum.inr) = 0 := by
    have h0 : H *ᵥ x = (H * Gᵀ) *ᵥ (w ∘ e.symm ∘ Sum.inl) +
        (H * Hᵀ) *ᵥ (w ∘ e.symm ∘ Sum.inr) := by
      calc
        H *ᵥ x = H *ᵥ ((w ∘ e.symm ∘ Sum.inl) ᵥ* G + (w ∘ e.symm ∘ Sum.inr) ᵥ* H) := by
            rw [← hdecomp]
        _ = H *ᵥ (Gᵀ *ᵥ (w ∘ e.symm ∘ Sum.inl)) + H *ᵥ (Hᵀ *ᵥ (w ∘ e.symm ∘ Sum.inr)) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_transpose, Matrix.mulVec_transpose]
        _ = (H * Gᵀ) *ᵥ (w ∘ e.symm ∘ Sum.inl) + (H * Hᵀ) *ᵥ (w ∘ e.symm ∘ Sum.inr) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hx, hHG, Matrix.zero_mulVec, zero_add] at h0
    exact h0.symm
  have hw₂ : w ∘ e.symm ∘ Sum.inr = 0 := by
    calc
      w ∘ e.symm ∘ Sum.inr = (1 : Matrix (Fin m) (Fin m) R) *ᵥ (w ∘ e.symm ∘ Sum.inr) :=
          (Matrix.one_mulVec _).symm
      _ = ((H * Hᵀ)⁻¹ * (H * Hᵀ)) *ᵥ (w ∘ e.symm ∘ Sum.inr) := by
          rw [Matrix.nonsing_inv_mul _ hHH_det]
      _ = (H * Hᵀ)⁻¹ *ᵥ ((H * Hᵀ) *ᵥ (w ∘ e.symm ∘ Sum.inr)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hH_mul, Matrix.mulVec_zero]
  rw [hdecomp, hw₂, Matrix.zero_vecMul, add_zero]
  exact mem_rowCode_iff.mpr ⟨_, rfl⟩

private lemma isFullRowRank_blocks_of_isUnit_stack {R : Type*} [CommRing R] [IsLocalRing R]
    {k m n : ℕ} (hkm : k + m = n) {G : Matrix (Fin k) (Fin n) R}
    {H : Matrix (Fin m) (Fin n) R} (hU : IsUnit (stackMatrices hkm G H)) :
    IsFullRowRank G ∧ IsFullRowRank H := by
  let M := stackMatrices hkm G H
  let e : Fin n ≃ Fin k ⊕ Fin m := (finCongr hkm.symm).trans finSumFinEquiv.symm
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  let N := M⁻¹
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M hM_det
  constructor
  · rw [isFullRowRank_iff_exists_mul_eq_one]
    refine ⟨N.submatrix id (e.symm ∘ Sum.inl), Matrix.ext fun i l ↦ ?_⟩
    have h1 := congrFun (congrFun hMN (e.symm (Sum.inl i))) (e.symm (Sum.inl l))
    calc
      (G * N.submatrix id (e.symm ∘ Sum.inl)) i l =
          ∑ j : Fin n, G i j * N j (e.symm (Sum.inl l)) := rfl
      _ = ∑ j : Fin n, M (e.symm (Sum.inl i)) j * N j (e.symm (Sum.inl l)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [M, e]
          rw [stackMatrices_symm_inl]
      _ = (1 : Matrix (Fin n) (Fin n) R) (e.symm (Sum.inl i)) (e.symm (Sum.inl l)) := h1
      _ = (1 : Matrix (Fin k) (Fin k) R) i l := by
          simp [Matrix.one_apply]
  · rw [isFullRowRank_iff_exists_mul_eq_one]
    refine ⟨N.submatrix id (e.symm ∘ Sum.inr), Matrix.ext fun i l ↦ ?_⟩
    have h1 := congrFun (congrFun hMN (e.symm (Sum.inr i))) (e.symm (Sum.inr l))
    calc
      (H * N.submatrix id (e.symm ∘ Sum.inr)) i l =
          ∑ j : Fin n, H i j * N j (e.symm (Sum.inr l)) := rfl
      _ = ∑ j : Fin n, M (e.symm (Sum.inr i)) j * N j (e.symm (Sum.inr l)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [M, e]
          rw [stackMatrices_symm_inr]
      _ = (1 : Matrix (Fin n) (Fin n) R) (e.symm (Sum.inr i)) (e.symm (Sum.inr l)) := h1
      _ = (1 : Matrix (Fin m) (Fin m) R) i l := by
          simp [Matrix.one_apply]

/-- If `G * Hᵀ = 0` and the stacked matrix of `G` and `H` is invertible over a commutative local
ring `R`, then `G` generates `checkCode H`, `H` checks `checkCode H`, `checkCode H` is LCD, and
both `G` and `H` have full row rank. -/
theorem isGenMatrix_and_isLCD_of_mul_transpose_eq_zero_of_isUnit_stack {R : Type*} [CommRing R]
    [IsLocalRing R] {k n : ℕ} (hk : k ≤ n) {G : Matrix (Fin k) (Fin n) R}
    {H : Matrix (Fin (n - k)) (Fin n) R} (hGH : G * Hᵀ = 0)
    (hU : IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H)) :
    IsGenMatrix (checkCode H) G ∧ IsParCheckMatrix (checkCode H) H ∧
      (checkCode H).IsLCD ∧ IsFullRowRank G ∧ IsFullRowRank H := by
  have hgen : IsGenMatrix (checkCode H) G :=
    (isGenMatrix_def _ _).mpr
      (rowCode_eq_checkCode_of_mul_transpose_eq_zero_of_isUnit_stack (Nat.add_sub_cancel' hk)
        hGH hU)
  have hpar : IsParCheckMatrix (checkCode H) H := (isParCheckMatrix_def _ _).mpr rfl
  have hLCD : (checkCode H).IsLCD :=
    isLCD_of_isUnit_stackMatrices (Nat.add_sub_cancel' hk) hgen hpar hU
  obtain ⟨hGr, hHr⟩ := isFullRowRank_blocks_of_isUnit_stack (Nat.add_sub_cancel' hk) hU
  exact ⟨hgen, hpar, hLCD, hGr, hHr⟩

private def residueVecMap (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) :
    (Fin n → R) →ₛₗ[IsLocalRing.residue R] (Fin n → IsLocalRing.ResidueField R) where
  toFun v i := IsLocalRing.residue R (v i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_mul _ _ _

private lemma residueVecMap_dotProduct {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (x y : Fin n → R) :
    residueVecMap R n x ⬝ᵥ residueVecMap R n y = IsLocalRing.residue R (x ⬝ᵥ y) := by
  simp [residueVecMap, dotProduct, map_sum, map_mul]

private lemma residueVecMap_mulVec {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (x : Fin n → R) :
    residueVecMap R k (A *ᵥ x) = (A.map (IsLocalRing.residue R)) *ᵥ residueVecMap R n x := by
  ext i
  simp [residueVecMap, Matrix.mulVec, dotProduct, map_sum, map_mul]

private lemma residueVecMap_vecMul {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    (x : Fin k → R) (A : Matrix (Fin k) (Fin n) R) :
    residueVecMap R n (x ᵥ* A) = residueVecMap R k x ᵥ* (A.map (IsLocalRing.residue R)) := by
  ext j
  simp [residueVecMap, Matrix.vecMul, dotProduct, map_sum, map_mul]

private lemma residueVecMap_surjective {R : Type*} [CommRing R] [IsLocalRing R] (n : ℕ) :
    Function.Surjective (residueVecMap R n) := by
  intro y
  choose x hx using fun i ↦ IsLocalRing.residue_surjective (y i)
  exact ⟨x, funext hx⟩

private lemma residue_map_isLCD {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} (hC : C.IsLCD) :
    (C.map (residueVecMap R n)).IsLCD := by
  rw [Submodule.isLCD_iff_forall]
  intro xbar hxbar hdot
  obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.mp hxbar
  obtain ⟨z, hz_ne, hz_ann⟩ := exists_ne_zero_mul_mem_maximalIdeal_eq_zero (R := R)
  have hzxC : z • x ∈ C := C.smul_mem z hxC
  have hzx_dual : z • x ∈ Submodule.euclideanDual C := by
    rw [Submodule.mem_euclideanDual]
    intro c hcC
    have hc_bar : residueVecMap R n c ∈ C.map (residueVecMap R n) :=
      Submodule.mem_map_of_mem hcC
    have hxc_bar : residueVecMap R n c ⬝ᵥ residueVecMap R n x = 0 := hdot _ hc_bar
    rw [residueVecMap_dotProduct, IsLocalRing.residue_eq_zero_iff] at hxc_bar
    calc
      c ⬝ᵥ (z • x) = z * (c ⬝ᵥ x) := by rw [dotProduct_smul, smul_eq_mul]
      _ = 0 := hz_ann _ hxc_bar
  have hzx0 : z • x = 0 := hC.eq_zero_of_mem_of_mem_euclideanDual hzxC hzx_dual
  ext i
  have hzi : z * x i = 0 := congrFun hzx0 i
  by_contra hxi
  dsimp [residueVecMap] at hxi
  change IsLocalRing.residue R (x i) ≠ 0 at hxi
  rw [IsLocalRing.residue_ne_zero_iff_isUnit] at hxi
  have hz0 : z = 0 := by
    calc
      z = z * (x i * ↑hxi.unit⁻¹) := by simp
      _ = (z * x i) * ↑hxi.unit⁻¹ := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hzi, zero_mul]
  exact hz_ne hz0

private lemma exists_gen_of_isLCD {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} (hC : C.IsLCD) :
    ∃ k ≤ n, ∃ G : Matrix (Fin k) (Fin n) R,
      IsGenMatrix C G ∧ IsFullRowRank G ∧ IsUnit (G * Gᵀ) ∧
        (G.map (IsLocalRing.residue R)).generatedBy = C.map (residueVecMap R n) := by
  classical
  let φ := IsLocalRing.residue R
  let Cbar := C.map (residueVecMap R n)
  have hCbar_LCD : Cbar.IsLCD := residue_map_isLCD hC
  let k := Module.finrank (IsLocalRing.ResidueField R) Cbar
  have hk : k ≤ n := by
    calc
      k ≤ Module.finrank (IsLocalRing.ResidueField R) (Fin n → IsLocalRing.ResidueField R) :=
          Submodule.finrank_le Cbar
      _ = n := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let b : Module.Basis (Fin k) (IsLocalRing.ResidueField R) Cbar :=
    Module.finBasis (IsLocalRing.ResidueField R) Cbar
  have hlift : ∀ i : Fin k, ∃ v ∈ C, residueVecMap R n v = (b i : Fin n → _) := fun i ↦
    Submodule.mem_map.mp (b i).prop
  choose v hv_mem hv_eq using hlift
  let G : Matrix (Fin k) (Fin n) R := Matrix.of v
  have hG_le : rowCode G ≤ C := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_rowCode_iff.mp hx
    rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem C fun i _ ↦ C.smul_mem (a i) (hv_mem i)
  have hGbar_eq : G.map φ = Matrix.of (fun i ↦ (b i : Fin n → IsLocalRing.ResidueField R)) := by
    ext i j
    exact congrFun (hv_eq i) j
  have hGbar_gen : (G.map φ).generatedBy = Cbar := by
    rw [hGbar_eq]
    exact (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
      (TauCeti.LinearCode.isGeneratorMatrix_of_basis b)
  have hGbar_li : LinearIndependent (IsLocalRing.ResidueField R) (G.map φ).row := by
    rw [hGbar_eq]
    exact TauCeti.LinearCode.linearIndependent_row_of_basis b
  have hG_rank : IsFullRowRank G := by
    rw [isFullRowRank_def, hGbar_li.rank_matrix, Fintype.card_fin]
  have hGram_bar : IsUnit (G.map φ * (G.map φ)ᵀ) :=
    (Matrix.generatedBy_isLCD_iff_isUnit_mul_transpose hGbar_li).mp (hGbar_gen ▸ hCbar_LCD)
  have hGram_det : IsUnit (G * Gᵀ).det := by
    have hmap : (G * Gᵀ).map φ = G.map φ * (G.map φ)ᵀ := by
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have hdet : φ (G * Gᵀ).det = ((G * Gᵀ).map φ).det := by
      rw [RingHom.map_det]
      rfl
    rw [hdet, hmap]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hGram_bar).ne_zero
  have hGram : IsUnit (G * Gᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr hGram_det
  have hD_bot : C ⊓ checkCode G = ⊥ := by
    rw [eq_bot_iff]
    intro r ⟨hrC, hrG⟩
    rw [Submodule.mem_bot]
    by_contra hr_ne
    have hmem_max : ∀ w ∈ C ⊓ checkCode G, ∀ j : Fin n, w j ∈ IsLocalRing.maximalIdeal R := by
      intro w ⟨hwC, hwG⟩ j
      have hwbar_C : residueVecMap R n w ∈ Cbar := Submodule.mem_map_of_mem hwC
      have hwbar_dual : residueVecMap R n w ∈ Cbar.euclideanDual := by
        rw [← hGbar_gen, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
          Matrix.mem_checkedBy_iff, ← residueVecMap_mulVec, mem_checkCode_iff.mp hwG, map_zero]
      have hwbar0 : residueVecMap R n w = 0 :=
        hCbar_LCD.eq_zero_of_mem_of_mem_euclideanDual hwbar_C hwbar_dual
      rw [← IsLocalRing.residue_eq_zero_iff]
      exact congrFun hwbar0 j
    have : IsArtinianRing R := isArtinian_of_finite
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson R
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.zero_eq_bot] at hN
    let P : ℕ → Prop := fun j ↦ ∀ s ∈ IsLocalRing.maximalIdeal R ^ j, s • r = 0
    have hPN : P N := fun s hs ↦ by
      rw [hN] at hs
      rw [(Submodule.mem_bot R).mp hs, zero_smul]
    have hP0 : ¬ P 0 := by
      intro h0
      have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R ^ 0 := by
        rw [pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      exact hr_ne (by simpa using h0 1 h1)
    let m := Nat.find ⟨N, hPN⟩
    have hm_spec : P m := Nat.find_spec ⟨N, hPN⟩
    have hm_ne : m ≠ 0 := fun h0 ↦ hP0 (h0 ▸ hm_spec)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hPj : ¬ P j := Nat.find_min ⟨N, hPN⟩ (by omega)
    dsimp only [P] at hPj
    push Not at hPj
    obtain ⟨s, hs_mem, hs_ne⟩ := hPj
    let d' : Fin n → R := s • r
    have hd'_D : d' ∈ C ⊓ checkCode G := Submodule.smul_mem _ s ⟨hrC, hrG⟩
    have hd'_ann : ∀ u ∈ IsLocalRing.maximalIdeal R, u • d' = 0 := fun u hu ↦ by
      have hsu : s * u ∈ IsLocalRing.maximalIdeal R ^ m := by
        rw [hj, pow_succ]
        exact Ideal.mul_mem_mul hs_mem hu
      simpa [d', mul_comm, smul_smul] using hm_spec (s * u) hsu
    have hd'_dual : d' ∈ Submodule.euclideanDual C := by
      rw [Submodule.mem_euclideanDual]
      intro c hcC
      let a : Fin k → R := (G * Gᵀ)⁻¹ *ᵥ (G *ᵥ c)
      let d : Fin n → R := c - a ᵥ* G
      have hd_C : d ∈ C := C.sub_mem hcC (hG_le (mem_rowCode_iff.mpr ⟨a, rfl⟩))
      have hd_G : d ∈ checkCode G := by
        rw [mem_checkCode_iff, Matrix.mulVec_sub]
        have hGa : G *ᵥ (a ᵥ* G) = G *ᵥ c := by
          dsimp only [a]
          rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGram_det, Matrix.one_mulVec]
        rw [hGa, sub_self]
      have hc_eq : c = a ᵥ* G + d := by simp [d]
      have h1 : (a ᵥ* G) ⬝ᵥ d' = 0 := by
        rw [← Matrix.dotProduct_mulVec, mem_checkCode_iff.mp hd'_D.2, dotProduct_zero]
      have h2 : d ⬝ᵥ d' = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 := congrFun (hd'_ann (d i) (hmem_max d ⟨hd_C, hd_G⟩ i)) i
        simpa [smul_eq_mul] using h0
      rw [hc_eq, add_dotProduct, h1, h2, zero_add]
    exact hs_ne (hC.eq_zero_of_mem_of_mem_euclideanDual hd'_D.1 hd'_dual)
  have hC_eq : rowCode G = C := by
    refine le_antisymm hG_le fun c hcC ↦ ?_
    let a : Fin k → R := (G * Gᵀ)⁻¹ *ᵥ (G *ᵥ c)
    let r : Fin n → R := c - a ᵥ* G
    have hr_C : r ∈ C := C.sub_mem hcC (hG_le (mem_rowCode_iff.mpr ⟨a, rfl⟩))
    have hr_G : r ∈ checkCode G := by
      rw [mem_checkCode_iff, Matrix.mulVec_sub]
      have hGa : G *ᵥ (a ᵥ* G) = G *ᵥ c := by
        dsimp only [a]
        rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGram_det, Matrix.one_mulVec]
      rw [hGa, sub_self]
    have hr0 : r = 0 := (Submodule.mem_bot R).mp (hD_bot ▸ ⟨hr_C, hr_G⟩)
    have hc_eq : c = a ᵥ* G := sub_eq_zero.mp hr0
    exact mem_rowCode_iff.mpr ⟨a, hc_eq.symm⟩
  exact ⟨k, hk, G, (isGenMatrix_def C G).mpr hC_eq, hG_rank, hGram, hGbar_gen⟩

/-- Over a finite commutative local ring, every LCD code `C` of length `n` admits a rank `k ≤ n`,
a full-row-rank `k × n` generator matrix `G`, and a full-row-rank `(n - k) × n` parity-check
matrix `H` with `G * Hᵀ = 0`. -/
theorem IsLCD.exists_gen_parCheck {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} (hC : C.IsLCD) :
    ∃ k ≤ n, ∃ (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin (n - k)) (Fin n) R),
      IsGenMatrix C G ∧ IsParCheckMatrix C H ∧ IsFullRowRank G ∧ IsFullRowRank H ∧ G * Hᵀ = 0 := by
  classical
  obtain ⟨k, hk, G, hG, hG_rank, hGram, hGbar_gen⟩ := exists_gen_of_isLCD hC
  let φ := IsLocalRing.residue R
  let Cbar := C.map (residueVecMap R n)
  have hCbar_LCD : Cbar.IsLCD := residue_map_isLCD hC
  have hdim_dual : Module.finrank (IsLocalRing.ResidueField R) Cbar.euclideanDual = n - k := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual Cbar
    rw [Fintype.card_fin] at hsum
    have hk' : Module.finrank (IsLocalRing.ResidueField R) (G.map φ).generatedBy = k := by
      have hli : LinearIndependent (IsLocalRing.ResidueField R) (G.map φ).row := by
        have hrk : (G.map φ).rank = Fintype.card (Fin k) := by
          simpa [isFullRowRank_def] using hG_rank
        rwa [Matrix.rank_eq_card_iff_vecMul_injective, Matrix.vecMul_injective_iff] at hrk
      rw [← TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        ((TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl) hli, Fintype.card_fin]
    have hkCbar : Module.finrank (IsLocalRing.ResidueField R) Cbar = k :=
      (LinearEquiv.ofEq _ _ hGbar_gen).finrank_eq.symm.trans hk'
    omega
  let b' : Module.Basis (Fin (n - k)) (IsLocalRing.ResidueField R) Cbar.euclideanDual :=
    Module.finBasisOfFinrankEq (IsLocalRing.ResidueField R) Cbar.euclideanDual hdim_dual
  have hlift' : ∀ i : Fin (n - k), ∃ w₀ : Fin n → R,
      residueVecMap R n w₀ = (b' i : Fin n → IsLocalRing.ResidueField R) := fun i ↦
    residueVecMap_surjective n (b' i : Fin n → IsLocalRing.ResidueField R)
  choose w₀ hw₀_eq using hlift'
  have hGram_det : IsUnit (G * Gᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hGram
  let w : Fin (n - k) → Fin n → R := fun i ↦ w₀ i - ((G * Gᵀ)⁻¹ *ᵥ (G *ᵥ w₀ i)) ᵥ* G
  let H : Matrix (Fin (n - k)) (Fin n) R := Matrix.of w
  have hGw : ∀ i, G *ᵥ w i = 0 := fun i ↦ by
    simp only [w, Matrix.mulVec_sub]
    have hproj : G *ᵥ (((G * Gᵀ)⁻¹ *ᵥ (G *ᵥ w₀ i)) ᵥ* G) = G *ᵥ w₀ i := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGram_det, Matrix.one_mulVec]
    rw [hproj, sub_self]
  have hGH : G * Hᵀ = 0 := by
    ext i j
    have hij := congrFun (hGw j) i
    simpa [H, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
  have hHbar_eq : H.map φ = Matrix.of (fun i ↦ (b' i : Fin n → IsLocalRing.ResidueField R)) := by
    ext i j
    have hGb' : (G.map φ) *ᵥ (b' i : Fin n → _) = 0 := by
      rw [← Matrix.mem_checkedBy_iff, Matrix.checkedBy_eq_euclideanDual_generatedBy, hGbar_gen]
      exact (b' i).prop
    have hGw₀_bar : residueVecMap R k (G *ᵥ w₀ i) = 0 := by
      rw [residueVecMap_mulVec, hw₀_eq i, hGb']
    have hcoeff_bar : residueVecMap R k ((G * Gᵀ)⁻¹ *ᵥ (G *ᵥ w₀ i)) = 0 := by
      rw [residueVecMap_mulVec, hGw₀_bar, Matrix.mulVec_zero]
    have hproj_bar : residueVecMap R n (((G * Gᵀ)⁻¹ *ᵥ (G *ᵥ w₀ i)) ᵥ* G) = 0 := by
      rw [residueVecMap_vecMul, hcoeff_bar, Matrix.zero_vecMul]
    have hw_bar : residueVecMap R n (w i) = (b' i : Fin n → _) := by
      simp only [w, map_sub, hw₀_eq i, hproj_bar, sub_zero]
    exact congrFun hw_bar j
  have hHbar_gen : (H.map φ).generatedBy = Cbar.euclideanDual := by
    rw [hHbar_eq]
    exact (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
      (TauCeti.LinearCode.isGeneratorMatrix_of_basis b')
  have hstack_bar : IsUnit ((stackMatrices (Nat.add_sub_cancel' hk) G H).map φ) := by
    let Mbar := (stackMatrices (Nat.add_sub_cancel' hk) G H).map φ
    have hMbar_eq : Mbar = stackMatrices (Nat.add_sub_cancel' hk) (G.map φ) (H.map φ) := by
      ext i j
      simp only [Mbar, Matrix.map_apply, stackMatrices_apply]
      split_ifs <;> rfl
    rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro x hx
    change Mbar *ᵥ x = 0 at hx
    rw [hMbar_eq, stackMatrices_mulVec_eq_zero_iff] at hx
    have hx_dual : x ∈ Cbar.euclideanDual := by
      dsimp only [Cbar]
      rw [← hGbar_gen, ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]
      exact hx.1
    have hx_Cbar : x ∈ Cbar := by
      rw [← Submodule.euclideanDual_euclideanDual Cbar, ← hHbar_gen,
        ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]
      exact hx.2
    exact hCbar_LCD.eq_zero_of_mem_of_mem_euclideanDual hx_Cbar hx_dual
  have hstack_det : IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have hdet : φ (stackMatrices (Nat.add_sub_cancel' hk) G H).det =
        ((stackMatrices (Nat.add_sub_cancel' hk) G H).map φ).det := by
      rw [RingHom.map_det]
      rfl
    rw [hdet]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hstack_bar).ne_zero
  have hstack : IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hstack_det
  have hG_check : IsGenMatrix (checkCode H) G :=
    (isGenMatrix_def _ _).mpr
      (rowCode_eq_checkCode_of_mul_transpose_eq_zero_of_isUnit_stack (Nat.add_sub_cancel' hk)
        hGH hstack)
  have hH_par : IsParCheckMatrix C H := by
    rw [isParCheckMatrix_def]
    calc
      checkCode H = rowCode G := ((isGenMatrix_def _ _).mp hG_check).symm
      _ = C := (isGenMatrix_def C G).mp hG
  obtain ⟨_, hH_rank⟩ := isFullRowRank_blocks_of_isUnit_stack (Nat.add_sub_cancel' hk) hstack
  exact ⟨k, hk, G, H, hG, hH_par, hG_rank, hH_rank, hGH⟩

private lemma euclideanDual_map_funCongrLeft {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] (e : ι ≃ κ) (C : TauCeti.LinearCode R ι) :
    Submodule.euclideanDual
        (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))) =
      (Submodule.euclideanDual C).map
        (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  let f : (ι → R) ≃ₗ[R] (κ → R) := LinearEquiv.funCongrLeft R R e.symm
  have hdot : ∀ x y : ι → R, f x ⬝ᵥ f y = x ⬝ᵥ y := fun x y ↦ by
    simp only [dotProduct, f, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    exact Equiv.sum_comp e.symm fun i ↦ x i * y i
  ext y
  obtain ⟨z, rfl⟩ := f.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_euclideanDual,
    Submodule.mem_euclideanDual]
  constructor
  · intro h x hx
    rw [← hdot x z]
    exact h (f x) (Submodule.mem_map_of_mem hx)
  · rintro h _ ⟨x, hx, rfl⟩
    rw [LinearEquiv.coe_coe, hdot x z]
    exact h x hx

private lemma isLCD_map_equiv {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (C : TauCeti.LinearCode R ι) :
    (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))).IsLCD ↔ C.IsLCD := by
  classical
  let f : (ι → R) ≃ₗ[R] (κ → R) := LinearEquiv.funCongrLeft R R e.symm
  have hinf : (C ⊓ Submodule.euclideanDual C).map (f : (ι → R) →ₗ[R] (κ → R)) =
      C.map (f : (ι → R) →ₗ[R] (κ → R)) ⊓
        (Submodule.euclideanDual C).map (f : (ι → R) →ₗ[R] (κ → R)) :=
    Submodule.map_inf _ f.injective
  have hbot : ∀ S : Submodule R (ι → R),
      S.map (f : (ι → R) →ₗ[R] (κ → R)) = ⊥ ↔ S = ⊥ := fun S ↦
    ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦
        (Submodule.mem_bot R).mpr (f.injective ((Submodule.mem_bot R).mp
          (h ▸ Submodule.mem_map_of_mem hx))),
      fun h ↦ by rw [h, Submodule.map_bot]⟩
  rw [Submodule.isLCD_iff_inf_eq_bot, Submodule.isLCD_iff_inf_eq_bot,
    euclideanDual_map_funCongrLeft e C, ← hinf, hbot]

/-- Over a finite commutative local ring, an LCD code and its Euclidean dual span the ambient
word space. -/
theorem IsLCD.sup_euclideanDual_eq_top {R ι : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [Fintype ι] {C : TauCeti.LinearCode R ι} (hC : C.IsLCD) :
    C ⊔ Submodule.euclideanDual C = ⊤ := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f : (ι → R) ≃ₗ[R] (Fin (Fintype.card ι) → R) := LinearEquiv.funCongrLeft R R e.symm
  let C' : TauCeti.LinearCode R (Fin (Fintype.card ι)) := C.map (f : (ι → R) →ₗ[R] _)
  have hC' : C'.IsLCD := (isLCD_map_equiv e C).mpr hC
  obtain ⟨k, hk, G, H, hG, hH, _, _, hGH⟩ := IsLCD.exists_gen_parCheck hC'
  have hU : IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H) :=
    (isLCD_iff_isUnit_stackMatrices hk hG hH).mp hC'
  have hsup' : C' ⊔ Submodule.euclideanDual C' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hMt_det : IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H)ᵀ.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hU
    let w := (stackMatrices (Nat.add_sub_cancel' hk) G H)ᵀ⁻¹ *ᵥ x
    have hw : (stackMatrices (Nat.add_sub_cancel' hk) G H)ᵀ *ᵥ w = x := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMt_det, Matrix.one_mulVec]
    rw [← hw, stackMatrices_transpose_mulVec]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [← (isGenMatrix_def C' G).mp hG]
      exact mem_rowCode_iff.mpr ⟨_, rfl⟩
    · rw [← (isGenMatrix_def C' G).mp hG, euclideanDual_rowCode]
      exact (rowCode_le_checkCode_iff H G).mpr (by
        rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_transpose, hGH])
        (mem_rowCode_iff.mpr ⟨_, rfl⟩)
  rw [euclideanDual_map_funCongrLeft e C, ← Submodule.map_sup] at hsup'
  exact Submodule.map_eq_top_iff.mp hsup'

/-- Over a finite commutative local ring, the Euclidean dual of an LCD code is LCD. -/
theorem IsLCD.euclideanDual {R ι : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype ι]
    {C : TauCeti.LinearCode R ι} (hC : C.IsLCD) :
    (Submodule.euclideanDual C).IsLCD := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f : (ι → R) ≃ₗ[R] (Fin (Fintype.card ι) → R) := LinearEquiv.funCongrLeft R R e.symm
  let C' : TauCeti.LinearCode R (Fin (Fintype.card ι)) := C.map (f : (ι → R) →ₗ[R] _)
  have hC' : C'.IsLCD := (isLCD_map_equiv e C).mpr hC
  obtain ⟨k, hk, G, H, hG, hH, _, _, hGH⟩ := IsLCD.exists_gen_parCheck hC'
  have hU : IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H) :=
    (isLCD_iff_isUnit_stackMatrices hk hG hH).mp hC'
  have hHG : H * Gᵀ = 0 := by
    rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_transpose, hGH]
  have hU_symm : IsUnit (stackMatrices ((add_comm (Fintype.card ι - k) k).trans
      (Nat.add_sub_cancel' hk)) H G) := (isUnit_stackMatrices_comm _ G H).mpr hU
  have hrowH : rowCode H = Submodule.euclideanDual C' := by
    rw [← (isGenMatrix_def C' G).mp hG, euclideanDual_rowCode]
    exact rowCode_eq_checkCode_of_mul_transpose_eq_zero_of_isUnit_stack _ hHG hU_symm
  have hparG : checkCode G = Submodule.euclideanDual C' := by
    rw [← (isGenMatrix_def C' G).mp hG, euclideanDual_rowCode]
  have hdual'_LCD : (Submodule.euclideanDual C').IsLCD :=
    isLCD_of_isUnit_stackMatrices _ ((isGenMatrix_def _ H).mpr hrowH)
      ((isParCheckMatrix_def _ G).mpr hparG) hU_symm
  rw [euclideanDual_map_funCongrLeft e C, isLCD_map_equiv] at hdual'_LCD
  exact hdual'_LCD

/-- Over a finite commutative local ring, the Euclidean dual of `C` is LCD if and only if `C` is
LCD. -/
theorem isLCD_euclideanDual_iff {R ι : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype ι]
    (C : TauCeti.LinearCode R ι) :
    (Submodule.euclideanDual C).IsLCD ↔ C.IsLCD := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsLCD.euclideanDual h⟩
  have hle : C ≤ Submodule.euclideanDual (Submodule.euclideanDual C) :=
    Submodule.le_euclideanDual_comm.mp le_rfl
  exact Submodule.isLCD_def.mpr (Disjoint.mono_left hle h.disjoint.symm)

end LCDCharacterization

/-! ### 5. Unique invertible left factorization through a generator matrix -/

section LeftFactorization

/-- If `G` is a full-row-rank `k × n` generator matrix for `C` over a commutative local ring and
`A₁` is any `k × n` matrix whose rows belong to `C`, then there is a unique `k × k` matrix `L`
such that `L * G = A₁`. -/
theorem IsGenMatrix.existsUnique_leftFactor {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} {G : Matrix (Fin k) (Fin n) R}
    (hG : IsGenMatrix C G) (hG_rank : IsFullRowRank G)
    {A₁ : Matrix (Fin k) (Fin n) R} (hA₁ : ∀ i, A₁.row i ∈ C) :
    ∃! L : Matrix (Fin k) (Fin k) R, L * G = A₁ := by
  have hrow : ∀ i : Fin k, ∃ l : Fin k → R, l ᵥ* G = A₁.row i := fun i ↦
    mem_rowCode_iff.mp ((isGenMatrix_def C G).mp hG ▸ hA₁ i)
  choose L_rows hL_rows using hrow
  refine ⟨Matrix.of L_rows, ?_, ?_⟩
  · ext i j
    exact congrFun (hL_rows i) j
  · intro L' hL'
    obtain ⟨B, hB⟩ := (isFullRowRank_iff_exists_mul_eq_one G).mp hG_rank
    have hmul : L' * G = Matrix.of L_rows * G := by
      rw [hL']
      ext i j
      exact (congrFun (hL_rows i) j).symm
    calc
      L' = L' * 1 := (Matrix.mul_one L').symm
      _ = L' * (G * B) := by rw [hB]
      _ = (L' * G) * B := (Matrix.mul_assoc L' G B).symm
      _ = (Matrix.of L_rows * G) * B := by rw [hmul]
      _ = Matrix.of L_rows * (G * B) := Matrix.mul_assoc _ _ _
      _ = Matrix.of L_rows * 1 := by rw [hB]
      _ = Matrix.of L_rows := Matrix.mul_one _

/-- If `L * G = A₁` and `A₁` has full row rank over a commutative local ring, then the square
left factor `L` is a unit. -/
theorem isUnit_of_mul_eq_isFullRowRank {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    {G A₁ : Matrix (Fin k) (Fin n) R} {L : Matrix (Fin k) (Fin k) R}
    (hL : L * G = A₁) (hA₁ : IsFullRowRank A₁) : IsUnit L := by
  obtain ⟨B, hB⟩ := (isFullRowRank_iff_exists_mul_eq_one A₁).mp hA₁
  have hLB : L * (G * B) = 1 := by
    rw [← Matrix.mul_assoc, hL, hB]
  exact (Matrix.isUnit_iff_isUnit_det L).mpr (Matrix.isUnit_det_of_right_inverse hLB)

/-- If `G` is a full-row-rank `k × n` generator matrix for `C` over a commutative local ring and
`A₁` is a full-row-rank `k × n` matrix whose rows belong to `C`, then there is a unique `k × k`
matrix `L` with `L * G = A₁`, and this `L` is a unit. -/
theorem IsGenMatrix.isUnit_leftFactor_of_isFullRowRank {R : Type*} [CommRing R] [IsLocalRing R]
    {k n : ℕ} {C : TauCeti.LinearCode R (Fin n)} {G : Matrix (Fin k) (Fin n) R}
    (hG : IsGenMatrix C G) (hG_rank : IsFullRowRank G)
    {A₁ : Matrix (Fin k) (Fin n) R} (hA₁ : ∀ i, A₁.row i ∈ C) (hA₁_rank : IsFullRowRank A₁) :
    ∃! L : Matrix (Fin k) (Fin k) R, L * G = A₁ ∧ IsUnit L := by
  obtain ⟨L, hL, hL_uniq⟩ := hG.existsUnique_leftFactor hG_rank hA₁
  exact ⟨L, ⟨hL, isUnit_of_mul_eq_isFullRowRank hL hA₁_rank⟩, fun L' ⟨hL', _⟩ ↦ hL_uniq L' hL'⟩

end LeftFactorization

/-! ### 6. Access structures (Section 2.1) -/

section AccessStructures

variable {P : Type*}

/-- A collection `A : Set (Set P)` of participant subsets is *monotone* when it is closed under
taking supersets. -/
def IsMonotoneCollection (A : Set (Set P)) : Prop :=
  ∀ ⦃B C : Set P⦄, B ∈ A → B ⊆ C → C ∈ A

/-- An *access structure* on a participant type `P` is a monotone collection of nonempty subsets
of `P`. -/
def IsAccessStructure (A : Set (Set P)) : Prop :=
  IsMonotoneCollection A ∧ ∀ B ∈ A, B.Nonempty

/-- Definitional characterization of `IsMonotoneCollection`. -/
theorem isMonotoneCollection_def (A : Set (Set P)) :
    IsMonotoneCollection A ↔ ∀ ⦃B C : Set P⦄, B ∈ A → B ⊆ C → C ∈ A :=
  Iff.rfl

/-- Definitional characterization of `IsAccessStructure`. -/
theorem isAccessStructure_def (A : Set (Set P)) :
    IsAccessStructure A ↔ IsMonotoneCollection A ∧ ∀ B ∈ A, B.Nonempty :=
  Iff.rfl

/-- A monotone collection contains every superset of any of its members. -/
theorem IsMonotoneCollection.superset {A : Set (Set P)} (hA : IsMonotoneCollection A)
    {B C : Set P} (hB : B ∈ A) (hBC : B ⊆ C) : C ∈ A :=
  hA hB hBC

/-- An access structure is monotone. -/
theorem IsAccessStructure.monotone {A : Set (Set P)} (hA : IsAccessStructure A) :
    IsMonotoneCollection A :=
  hA.1

/-- Every authorized subset in an access structure is nonempty. -/
theorem IsAccessStructure.nonempty_of_mem {A : Set (Set P)} (hA : IsAccessStructure A)
    {B : Set P} (hB : B ∈ A) : B.Nonempty :=
  hA.2 B hB

/-- The empty subset cannot belong to an access structure. -/
theorem IsAccessStructure.notMem_empty {A : Set (Set P)} (hA : IsAccessStructure A) :
    (∅ : Set P) ∉ A :=
  fun h ↦ (hA.nonempty_of_mem h).ne_empty rfl

/-- A collection is an access structure if and only if it is monotone and does not contain `∅`. -/
theorem isAccessStructure_iff_notMem_empty (A : Set (Set P)) :
    IsAccessStructure A ↔ IsMonotoneCollection A ∧ (∅ : Set P) ∉ A := by
  refine ⟨fun hA ↦ ⟨hA.monotone, hA.notMem_empty⟩, fun ⟨hmono, hemp⟩ ↦ ⟨hmono, fun B hB ↦ ?_⟩⟩
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hemp hB

/-- The empty collection is monotone. -/
@[simp]
theorem isMonotoneCollection_empty : IsMonotoneCollection (∅ : Set (Set P)) :=
  fun _ _ h ↦ h.elim

/-- The empty collection is an access structure. -/
@[simp]
theorem isAccessStructure_empty : IsAccessStructure (∅ : Set (Set P)) :=
  ⟨isMonotoneCollection_empty, fun _ h ↦ h.elim⟩

/-- The full power set is monotone. -/
@[simp]
theorem isMonotoneCollection_univ : IsMonotoneCollection (Set.univ : Set (Set P)) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- The full power set is not an access structure because it contains the empty set. -/
@[simp]
theorem not_isAccessStructure_univ : ¬ IsAccessStructure (Set.univ : Set (Set P)) :=
  fun h ↦ h.notMem_empty (Set.mem_univ _)

/-- The intersection of two monotone collections is monotone. -/
theorem isMonotoneCollection_inter {A₁ A₂ : Set (Set P)} (h₁ : IsMonotoneCollection A₁)
    (h₂ : IsMonotoneCollection A₂) : IsMonotoneCollection (A₁ ∩ A₂) :=
  fun _ _ ⟨hB₁, hB₂⟩ hBC ↦ ⟨h₁ hB₁ hBC, h₂ hB₂ hBC⟩

/-- The union of two monotone collections is monotone. -/
theorem isMonotoneCollection_union {A₁ A₂ : Set (Set P)} (h₁ : IsMonotoneCollection A₁)
    (h₂ : IsMonotoneCollection A₂) : IsMonotoneCollection (A₁ ∪ A₂) :=
  fun _ _ hB hBC ↦ hB.elim (fun h ↦ Or.inl (h₁ h hBC)) (fun h ↦ Or.inr (h₂ h hBC))

/-- The intersection of two access structures is an access structure. -/
theorem isAccessStructure_inter {A₁ A₂ : Set (Set P)} (h₁ : IsAccessStructure A₁)
    (h₂ : IsAccessStructure A₂) : IsAccessStructure (A₁ ∩ A₂) :=
  ⟨isMonotoneCollection_inter h₁.monotone h₂.monotone, fun _ hB ↦ h₁.nonempty_of_mem hB.1⟩

/-- The union of two access structures is an access structure. -/
theorem isAccessStructure_union {A₁ A₂ : Set (Set P)} (h₁ : IsAccessStructure A₁)
    (h₂ : IsAccessStructure A₂) : IsAccessStructure (A₁ ∪ A₂) :=
  ⟨isMonotoneCollection_union h₁.monotone h₂.monotone,
    fun _ hB ↦ hB.elim (fun h ↦ h₁.nonempty_of_mem h) (fun h ↦ h₂.nonempty_of_mem h)⟩

end AccessStructures

end Papers.arxiv_2112_05469
