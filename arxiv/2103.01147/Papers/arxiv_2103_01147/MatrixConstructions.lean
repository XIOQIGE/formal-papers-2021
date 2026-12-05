module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Budroni, Igor Semaev, "New
   Public-Key Crypto-System EHT", arXiv:2103.01147, https://arxiv.org/abs/2103.01147. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Configuration
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Constructions of the Trapdoor Matrix `C`, Permutation `P*`, and Parameters (`arXiv:2103.01147`)

This module formalizes Section 4.3 (Three Methods to Construct the Matrix `C`), Section 4.4
(Permutation `P*` and Tables 1–2), and Section 6 (Proposed Parameters, Table 3) from Alessandro
Budroni and Igor Semaev, *New Public-Key Crypto-System EHT* (`arXiv:2103.01147`).

## Main definitions

* `signInt`: maps `Bool` to `{1, -1} ⊆ ℤ`.
* `sparseSignMatrix`: Method 1 sparse `±1` matrix (`main.tex:107-114`).
* `projPlaneMatrix`: Method 2 projective-plane `±1` incidence matrix on Mathlib's
  `Configuration.ProjectivePlane` (`main.tex:115-117`).
* `walshHadamard`, `hadamardBlockDiag`, `permMatrix`, `hadamardC`: Method 3 Walsh–Hadamard
  Kronecker construction `C = P (I_r ⊗ H) Q` (`main.tex:119-136`).
* `rowSupport`, `IsPStarSpec`: row supports and the weak-key-avoiding permutation `P*`
  specification (`main.tex:140-169`).
* `tableP`, `tableM`, `tablePStar`: explicit permutations from Tables 1 and 2 (`main.tex:142-168`).
* `EHTParamSet` and the six parameter sets of Table 3 (`main.tex:443-460`).

## Main results

* `sparseSignMatrix_row_sqNorm`, `sparseSignMatrix_sum_dotProduct_eq_zero`: Method 1 row norm `λ`
  and zero average dot product over uniform `±1` signs.
* `projPlaneMatrix_card`, `projPlaneMatrix_row_sqNorm`, `projPlaneMatrix_dot_abs_eq_one`,
  `projPlaneOfField_order`: Method 2 parameters (`p² + p + 1` points/lines, row squared norm
  `p + 1`, off-diagonal `|C_u · C_v| = 1`, i.e., `γ = 1`), instantiated over finite fields `K`.
* `walshHadamard_mul_self`, `walshHadamard_isHadamard`, `hadamardBlockDiag_reindex_prodComm`,
  `hadamardC_mul_transpose`, `hadamardC_row_sqNorm`, `hadamardC_row_orthogonal`,
  `hadamardC_inv_mod`: Method 3 orthogonality (`γ = 0`), `H² = 2^s I`, and explicit inverse
  `C⁻¹ = 2⁻ˢ Q⁻¹ (I_r ⊗ H) P⁻¹` over any commutative ring where `2` is a unit (e.g. `ZMod q`
  for odd `q`).
* `hadamardC_rowSupport_eq_iff`, `pStar_no_weak_keys`, `exists_pStar_of_pow_two_le`,
  `exists_pStar_of_pow_two_dvd`: complete weak-key elimination by `P*` and constructive existence
  whenever `2^s ≤ n` (in particular `2^s ∣ n`).
* `tableP_weak_pairs`, `tablePStar_no_weak_pairs`: exact verification of Tables 1 and 2.
* `proposedParams_valid`: verification of the design constraints for all six Table 3 parameter sets.
-/

public section

namespace Papers.arxiv_2103_01147

open scoped BigOperators Matrix Kronecker LinearAlgebra.Projectivization
open Matrix

/-! ### Helper: `±1` Signs -/

/-- Sign map encoding `true ↦ 1` and `false ↦ -1` in `ℤ`. -/
def signInt (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp]
theorem signInt_sq (b : Bool) : signInt b ^ 2 = 1 := by
  cases b <;> rfl

@[simp]
theorem signInt_mul_self (b : Bool) : signInt b * signInt b = 1 := by
  cases b <;> rfl

@[simp]
theorem signInt_not (b : Bool) : signInt (!b) = -signInt b := by
  cases b <;> rfl

@[simp]
theorem abs_signInt (b : Bool) : |signInt b| = 1 := by
  cases b <;> decide

theorem signInt_ne_zero (b : Bool) : signInt b ≠ 0 := by
  cases b <;> decide

/-! ### Section 4.3, Method 1: Sparse `±1` Matrix -/

/-- Method 1 construction (`main.tex:107-113`): row `u` places `±1` on `S u` and `0` elsewhere. -/
def sparseSignMatrix {ι : Type*} [DecidableEq ι]
    (S : ι → Finset ι) (ε : ι → ι → Bool) : Matrix ι ι ℤ :=
  Matrix.of fun u j ↦ if j ∈ S u then signInt (ε u j) else 0

/-- Every row `u` of `sparseSignMatrix S ε` has squared Euclidean norm `(S u).card`
(`main.tex:107-113`). -/
theorem sparseSignMatrix_row_sqNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ι) (ε : ι → ι → Bool) (u : ι) :
    sparseSignMatrix S ε u ⬝ᵥ sparseSignMatrix S ε u = (S u).card := by
  simp only [dotProduct, sparseSignMatrix, Matrix.of_apply]
  trans ∑ j : ι, if j ∈ S u then (1 : ℤ) else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  · simp

/-- Zero average dot product for Method 1 (`main.tex:114`): for any fixed row supports `S_u, S_v`
and any fixed sign vector `ε₂`, summing the row dot product over all sign assignments
`ε₁ : ι → Bool` equals `0` (hence the uniform average over independent `±1` signs is `0`). -/
theorem sparseSignMatrix_sum_dotProduct_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_u S_v : Finset ι) (ε₂ : ι → Bool) :
    ∑ ε₁ : ι → Bool,
      ((fun j ↦ if j ∈ S_u then signInt (ε₁ j) else 0) ⬝ᵥ
        (fun j ↦ if j ∈ S_v then signInt (ε₂ j) else 0)) = 0 := by
  let f : (ι → Bool) → ℤ := fun ε₁ ↦
    (fun j ↦ if j ∈ S_u then signInt (ε₁ j) else 0) ⬝ᵥ
      (fun j ↦ if j ∈ S_v then signInt (ε₂ j) else 0)
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ε₁ j ↦ !(ε₁ j)
      invFun := fun ε₁ j ↦ !(ε₁ j)
      left_inv := fun ε₁ ↦ by ext j; simp
      right_inv := fun ε₁ ↦ by ext j; simp }
  have hflip : ∀ ε₁, f (flip ε₁) = -f ε₁ := by
    intro ε₁
    simp only [f, flip, dotProduct, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hsum : ∑ ε₁ : ι → Bool, f ε₁ = ∑ ε₁ : ι → Bool, f (flip ε₁) :=
    (Fintype.sum_equiv flip _ _ fun _ ↦ rfl).symm
  have hneg : ∑ ε₁ : ι → Bool, f (flip ε₁) = -∑ ε₁ : ι → Bool, f ε₁ := by
    simp_rw [hflip, Finset.sum_neg_distrib]
  linarith

/-! ### Section 4.3, Method 2: Projective Plane Incidence Matrix -/

/-- Method 2 construction (`main.tex:115-117`): signed incidence matrix of a projective plane
`(P, L)` with arbitrary `±1` signs `ε l x` on incident point-line pairs `x ∈ l` and `0`
elsewhere. -/
noncomputable def projPlaneMatrix {P L : Type*} [Membership P L]
    (ε : L → P → Bool) : Matrix L P ℤ := by
  classical
  exact Matrix.of fun l x ↦ if x ∈ l then signInt (ε l x) else 0

/-- A finite projective plane of order `p` has `p² + p + 1` points and `p² + p + 1` lines
(`main.tex:116`). -/
theorem projPlaneMatrix_card (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L] :
    Fintype.card P = Configuration.ProjectivePlane.order P L ^ 2 +
        Configuration.ProjectivePlane.order P L + 1 ∧
      Fintype.card L = Configuration.ProjectivePlane.order P L ^ 2 +
        Configuration.ProjectivePlane.order P L + 1 :=
  ⟨Configuration.ProjectivePlane.card_points P L, Configuration.ProjectivePlane.card_lines P L⟩

/-- Every row of `projPlaneMatrix ε` has squared Euclidean norm `p + 1` (`main.tex:116-117`). -/
theorem projPlaneMatrix_row_sqNorm {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    (ε : L → P → Bool) (l : L) :
    projPlaneMatrix ε l ⬝ᵥ projPlaneMatrix ε l =
      (Configuration.ProjectivePlane.order P L + 1 : ℤ) := by
  classical
  simp only [dotProduct, projPlaneMatrix, Matrix.of_apply]
  trans ∑ x : P, if x ∈ l then (1 : ℤ) else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  · rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun x : P ↦ x ∈ l).card = Configuration.pointCount P l := by
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, Configuration.ProjectivePlane.pointCount_eq (P := P) (L := L) l]
    push_cast
    rfl

/-- Any two distinct rows of `projPlaneMatrix ε` have dot product `±1`, hence `|C_u · C_v| = 1`
and `γ = 1` (`main.tex:117`). -/
theorem projPlaneMatrix_dot_abs_eq_one {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P]
    (ε : L → P → Bool) {l₁ l₂ : L} (h : l₁ ≠ l₂) :
    |projPlaneMatrix ε l₁ ⬝ᵥ projPlaneMatrix ε l₂| = 1 := by
  classical
  obtain ⟨x₀, ⟨hx₁, hx₂⟩, huniq⟩ :=
    Configuration.HasPoints.existsUnique_point (P := P) (L := L) l₁ l₂ h
  have hsum : projPlaneMatrix ε l₁ ⬝ᵥ projPlaneMatrix ε l₂ =
      signInt (ε l₁ x₀) * signInt (ε l₂ x₀) := by
    simp only [dotProduct, projPlaneMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single x₀]
    · simp [hx₁, hx₂]
    · intro x _ hxne
      by_cases h1 : x ∈ l₁
      · by_cases h2 : x ∈ l₂
        · exact absurd (huniq x ⟨h1, h2⟩) hxne
        · simp [h1, h2]
      · simp [h1]
    · intro hxabs
      exact absurd (Finset.mem_univ x₀) hxabs
  rw [hsum, abs_mul, abs_signInt, abs_signInt, mul_one]

/-- Finite-field projective plane instantiation (`main.tex:116`): for any finite field `K`
(in particular `ZMod p` for prime `p`), the projective plane `ℙ K (Fin 3 → K)` has order
`Fintype.card K`. -/
theorem projPlaneOfField_order (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Configuration.ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) =
      Fintype.card K := by
  classical
  have hfin : Finite (ℙ K (Fin 3 → K)) :=
    (Projectivization.finite_iff_of_finite (k := K) (V := Fin 3 → K)).mpr inferInstance
  let _ : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite _
  have hcard1 : Nat.card (ℙ K (Fin 3 → K)) =
      Configuration.ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ^ 2 +
        Configuration.ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Configuration.ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  have hcard2 : Nat.card (ℙ K (Fin 3 → K)) =
      Fintype.card K ^ 2 + Fintype.card K + 1 := by
    have hrank : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
    rw [Projectivization.card_of_finrank K (Fin 3 → K) hrank, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, Nat.card_eq_fintype_card]
    ring
  nlinarith

/-! ### Section 4.3, Method 3: Walsh–Hadamard Kronecker Construction -/

private theorem neg_one_pow_zmodTwo_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  revert x y
  decide

/-- The `2^s × 2^s` Walsh–Hadamard matrix `H` indexed by binary `s`-strings `a, b : Fin s → ZMod 2`
with entries `H_{a,b} = (-1)^{a · b}` (`main.tex:119`). -/
def walshHadamard (s : ℕ) : Matrix (Fin s → ZMod 2) (Fin s → ZMod 2) ℤ :=
  Matrix.of fun a b ↦ (-1 : ℤ) ^ (a ⬝ᵥ b).val

/-- `walshHadamard s` is symmetric (`Hᵀ = H`). -/
@[simp]
theorem walshHadamard_transpose (s : ℕ) : (walshHadamard s)ᵀ = walshHadamard s := by
  ext a b
  simp [walshHadamard, dotProduct_comm]

/-- Every entry of `walshHadamard s` is nonzero (`±1`). -/
theorem walshHadamard_apply_ne_zero (s : ℕ) (a b : Fin s → ZMod 2) :
    walshHadamard s a b ≠ 0 := by
  simp only [walshHadamard, Matrix.of_apply]
  exact pow_ne_zero _ (by decide)

/-- Every entry of `walshHadamard s` squares to `1`. -/
@[simp]
theorem walshHadamard_apply_sq (s : ℕ) (a b : Fin s → ZMod 2) :
    walshHadamard s a b ^ 2 = 1 := by
  simp only [walshHadamard, Matrix.of_apply]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Fundamental Walsh–Hadamard identity `H² = 2^s I_{2^s}` (`main.tex:133`). -/
theorem walshHadamard_mul_self (s : ℕ) :
    walshHadamard s * walshHadamard s =
      ((2 : ℤ) ^ s) • (1 : Matrix (Fin s → ZMod 2) (Fin s → ZMod 2) ℤ) := by
  ext a c
  simp only [Matrix.mul_apply, walshHadamard, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ b : Fin s → ZMod 2,
      (-1 : ℤ) ^ (a ⬝ᵥ b).val * (-1 : ℤ) ^ (b ⬝ᵥ c).val = (-1 : ℤ) ^ ((a + c) ⬝ᵥ b).val := by
    intro b
    rw [add_dotProduct, dotProduct_comm b c, neg_one_pow_zmodTwo_add]
  simp_rw [hterm]
  by_cases hac : a = c
  · subst hac
    have hzero : a + a = 0 := by
      ext i
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      exact h2 (a i)
    simp only [hzero, zero_dotProduct, ZMod.val_zero, pow_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin,
      Matrix.one_apply_eq, mul_one]
    simp
  · rw [Matrix.one_apply_ne hac, mul_zero]
    have hne : a + c ≠ 0 := by
      intro h0
      apply hac
      ext i
      have hi : a i + c i = 0 := congrFun h0 i
      have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      exact h2 (a i) (c i) hi
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin s, (a + c) i₀ ≠ 0 := Function.ne_iff.mp hne
    have hi₁ : (a + c) i₀ = 1 := by
      have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h2 ((a + c) i₀) hi₀
    let flip : (Fin s → ZMod 2) ≃ (Fin s → ZMod 2) :=
      { toFun := fun b ↦ Function.update b i₀ (b i₀ + 1)
        invFun := fun b ↦ Function.update b i₀ (b i₀ + 1)
        left_inv := fun b ↦ by
          ext j
          by_cases hj : j = i₀
          · subst hj
            have h2 : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
            simp [h2]
          · simp [hj]
        right_inv := fun b ↦ by
          ext j
          by_cases hj : j = i₀
          · subst hj
            have h2 : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
            simp [h2]
          · simp [hj] }
    have hflip : ∀ b : Fin s → ZMod 2,
        (-1 : ℤ) ^ ((a + c) ⬝ᵥ flip b).val = -((-1 : ℤ) ^ ((a + c) ⬝ᵥ b).val) := by
      intro b
      have hdot : (a + c) ⬝ᵥ flip b = (a + c) ⬝ᵥ b + 1 := by
        simp only [dotProduct, flip, Equiv.coe_fn_mk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ (a + c) j * b j) (Finset.mem_univ i₀)]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, (a + c) j * Function.update b i₀ (b i₀ + 1) j =
            ∑ j ∈ Finset.univ.erase i₀, (a + c) j * b j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [Finset.ne_of_mem_erase hj]
        rw [hrest, Function.update_self, hi₁, one_mul, one_mul]
        ring
      rw [hdot, neg_one_pow_zmodTwo_add]
      have h1 : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide
      rw [h1, mul_neg_one]
    have hsum : ∑ b : Fin s → ZMod 2, (-1 : ℤ) ^ ((a + c) ⬝ᵥ b).val =
        ∑ b : Fin s → ZMod 2, (-1 : ℤ) ^ ((a + c) ⬝ᵥ flip b).val :=
      (Fintype.sum_equiv flip _ _ fun _ ↦ rfl).symm
    have hneg : ∑ b : Fin s → ZMod 2, (-1 : ℤ) ^ ((a + c) ⬝ᵥ flip b).val =
        -∑ b : Fin s → ZMod 2, (-1 : ℤ) ^ ((a + c) ⬝ᵥ b).val := by
      simp_rw [hflip, Finset.sum_neg_distrib]
    linarith

/-- `walshHadamard s` satisfies Mathlib's `Matrix.IsHadamard` predicate (`main.tex:119`). -/
theorem walshHadamard_isHadamard (s : ℕ) : (walshHadamard s).IsHadamard := by
  refine ⟨fun a b ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    have hsq := walshHadamard_apply_sq s a b
    simp only [star_trivial]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hcard : (Fintype.card (Fin s → ZMod 2) : ℤ) = (2 : ℤ) ^ s := by
      simp [Fintype.card_pi]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, walshHadamard_transpose,
      walshHadamard_mul_self, hcard]
  · have hcard : (Fintype.card (Fin s → ZMod 2) : ℤ) = (2 : ℤ) ^ s := by
      simp [Fintype.card_pi]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, walshHadamard_transpose,
      walshHadamard_mul_self, hcard]

/-- Block-diagonal matrix `diag(H, ..., H) = I_r ⊗ H` of size `(r · 2^s) × (r · 2^s)` from
Section 4.3, Method 3 (`main.tex:120-125`). -/
def hadamardBlockDiag (r s : ℕ) :
    Matrix (Fin r × (Fin s → ZMod 2)) (Fin r × (Fin s → ZMod 2)) ℤ :=
  (1 : Matrix (Fin r) (Fin r) ℤ) ⊗ₖ walshHadamard s

/-- `hadamardBlockDiag r s` is symmetric. -/
@[simp]
theorem hadamardBlockDiag_transpose (r s : ℕ) :
    (hadamardBlockDiag r s)ᵀ = hadamardBlockDiag r s := by
  ext ⟨j₁, a₁⟩ ⟨j₂, a₂⟩
  simp only [hadamardBlockDiag, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    walshHadamard, Matrix.of_apply, dotProduct_comm a₂ a₁]
  by_cases h : j₁ = j₂
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `(I_r ⊗ H)² = 2^s I_{r · 2^s}` (`main.tex:126-133`). -/
theorem hadamardBlockDiag_mul_self (r s : ℕ) :
    hadamardBlockDiag r s * hadamardBlockDiag r s =
      ((2 : ℤ) ^ s) • (1 : Matrix (Fin r × (Fin s → ZMod 2)) (Fin r × (Fin s → ZMod 2)) ℤ) := by
  unfold hadamardBlockDiag
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, walshHadamard_mul_self, Matrix.kronecker_smul,
    Matrix.one_kronecker_one]

/-- Reindexing `I_r ⊗ H` by coordinate swap yields `H ⊗ I_r`, showing that the text notation
`H ⊗ I_r` and the explicit block-diagonal display `diag(H, ..., H)` in `main.tex:119-125` are
permutation-similar. -/
theorem hadamardBlockDiag_reindex_prodComm (r s : ℕ) :
    Matrix.reindex (Equiv.prodComm (Fin r) (Fin s → ZMod 2))
        (Equiv.prodComm (Fin r) (Fin s → ZMod 2)) (hadamardBlockDiag r s) =
      walshHadamard s ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ) := by
  ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
  simp [hadamardBlockDiag, mul_comm]

/-- Permutation matrix of `σ : Equiv.Perm ι` over `ℤ`, placing `1` at `(σ j, j)` so that
left-multiplying by `permMatrix σ` moves row `j` to row `σ j`. -/
def permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0

theorem permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ τ : Equiv.Perm ι) :
    permMatrix σ * permMatrix τ = permMatrix (σ * τ) := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Equiv.Perm.coe_mul,
    Function.comp_apply]
  rw [Finset.sum_eq_single (τ j)]
  · by_cases h : σ (τ j) = i <;> simp [h]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem permMatrix_one {ι : Type*} [DecidableEq ι] :
    permMatrix (1 : Equiv.Perm ι) = 1 := by
  ext i j
  by_cases h : j = i
  · subst h; simp [permMatrix]
  · simp [permMatrix, h, Ne.symm h]

@[simp]
theorem permMatrix_transpose {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    (permMatrix σ)ᵀ = permMatrix σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMatrix, Matrix.of_apply, Equiv.Perm.inv_def]
  have hiff : σ i = j ↔ σ.symm j = i := by
    constructor <;> intro h
    · rw [← h, σ.symm_apply_apply]
    · rw [← h, σ.apply_symm_apply]
  by_cases h : σ i = j
  · simp [h, hiff.mp h]
  · have h' : σ.symm j ≠ i := mt hiff.mpr h
    simp [h, h']

theorem permMatrix_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    permMatrix σ * (permMatrix σ)ᵀ = 1 := by
  rw [permMatrix_transpose, permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem permMatrix_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (permMatrix σ)ᵀ * permMatrix σ = 1 := by
  rw [permMatrix_transpose, permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Left-multiplication by `permMatrix p` sends entry `(p⁻¹ u, v)` of `M` to `(u, v)`. -/
theorem permMatrix_mul_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (p : Equiv.Perm ι) (M : Matrix ι κ ℤ) (u : ι) (v : κ) :
    (permMatrix p * M) u v = M (p⁻¹ u) v := by
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (p⁻¹ u)]
  · simp
  · intro k _ hk
    have hne : p k ≠ u := fun h ↦ hk (by rw [← h, Equiv.Perm.inv_def, p.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right-multiplication by `permMatrix q` sends entry `(u, q v)` of `M` to `(u, v)`. -/
theorem mul_permMatrix_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℤ) (q : Equiv.Perm κ) (u : ι) (v : κ) :
    (M * permMatrix q) u v = M u (q v) := by
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (q v)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Method 3 trapdoor matrix `C = P (I_r ⊗ H) Q` (`main.tex:119-125`). -/
def hadamardC {r s : ℕ}
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2))) :
    Matrix (Fin r × (Fin s → ZMod 2)) (Fin r × (Fin s → ZMod 2)) ℤ :=
  permMatrix p * hadamardBlockDiag r s * permMatrix q

/-- Entry formula: `(hadamardC p q) u v = (hadamardBlockDiag r s) (p⁻¹ u) (q v)`. -/
theorem hadamardC_apply {r s : ℕ}
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2)))
    (u v : Fin r × (Fin s → ZMod 2)) :
    hadamardC p q u v = hadamardBlockDiag r s (p⁻¹ u) (q v) := by
  unfold hadamardC
  rw [mul_permMatrix_apply, permMatrix_mul_apply]

/-- Orthogonality of Method 3 (`main.tex:134`): `C Cᵀ = 2^s I`. -/
theorem hadamardC_mul_transpose {r s : ℕ}
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2))) :
    hadamardC p q * (hadamardC p q)ᵀ =
      ((2 : ℤ) ^ s) • (1 : Matrix (Fin r × (Fin s → ZMod 2)) (Fin r × (Fin s → ZMod 2)) ℤ) := by
  unfold hadamardC
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hadamardBlockDiag_transpose]
  calc
    permMatrix p * hadamardBlockDiag r s * permMatrix q *
        ((permMatrix q)ᵀ * (hadamardBlockDiag r s * (permMatrix p)ᵀ))
        = permMatrix p * hadamardBlockDiag r s * (permMatrix q * (permMatrix q)ᵀ) *
            hadamardBlockDiag r s * (permMatrix p)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = permMatrix p * (hadamardBlockDiag r s * hadamardBlockDiag r s) * (permMatrix p)ᵀ := by
          rw [permMatrix_mul_transpose, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = ((2 : ℤ) ^ s) • (permMatrix p * (permMatrix p)ᵀ) := by
          rw [hadamardBlockDiag_mul_self, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = ((2 : ℤ) ^ s) • 1 := by
          rw [permMatrix_mul_transpose]

/-- Every row of `hadamardC p q` has squared Euclidean norm `2^s` (`main.tex:138`). -/
theorem hadamardC_row_sqNorm {r s : ℕ}
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2)))
    (u : Fin r × (Fin s → ZMod 2)) :
    hadamardC p q u ⬝ᵥ hadamardC p q u = (2 : ℤ) ^ s := by
  have h := congrFun (congrFun (hadamardC_mul_transpose p q) u) u
  simpa [Matrix.mul_apply, dotProduct] using h

/-- Distinct rows of `hadamardC p q` are orthogonal (`γ = 0`, `main.tex:134`). -/
theorem hadamardC_row_orthogonal {r s : ℕ}
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2)))
    {u v : Fin r × (Fin s → ZMod 2)} (huv : u ≠ v) :
    hadamardC p q u ⬝ᵥ hadamardC p q v = 0 := by
  have h := congrFun (congrFun (hadamardC_mul_transpose p q) u) v
  simpa [Matrix.mul_apply, dotProduct, huv] using h

/-- Explicit inverse formula for Method 3 (`main.tex:126-133`): over any commutative ring `R` in
which `2` is a unit (such as `ZMod m` for odd `m`, in particular any odd prime `q`), the image
`C_R` of `C = P (I_r ⊗ H) Q` is invertible with two-sided inverse
`C_R⁻¹ = 2⁻ˢ Q⁻¹ (I_r ⊗ H) P⁻¹`. -/
theorem hadamardC_inv_mod {r s : ℕ} {R : Type*} [CommRing R]
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2)))
    (u₂ : Rˣ) (hu₂ : (u₂ : R) = 2) :
    let f := Int.castRingHom R
    let C_R := (hadamardC p q).map f
    let C_inv := ((u₂⁻¹ : Rˣ) ^ s : R) •
      (permMatrix q⁻¹ * hadamardBlockDiag r s * permMatrix p⁻¹).map f
    C_R * C_inv = 1 ∧ C_inv * C_R = 1 ∧ IsUnit C_R.det := by
  intro f C_R C_inv
  have hpow : ((u₂⁻¹ : Rˣ) ^ s : R) * ((2 : R) ^ s) = 1 := by
    rw [← hu₂, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
  have hright_int :
      hadamardC p q * (permMatrix q⁻¹ * hadamardBlockDiag r s * permMatrix p⁻¹) =
        ((2 : ℤ) ^ s) • 1 := by
    have h := hadamardC_mul_transpose p q
    simpa [hadamardC, Matrix.transpose_mul, hadamardBlockDiag_transpose,
      Matrix.mul_assoc] using h
  have hleft_int :
      (permMatrix q⁻¹ * hadamardBlockDiag r s * permMatrix p⁻¹) * hadamardC p q =
        ((2 : ℤ) ^ s) • 1 := by
    unfold hadamardC
    calc
      permMatrix q⁻¹ * hadamardBlockDiag r s * permMatrix p⁻¹ *
          (permMatrix p * hadamardBlockDiag r s * permMatrix q)
          = permMatrix q⁻¹ * hadamardBlockDiag r s * (permMatrix p⁻¹ * permMatrix p) *
              hadamardBlockDiag r s * permMatrix q := by
            simp only [Matrix.mul_assoc]
      _ = permMatrix q⁻¹ * (hadamardBlockDiag r s * hadamardBlockDiag r s) * permMatrix q := by
            rw [permMatrix_mul, inv_mul_cancel, permMatrix_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = ((2 : ℤ) ^ s) • (permMatrix q⁻¹ * permMatrix q) := by
            rw [hadamardBlockDiag_mul_self, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = ((2 : ℤ) ^ s) • 1 := by
            rw [permMatrix_mul, inv_mul_cancel, permMatrix_one]
  have hright : C_R * C_inv = 1 := by
    dsimp only [C_R, C_inv]
    rw [Matrix.mul_smul, ← Matrix.map_mul, hright_int]
    ext a b
    by_cases h : a = b
    · subst h
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul,
        map_pow, map_ofNat, mul_one, f]
      exact hpow
    · simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_ne h, smul_eq_mul,
        mul_zero, map_zero]
  have hleft : C_inv * C_R = 1 := by
    dsimp only [C_R, C_inv]
    rw [Matrix.smul_mul, ← Matrix.map_mul, hleft_int]
    ext a b
    by_cases h : a = b
    · subst h
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul,
        map_pow, map_ofNat, mul_one, f]
      exact hpow
    · simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_ne h, smul_eq_mul,
        mul_zero, map_zero]
  exact ⟨hright, hleft, Matrix.isUnit_det_of_right_inverse hright⟩

/-! ### Section 4.4: Weak-Key Avoidance via Permutation `P*` -/

/-- Support (set of column indices with nonzero entries) of row `u` of an integer matrix `M`. -/
def rowSupport {ι κ : Type*} (M : Matrix ι κ ℤ) (u : ι) : Set κ :=
  {v | M u v ≠ 0}

/-- Two rows `u, v` of `hadamardC p q` have the same support if and only if their preimages
`p⁻¹ u` and `p⁻¹ v` belong to the same `H`-block (`main.tex:140-152`). -/
theorem hadamardC_rowSupport_eq_iff {r s : ℕ}
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2)))
    (u v : Fin r × (Fin s → ZMod 2)) :
    rowSupport (hadamardC p q) u = rowSupport (hadamardC p q) v ↔ (p⁻¹ u).1 = (p⁻¹ v).1 := by
  have hmem : ∀ w x, x ∈ rowSupport (hadamardC p q) w ↔ (p⁻¹ w).1 = (q x).1 := by
    intro w x
    simp only [rowSupport, Set.mem_ofPred_eq, hadamardC_apply, hadamardBlockDiag,
      Matrix.kroneckerMap_apply]
    by_cases h : (p⁻¹ w).1 = (q x).1
    · rw [h, Matrix.one_apply_eq, one_mul]
      exact iff_of_true (walshHadamard_apply_ne_zero s _ _) rfl
    · rw [Matrix.one_apply_ne h, zero_mul]
      exact iff_of_false (not_not.mpr rfl) h
  constructor
  · intro heq
    let x₀ : Fin r × (Fin s → ZMod 2) := q⁻¹ ((p⁻¹ u).1, 0)
    have hx₀ : x₀ ∈ rowSupport (hadamardC p q) u := by
      rw [hmem]
      simp [x₀]
    rw [heq, hmem] at hx₀
    simpa [x₀] using hx₀.symm
  · intro hblk
    ext x
    rw [hmem, hmem, hblk]

/-- Section 4.4 specification for the mapping `M` and permutation `P*` (`main.tex:156-158`):
relative to a chunk identification `e : Fin r × (Fin s → ZMod 2) ≃ Fin n × Fin k`,
* `P*` sends each `x` into chunk `M x`, i.e. `(e (p x)).1 = M x`, and
* on each fixed `H`-block `j : Fin r`, `a ↦ M (j, a)` is injective. -/
def IsPStarSpec {r s n k : ℕ}
    (e : Fin r × (Fin s → ZMod 2) ≃ Fin n × Fin k)
    (M : Fin r × (Fin s → ZMod 2) → Fin n)
    (p : Equiv.Perm (Fin r × (Fin s → ZMod 2))) : Prop :=
  (∀ x, (e (p x)).1 = M x) ∧ ∀ j : Fin r, Function.Injective fun a ↦ M (j, a)

/-- No-weak-key theorem for `P*` (`main.tex:152-158`, `main.tex:337`): if `(M, p)` satisfies
`IsPStarSpec e M p`, then for any column permutation `q`, no two distinct rows `u ≠ v` in the
same chunk (`(e u).1 = (e v).1`) of `C = p (I_r ⊗ H) q` have the same nonzero column positions. -/
theorem pStar_no_weak_keys {r s n k : ℕ}
    (e : Fin r × (Fin s → ZMod 2) ≃ Fin n × Fin k)
    (M : Fin r × (Fin s → ZMod 2) → Fin n)
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2)))
    (hspec : IsPStarSpec e M p)
    {u v : Fin r × (Fin s → ZMod 2)}
    (hchunk : (e u).1 = (e v).1)
    (hsupp : rowSupport (hadamardC p q) u = rowSupport (hadamardC p q) v) :
    u = v := by
  have hblk : (p⁻¹ u).1 = (p⁻¹ v).1 := (hadamardC_rowSupport_eq_iff p q u v).mp hsupp
  have hM : M (p⁻¹ u) = M (p⁻¹ v) := by
    rw [← hspec.1 (p⁻¹ u), ← hspec.1 (p⁻¹ v), Equiv.Perm.inv_def, p.apply_symm_apply,
      p.apply_symm_apply, hchunk]
  have hsecond : (p⁻¹ u).2 = (p⁻¹ v).2 := by
    have hpair : M ((p⁻¹ u).1, (p⁻¹ u).2) = M ((p⁻¹ u).1, (p⁻¹ v).2) := by
      conv_rhs => rw [hblk]
      exact hM
    exact hspec.2 (p⁻¹ u).1 hpair
  have hpinv : p⁻¹ u = p⁻¹ v := Prod.ext hblk hsecond
  exact p⁻¹.injective hpinv

/-- Constructive existence of `(M, P*)` (`main.tex:152-157`): whenever `2^s ≤ n` and
`r · 2^s = n · k`, there exists a chunk identification `e`, a block-injective mapping `M`, and
a permutation `p` satisfying `IsPStarSpec e M p`. -/
theorem exists_pStar_of_pow_two_le {r s n k : ℕ}
    (hle : 2 ^ s ≤ n) (hdim : r * 2 ^ s = n * k) :
    ∃ (e : Fin r × (Fin s → ZMod 2) ≃ Fin n × Fin k)
      (M : Fin r × (Fin s → ZMod 2) → Fin n)
      (p : Equiv.Perm (Fin r × (Fin s → ZMod 2))),
      IsPStarSpec e M p := by
  have hcard_s : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by
    simp [Fintype.card_pi]
  let e_s : (Fin s → ZMod 2) ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq hcard_s
  let e_flat : Fin r × (Fin s → ZMod 2) ≃ Fin (r * 2 ^ s) :=
    (Equiv.prodCongr (Equiv.refl (Fin r)) e_s).trans finProdFinEquiv
  let e_nk : Fin (r * 2 ^ s) ≃ Fin (n * k) := finCongr hdim
  let e : Fin r × (Fin s → ZMod 2) ≃ Fin n × Fin k :=
    (e_flat.trans e_nk).trans finProdFinEquiv.symm
  by_cases hk : k = 0
  · subst hk
    have hr : r = 0 := by
      have hpos : 0 < 2 ^ s := pow_pos (by decide) s
      nlinarith
    subst hr
    exact ⟨e, fun x ↦ Fin.elim0 x.1, Equiv.refl _,
      ⟨fun x ↦ Fin.elim0 x.1, fun j ↦ Fin.elim0 j⟩⟩
  · have hn : 0 < n := lt_of_lt_of_le (pow_pos (by decide) s) hle
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    -- Bijection `Fin (n * k) ≃ Fin n × Fin k` via `x ↦ (x % n, x / n)`
    let modDivEquiv : Fin (n * k) ≃ Fin n × Fin k :=
      { toFun := fun x ↦ (⟨x.1 % n, Nat.mod_lt x.1 hn⟩, ⟨x.1 / n, Nat.div_lt_of_lt_mul x.2⟩)
        invFun := fun ij ↦ ⟨ij.2.1 * n + ij.1.1, by
          have h1 : ij.2.1 * n + ij.1.1 < ij.2.1 * n + n := Nat.add_lt_add_left ij.1.2 _
          have h2 : ij.2.1 * n + n = (ij.2.1 + 1) * n := by ring
          have h3 : (ij.2.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n ij.2.2
          have h4 : k * n = n * k := Nat.mul_comm k n
          omega⟩
        left_inv := fun x ↦ by
          ext
          dsimp
          have := Nat.div_add_mod x.1 n
          rw [mul_comm]
          omega
        right_inv := fun ij ↦ by
          ext
          · dsimp
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ij.1.2]
          · dsimp
            rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt ij.1.2, add_zero] }
    let p : Equiv.Perm (Fin r × (Fin s → ZMod 2)) :=
      (e_flat.trans e_nk).trans (modDivEquiv.trans e.symm)
    let M : Fin r × (Fin s → ZMod 2) → Fin n := fun x ↦ (modDivEquiv (e_nk (e_flat x))).1
    refine ⟨e, M, p, fun x ↦ ?_, fun j a₁ a₂ ha ↦ ?_⟩
    · simp [p, M]
    · have hval : ((e_s a₁).1 + 2 ^ s * j.1) % n = ((e_s a₂).1 + 2 ^ s * j.1) % n := by
        simpa [M, modDivEquiv, e_nk, e_flat, finProdFinEquiv] using congrArg Fin.val ha
      have h1 : (e_s a₁).1 < n := lt_of_lt_of_le (e_s a₁).2 hle
      have h2 : (e_s a₂).1 < n := lt_of_lt_of_le (e_s a₂).2 hle
      have hme : (e_s a₁).1 ≡ (e_s a₂).1 [MOD n] :=
        Nat.ModEq.add_right_cancel' (2 ^ s * j.1) hval
      have heq_val : (e_s a₁).1 = (e_s a₂).1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hme
        exact hme
      exact e_s.injective (Fin.ext heq_val)

/-- Corollary for the paper's divisibility condition `2^s ∣ n` (`main.tex:152`): when `n > 0`
and `2^s ∣ n`, a valid `(M, P*)` exists for `r = (n / 2^s) * k`. -/
theorem exists_pStar_of_pow_two_dvd {s n k : ℕ} (hn : 0 < n) (hdvd : 2 ^ s ∣ n) :
    ∃ (e : Fin ((n / 2 ^ s) * k) × (Fin s → ZMod 2) ≃ Fin n × Fin k)
      (M : Fin ((n / 2 ^ s) * k) × (Fin s → ZMod 2) → Fin n)
      (p : Equiv.Perm (Fin ((n / 2 ^ s) * k) × (Fin s → ZMod 2))),
      IsPStarSpec e M p := by
  have hle : 2 ^ s ≤ n := Nat.le_of_dvd hn hdvd
  have hdim : (n / 2 ^ s) * k * 2 ^ s = n * k := by
    calc
      (n / 2 ^ s) * k * 2 ^ s = (n / 2 ^ s * 2 ^ s) * k := by ring
      _ = n * k := by rw [Nat.div_mul_cancel hdvd]
  exact exists_pStar_of_pow_two_le hle hdim

/-! ### Tables 1 and 2 (`n = 8, k = 2, λ² = 4`) Exact Verification -/

/-- Table 1 permutation `P` on `{0, ..., 15}` (0-indexed from `main.tex:142-151`). -/
def tableP : Fin 16 → Fin 16 :=
  ![13, 0, 9, 8, 5, 12, 4, 15, 14, 1, 11, 2, 6, 10, 7, 3]

/-- Table 2 mapping `M : {0, ..., 15} → {0, ..., 7}` (0-indexed from `main.tex:158-167`). -/
def tableM : Fin 16 → Fin 8 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 0, 2, 4, 6, 1, 3, 5, 7]

/-- Table 2 permutation `P*` on `{0, ..., 15}` (0-indexed from `main.tex:158-167`). -/
def tablePStar : Fin 16 → Fin 16 :=
  ![0, 2, 4, 6, 8, 10, 12, 14, 1, 5, 9, 13, 3, 7, 11, 15]

/-- `tableP` is a bijection on `Fin 16`. -/
theorem tableP_bijective : Function.Bijective tableP := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide, rfl⟩

/-- Exact weak-key verification for Table 1 (`main.tex:152`): two distinct output rows `u < v`
lie in the same `k = 2` chunk (`u / 2 = v / 2`) AND originate from the same `λ² = 4` Hadamard
block (`x / 4 = y / 4` where `tableP x = u`, `tableP y = v`) if and only if `(u, v)` is one of
`(4, 5)`, `(6, 7)`, or `(8, 9)` (1-indexed: `(C₅, C₆)`, `(C₇, C₈)`, `(C₉, C₁₀)`). -/
theorem tableP_weak_pairs (u v : Fin 16) (huv : u < v) :
    (u.1 / 2 = v.1 / 2 ∧
        ∃ x y : Fin 16, tableP x = u ∧ tableP y = v ∧ x.1 / 4 = y.1 / 4) ↔
      (u, v) = (4, 5) ∨ (u, v) = (6, 7) ∨ (u, v) = (8, 9) := by
  revert u v huv
  decide

/-- `tablePStar` is a bijection on `Fin 16`. -/
theorem tablePStar_bijective : Function.Bijective tablePStar := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide, rfl⟩

/-- Table 2 verification (`main.tex:156-168`): `tableM` is injective on each `λ² = 4` block,
`tablePStar x` lands in chunk `tableM x` (`tablePStar x / 2 = tableM x`), and `tablePStar`
produces zero same-chunk, same-block weak pairs. -/
theorem tablePStar_no_weak_pairs :
    (∀ x : Fin 16, (tablePStar x).1 / 2 = (tableM x).1) ∧
    (∀ x y : Fin 16, x.1 / 4 = y.1 / 4 → tableM x = tableM y → x = y) ∧
    (∀ x y : Fin 16, x ≠ y → x.1 / 4 = y.1 / 4 →
      (tablePStar x).1 / 2 ≠ (tablePStar y).1 / 2) := by
  decide

/-! ### Section 6: Proposed Parameters (Table 3, `main.tex:443-460`) -/

/-- Parameter record for the six concrete EHT instances in Table 3 (`main.tex:443-460`). -/
@[ext]
structure EHTParamSet where
  /-- Dimension `n`. -/
  n : ℕ
  /-- Repetition parameter `k`. -/
  k : ℕ
  /-- Prime modulus `q`. -/
  q : ℕ
  /-- Row squared norm `λ²` (a power of `2`). -/
  lamSq : ℕ
  /-- Standard deviation `σ` represented as an exact rational (`8.8`, `14.5`, etc.). -/
  sigma : ℚ

/-- `EHT-light-A` (Level 1, `1 - β₁ ≈ 7.4 · 10⁻⁶`, `main.tex:449`). -/
def ehtLightA : EHTParamSet := ⟨256, 16, 1021, 32, 88 / 10⟩

/-- `EHT-light-B` (Level 1, `1 - β₁ ≈ 4.6 · 10⁻¹¹`, `main.tex:450`). -/
def ehtLightB : EHTParamSet := ⟨256, 25, 2039, 32, 145 / 10⟩

/-- `EHT-medium-A` (Level 3, `1 - β₁ ≈ 3.3 · 10⁻⁶`, `main.tex:451`). -/
def ehtMediumA : EHTParamSet := ⟨384, 14, 2039, 32, 135 / 10⟩

/-- `EHT-medium-B` (Level 3, `1 - β₁ ≈ 4.8 · 10⁻¹¹`, `main.tex:452`). -/
def ehtMediumB : EHTParamSet := ⟨384, 24, 2039, 32, 135 / 10⟩

/-- `EHT-high-A` (Level 5, `1 - β₁ ≈ 5.2 · 10⁻⁶`, `main.tex:453`). -/
def ehtHighA : EHTParamSet := ⟨448, 17, 2039, 32, 175 / 10⟩

/-- `EHT-high-B` (Level 5, `1 - β₁ ≈ 5.6 · 10⁻¹¹`, `main.tex:454`). -/
def ehtHighB : EHTParamSet := ⟨448, 24, 4091, 32, 27⟩

/-- Structural validity predicate from Section 6 (`main.tex:439-440`):
`q` is an odd prime `< 2¹⁶`, `64 ∣ n`, `λ² = 2⁵`, `λ² ∣ n`, `0 < k`, and `0 < σ`. -/
def EHTParamSet.IsValidDesign (p : EHTParamSet) : Prop :=
  Nat.Prime p.q ∧ Odd p.q ∧ p.q < 2 ^ 16 ∧ 64 ∣ p.n ∧
    p.lamSq = 2 ^ 5 ∧ p.lamSq ∣ p.n ∧ 0 < p.k ∧ 0 < p.sigma

/-- All six proposed parameter sets in Table 3 satisfy the design constraints of Section 6
(`main.tex:439-455`). -/
theorem proposedParams_valid :
    ehtLightA.IsValidDesign ∧ ehtLightB.IsValidDesign ∧
    ehtMediumA.IsValidDesign ∧ ehtMediumB.IsValidDesign ∧
    ehtHighA.IsValidDesign ∧ ehtHighB.IsValidDesign := by
  have h1021 : Nat.Prime 1021 := by norm_num
  have h2039 : Nat.Prime 2039 := by norm_num
  have h4091 : Nat.Prime 4091 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h1021, ⟨510, by norm_num [ehtLightA]⟩, by norm_num [ehtLightA],
      ⟨4, by norm_num [ehtLightA]⟩, by norm_num [ehtLightA], ⟨8, by norm_num [ehtLightA]⟩,
      by norm_num [ehtLightA], by norm_num [ehtLightA]⟩
  · refine ⟨h2039, ⟨1019, by norm_num [ehtLightB]⟩, by norm_num [ehtLightB],
      ⟨4, by norm_num [ehtLightB]⟩, by norm_num [ehtLightB], ⟨8, by norm_num [ehtLightB]⟩,
      by norm_num [ehtLightB], by norm_num [ehtLightB]⟩
  · refine ⟨h2039, ⟨1019, by norm_num [ehtMediumA]⟩, by norm_num [ehtMediumA],
      ⟨6, by norm_num [ehtMediumA]⟩, by norm_num [ehtMediumA], ⟨12, by norm_num [ehtMediumA]⟩,
      by norm_num [ehtMediumA], by norm_num [ehtMediumA]⟩
  · refine ⟨h2039, ⟨1019, by norm_num [ehtMediumB]⟩, by norm_num [ehtMediumB],
      ⟨6, by norm_num [ehtMediumB]⟩, by norm_num [ehtMediumB], ⟨12, by norm_num [ehtMediumB]⟩,
      by norm_num [ehtMediumB], by norm_num [ehtMediumB]⟩
  · refine ⟨h2039, ⟨1019, by norm_num [ehtHighA]⟩, by norm_num [ehtHighA],
      ⟨7, by norm_num [ehtHighA]⟩, by norm_num [ehtHighA], ⟨14, by norm_num [ehtHighA]⟩,
      by norm_num [ehtHighA], by norm_num [ehtHighA]⟩
  · refine ⟨h4091, ⟨2045, by norm_num [ehtHighB]⟩, by norm_num [ehtHighB],
      ⟨7, by norm_num [ehtHighB]⟩, by norm_num [ehtHighB], ⟨14, by norm_num [ehtHighB]⟩,
      by norm_num [ehtHighB], by norm_num [ehtHighB]⟩

end Papers.arxiv_2103_01147
