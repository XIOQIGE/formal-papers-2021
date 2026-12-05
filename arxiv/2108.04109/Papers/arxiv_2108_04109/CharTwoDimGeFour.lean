module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Markova, C. Martínez, R. L.
   Rodrigues, "Algebras of length one", arXiv:2108.04109, https://arxiv.org/abs/2108.04109.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04109.CharTwoBase

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Length-One Algebras of Dimension ≥ 4 in Characteristic Two

Formalization of the dimension `≥ 4` classification (repaired Theorem 4.6 and the following
remark) from Section 4 of O. V. Markova, C. Martínez, and R. L. Rodrigues,
*Algebras of length one* (`arXiv:2108.04109`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2108.04109».IsCharTwoDimGeFourTypeI`,
  `Papers.«arxiv-2108.04109».IsCharTwoDimGeFourTypeII`: singly-indexed normal forms for length-one
  algebras of dimension `≥ 4` in characteristic `2`.
- `Papers.«arxiv-2108.04109».theorem4_6_repaired`: repaired classification of length-one algebras
  of dimension `≥ 4` over fields of characteristic `2`.
- `Papers.«arxiv-2108.04109».theorem4_6_typeII_commutator`,
  `Papers.«arxiv-2108.04109».remark_743_typeI`,
  `Papers.«arxiv-2108.04109».remark_743_typeII`,
  `Papers.«arxiv-2108.04109».theorem4_6_types_disjoint`: commutator identity, square formulas,
  and mutual exclusivity of Types (I) and (II).

## Source correspondence

- `main.tex`, Section 4 (`Theorem 4.6` and following remark).

## Formalization Notes

- The source statement of `Theorem 4.6` writes doubly-indexed parameters `β_{ij}, β_{ji}`, whereas
  the proof and valid characterization require singly-indexed `β_j, β_i` (`theorem4_6_repaired`).
-/

public section

namespace Papers.arxiv_2108_04109

section DimGeFour

section TypeDefs

variable {F A : Type*} [CommSemiring F] [NonAssocRing A] [Module F A] {n : ℕ} [NeZero n]

/-- Type (I) normal form in characteristic `2` for dimension `n ≥ 4`: `b 0 = 1`, `b i^2 ≡ 0`,
and `b i * b j ≡ b j * b i ≡ β j • b i + β i • b j` for distinct nonzero `i, j`. -/
@[expose]
def IsCharTwoDimGeFourTypeI (b : Module.Basis (Fin n) F A) (β : Fin n → F) : Prop :=
  b 0 = 1 ∧ (∀ i : Fin n, i ≠ 0 → congOne F (b i * b i) 0) ∧
    (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
      congOne F (b i * b j) (β j • b i + β i • b j) ∧
      congOne F (b j * b i) (β j • b i + β i • b j))

/-- Definitional unfolding of `IsCharTwoDimGeFourTypeI`. -/
theorem isCharTwoDimGeFourTypeI_def (b : Module.Basis (Fin n) F A) (β : Fin n → F) :
    IsCharTwoDimGeFourTypeI b β =
      (b 0 = 1 ∧ (∀ i : Fin n, i ≠ 0 → congOne F (b i * b i) 0) ∧
        (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
          congOne F (b i * b j) (β j • b i + β i • b j) ∧
          congOne F (b j * b i) (β j • b i + β i • b j))) := rfl

/-- Characterization of `IsCharTwoDimGeFourTypeI`. -/
@[simp, grind =]
theorem isCharTwoDimGeFourTypeI_iff (b : Module.Basis (Fin n) F A) (β : Fin n → F) :
    IsCharTwoDimGeFourTypeI b β ↔
      b 0 = 1 ∧ (∀ i : Fin n, i ≠ 0 → congOne F (b i * b i) 0) ∧
        (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
          congOne F (b i * b j) (β j • b i + β i • b j) ∧
          congOne F (b j * b i) (β j • b i + β i • b j)) := Iff.rfl

/-- Type (II) normal form in characteristic `2` for dimension `n ≥ 4`: `b 0 = 1`, `b i^2 ≡ b i`,
and `b i * b j ≡ β j • b i + (1 + β i) • b j` for distinct nonzero `i, j`. -/
@[expose]
def IsCharTwoDimGeFourTypeII (b : Module.Basis (Fin n) F A) (β : Fin n → F) : Prop :=
  b 0 = 1 ∧ (∀ i : Fin n, i ≠ 0 → congOne F (b i * b i) (b i)) ∧
    (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
      congOne F (b i * b j) (β j • b i + (1 + β i) • b j))

/-- Definitional unfolding of `IsCharTwoDimGeFourTypeII`. -/
theorem isCharTwoDimGeFourTypeII_def (b : Module.Basis (Fin n) F A) (β : Fin n → F) :
    IsCharTwoDimGeFourTypeII b β =
      (b 0 = 1 ∧ (∀ i : Fin n, i ≠ 0 → congOne F (b i * b i) (b i)) ∧
        (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
          congOne F (b i * b j) (β j • b i + (1 + β i) • b j))) := rfl

/-- Characterization of `IsCharTwoDimGeFourTypeII`. -/
@[simp, grind =]
theorem isCharTwoDimGeFourTypeII_iff (b : Module.Basis (Fin n) F A) (β : Fin n → F) :
    IsCharTwoDimGeFourTypeII b β ↔
      b 0 = 1 ∧ (∀ i : Fin n, i ≠ 0 → congOne F (b i * b i) (b i)) ∧
        (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
          congOne F (b i * b j) (β j • b i + (1 + β i) • b j)) := Iff.rfl

end TypeDefs

/-- Commutator identity for `IsCharTwoDimGeFourTypeII`: `b i * b j + b j * b i ≡ b i + b j`
for distinct nonzero `i, j`. -/
theorem theorem4_6_typeII_commutator {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} {β : Fin n → F}
    (h : IsCharTwoDimGeFourTypeII b β) {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    congOne F (b i * b j + b j * b i) (b i + b j) := by
  have h1 := h.2.2 i j hi hj hij
  have h2 := h.2.2 j i hj hi hij.symm
  have heq : (β j • b i + (1 + β i) • b j) + (β i • b j + (1 + β j) • b i) = b i + b j := by
    calc _ = ((β j + β j) + 1) • b i + ((β i + β i) + 1) • b j := by module
      _ = b i + b j := by
        rw [add_self_eq_zero_of_charTwo (F := F) (β j),
          add_self_eq_zero_of_charTwo (F := F) (β i), zero_add, one_smul, one_smul]
  exact heq ▸ congOne_add h1 h2

/-- Split a double sum `∑ i ∈ S, ∑ j ∈ S, f i j` into diagonal `f i i` plus ordered
off-diagonal sums `f i j + f j i` for `i < j`. -/
private theorem sum_diag_add_lt {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (S : Finset α) (f : α → α → M) :
    (∑ i ∈ S, ∑ j ∈ S, f i j) =
      (∑ i ∈ S, f i i) +
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), (f i j + f j i)) := by
  classical
  have hpart : ∀ i ∈ S, (∑ j ∈ S, f i j) =
      f i i + (∑ j ∈ S.filter (fun j ↦ i < j), f i j) +
        (∑ j ∈ S.filter (fun j ↦ j < i), f i j) := by
    intro i hi
    have h1 : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
    have h2 : S.erase i = S.filter (fun j ↦ i < j) ∪ S.filter (fun j ↦ j < i) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hj⟩
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact Or.inl ⟨hj, hlt⟩
        · exact absurd rfl hne
        · exact Or.inr ⟨hj, hgt⟩
      · rintro (⟨hj, hlt⟩ | ⟨hj, hgt⟩)
        · exact ⟨hlt.ne', hj⟩
        · exact ⟨hgt.ne, hj⟩
    have hdisj : Disjoint (S.filter (fun j ↦ i < j)) (S.filter (fun j ↦ j < i)) := by
      rw [Finset.disjoint_left]; intro j h1' h2'
      simp only [Finset.mem_filter] at h1' h2'; exact lt_asymm h1'.2 h2'.2
    conv_lhs => rw [h1, Finset.sum_insert (Finset.notMem_erase i S), h2, Finset.sum_union hdisj]
    rw [add_assoc]
  have hsplit : (∑ i ∈ S, ∑ j ∈ S, f i j) =
      (∑ i ∈ S, f i i) + (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), f i j) +
        (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ j < i), f i j) := by
    rw [Finset.sum_congr rfl hpart]; simp only [Finset.sum_add_distrib]
  have hswap : (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ j < i), f i j) =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), f j i := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  rw [hsplit, hswap, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]

/-- Decomposition of any element `x : A` modulo `F · 1` into `s = ∑ i ≠ 0, x_i b_i`, together
with the expansion of `s * s` into diagonal and ordered off-diagonal pairs. -/
private theorem sum_nonzero_sq_congOne {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} [NeZero n]
    (b : Module.Basis (Fin n) F A) (hb0 : b 0 = 1) (x : A)
    {diag offdiag : A}
    (hdiag : congOne F
      (∑ i ∈ Finset.univ.erase (0 : Fin n), (b.repr x i * b.repr x i) • (b i * b i)) diag)
    (hoff : congOne F
      (∑ i ∈ Finset.univ.erase (0 : Fin n),
        ∑ j ∈ (Finset.univ.erase (0 : Fin n)).filter (fun j ↦ i < j),
          (b.repr x i * b.repr x j) • (b i * b j + b j * b i)) offdiag) :
    congOne F (x * x) (diag + offdiag) := by
  classical
  let S := Finset.univ.erase (0 : Fin n)
  let c := b.repr x
  have hsum : x = c 0 • (1 : A) + ∑ i ∈ S, c i • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), hb0]
  set s := ∑ i ∈ S, c i • b i
  have hcong : congOne F x s := by rw [hsum]; exact congOne_smul_one_add _ _
  have hexp : s * s =
      (∑ i ∈ S, (c i * c i) • (b i * b i)) +
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), (c i * c j) • (b i * b j + b j * b i)) := by
    have hmul : s * s = ∑ i ∈ S, ∑ j ∈ S, (c i * c j) • (b i * b j) := by
      calc s * s = ∑ i ∈ S, ∑ j ∈ S, (c i • b i) * (c j • b j) := by
            simp only [s, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ i ∈ S, ∑ j ∈ S, (c i * c j) • (b i * b j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hmul, sum_diag_add_lt S fun i j ↦ (c i * c j) • (b i * b j)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (c j) (c i), smul_add]
  exact congOne_trans (congOne_sq_of_congOne hcong) (hexp ▸ congOne_add hdiag hoff)

/-- In an algebra satisfying `IsCharTwoDimGeFourTypeI b β`, every element `x` satisfies `x * x ≡ 0`
modulo `1`. -/
theorem remark_743_typeI {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} [NeZero n]
    {b : Module.Basis (Fin n) F A} {β : Fin n → F} (h : IsCharTwoDimGeFourTypeI b β) (x : A) :
    congOne F (x * x) 0 := by
  classical
  rcases h with ⟨hb0, hsq, hmul⟩
  let S := Finset.univ.erase (0 : Fin n)
  have hdiag : congOne F
      (∑ i ∈ S, (b.repr x i * b.repr x i) • (b i * b i)) 0 := by
    have h0 : (0 : A) = ∑ _i ∈ S, (0 : A) := by simp
    rw [h0]; refine congOne_sum S fun i hi ↦ ?_
    simpa [smul_zero] using congOne_smul (b.repr x i * b.repr x i)
      (hsq i (Finset.mem_erase.mp hi).1)
  have hoff : congOne F
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j),
        (b.repr x i * b.repr x j) • (b i * b j + b j * b i)) 0 := by
    have h0 : (0 : A) = ∑ _i ∈ S, ∑ _j ∈ S.filter (fun j ↦ _i < j), (0 : A) := by simp
    rw [h0]; refine congOne_sum S fun i hi ↦ congOne_sum _ fun j hj ↦ ?_
    have hj' := Finset.mem_filter.mp hj
    have hpair := hmul i j (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hj'.1).1 hj'.2.ne
    have hadd : congOne F (b i * b j + b j * b i) 0 := by
      simpa [add_self_eq_zero_of_charTwo (F := F) _] using congOne_add hpair.1 hpair.2
    simpa [smul_zero] using congOne_smul (b.repr x i * b.repr x j) hadd
  simpa using sum_nonzero_sq_congOne b hb0 x hdiag hoff

/-- In an algebra satisfying `IsCharTwoDimGeFourTypeII b β`, every element `x` satisfies
`x * x ≡ (∑ i ≠ 0, (b.repr x i)) • x` modulo `1`. -/
theorem remark_743_typeII {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} [NeZero n]
    {b : Module.Basis (Fin n) F A} {β : Fin n → F} (h : IsCharTwoDimGeFourTypeII b β) (x : A) :
    congOne F (x * x) ((∑ i ∈ Finset.univ.erase (0 : Fin n), b.repr x i) • x) := by
  classical
  let S := Finset.univ.erase (0 : Fin n)
  let c := b.repr x
  let Λ : F := ∑ i ∈ S, c i
  have hdiag : congOne F (∑ i ∈ S, (c i * c i) • (b i * b i))
      (∑ i ∈ S, (c i * c i) • b i) :=
    congOne_sum S fun i hi ↦ congOne_smul _ (h.2.1 i (Finset.mem_erase.mp hi).1)
  have hoff : congOne F
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), (c i * c j) • (b i * b j + b j * b i))
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), (c i * c j) • (b i + b j)) := by
    refine congOne_sum S fun i hi ↦ congOne_sum _ fun j hj ↦ ?_
    have hj' := Finset.mem_filter.mp hj
    exact congOne_smul _ (theorem4_6_typeII_commutator h
      (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hj'.1).1 hj'.2.ne)
  have hsq_s := sum_nonzero_sq_congOne b h.1 x hdiag hoff
  have hcomb : (∑ i ∈ S, (c i * c i) • b i) +
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), (c i * c j) • (b i + b j)) =
      Λ • (∑ i ∈ S, c i • b i) := by
    have hfull : (∑ i ∈ S, ∑ j ∈ S, (c i * c j) • b i) = Λ • (∑ i ∈ S, c i • b i) := by
      simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_smul, Λ, mul_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    rw [← hfull, sum_diag_add_lt S fun i j ↦ (c i * c j) • b i]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (c j) (c i), smul_add]
  have hsum : x = c 0 • (1 : A) + ∑ i ∈ S, c i • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), h.1]
  have hx_cong : congOne F (∑ i ∈ S, c i • b i) x :=
    congOne_symm (by rw [hsum]; exact congOne_smul_one_add _ _)
  exact congOne_trans (hcomb ▸ hsq_s) (congOne_smul Λ hx_cong)

/-- Mutual exclusivity of `IsCharTwoDimGeFourTypeI` and `IsCharTwoDimGeFourTypeII` when
`n ≥ 4`. -/
theorem theorem4_6_types_disjoint {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ¬ ((∃ b₁ : Module.Basis (Fin n) F A, ∃ β₁, IsCharTwoDimGeFourTypeI b₁ β₁) ∧
       (∃ b₂ : Module.Basis (Fin n) F A, ∃ β₂, IsCharTwoDimGeFourTypeII b₂ β₂)) := by
  rintro ⟨⟨b₁, β₁, h1⟩, ⟨b₂, β₂, hb20, h2sq, _⟩⟩
  have hi1 : (⟨1, by omega⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  exact not_congOne_zero_of_basis_ne b₂ hb20 hi1
    (congOne_trans (congOne_symm (h2sq ⟨1, by omega⟩ hi1)) (remark_743_typeI h1 _))

/-- Backward direction of `theorem4_6_repaired` for `TypeI`. -/
private theorem algLength_eq_one_of_typeI {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) {b : Module.Basis (Fin n) F A} {β : Fin n → F}
    (hI : IsCharTwoDimGeFourTypeI b β) :
    NonAssocAlgebra.algLength F A = 1 := by
  classical
  have hfd : FiniteDimensional F A := Module.Finite.of_basis b
  have hdim : Module.finrank F A = n := by simpa using Module.finrank_eq_card_basis b
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨by omega, fun x y ↦ ?_⟩
  let S := Finset.univ.erase (0 : Fin n)
  let c := b.repr x; let d := b.repr y
  let A_lin : F := ∑ j ∈ S, d j * β j
  let B_lin : F := ∑ i ∈ S, c i * β i
  have hdecomp : ∀ z : A, z - b.repr z 0 • (1 : A) = ∑ i ∈ S, b.repr z i • b i := fun z ↦ by
    have hz := b.sum_repr z
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), hI.1] at hz
    exact sub_eq_of_eq_add' hz.symm
  apply mul_mem_span_of_shift (c 0) (d 0)
  rw [hdecomp x, hdecomp y]
  set x' := ∑ i ∈ S, c i • b i; set y' := ∑ j ∈ S, d j • b j
  have hmul_eq : x' * y' = ∑ i ∈ S, ∑ j ∈ S, (c i * d j) • (b i * b j) := by
    simp only [x', y', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hterm : ∀ i ∈ S, ∀ j ∈ S, congOne F ((c i * d j) • (b i * b j))
      ((c i * d j) • (β j • b i + β i • b j)) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      have h1 := congOne_smul (c i * d i) (hI.2.1 i (Finset.mem_erase.mp hi).1)
      have h2 : (c i * d i) • (β i • b i + β i • b i) = 0 := by
        rw [add_self_eq_zero_of_charTwo (F := F) (β i • b i), smul_zero]
      simpa [smul_zero, h2] using h1
    · exact congOne_smul _ (hI.2.2 i j (Finset.mem_erase.mp hi).1
        (Finset.mem_erase.mp hj).1 hij).1
  have hcong_sum : congOne F (x' * y') (A_lin • x' + B_lin • y') := by
    have hrhs : ∑ i ∈ S, ∑ j ∈ S, (c i * d j) • (β j • b i + β i • b j) =
        A_lin • x' + B_lin • y' := by
      simp only [smul_add, Finset.sum_add_distrib, smul_smul]
      have h1 : (∑ i ∈ S, ∑ j ∈ S, (c i * d j * β j) • b i) = A_lin • x' := by
        simp only [A_lin, x', Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ i ∈ S, ∑ j ∈ S, (c i * d j * β i) • b j) = B_lin • y' := by
        rw [Finset.sum_comm]
        simp only [B_lin, y', Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2]
    rw [hmul_eq, ← hrhs]
    exact congOne_sum S fun i hi ↦ congOne_sum S fun j hj ↦ hterm i hi j hj
  exact mem_span_one_pair_iff_congOne.mpr ⟨A_lin, B_lin, hcong_sum⟩

/-- Backward direction of `theorem4_6_repaired` for `TypeII`. -/
private theorem algLength_eq_one_of_typeII {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) {b : Module.Basis (Fin n) F A} {β : Fin n → F}
    (hII : IsCharTwoDimGeFourTypeII b β) :
    NonAssocAlgebra.algLength F A = 1 := by
  classical
  have hfd : FiniteDimensional F A := Module.Finite.of_basis b
  have hdim : Module.finrank F A = n := by simpa using Module.finrank_eq_card_basis b
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨by omega, fun x y ↦ ?_⟩
  let S := Finset.univ.erase (0 : Fin n)
  let c := b.repr x; let d := b.repr y
  let A_lin : F := ∑ j ∈ S, d j * β j
  let B_lin : F := ∑ i ∈ S, c i * (1 + β i)
  have hdecomp : ∀ z : A, z - b.repr z 0 • (1 : A) = ∑ i ∈ S, b.repr z i • b i := fun z ↦ by
    have hz := b.sum_repr z
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), hII.1] at hz
    exact sub_eq_of_eq_add' hz.symm
  apply mul_mem_span_of_shift (c 0) (d 0)
  rw [hdecomp x, hdecomp y]
  set x' := ∑ i ∈ S, c i • b i; set y' := ∑ j ∈ S, d j • b j
  have hmul_eq : x' * y' = ∑ i ∈ S, ∑ j ∈ S, (c i * d j) • (b i * b j) := by
    simp only [x', y', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hterm : ∀ i ∈ S, ∀ j ∈ S, congOne F ((c i * d j) • (b i * b j))
      ((c i * d j) • (β j • b i + (1 + β i) • b j)) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      have h1 := congOne_smul (c i * d i) (hII.2.1 i (Finset.mem_erase.mp hi).1)
      have h2 : β i • b i + (1 + β i) • b i = b i := by
        calc _ = ((β i + β i) + 1) • b i := by module
          _ = b i := by rw [add_self_eq_zero_of_charTwo (F := F) (β i), zero_add, one_smul]
      simpa [h2] using h1
    · exact congOne_smul _ (hII.2.2 i j (Finset.mem_erase.mp hi).1
        (Finset.mem_erase.mp hj).1 hij)
  have hcong_sum : congOne F (x' * y') (A_lin • x' + B_lin • y') := by
    have hrhs : ∑ i ∈ S, ∑ j ∈ S, (c i * d j) • (β j • b i + (1 + β i) • b j) =
        A_lin • x' + B_lin • y' := by
      simp only [smul_add, Finset.sum_add_distrib, smul_smul]
      have h1 : (∑ i ∈ S, ∑ j ∈ S, (c i * d j * β j) • b i) = A_lin • x' := by
        simp only [A_lin, x', Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ i ∈ S, ∑ j ∈ S, (c i * d j * (1 + β i)) • b j) = B_lin • y' := by
        rw [Finset.sum_comm]
        simp only [B_lin, y', Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2]
    rw [hmul_eq, ← hrhs]
    exact congOne_sum S fun i hi ↦ congOne_sum S fun j hj ↦ hterm i hi j hj
  exact mem_span_one_pair_iff_congOne.mpr ⟨A_lin, B_lin, hcong_sum⟩

/-- **Repaired classification in dimension `n ≥ 4` and characteristic `2`**: over a field `F` of
characteristic `2`, a unital algebra `A` of dimension `n ≥ 4` has length `1` if and only if it
admits a basis `{1, b 1, ..., b (n-1)}` satisfying `IsCharTwoDimGeFourTypeI` or
`IsCharTwoDimGeFourTypeII`. -/
theorem theorem4_6_repaired {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    {n : ℕ} (hn : 4 ≤ n) (hdim : Module.finrank F A = n) :
    NonAssocAlgebra.algLength F A = 1 ↔
      ∃ (b : Module.Basis (Fin n) F A) (β : Fin n → F),
        let : NeZero n := ⟨by omega⟩
        IsCharTwoDimGeFourTypeI b β ∨ IsCharTwoDimGeFourTypeII b β := by
  classical
  have hne : NeZero n := ⟨by omega⟩
  constructor
  · intro hlen
    rcases exists_basis_fin_zero_eq_one hdim with ⟨b₀, hb0⟩
    have hmul : ∀ x y : A, x * y ∈ Submodule.span F ({1, x, y} : Set A) :=
      NonAssocAlgebra.algLength_le_one_iff_forall_mul_mem_span.mp hlen.le
    have hsq : ∀ x : A, x * x ∈ Submodule.span F ({1, x} : Set A) :=
      NonAssocAlgebra.sq_mem_span_of_algLength_le_one hlen.le
    have hγ₀ : ∀ i : Fin n, ∃ γ : F, congOne F (b₀ i * b₀ i) (γ • b₀ i) := fun i ↦
      mem_span_one_single_iff_congOne.mp (hsq (b₀ i))
    let γ : Fin n → F := fun i ↦ if i = 0 then 0 else (hγ₀ i).choose
    let u : Fin n → F := fun i ↦ if γ i = 0 then 1 else (γ i)⁻¹
    have hu : ∀ i : Fin n, u i ≠ 0 := fun i ↦ by
      dsimp [u]; split_ifs with h <;> simp [h]
    let b := basisScaleOne b₀ u hu
    have hb0' : b 0 = 1 := by simp [b, basisScaleOne_apply, u, γ, hb0]
    let δ : Fin n → F := fun i ↦ if γ i = 0 then 0 else 1
    have hδ : ∀ i : Fin n, δ i = 0 ∨ δ i = 1 := fun i ↦ by dsimp [δ]; split_ifs <;> simp
    have hbb : ∀ i : Fin n, i ≠ 0 → congOne F (b i * b i) (δ i • b i) := by
      intro i hi
      have hbi : b i = u i • b₀ i := basisScaleOne_apply b₀ u hu i
      have hγi : congOne F (b₀ i * b₀ i) (γ i • b₀ i) := by
        simpa [γ, hi] using (hγ₀ i).choose_spec
      by_cases h0 : γ i = 0
      · simp only [δ, h0, ↓reduceIte, zero_smul, hbi, u]
        simpa [h0] using hγi
      · simp only [δ, h0, ↓reduceIte, one_smul]
        rw [hbi]; simp only [u, h0, ↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
        simpa [smul_smul, mul_assoc, inv_mul_cancel₀ h0] using
          congOne_smul ((γ i)⁻¹ * (γ i)⁻¹) hγi
    have hpair_raw : ∀ i j : Fin n,
        ∃ α β' : F, congOne F (b i * b j) (α • b i + β' • b j) := fun i j ↦
      mem_span_one_pair_iff_congOne.mp (hmul (b i) (b j))
    let p₁ : Fin n → Fin n → F := fun i j ↦ (hpair_raw i j).choose
    let p₂ : Fin n → Fin n → F := fun i j ↦ (hpair_raw i j).choose_spec.choose
    have hp : ∀ i j : Fin n, congOne F (b i * b j) (p₁ i j • b i + p₂ i j • b j) :=
      fun i j ↦ (hpair_raw i j).choose_spec.choose_spec
    have hp_i : ∀ i j k : Fin n, i ≠ 0 → j ≠ 0 → k ≠ 0 →
        i ≠ j → i ≠ k → j ≠ k → p₂ i j = p₂ i k := by
      intro i j k hi0 hj0 hk0 hij hik hjk
      rcases mem_span_one_pair_iff_congOne.mp (hmul (b i) (b j + b k)) with ⟨s, t, hst⟩
      have hadd := congOne_add (hp i j) (hp i k)
      have hlhs : b i * (b j + b k) = b i * b j + b i * b k := mul_add _ _ _
      have hcmp := congOne_trans (congOne_symm (hlhs ▸ hst)) hadd
      have hrepr := (congOne_iff_repr_eq b hb0').mp hcmp
      have hjc : t = p₂ i j := by
        have hr := hrepr j hj0
        simpa [map_add, map_smul, b.repr_self, hij.symm, hik.symm, hjk.symm] using hr
      have hkc : t = p₂ i k := by
        have hr := hrepr k hk0
        simpa [map_add, map_smul, b.repr_self, hij.symm, hik.symm, hjk] using hr
      exact hjc.symm.trans hkc
    have hp_j : ∀ i j k : Fin n, i ≠ 0 → j ≠ 0 → k ≠ 0 →
        i ≠ j → i ≠ k → j ≠ k → p₁ j i = p₁ k i := by
      intro i j k hi0 hj0 hk0 hij hik hjk
      rcases mem_span_one_pair_iff_congOne.mp (hmul (b j + b k) (b i)) with ⟨s, t, hst⟩
      have hadd := congOne_add (hp j i) (hp k i)
      have hlhs : (b j + b k) * b i = b j * b i + b k * b i := add_mul _ _ _
      have hcmp := congOne_trans (congOne_symm (hlhs ▸ hst)) hadd
      have hrepr := (congOne_iff_repr_eq b hb0').mp hcmp
      have hjc : s = p₁ j i := by
        have hr := hrepr j hj0
        simpa [map_add, map_smul, b.repr_self, hij.symm, hik.symm, hjk.symm] using hr
      have hkc : s = p₁ k i := by
        have hr := hrepr k hk0
        simpa [map_add, map_smul, b.repr_self, hij.symm, hik.symm, hjk] using hr
      exact hjc.symm.trans hkc
    have hexists_other : ∀ i : Fin n, ∃ j : Fin n, j ≠ 0 ∧ j ≠ i := fun i ↦ by
      have hcard : ((Finset.univ.erase (0 : Fin n)).erase i).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have hle : (Finset.univ : Finset (Fin n)).card ≤ 2 := by
          have hsub : (Finset.univ : Finset (Fin n)) ⊆ ({0, i} : Finset (Fin n)) := by
            intro x _
            by_contra hx
            have hmem : x ∈ (Finset.univ.erase (0 : Fin n)).erase i := by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              exact ⟨hx.2, hx.1⟩
            rw [h0] at hmem; simp at hmem
          calc (Finset.univ : Finset (Fin n)).card ≤ ({0, i} : Finset (Fin n)).card :=
                Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        simp only [Finset.card_fin] at hle; omega
      rcases hcard with ⟨j, hj⟩
      exact ⟨j, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
        (Finset.mem_erase.mp hj).1⟩
    let βs : Fin n → F := fun i ↦ p₂ i (hexists_other i).choose
    let β : Fin n → F := fun i ↦ p₁ (hexists_other i).choose i
    have hβs_eq : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → p₂ i j = βs i := by
      intro i j hi0 hj0 hij
      set k := (hexists_other i).choose
      have hk : k ≠ 0 ∧ k ≠ i := (hexists_other i).choose_spec
      by_cases hjk : j = k
      · rw [hjk]
      · exact hp_i i j k hi0 hj0 hk.1 hij hk.2.symm hjk
    have hβ_eq : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → p₁ j i = β i := by
      intro i j hi0 hj0 hij
      set k := (hexists_other i).choose
      have hk : k ≠ 0 ∧ k ≠ i := (hexists_other i).choose_spec
      by_cases hjk : j = k
      · rw [hjk]
      · exact hp_j i j k hi0 hj0 hk.1 hij hk.2.symm hjk
    have hmul_b : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
        congOne F (b i * b j) (β j • b i + βs i • b j) := by
      intro i j hi0 hj0 hij
      simpa [hβ_eq j i hj0 hi0 hij.symm, hβs_eq i j hi0 hj0 hij] using hp i j
    have hrel_b : ∀ i : Fin n, i ≠ 0 → β i + βs i = δ i := by
      intro i hi0
      have hexists_pair : ∃ j k : Fin n, j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
        have h1 : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have h2 : n - 2 ≤ ((Finset.univ.erase (0 : Fin n)).erase i).card := by
          have := Finset.pred_card_le_card_erase (s := Finset.univ.erase (0 : Fin n)) (a := i)
          omega
        rcases Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ.erase (0 : Fin n)).erase i).card)
          with ⟨j, hj, k, hk, hjk⟩
        refine ⟨j, k, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
          (Finset.mem_erase.mp hj).1.symm, (Finset.mem_erase.mp hk).1.symm, hjk⟩
      rcases hexists_pair with ⟨j, k, hj0, hk0, hij, hik, hjk⟩
      rcases mem_span_one_pair_iff_congOne.mp (hmul (b i + b j) (b i + b k)) with ⟨s, t, hst⟩
      have hexp : (b i + b j) * (b i + b k) = b i * b i + b i * b k + b j * b i + b j * b k := by
        simp only [add_mul, mul_add]; abel
      have hadd := congOne_add (congOne_add (congOne_add (hbb i hi0) (hmul_b i k hi0 hk0 hik))
        (hmul_b j i hj0 hi0 hij.symm)) (hmul_b j k hj0 hk0 hjk)
      have hrhs : δ i • b i + (β k • b i + βs i • b k) + (β i • b j + βs j • b i) +
          (β k • b j + βs j • b k) =
          (δ i + β k + βs j) • b i + (β i + β k) • b j + (βs i + βs j) • b k := by module
      have hcmp := congOne_trans (congOne_symm (hexp ▸ hst)) (hrhs ▸ hadd)
      have hrepr := (congOne_iff_repr_eq b hb0').mp hcmp
      have hci : s + t = δ i + β k + βs j := by
        have hr := hrepr i hi0
        simpa [map_add, map_smul, b.repr_self, hij, hik] using hr
      have hcj : s = β i + β k := by
        have hr := hrepr j hj0
        simpa [map_add, map_smul, b.repr_self, hij.symm, hjk] using hr
      have hck : t = βs i + βs j := by
        have hr := hrepr k hk0
        simpa [map_add, map_smul, b.repr_self, hik.symm, hjk.symm] using hr
      have hsum_eq : (β i + β k) + (βs i + βs j) = δ i + β k + βs j := by
        rw [← hcj, ← hck, hci]
      have h0 : β i + βs i + (β k + β k) + (βs j + βs j) =
          δ i + (β k + β k) + (βs j + βs j) := by
        calc β i + βs i + (β k + β k) + (βs j + βs j)
            = (β i + β k) + (βs i + βs j) + (β k + βs j) := by ring
          _ = (δ i + β k + βs j) + (β k + βs j) := by rw [hsum_eq]
          _ = δ i + (β k + β k) + (βs j + βs j) := by ring
      simpa only [add_self_eq_zero_of_charTwo (F := F) (β k),
        add_self_eq_zero_of_charTwo (F := F) (βs j), add_zero] using h0
    have hβs_val : ∀ k : Fin n, k ≠ 0 → βs k = β k + δ k := fun k hk0 ↦ by
      have hk := hrel_b k hk0
      have h2 := add_self_eq_zero_of_charTwo (F := F) (δ k)
      exact (eq_iff_add_eq_zero_of_charTwo F).mpr (by
        calc βs k + (β k + δ k) = (β k + βs k) + δ k := by ring
          _ = δ k + δ k := by rw [hk]
          _ = 0 := h2)
    by_cases hall : ∀ i : Fin n, i ≠ 0 → δ i = δ ⟨1, by omega⟩
    · rcases hδ ⟨1, by omega⟩ with hδ0 | hδ0
      · refine ⟨b, β, Or.inl ⟨hb0', ?_, fun i j hi0 hj0 hij ↦ ?_⟩⟩
        · intro i hi0; have hi := hbb i hi0; rwa [hall i hi0, hδ0, zero_smul] at hi
        · have hβsi : βs i = β i := by rw [hβs_val i hi0, hall i hi0, hδ0, add_zero]
          have hβsj : βs j = β j := by rw [hβs_val j hj0, hall j hj0, hδ0, add_zero]
          exact ⟨by simpa [hβsi] using hmul_b i j hi0 hj0 hij,
            by simpa [hβsj, add_comm (β i • b j)] using hmul_b j i hj0 hi0 hij.symm⟩
      · refine ⟨b, β, Or.inr ⟨hb0', ?_, fun i j hi0 hj0 hij ↦ ?_⟩⟩
        · intro i hi0; have hi := hbb i hi0; rwa [hall i hi0, hδ0, one_smul] at hi
        · have hβsi : βs i = 1 + β i := by
            rw [hβs_val i hi0, hall i hi0, hδ0, add_comm]
          simpa [hβsi] using hmul_b i j hi0 hj0 hij
    · push Not at hall
      have hex1 : ∃ r : Fin n, r ≠ 0 ∧ δ r = 1 := by
        by_contra hno
        push Not at hno
        rcases hall with ⟨i, hi0, hne_i⟩
        have hi_z : δ i = 0 := (hδ i).resolve_right (hno i hi0)
        have h1_z : δ ⟨1, by omega⟩ = 0 :=
          (hδ ⟨1, by omega⟩).resolve_right (hno ⟨1, by omega⟩ (by simp [Fin.ext_iff]))
        exact hne_i (hi_z.trans h1_z.symm)
      rcases hex1 with ⟨r, hr0, hr1⟩
      let v : Fin n → A := fun i ↦ if i = 0 then 1 else if δ i = 0 then b i + b r else b i
      have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
        rw [← b.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
        by_cases hi0 : i = 0
        · subst hi0; rw [hb0']; exact Submodule.subset_span ⟨0, by simp [v]⟩
        · by_cases hdi : δ i = 0
          · have hv_i : v i = b i + b r := by simp [v, hi0, hdi]
            have hv_r : v r = b r := by simp [v, hr0, hr1]
            rw [show b i = v i - v r by rw [hv_i, hv_r]; abel]
            exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩)
              (Submodule.subset_span ⟨r, rfl⟩)
          · have hv_i : v i = b i := by simp [v, hi0, hdi]
            rw [← hv_i]; exact Submodule.subset_span ⟨i, rfl⟩
      let a : Module.Basis (Fin n) F A :=
        basisOfTopLeSpanOfCardEqFinrank v hspan (by simp [Module.finrank_eq_card_basis b])
      have ha0 : a 0 = 1 := by simp [a, v]
      have ha_zero : ∀ i : Fin n, i ≠ 0 → δ i = 0 → a i = b i + b r := fun i hi0 hdi ↦ by
        simp [a, v, hi0, hdi]
      have ha_one : ∀ i : Fin n, i ≠ 0 → δ i = 1 → a i = b i := fun i hi0 hdi ↦ by
        simp [a, v, hi0, hdi]
      have h_ir : ∀ i : Fin n, i ≠ 0 → δ i = 0 → i ≠ r := fun i _ hdi hir ↦ by
        rw [hir, hr1] at hdi; exact one_ne_zero hdi
      have ha_sq : ∀ i : Fin n, i ≠ 0 → congOne F (a i * a i) (a i) := by
        intro i hi0
        rcases hδ i with hdi | hdi
        · rw [ha_zero i hi0 hdi]
          have hir := h_ir i hi0 hdi
          have hadd := congOne_add_sq (hbb i hi0) (hmul_b i r hi0 hr0 hir)
            (hmul_b r i hr0 hi0 hir.symm) (hbb r hr0)
          have heq : δ i • b i + (β r • b i + βs i • b r) + (β i • b r + βs r • b i) +
              δ r • b r = b i + b r := by
            rw [hβs_val i hi0, hβs_val r hr0, hdi, hr1]
            calc (0 : F) • b i + (β r • b i + (β i + 0) • b r) +
                  (β i • b r + (β r + 1) • b i) + (1 : F) • b r
                = ((β r + β r) + 1) • b i + ((β i + β i) + 1) • b r := by module
              _ = b i + b r := by
                  rw [add_self_eq_zero_of_charTwo (F := F) (β r),
                    add_self_eq_zero_of_charTwo (F := F) (β i), zero_add, one_smul, one_smul]
          exact heq ▸ hadd
        · rw [ha_one i hi0 hdi]; have hi := hbb i hi0; rwa [hdi, one_smul] at hi
      let β' : Fin n → F := fun i ↦ if δ i = 0 then β i + β r else β i
      have ha_prod : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
          congOne F (a i * a j) (β' j • a i + (1 + β' i) • a j) := by
        intro i j hi0 hj0 hij
        have hz : ∀ x : F, x + x = 0 := fun x ↦ add_self_eq_zero_of_charTwo (F := F) x
        rcases hδ i with hdi | hdi <;> rcases hδ j with hdj | hdj
        · have hir := h_ir i hi0 hdi
          have hjr := h_ir j hj0 hdj
          rw [ha_zero i hi0 hdi, ha_zero j hj0 hdj]
          have hexp : (b i + b r) * (b j + b r) =
              b i * b j + b i * b r + b r * b j + b r * b r := by
            simp only [add_mul, mul_add]; abel
          have hadd := congOne_add (congOne_add (congOne_add
            (hmul_b i j hi0 hj0 hij) (hmul_b i r hi0 hr0 hir))
            (hmul_b r j hr0 hj0 hjr.symm)) (hbb r hr0)
          have heq : (β j • b i + βs i • b j) + (β r • b i + βs i • b r) +
              (β j • b r + βs r • b j) + δ r • b r =
              β' j • (b i + b r) + (1 + β' i) • (b j + b r) := by
            simp only [β', hdi, hdj, ↓reduceIte]
            rw [hβs_val i hi0, hβs_val r hr0, hdi, hr1]
            have hsum_r : (β j + β r) + (1 + (β i + β r)) =
                (β i + β j + 1) + (β r + β r) := by ring
            have hsum_r' : (β i + β j + 1) + (β r + β r) = β i + β j + 1 := by
              rw [hz (β r), add_zero]
            calc (β j • b i + (β i + 0) • b j) + (β r • b i + (β i + 0) • b r) +
                  (β j • b r + (β r + 1) • b j) + (1 : F) • b r
                = (β j + β r) • b i + (1 + (β i + β r)) • b j +
                    (β i + β j + 1) • b r := by module
              _ = (β j + β r) • b i + (1 + (β i + β r)) • b j +
                    ((β j + β r) + (1 + (β i + β r))) • b r := by
                  rw [← hsum_r', ← hsum_r]
              _ = (β j + β r) • (b i + b r) + (1 + (β i + β r)) • (b j + b r) := by module
          exact (hexp.symm ▸ (heq ▸ hadd))
        · have hir := h_ir i hi0 hdi
          have hdj0 : δ j ≠ 0 := by rw [hdj]; exact one_ne_zero
          rw [ha_zero i hi0 hdi, ha_one j hj0 hdj]
          by_cases hjr : j = r
          · subst hjr
            have hexp : (b i + b j) * b j = b i * b j + b j * b j := add_mul _ _ _
            have hadd := congOne_add (hmul_b i j hi0 hj0 hij) (hbb j hj0)
            have heq : (β j • b i + βs i • b j) + δ j • b j =
                β' j • (b i + b j) + (1 + β' i) • b j := by
              simp only [β', hdi, hdj0, ↓reduceIte]
              rw [hβs_val i hi0, hdi, hr1]
              calc β j • b i + (β i + 0) • b j + (1 : F) • b j
                  = β j • b i + (1 + β i + (β j + β j)) • b j := by rw [hz (β j)]; module
                _ = β j • (b i + b j) + (1 + (β i + β j)) • b j := by module
            exact (hexp.symm ▸ (heq ▸ hadd))
          · have hexp : (b i + b r) * b j = b i * b j + b r * b j := add_mul _ _ _
            have hadd := congOne_add (hmul_b i j hi0 hj0 hij)
              (hmul_b r j hr0 hj0 (Ne.symm hjr))
            have heq : (β j • b i + βs i • b j) + (β j • b r + βs r • b j) =
                β' j • (b i + b r) + (1 + β' i) • b j := by
              simp only [β', hdi, hdj0, ↓reduceIte]
              rw [hβs_val i hi0, hβs_val r hr0, hdi, hr1]
              calc (β j • b i + (β i + 0) • b j) + (β j • b r + (β r + 1) • b j)
                  = β j • (b i + b r) + (1 + (β i + β r) + (β r + β r)) • b j := by
                    rw [hz (β r)]; module
                _ = β j • (b i + b r) + (1 + (β i + β r)) • b j := by rw [hz (β r), add_zero]
            exact (hexp.symm ▸ (heq ▸ hadd))
        · have hjr := h_ir j hj0 hdj
          have hdi0 : δ i ≠ 0 := by rw [hdi]; exact one_ne_zero
          rw [ha_one i hi0 hdi, ha_zero j hj0 hdj]
          by_cases hir : i = r
          · subst hir
            have hexp : b i * (b j + b i) = b i * b j + b i * b i := mul_add _ _ _
            have hadd := congOne_add (hmul_b i j hi0 hj0 hij) (hbb i hi0)
            have heq : (β j • b i + βs i • b j) + δ i • b i =
                β' j • b i + (1 + β' i) • (b j + b i) := by
              simp only [β', hdj, hdi0, ↓reduceIte]
              rw [hβs_val i hi0, hr1]
              have hc1 : (β j + β i) + (1 + β i) = (β j + 1) + (β i + β i) := by ring
              have hc2 : (β j + 1) + (β i + β i) = β j + 1 := by rw [hz (β i), add_zero]
              calc (β j • b i + (β i + 1) • b j) + (1 : F) • b i
                  = (β j + 1) • b i + (1 + β i) • b j := by module
                _ = ((β j + β i) + (1 + β i)) • b i + (1 + β i) • b j := by rw [hc1, hc2]
                _ = (β j + β i) • b i + (1 + β i) • (b j + b i) := by module
            exact (hexp.symm ▸ (heq ▸ hadd))
          · have hexp : b i * (b j + b r) = b i * b j + b i * b r := mul_add _ _ _
            have hadd := congOne_add (hmul_b i j hi0 hj0 hij) (hmul_b i r hi0 hr0 hir)
            have heq : (β j • b i + βs i • b j) + (β r • b i + βs i • b r) =
                β' j • b i + (1 + β' i) • (b j + b r) := by
              simp only [β', hdj, hdi0, ↓reduceIte]
              rw [hβs_val i hi0, hdi]
              exact (by module :
                (β j • b i + (β i + 1) • b j) + (β r • b i + (β i + 1) • b r) =
                  (β j + β r) • b i + (1 + β i) • (b j + b r))
            exact (hexp.symm ▸ (heq ▸ hadd))
        · have hdi0 : δ i ≠ 0 := by rw [hdi]; exact one_ne_zero
          have hdj0 : δ j ≠ 0 := by rw [hdj]; exact one_ne_zero
          rw [ha_one i hi0 hdi, ha_one j hj0 hdj]
          simpa [β', hdi0, hdj0, hβs_val i hi0, hdi, add_comm (1 : F) (β i)] using
            hmul_b i j hi0 hj0 hij
      exact ⟨a, β', Or.inr ⟨ha0, ha_sq, ha_prod⟩⟩
  · rintro ⟨b, β, hI | hII⟩
    · exact algLength_eq_one_of_typeI hn hI
    · exact algLength_eq_one_of_typeII hn hII

end DimGeFour

end Papers.arxiv_2108_04109
