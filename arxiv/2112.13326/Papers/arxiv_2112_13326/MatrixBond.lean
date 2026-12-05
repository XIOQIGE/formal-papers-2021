module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Nomura, Paul Terwilliger,
   "Compatibility and companions for Leonard pairs", arXiv:2112.13326 (v1),
   https://arxiv.org/abs/2112.13326. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_13326.TridiagonalEquiv

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# The Matrix Bond Relation and Zero-Diameter Leonard Pairs

Formalization of Section 5 and Note 6.3 ($d = 0$) of Kazumasa Nomura and Paul Terwilliger,
*Compatibility and companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean axioms
over an arbitrary field $F$:

1. **Off-diagonal negation under diagonal conjugation (`isDiag_conj_neg_offDiag_tfae`)**: four-way
   equivalence between negated subdiagonals, negated superdiagonals, diagonality of $A + B$, and
   alternating diagonal entries $S_{i, i} = (-1)^i S_{0, 0}$, together with the diagonal entry
   formula $(A + B)_{i, i} = 2 A_{i, i}$.
2. **Alternating-sign matrix and bond partner (`altSignDiag`, `bondPartner`)**: diagonal matrix
   $\mathbb{S} = \mathrm{diag}(1, -1, \dots, (-1)^d)$, involution $A^\vee = -\mathbb{S} A
   \mathbb{S}^{-1}$, entrywise evaluation, preservation of irreducible tridiagonality, diagonal
   equivalence to $-A$, and triviality in characteristic $2$.
3. **The matrix bond relation (`IsBonded`)**: symmetric binary relation on irreducible tridiagonal
   matrices in $\mathrm{Mat}_{d+1}(F)$, existence and uniqueness of a bonded partner, entrywise and
   diagonal-difference characterizations, preservation of subdiagonal normalization, and
   self-bonding criteria in characteristic $2$ versus characteristic $\neq 2$.
4. **Zero-diameter Leonard pairs (`formsLeonardPair_of_finrank_eq_one`)**: when $\dim_F V = 1$
   ($d = 0$), every ordered pair of endomorphisms in $\mathrm{End}_F(V)$ forms a Leonard pair on
   $V$.

## Main declarations

- `isDiag_conj_neg_offDiag_tfae`, `isDiag_add_and_diag_eq_two_mul_of_neg_subdiag`.
- `altSignDiag`, `bondPartner`, `bondPartner_bondPartner`, `isDiagEquiv_neg_bondPartner`,
  `isIrredTridiagonal_bondPartner`.
- `IsBonded`, `IsBonded.symm`, `existsUnique_isIrredTridiagonal_and_isBonded`,
  `isBonded_iff_entries`, `IsBonded.isNormalizedIrredTridiagonal_iff`, `isBonded_tfae`,
  `isBonded_sub_iff_diag_eq`, `isBonded_self_of_ringChar_eq_two`,
  `isBonded_self_iff_diag_eq_zero_of_ringChar_ne_two`.
- `formsLeonardPair_of_finrank_eq_one`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 5 (`\label{sec:bond}`,
  lines 901–1086):
  - `\label{lem:tridnew2}` (lines 911–951): `isDiag_conj_neg_offDiag_tfae`,
    `isDiag_add_and_diag_eq_two_mul_of_neg_subdiag`.
  - `\label{def:vee}` (lines 956–962): `altSignDiag`, `altSignDiag_def`, `isDiag_altSignDiag`,
    `altSignDiag_apply_diag`, `altSignDiag_mul_self`, `inv_altSignDiag`, `bondPartner`,
    `bondPartner_def`, `bondPartner_apply`, `bondPartner_diag`, `bondPartner_subdiag`,
    `bondPartner_superdiag`, `isDiagEquiv_neg_bondPartner`, `isIrredTridiagonal_bondPartner`.
  - `\label{note:vee}` (lines 964–968): `bondPartner_bondPartner`.
  - `\label{note:vee2}` (lines 970–974): `altSignDiag_of_charTwo`, `bondPartner_of_charTwo`.
  - `\label{def:bond}` (lines 976–980): `IsBonded`, `isBonded_def`,
    `IsBonded.isIrredTridiagonal_left`, `IsBonded.isIrredTridiagonal_right`,
    `IsBonded.eq_bondPartner`, `isBonded_iff_eq_bondPartner`,
    `isBonded_iff_of_isIrredTridiagonal`, `isBonded_bondPartner`.
  - `\label{note:bond00}` (lines 982–986): `IsBonded.symm`, `isBonded_comm`.
  - `\label{lem:bondunique}` (lines 988–996): `existsUnique_isIrredTridiagonal_and_isBonded`,
    `existsUnique_isBonded`.
  - `\label{lem:bond000}` (lines 998–1014): `isBonded_iff_entries`.
  - `\label{lem:bondnormalized}` (lines 1017–1026): `IsBonded.isNormalizedIrredTridiagonal_iff`.
  - `\label{lem:bond000b}` (lines 1031–1047): `isBonded_iff_sub_isDiag_and_diag_eq`,
    `isBonded_tfae`.
  - `\label{lem:bonded0}` (lines 1049–1063): `isIrredTridiagonal_sub_of_isDiag`,
    `isBonded_sub_iff_diag_eq`.
  - `\label{lem:bond0c}` (lines 1065–1085): `isBonded_self_of_charTwo`,
    `isBonded_self_of_ringChar_eq_two`, `isBonded_self_iff_diag_eq_zero`,
    `isBonded_self_iff_diag_eq_zero_of_ringChar_ne_two`.
- `main.tex` (`arXiv:2112.13326v1`), Section 6:
  - `\label{note:d0}` (lines 1150–1154): `formsLeonardPair_of_finrank_eq_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End

section OffDiagNegation

variable {d : ℕ} {F : Type*} [Field F] {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}

/-- Four-way equivalence for an irreducible tridiagonal matrix $A$ and $B = S A S^{-1}$ with $S$
invertible diagonal: (1) $A_{i, i-1} = -B_{i, i-1}$; (2) $A_{i-1, i} = -B_{i-1, i}$; (3) $A + B$
is diagonal; (4) $S_{i, i} = (-1)^i S_{0, 0}$ for all $i$. -/
theorem isDiag_conj_neg_offDiag_tfae (hA : A.IsIrredTridiagonal)
    {S : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ}
    (hS : (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F).IsDiag)
    (hB : B = (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A *
      (↑S⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F)) :
    List.TFAE [∀ i : Fin d, A i.succ i.castSucc = -B i.succ i.castSucc,
      ∀ i : Fin d, A i.castSucc i.succ = -B i.castSucc i.succ, (A + B).IsDiag,
      ∀ i : Fin (d + 1),
        (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) i i =
          (-1 : F) ^ (i : ℕ) * (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) 0 0] := by
  have hAB : IsDiagEquiv A B := ⟨S, hS, hB⟩
  have hBirr : B.IsIrredTridiagonal := hAB.isIrredTridiagonal_iff.mp hA
  have h12 : (∀ i : Fin d, A i.succ i.castSucc = -B i.succ i.castSucc) ↔
      (∀ i : Fin d, A i.castSucc i.succ = -B i.castSucc i.succ) :=
    ⟨fun h1 i ↦ mul_left_cancel₀ (subdiag_fin_ne_zero hBirr i) (by
       have hp := hAB.mul_symm_entry_eq i.succ i.castSucc; rw [h1 i] at hp; linear_combination -hp),
     fun h2 i ↦ mul_right_cancel₀ (superdiag_fin_ne_zero hBirr i) (by
       have hp := hAB.mul_symm_entry_eq i.succ i.castSucc; rw [h2 i] at hp; linear_combination -hp)⟩
  have h3 : (A + B).IsDiag ↔ (∀ i : Fin d, A i.succ i.castSucc = -B i.succ i.castSucc) ∧
      (∀ i : Fin d, A i.castSucc i.succ = -B i.castSucc i.succ) := by
    rw [isDiag_iff_of_isTridiagonal (hA.isTridiagonal.add hBirr.isTridiagonal)]
    simp only [Matrix.add_apply, add_eq_zero_iff_eq_neg]
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 → 3 := fun h1 ↦ h3.mpr ⟨h1, h12.mp h1⟩
  tfae_have 3 → 1 := fun hD ↦ (h3.mp hD).1
  tfae_have 1 ↔ 4 := by
    simpa [neg_one_mul] using
      unit_diag_eq_pow_mul_zero_iff hA hS hB (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
  tfae_finish

/-- When $B = S A S^{-1}$ ($A$ irreducible tridiagonal, $S$ invertible diagonal) satisfies negated
subdiagonals, $A + B$ is diagonal with $(i, i)$-entry $2 A_{i, i}$. -/
theorem isDiag_add_and_diag_eq_two_mul_of_neg_subdiag (hA : A.IsIrredTridiagonal)
    {S : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ}
    (hS : (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F).IsDiag)
    (hB : B = (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A *
      (↑S⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F))
    (hsub : ∀ i : Fin d, A i.succ i.castSucc = -B i.succ i.castSucc) :
    (A + B).IsDiag ∧ ∀ i : Fin (d + 1), (A + B) i i = 2 * A i i := by
  have hAB : IsDiagEquiv A B := ⟨S, hS, hB⟩
  refine ⟨((isDiag_conj_neg_offDiag_tfae hA hS hB).out 1 3).mp hsub, fun i ↦ ?_⟩
  rw [Matrix.add_apply, ← hAB.diag_eq i, two_mul]

end OffDiagNegation

section AltSignAndBondPartner

/-- Alternating-sign diagonal matrix $\mathbb{S} = \mathrm{diag}(1, -1, 1, \dots, (-1)^d)$ over a
ring $R$. -/
def altSignDiag (R : Type*) [Ring R] (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  diagonal (fun i : Fin (d + 1) ↦ (-1 : R) ^ (i : ℕ))

/-- Definitional expansion of `altSignDiag`. -/
theorem altSignDiag_def (R : Type*) [Ring R] (d : ℕ) :
    altSignDiag R d = diagonal (fun i : Fin (d + 1) ↦ (-1 : R) ^ (i : ℕ)) := rfl

/-- `altSignDiag R d` is diagonal. -/
@[simp]
theorem isDiag_altSignDiag (R : Type*) [Ring R] (d : ℕ) : (altSignDiag R d).IsDiag :=
  isDiag_diagonal _

/-- Diagonal entry evaluation `(altSignDiag R d) i i = (-1) ^ (i : ℕ)`. -/
@[simp, grind =]
theorem altSignDiag_apply_diag (R : Type*) [Ring R] (d : ℕ) (i : Fin (d + 1)) :
    altSignDiag R d i i = (-1 : R) ^ (i : ℕ) := by simp [altSignDiag_def]

/-- `altSignDiag` satisfies $\mathbb{S}^2 = I$. -/
@[simp]
theorem altSignDiag_mul_self (R : Type*) [Ring R] (d : ℕ) :
    altSignDiag R d * altSignDiag R d = 1 := by
  rw [altSignDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin (d + 1)) (α := R) with i
  rw [← pow_add, ← two_mul, pow_mul]; simp

/-- In characteristic $2$, $\mathbb{S} = I$. -/
theorem altSignDiag_of_charTwo (R : Type*) [Ring R] [CharP R 2] (d : ℕ) :
    altSignDiag R d = 1 := by
  have h2 : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two]; exact_mod_cast CharP.cast_eq_zero R 2
  rw [altSignDiag_def]
  convert diagonal_one (n := Fin (d + 1)) (α := R) with i
  rw [(eq_neg_of_add_eq_zero_left h2).symm, one_pow]

/-- Over a commutative ring, $\mathbb{S}^{-1} = \mathbb{S}$. -/
@[simp]
theorem inv_altSignDiag (R : Type*) [CommRing R] (d : ℕ) :
    (altSignDiag R d)⁻¹ = altSignDiag R d :=
  inv_eq_right_inv (altSignDiag_mul_self R d)

variable {d : ℕ} {R : Type*} [CommRing R]

/-- Bond partner $A^\vee = -\mathbb{S} A \mathbb{S}^{-1}$ of a matrix
$A \in \mathrm{Mat}_{d+1}(R)$. -/
noncomputable def bondPartner (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  -(altSignDiag R d * A * (altSignDiag R d)⁻¹)

/-- Definitional expansion of `bondPartner`. -/
theorem bondPartner_def (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    bondPartner A = -(altSignDiag R d * A * (altSignDiag R d)⁻¹) := rfl

/-- Entrywise evaluation $(A^\vee)_{i, j} = -((-1)^{i + j} A_{i, j})$. -/
@[grind =]
theorem bondPartner_apply (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (i j : Fin (d + 1)) :
    bondPartner A i j = -((-1 : R) ^ ((i : ℕ) + (j : ℕ)) * A i j) := by
  rw [bondPartner_def, inv_altSignDiag, altSignDiag_def, Matrix.neg_apply, mul_diagonal,
    diagonal_mul, pow_add]; ring

/-- Diagonal entries satisfy $(A^\vee)_{i, i} = -A_{i, i}$. -/
@[simp, grind =]
theorem bondPartner_diag (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (i : Fin (d + 1)) :
    bondPartner A i i = -A i i := by
  rw [bondPartner_apply, ← two_mul, pow_mul]; simp

/-- Subdiagonal entries satisfy $(A^\vee)_{k+1, k} = A_{k+1, k}$. -/
@[simp, grind =]
theorem bondPartner_subdiag (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (k : Fin d) :
    bondPartner A k.succ k.castSucc = A k.succ k.castSucc := by
  have hexp : (k.succ : ℕ) + (k.castSucc : ℕ) = 2 * (k : ℕ) + 1 := by
    simp [Fin.val_succ, Fin.val_castSucc]; omega
  rw [bondPartner_apply, hexp, pow_succ, pow_mul]; simp

/-- Superdiagonal entries satisfy $(A^\vee)_{k, k+1} = A_{k, k+1}$. -/
@[simp, grind =]
theorem bondPartner_superdiag (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (k : Fin d) :
    bondPartner A k.castSucc k.succ = A k.castSucc k.succ := by
  have hexp : (k.castSucc : ℕ) + (k.succ : ℕ) = 2 * (k : ℕ) + 1 := by
    simp [Fin.val_succ, Fin.val_castSucc]; omega
  rw [bondPartner_apply, hexp, pow_succ, pow_mul]; simp

/-- Double bond-partner involution $(A^\vee)^\vee = A$. -/
@[simp, grind =]
theorem bondPartner_bondPartner (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    bondPartner (bondPartner A) = A := by
  ext i j
  rw [bondPartner_apply, bondPartner_apply, mul_neg, neg_neg, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul]; simp

/-- In characteristic $2$, every matrix satisfies $A^\vee = A$. -/
theorem bondPartner_of_charTwo [CharP R 2] (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    bondPartner A = A := by
  rw [bondPartner_def, altSignDiag_of_charTwo, inv_one, one_mul, mul_one]
  ext i j; rw [Matrix.neg_apply]
  have h2 : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two]; exact_mod_cast CharP.cast_eq_zero R 2
  exact (eq_neg_of_add_eq_zero_left (by calc
    A i j + A i j = ((1 : R) + 1) * A i j := by ring
    _ = 0 := by rw [h2, zero_mul])).symm

end AltSignAndBondPartner

section BondRelation

variable {d : ℕ} {F : Type*} [Field F] {A B K : Matrix (Fin (d + 1)) (Fin (d + 1)) F}

/-- For every matrix $A \in \mathrm{Mat}_{d+1}(F)$, $-A$ is diagonally equivalent to $A^\vee$. -/
theorem isDiagEquiv_neg_bondPartner (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    IsDiagEquiv (-A) (bondPartner A) :=
  isDiagEquiv_iff_exists_diagonal.mpr
    ⟨fun i ↦ (-1 : F) ^ (i : ℕ), fun _ ↦ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), by
      rw [bondPartner_def, altSignDiag_def, mul_neg, neg_mul]⟩

/-- If $A$ is irreducible tridiagonal, then $A^\vee$ is irreducible tridiagonal. -/
theorem isIrredTridiagonal_bondPartner (hA : A.IsIrredTridiagonal) :
    (bondPartner A).IsIrredTridiagonal := by
  have hneg : (-A).IsIrredTridiagonal :=
    isIrredTridiagonal_iff.mpr ⟨isTridiagonal_iff.mpr fun i j hij ↦ by
        rw [Matrix.neg_apply, isTridiagonal_iff.mp hA.1 i j hij, neg_zero],
      fun i j hij ↦ by rw [Matrix.neg_apply]; exact neg_ne_zero.mpr (hA.superdiag_ne_zero hij),
      fun i j hij ↦ by rw [Matrix.neg_apply]; exact neg_ne_zero.mpr (hA.subdiag_ne_zero hij)⟩
  exact (isDiagEquiv_neg_bondPartner A).isIrredTridiagonal_iff.mp hneg

/-- Irreducible tridiagonal matrices $A, B \in \mathrm{Mat}_{d+1}(F)$ are *bonded* when
$B = A^\vee$. -/
def IsBonded (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) : Prop :=
  A.IsIrredTridiagonal ∧ B.IsIrredTridiagonal ∧ B = bondPartner A

/-- Definitional expansion of `IsBonded`. -/
theorem isBonded_def (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    IsBonded A B ↔ A.IsIrredTridiagonal ∧ B.IsIrredTridiagonal ∧ B = bondPartner A := Iff.rfl

/-- Left irreducible-tridiagonality projection from `IsBonded A B`. -/
theorem IsBonded.isIrredTridiagonal_left (h : IsBonded A B) : A.IsIrredTridiagonal := h.1

/-- Right irreducible-tridiagonality projection from `IsBonded A B`. -/
theorem IsBonded.isIrredTridiagonal_right (h : IsBonded A B) : B.IsIrredTridiagonal := h.2.1

/-- Bond-partner equality from `IsBonded A B`. -/
theorem IsBonded.eq_bondPartner (h : IsBonded A B) : B = bondPartner A := h.2.2

/-- For an irreducible tridiagonal matrix $A$, `IsBonded A B` holds if and only if
$B = A^\vee$. -/
@[grind =]
theorem isBonded_iff_eq_bondPartner (hA : A.IsIrredTridiagonal) :
    IsBonded A B ↔ B = bondPartner A :=
  ⟨fun h ↦ h.2.2, fun hB ↦ ⟨hA, hB ▸ isIrredTridiagonal_bondPartner hA, hB⟩⟩

/-- For irreducible tridiagonal matrices $A$ and $B$, `IsBonded A B` holds if and only if
$B = A^\vee$. -/
theorem isBonded_iff_of_isIrredTridiagonal (hA : A.IsIrredTridiagonal)
    (hB : B.IsIrredTridiagonal) : IsBonded A B ↔ B = bondPartner A :=
  ⟨fun h ↦ h.2.2, fun hEq ↦ ⟨hA, hB, hEq⟩⟩

/-- Every irreducible tridiagonal matrix $A$ is bonded to `bondPartner A`. -/
theorem isBonded_bondPartner (hA : A.IsIrredTridiagonal) : IsBonded A (bondPartner A) :=
  ⟨hA, isIrredTridiagonal_bondPartner hA, rfl⟩

/-- Symmetry of `IsBonded`. -/
@[symm]
theorem IsBonded.symm (h : IsBonded A B) : IsBonded B A :=
  ⟨h.2.1, h.1, by rw [h.2.2, bondPartner_bondPartner]⟩

/-- `A` is bonded to `B` if and only if `B` is bonded to `A`. -/
theorem isBonded_comm : IsBonded A B ↔ IsBonded B A := ⟨IsBonded.symm, IsBonded.symm⟩

/-- Every irreducible tridiagonal matrix $A \in \mathrm{Mat}_{d+1}(F)$ has a unique irreducible
tridiagonal matrix bonded to it. -/
theorem existsUnique_isIrredTridiagonal_and_isBonded (hA : A.IsIrredTridiagonal) :
    ∃! B : Matrix (Fin (d + 1)) (Fin (d + 1)) F, B.IsIrredTridiagonal ∧ IsBonded A B :=
  ⟨bondPartner A, ⟨isIrredTridiagonal_bondPartner hA, isBonded_bondPartner hA⟩,
    fun _ ⟨_, hB⟩ ↦ hB.eq_bondPartner⟩

/-- Uniqueness form of `existsUnique_isIrredTridiagonal_and_isBonded` without repeating
irreducible tridiagonality of $B$. -/
theorem existsUnique_isBonded (hA : A.IsIrredTridiagonal) :
    ∃! B : Matrix (Fin (d + 1)) (Fin (d + 1)) F, IsBonded A B :=
  ⟨bondPartner A, isBonded_bondPartner hA, fun _ hB ↦ hB.eq_bondPartner⟩

/-- Entrywise characterization of the bond relation on irreducible tridiagonal matrices $A, B$. -/
theorem isBonded_iff_entries (hA : A.IsIrredTridiagonal) (hB : B.IsIrredTridiagonal) :
    IsBonded A B ↔
      (∀ i : Fin d, A i.succ i.castSucc = B i.succ i.castSucc) ∧
        (∀ i : Fin d, A i.castSucc i.succ = B i.castSucc i.succ) ∧
        (∀ i : Fin (d + 1), A i i = -B i i) := by
  rw [isBonded_iff_of_isIrredTridiagonal hA hB]
  refine ⟨?_, fun ⟨hsub, hsup, hdiag⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun i ↦ (bondPartner_subdiag A i).symm, fun i ↦ (bondPartner_superdiag A i).symm,
      fun _ ↦ by simp⟩
  · exact isTridiagonal_eq_of_entries hB.isTridiagonal (isIrredTridiagonal_bondPartner hA).1
      (fun i ↦ by rw [bondPartner_diag]; linear_combination hdiag i)
      (fun k ↦ by rw [bondPartner_subdiag, hsub k])
      (fun k ↦ by rw [bondPartner_superdiag, hsup k])

/-- Bonded irreducible tridiagonal matrices are simultaneously normalized or unnormalized. -/
theorem IsBonded.isNormalizedIrredTridiagonal_iff (h : IsBonded A B) :
    IsNormalizedIrredTridiagonal A ↔ IsNormalizedIrredTridiagonal B := by
  rcases (isBonded_iff_entries h.1 h.2.1).mp h with ⟨hsub, _, _⟩
  exact ⟨fun ⟨_, hN⟩ ↦ ⟨h.2.1, fun i ↦ hsub i ▸ hN i⟩,
    fun ⟨_, hN⟩ ↦ ⟨h.1, fun i ↦ (hsub i).symm ▸ hN i⟩⟩

/-- Diagonal-difference characterization of the bond relation on irreducible tridiagonal matrices:
$A$ and $B$ are bonded if and only if $A - B$ is diagonal with $(i, i)$-entry $2 A_{i, i}$. -/
theorem isBonded_iff_sub_isDiag_and_diag_eq (hA : A.IsIrredTridiagonal)
    (hB : B.IsIrredTridiagonal) :
    IsBonded A B ↔ (A - B).IsDiag ∧ ∀ i : Fin (d + 1), (A - B) i i = 2 * A i i := by
  rw [isBonded_iff_entries hA hB,
    isDiag_iff_of_isTridiagonal (isTridiagonal_sub hA.isTridiagonal hB.isTridiagonal)]
  refine ⟨fun ⟨hsub, hsup, hdiag⟩ ↦ ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, fun i ↦ ?_⟩,
    fun ⟨⟨hsub, hsup⟩, hdiag⟩ ↦ ⟨fun k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [Matrix.sub_apply, hsub k, sub_self]
  · rw [Matrix.sub_apply, hsup k, sub_self]
  · rw [Matrix.sub_apply]; linear_combination -hdiag i
  · exact sub_eq_zero.mp (by simpa only [Matrix.sub_apply] using hsub k)
  · exact sub_eq_zero.mp (by simpa only [Matrix.sub_apply] using hsup k)
  · have hi := hdiag i; rw [Matrix.sub_apply] at hi; linear_combination -hi

/-- Three-way characterization of the bond relation for irreducible tridiagonal matrices $A, B$:
(1) $A$ and $B$ are bonded; (2) $A - B$ is diagonal with $(i, i)$-entry $2 A_{i, i}$; (3) $B - A$
is diagonal with $(i, i)$-entry $2 B_{i, i}$. -/
theorem isBonded_tfae (hA : A.IsIrredTridiagonal) (hB : B.IsIrredTridiagonal) :
    List.TFAE [IsBonded A B, (A - B).IsDiag ∧ ∀ i : Fin (d + 1), (A - B) i i = 2 * A i i,
      (B - A).IsDiag ∧ ∀ i : Fin (d + 1), (B - A) i i = 2 * B i i] := by
  tfae_have 1 ↔ 2 := isBonded_iff_sub_isDiag_and_diag_eq hA hB
  tfae_have 1 ↔ 3 := isBonded_comm.trans (isBonded_iff_sub_isDiag_and_diag_eq hB hA)
  tfae_finish

/-- Subtracting a diagonal matrix $K$ from an irreducible tridiagonal matrix $A$ preserves
irreducible tridiagonality. -/
theorem isIrredTridiagonal_sub_of_isDiag (hA : A.IsIrredTridiagonal) (hK : K.IsDiag) :
    (A - K).IsIrredTridiagonal :=
  isIrredTridiagonal_iff.mpr ⟨isTridiagonal_iff.mpr fun i j hij ↦ by
      rw [Matrix.sub_apply, isTridiagonal_iff.mp hA.1 i j hij,
        hK (fun h ↦ by subst h; omega), sub_zero],
    fun i j hij ↦ by
      rw [Matrix.sub_apply, hK (fun h ↦ by subst h; omega), sub_zero]
      exact hA.superdiag_ne_zero hij,
    fun i j hij ↦ by
      rw [Matrix.sub_apply, hK (fun h ↦ by subst h; omega), sub_zero]
      exact hA.subdiag_ne_zero hij⟩

/-- For an irreducible tridiagonal matrix $A$ and a diagonal matrix $K$, $A$ and $A - K$ are bonded
if and only if $K_{i, i} = 2 A_{i, i}$ for all $0 \le i \le d$. -/
theorem isBonded_sub_iff_diag_eq (hA : A.IsIrredTridiagonal) (hK : K.IsDiag) :
    IsBonded A (A - K) ↔ ∀ i : Fin (d + 1), K i i = 2 * A i i := by
  rw [isBonded_iff_sub_isDiag_and_diag_eq hA (isIrredTridiagonal_sub_of_isDiag hA hK),
    sub_sub_cancel]
  exact and_iff_right hK

/-- Over a field of characteristic $2$ (`[CharP F 2]`), every irreducible tridiagonal matrix is
bonded to itself. -/
theorem isBonded_self_of_charTwo [CharP F 2] (hA : A.IsIrredTridiagonal) :
    IsBonded A A := ⟨hA, hA, (bondPartner_of_charTwo A).symm⟩

/-- Over a field with `ringChar F = 2`, every irreducible tridiagonal matrix is bonded to
itself. -/
theorem isBonded_self_of_ringChar_eq_two (hA : A.IsIrredTridiagonal) (hc : ringChar F = 2) :
    IsBonded A A := by
  have : CharP F 2 := hc ▸ ringChar.charP F
  exact isBonded_self_of_charTwo hA

/-- When $(2 : F) \neq 0$, an irreducible tridiagonal matrix $A$ is bonded to itself if and only if
every diagonal entry $A_{i, i}$ vanishes. -/
theorem isBonded_self_iff_diag_eq_zero (hA : A.IsIrredTridiagonal) (h2 : (2 : F) ≠ 0) :
    IsBonded A A ↔ ∀ i : Fin (d + 1), A i i = 0 := by
  have h0 := isBonded_sub_iff_diag_eq hA (isDiag_zero : (0 : Matrix _ _ F).IsDiag)
  rw [sub_zero] at h0; rw [h0]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.zero_apply, eq_comm, mul_eq_zero]; exact or_iff_right h2

/-- When `ringChar F ≠ 2`, an irreducible tridiagonal matrix $A$ is bonded to itself if and only if
every diagonal entry $A_{i, i}$ vanishes. -/
theorem isBonded_self_iff_diag_eq_zero_of_ringChar_ne_two (hA : A.IsIrredTridiagonal)
    (hc : ringChar F ≠ 2) : IsBonded A A ↔ ∀ i : Fin (d + 1), A i i = 0 := by
  refine isBonded_self_iff_diag_eq_zero hA fun h20 ↦ ?_
  have hdiv : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa [Nat.cast_ofNat] using h20)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
  · exact hc ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hp.ne_one)
  · rw [hzero] at hdiv; exact absurd (zero_dvd_iff.mp hdiv) (by decide)

end BondRelation

section ZeroDiameter

/-- When $\dim_F V = 1$ ($d = 0$), every ordered pair of endomorphisms in $\mathrm{End}_F(V)$ forms
a Leonard pair on $V$. -/
theorem formsLeonardPair_of_finrank_eq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hdim : Module.finrank F V = 1) (A Astar : Module.End F V) :
    FormsLeonardPair A Astar := by
  rcases (finrank_eq_one_iff (Fin 1)).mp hdim with ⟨b⟩
  exact (formsLeonardPair_def A Astar).mpr
    ⟨0, ⟨b, isIrredTridiagonal_fin_one _, fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩,
      ⟨b, isIrredTridiagonal_fin_one _, fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩⟩

end ZeroDiameter

end Papers.arxiv_2112_13326
