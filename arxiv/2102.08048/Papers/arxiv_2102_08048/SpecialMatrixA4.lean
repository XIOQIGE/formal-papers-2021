module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KaykobadDecomposition
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2102_08048.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special $12 \times 12$ CP Matrix $A_4$ and Its Exact CP-Rank $37$

This module formalizes Section 6.3 and Appendix C's $12 \times 12$ completely positive benchmark
matrix $A_4$ from Zhenyue Zhang and Bingjie Li, *Exterior Point Method for Completely Positive
Factorization* (`arXiv:2102.08048v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- the $12 \times 12$ block matrix $A_4$ (`specialMatrixA4` on `Fin 3 × Fin 4` and
  `specialMatrixA4Fin12` on `Fin 12`), with $\mathrm{rank}(A_4) = 10$;
- Appendix C's explicit $37$-column nonnegative factor $B = [B_1, B_2, B_3, B_4]$
  (`specialFactorB4` and `specialFactorB4Fin12`), proving `IsCPFFactor` and the upper bound
  $r_{\mathrm{cp}}(A_4) \le 37$;
- an elementary block-support lower bound proving $37 \le r_{\mathrm{cp}}(A_4)$, hence exact
  $r_{\mathrm{cp}}(A_4) = 37$, `IsStrictCPF`, $n^2 / 4 = 36 < r_{\mathrm{cp}}(A_4)$, and
  $\mathrm{rank}(A_4) < r_{\mathrm{cp}}(A_4)$.

## Main declarations

- `Papers.«arxiv-2102.08048».specialBlockG`, `specialBlockH`, `specialMatrixA4`,
  `specialMatrixA4Fin12`: the $12 \times 12$ block matrix $A_4$.
- `Papers.«arxiv-2102.08048».specialPermP2`, `specialPermP3`, `specialBlockB14`,
  `specialBlockB24`, `specialBlockB34`, `specialBlockBi4`, `specialFactorB4First7`,
  `specialFactorB4`, `specialFactorB4Fin12`: Appendix C's explicit $37$-column strict CPF.
- `Papers.«arxiv-2102.08048».rank_specialMatrixA4`, `completelyPositiveRank_specialMatrixA4`,
  `isStrictCPF_specialMatrixA4`, `rank_lt_completelyPositiveRank_specialMatrixA4`,
  `sq_div_four_lt_completelyPositiveRank_specialMatrixA4` (and `Fin 12` counterparts): proof that
  $(\mathrm{rank}(A_4), r_{\mathrm{cp}}(A_4)) = (10, 37)$, `IsStrictCPF`, and $12^2 / 4 < 37$.

## Source correspondence

- Source file: `EPM_CPF.tex` (`arXiv:2102.08048v1`)
- Section 6.3 (`lines 1435–1463, 1471`): `specialMatrixA4`, `specialMatrixA4Fin12`,
  `rank_specialMatrixA4`, `completelyPositiveRank_specialMatrixA4`,
  `sq_div_four_lt_completelyPositiveRank_specialMatrixA4`.
- Appendix C (`lines 1647–1666`): `specialPermP2`, `specialPermP3`, `specialBlockB14`,
  `specialBlockB24`, `specialBlockB34`, `specialFactorB4`, `isCPFFactor_specialMatrixA4`,
  `isStrictCPF_specialMatrixA4`.
-/

public section

namespace Papers.arxiv_2102_08048

open Matrix
open scoped Matrix

/-! ### Section 6.3 & Appendix C: Matrix $A_4$ and Its Explicit $37$-Column Strict CPF -/

section MatrixA4

/-- Diagonal $4 \times 4$ block `G = diag(91, 42, 42, 42)` of `A_4`. -/
def specialBlockG : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![91, 42, 42, 42]

theorem specialBlockG_def : specialBlockG = Matrix.diagonal ![91, 42, 42, 42] := by rfl

/-- Off-diagonal $4 \times 4$ block `H` of `A_4`. -/
def specialBlockH : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![19, 24, 24, 24], ![24, 6, 6, 6], ![24, 6, 6, 6], ![24, 6, 6, 6]]

theorem specialBlockH_def :
    specialBlockH =
      Matrix.of ![![19, 24, 24, 24], ![24, 6, 6, 6], ![24, 6, 6, 6], ![24, 6, 6, 6]] := by rfl

/-- The $12 \times 12$ block matrix `A_4` indexed by `Fin 3 × Fin 4`, with diagonal blocks `G` and
off-diagonal blocks `H`. -/
def specialMatrixA4 : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then specialBlockG p.2 q.2 else specialBlockH p.2 q.2

theorem specialMatrixA4_def :
    specialMatrixA4 =
      Matrix.of fun p q ↦ if p.1 = q.1 then specialBlockG p.2 q.2 else specialBlockH p.2 q.2 := by
  rfl

@[simp, grind =]
theorem specialMatrixA4_apply (p q : Fin 3 × Fin 4) :
    specialMatrixA4 p q =
      if p.1 = q.1 then specialBlockG p.2 q.2 else specialBlockH p.2 q.2 := by rfl

/-- `Fin 12`-indexed presentation of `specialMatrixA4` via `finProdFinEquiv`. -/
def specialMatrixA4Fin12 : Matrix (Fin 12) (Fin 12) ℝ :=
  specialMatrixA4.submatrix (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).symm
    (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).symm

theorem specialMatrixA4Fin12_def :
    specialMatrixA4Fin12 =
      specialMatrixA4.submatrix (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).symm
        (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).symm := by rfl

theorem rank_specialMatrixA4 : specialMatrixA4.rank = 10 := by
  let k₁ : Fin 3 × Fin 4 → ℝ := fun p ↦ ![1, 0, -1] p.1
  let k₂ : Fin 3 × Fin 4 → ℝ := fun p ↦ ![0, 1, -1] p.1
  have hli : LinearIndependent ℝ ![k₁, k₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun hc (0, 0); have h1 := congr_fun hc (1, 0)
    simp [Fin.sum_univ_two, k₁, k₂] at h0 h1
    intro i; fin_cases i <;> simp [h0, h1]
  have hker :
      LinearMap.ker specialMatrixA4.mulVecLin = Submodule.span ℝ (Set.range ![k₁, k₂]) := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · intro hw
      have expand (b : Fin 3) (r : Fin 4) :
          ∑ b' : Fin 3, ∑ s : Fin 4,
            (if b = b' then specialBlockG r s else specialBlockH r s) * w (b', s) = 0 := by
        simpa [mulVec, dotProduct, Fintype.sum_prod_type, specialMatrixA4_apply] using
          congr_fun hw (b, r)
      have e00 := expand 0 0; have e01 := expand 0 1; have e02 := expand 0 2
      have e03 := expand 0 3; have e10 := expand 1 0; have e11 := expand 1 1
      have e12 := expand 1 2; have e13 := expand 1 3; have e20 := expand 2 0
      have e21 := expand 2 1; have e22 := expand 2 2; have e23 := expand 2 3
      simp [Fin.sum_univ_three, Fin.sum_univ_four, specialBlockG_def, specialBlockH_def]
        at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23
      refine ⟨![w (0, 0), w (1, 0)], ?_⟩
      ext ⟨b, r⟩; fin_cases b <;> fin_cases r <;> simp [Fin.sum_univ_two, k₁, k₂] <;> linarith
    · rintro ⟨c, rfl⟩
      ext ⟨b, r⟩
      fin_cases b <;> fin_cases r <;>
        simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four,
          Fin.sum_univ_two, specialBlockG_def, specialBlockH_def, k₁, k₂] <;> ring
  have hnull : Module.finrank ℝ (LinearMap.ker specialMatrixA4.mulVecLin) = 2 := by
    rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker specialMatrixA4.mulVecLin
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hnull] at hrn
  change Module.finrank ℝ (LinearMap.range specialMatrixA4.mulVecLin) = 10; omega

private def a4Triple : Fin 30 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3),
    (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 1), (0, 3, 2),
    (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 3, 0),
    (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 2, 0), (2, 3, 0),
    (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 2, 0)]

private def permP2Fun : Fin 30 → Fin 30 :=
  ![0, 1, 12, 13, 14, 15, 19, 20, 21, 22, 26, 27, 2, 3, 4, 5, 16, 23, 28,
    6, 7, 8, 9, 17, 24, 29, 10, 11, 18, 25]

private def permP3Fun : Fin 30 → Fin 30 :=
  ![12, 19, 2, 16, 23, 28, 6, 17, 24, 29, 18, 25, 0, 13, 20, 26, 3, 7, 10,
    1, 14, 21, 27, 4, 8, 11, 15, 22, 5, 9]

private theorem permP2Fun_involutive : Function.Involutive permP2Fun :=
  fun k ↦ by fin_cases k <;> rfl

private theorem permP3Fun_involutive : Function.Involutive permP3Fun :=
  fun k ↦ by fin_cases k <;> rfl

/-- Permutation `P_2 : Equiv.Perm (Fin 30)` in Appendix C (`B_{24} = B_{14} P_2ᵀ`). -/
def specialPermP2 : Equiv.Perm (Fin 30) where
  toFun := permP2Fun
  invFun := permP2Fun
  left_inv := permP2Fun_involutive
  right_inv := permP2Fun_involutive

/-- Permutation `P_3 : Equiv.Perm (Fin 30)` in Appendix C (`B_{34} = B_{14} P_3ᵀ`). -/
def specialPermP3 : Equiv.Perm (Fin 30) where
  toFun := permP3Fun
  invFun := permP3Fun
  left_inv := permP3Fun_involutive
  right_inv := permP3Fun_involutive

private def specialBlockB14Nat : Matrix (Fin 4) (Fin 30) ℕ :=
  Matrix.of fun r k ↦ if (a4Triple k).1 = r then 1 else 0

private def specialBlockB24Nat : Matrix (Fin 4) (Fin 30) ℕ :=
  Matrix.of fun r k ↦ if (a4Triple (specialPermP2 k)).1 = r then 1 else 0

private def specialBlockB34Nat : Matrix (Fin 4) (Fin 30) ℕ :=
  Matrix.of fun r k ↦ if (a4Triple (specialPermP3 k)).1 = r then 1 else 0

/-- Appendix C block `B_{14} = [e_1 1_{12}ᵀ, e_2 1_7ᵀ, e_3 1_7ᵀ, e_4 1_4ᵀ]`. -/
def specialBlockB14 : Matrix (Fin 4) (Fin 30) ℝ :=
  Matrix.of fun r k ↦
    if k.val < 12 then (if r = 0 then 1 else 0)
    else if k.val < 19 then (if r = 1 then 1 else 0)
    else if k.val < 26 then (if r = 2 then 1 else 0)
    else (if r = 3 then 1 else 0)

theorem specialBlockB14_def :
    specialBlockB14 =
      Matrix.of fun r k ↦
        if k.val < 12 then (if r = 0 then 1 else 0)
        else if k.val < 19 then (if r = 1 then 1 else 0)
        else if k.val < 26 then (if r = 2 then 1 else 0)
        else (if r = 3 then 1 else 0) := by rfl

/-- Appendix C block `B_{24} = B_{14} * (P_2.permMatrix ℝ)ᵀ`. -/
def specialBlockB24 : Matrix (Fin 4) (Fin 30) ℝ :=
  specialBlockB14 * (specialPermP2.permMatrix ℝ)ᵀ

theorem specialBlockB24_def :
    specialBlockB24 = specialBlockB14 * (specialPermP2.permMatrix ℝ)ᵀ := by rfl

/-- Appendix C block `B_{34} = B_{14} * (P_3.permMatrix ℝ)ᵀ`. -/
def specialBlockB34 : Matrix (Fin 4) (Fin 30) ℝ :=
  specialBlockB14 * (specialPermP3.permMatrix ℝ)ᵀ

theorem specialBlockB34_def :
    specialBlockB34 = specialBlockB14 * (specialPermP3.permMatrix ℝ)ᵀ := by rfl

private theorem specialBlockB14_eq_map_nat :
    specialBlockB14 = specialBlockB14Nat.map (Nat.cast : ℕ → ℝ) := by
  let b14BlockNat : Matrix (Fin 4) (Fin 30) ℕ :=
    Matrix.of fun r k ↦
      if k.val < 12 then (if r = 0 then 1 else 0)
      else if k.val < 19 then (if r = 1 then 1 else 0)
      else if k.val < 26 then (if r = 2 then 1 else 0)
      else (if r = 3 then 1 else 0)
  have hnat : b14BlockNat = specialBlockB14Nat := by ext r k; fin_cases r <;> fin_cases k <;> rfl
  rw [← hnat]; ext r k; dsimp [specialBlockB14, b14BlockNat]; split_ifs <;> norm_num

private theorem mul_transpose_permMatrix_apply (M : Matrix (Fin 4) (Fin 30) ℝ)
    (σ : Equiv.Perm (Fin 30)) (r : Fin 4) (k : Fin 30) :
    (M * (σ.permMatrix ℝ)ᵀ) r k = M r (σ k) := by
  have h := congr_fun (congr_fun (PEquiv.toMatrix_toPEquiv_mul σ Mᵀ) k) r
  have htr : (M * (σ.permMatrix ℝ)ᵀ) r k = (σ.permMatrix ℝ * Mᵀ) k r := by
    rw [← transpose_apply (M * (σ.permMatrix ℝ)ᵀ) k r, transpose_mul, transpose_transpose]
  rw [htr, h]; rfl

private theorem specialBlockB24_eq_map_nat :
    specialBlockB24 = specialBlockB24Nat.map (Nat.cast : ℕ → ℝ) := by
  ext r k; rw [specialBlockB24_def, mul_transpose_permMatrix_apply, specialBlockB14_eq_map_nat]
  simp [specialBlockB14Nat, specialBlockB24Nat]

private theorem specialBlockB34_eq_map_nat :
    specialBlockB34 = specialBlockB34Nat.map (Nat.cast : ℕ → ℝ) := by
  ext r k; rw [specialBlockB34_def, mul_transpose_permMatrix_apply, specialBlockB14_eq_map_nat]
  simp [specialBlockB14Nat, specialBlockB34Nat]

private def specialBlockBi4Nat : Fin 3 → Matrix (Fin 4) (Fin 30) ℕ :=
  ![specialBlockB14Nat, specialBlockB24Nat, specialBlockB34Nat]

private def a4OffDiagBlockNat : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![![2, 4, 4, 2], ![4, 1, 1, 1], ![4, 1, 1, 1], ![2, 1, 1, 0]]

private def a4DiagBlockNat : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.diagonal ![12, 7, 7, 4]

private theorem nat_block_gram_diag (i : Fin 3) :
    specialBlockBi4Nat i * (specialBlockBi4Nat i)ᵀ = a4DiagBlockNat := by
  ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;> rfl

private theorem nat_block_gram_off {i j : Fin 3} (hij : i ≠ j) :
    specialBlockBi4Nat i * (specialBlockBi4Nat j)ᵀ = a4OffDiagBlockNat := by
  ext r s; fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals fin_cases r <;> fin_cases s <;> rfl

/-- Indexed family `i ↦ B_{i4}` (`i : Fin 3`) of the three $4 \times 30$ blocks in Appendix C. -/
def specialBlockBi4 : Fin 3 → Matrix (Fin 4) (Fin 30) ℝ :=
  ![specialBlockB14, specialBlockB24, specialBlockB34]

private theorem specialBlockBi4_eq_map_nat (i : Fin 3) :
    specialBlockBi4 i = (specialBlockBi4Nat i).map (Nat.cast : ℕ → ℝ) := by
  fin_cases i
  · exact specialBlockB14_eq_map_nat
  · exact specialBlockB24_eq_map_nat
  · exact specialBlockB34_eq_map_nat

theorem specialBlockBi4_mul_self_transpose (i : Fin 3) :
    specialBlockBi4 i * (specialBlockBi4 i)ᵀ = Matrix.diagonal ![12, 7, 7, 4] := by
  rw [specialBlockBi4_eq_map_nat i]
  have hmap := congr_arg (Matrix.map · (Nat.castRingHom ℝ)) (nat_block_gram_diag i)
  rw [Matrix.map_mul] at hmap; ext r s
  have hrs := congr_fun (congr_fun hmap r) s
  fin_cases r <;> fin_cases s <;>
    simpa [Matrix.mul_apply, a4DiagBlockNat, diagonal_apply] using hrs

theorem specialBlockBi4_mul_other_transpose {i j : Fin 3} (hij : i ≠ j) :
    specialBlockBi4 i * (specialBlockBi4 j)ᵀ =
      Matrix.of ![![2, 4, 4, 2], ![4, 1, 1, 1], ![4, 1, 1, 1], ![2, 1, 1, 0]] := by
  rw [specialBlockBi4_eq_map_nat i, specialBlockBi4_eq_map_nat j]
  have hmap := congr_arg (Matrix.map · (Nat.castRingHom ℝ)) (nat_block_gram_off hij)
  rw [Matrix.map_mul] at hmap; ext r s
  have hrs := congr_fun (congr_fun hmap r) s
  fin_cases r <;> fin_cases s <;> simpa [Matrix.mul_apply, a4OffDiagBlockNat] using hrs

/-- First $7$ columns `[B_1, B_2, B_3]` of Appendix C's factor `B` (`1 + 3 + 3 = 7` columns). -/
noncomputable def specialFactorB4First7 : Matrix (Fin 3 × Fin 4) (Fin 7) ℝ :=
  Matrix.of fun p c ↦
    match c.val with
    | 0 => if p.2 = 3 then 1 else 0
    | 1 => Real.sqrt 5 * (if p.1 = 1 then (if p.2 = 0 then 1 else 0)
        else (if p.2 = 3 then 1 else 0))
    | 2 => Real.sqrt 5 * (if p.1 = 0 then (if p.2 = 0 then 1 else 0)
        else (if p.2 = 3 then 1 else 0))
    | 3 => Real.sqrt 5 * (if p.1 = 2 then (if p.2 = 0 then 1 else 0)
        else (if p.2 = 3 then 1 else 0))
    | 4 => Real.sqrt 7 * (if p.1 = 1 then (if p.2 = 3 then 1 else 0)
        else (if p.2 = 0 then 1 else 0))
    | 5 => Real.sqrt 7 * (if p.1 = 0 then (if p.2 = 3 then 1 else 0)
        else (if p.2 = 0 then 1 else 0))
    | _ => Real.sqrt 7 * (if p.1 = 2 then (if p.2 = 3 then 1 else 0)
        else (if p.2 = 0 then 1 else 0))

/-- Appendix C's explicit $37$-column nonnegative factor `B = [B_1, B_2, B_3, B_4]`
(`7 + 30 = 37` columns via `finSumFinEquiv`) satisfying `A_4 = B * Bᵀ`. -/
noncomputable def specialFactorB4 : Matrix (Fin 3 × Fin 4) (Fin 37) ℝ :=
  Matrix.of fun p c ↦
    Sum.elim (specialFactorB4First7 p) (fun k ↦ Real.sqrt 6 * specialBlockBi4 p.1 p.2 k)
      ((finSumFinEquiv : Fin 7 ⊕ Fin 30 ≃ Fin 37).symm c)

theorem specialFactorB4_def :
    specialFactorB4 =
      Matrix.of fun p c ↦
        Sum.elim (specialFactorB4First7 p) (fun k ↦ Real.sqrt 6 * specialBlockBi4 p.1 p.2 k)
          ((finSumFinEquiv : Fin 7 ⊕ Fin 30 ≃ Fin 37).symm c) := by rfl

/-- `Fin 12`-indexed presentation of Appendix C's $37$-column factor `specialFactorB4`. -/
noncomputable def specialFactorB4Fin12 : Matrix (Fin 12) (Fin 37) ℝ :=
  specialFactorB4.submatrix (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).symm id

theorem specialFactorB4Fin12_def :
    specialFactorB4Fin12 =
      specialFactorB4.submatrix (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).symm id := by rfl

private def b123Weight : Fin 7 → ℕ := ![1, 5, 5, 5, 7, 7, 7]

private def b123Pat (p : Fin 3 × Fin 4) (c : Fin 7) : ℕ :=
  match c.val with
  | 0 => if p.2 = 3 then 1 else 0
  | 1 => if p.1 = 1 then (if p.2 = 0 then 1 else 0) else (if p.2 = 3 then 1 else 0)
  | 2 => if p.1 = 0 then (if p.2 = 0 then 1 else 0) else (if p.2 = 3 then 1 else 0)
  | 3 => if p.1 = 2 then (if p.2 = 0 then 1 else 0) else (if p.2 = 3 then 1 else 0)
  | 4 => if p.1 = 1 then (if p.2 = 3 then 1 else 0) else (if p.2 = 0 then 1 else 0)
  | 5 => if p.1 = 0 then (if p.2 = 3 then 1 else 0) else (if p.2 = 0 then 1 else 0)
  | _ => if p.1 = 2 then (if p.2 = 3 then 1 else 0) else (if p.2 = 0 then 1 else 0)

private theorem specialFactorB4First7_eq (p : Fin 3 × Fin 4) (c : Fin 7) :
    specialFactorB4First7 p c = Real.sqrt (b123Weight c) * (b123Pat p c : ℝ) := by
  fin_cases c <;> dsimp [specialFactorB4First7, b123Weight, b123Pat] <;> split_ifs <;> simp

private theorem isEntrywiseNonneg_specialBlockBi4 (b : Fin 3) :
    (specialBlockBi4 b).IsEntrywiseNonneg := by
  intro r k; rw [specialBlockBi4_eq_map_nat b]; simp

theorem isCPFFactor_specialMatrixA4 : IsCPFFactor specialMatrixA4 specialFactorB4 := by
  rw [isCPFFactor_iff]
  have hs6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  constructor
  · intro p c
    rw [specialFactorB4_def, of_apply]
    rcases (finSumFinEquiv : Fin 7 ⊕ Fin 30 ≃ Fin 37).symm c with c7 | k
    · dsimp only [Sum.elim_inl]; rw [specialFactorB4First7_eq]
      exact mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    · exact mul_nonneg (Real.sqrt_nonneg 6) (isEntrywiseNonneg_specialBlockBi4 p.1 p.2 k)
  · ext ⟨b₁, r⟩ ⟨b₂, s⟩
    rw [Matrix.mul_apply]
    let e : Fin 7 ⊕ Fin 30 ≃ Fin 37 := finSumFinEquiv
    have hsplit :
        (∑ c : Fin 37, specialFactorB4 (b₁, r) c * (specialFactorB4ᵀ) c (b₂, s)) =
          (∑ c : Fin 7, specialFactorB4First7 (b₁, r) c * specialFactorB4First7 (b₂, s) c) +
            6 * ((specialBlockBi4 b₁ * (specialBlockBi4 b₂)ᵀ) r s) := by
      rw [← e.sum_comp, Fintype.sum_sum_type]; congr 1
      calc
        ∑ k : Fin 30, specialFactorB4 (b₁, r) (e (Sum.inr k)) *
            (specialFactorB4ᵀ) (e (Sum.inr k)) (b₂, s)
          = ∑ k : Fin 30, 6 * (specialBlockBi4 b₁ r k * specialBlockBi4 b₂ s k) :=
              Finset.sum_congr rfl fun k _ ↦ by
                simp only [e, transpose_apply, specialFactorB4_def, of_apply,
                  Equiv.symm_apply_apply, Sum.elim_inr]
                linear_combination specialBlockBi4 b₁ r k * specialBlockBi4 b₂ s k * hs6
        _ = 6 * ((specialBlockBi4 b₁ * (specialBlockBi4 b₂)ᵀ) r s) := by
              rw [← Finset.mul_sum, Matrix.mul_apply]; rfl
    have hfirst7 :
        (∑ c : Fin 7, specialFactorB4First7 (b₁, r) c * specialFactorB4First7 (b₂, s) c) =
          ((∑ c : Fin 7, b123Weight c * b123Pat (b₁, r) c * b123Pat (b₂, s) c : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [specialFactorB4First7_eq, specialFactorB4First7_eq]
      have hsq : Real.sqrt (b123Weight c) * Real.sqrt (b123Weight c) = (b123Weight c : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      linear_combination (b123Pat (b₁, r) c : ℝ) * (b123Pat (b₂, s) c : ℝ) * hsq
    rw [hsplit, hfirst7]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [specialMatrixA4_apply, ↓reduceIte, specialBlockBi4_mul_self_transpose]
      have h6 : 6 * (Matrix.diagonal ![12, 7, 7, 4] : Matrix (Fin 4) (Fin 4) ℝ) r s =
          ((6 * a4DiagBlockNat r s : ℕ) : ℝ) := by
        fin_cases r <;> fin_cases s <;> simp [a4DiagBlockNat] <;> norm_num
      have hG : specialBlockG r s =
          ((Matrix.diagonal ![91, 42, 42, 42] : Matrix (Fin 4) (Fin 4) ℕ) r s : ℝ) := by
        fin_cases r <;> fin_cases s <;> simp [specialBlockG_def]
      rw [h6, hG, ← Nat.cast_add]
      exact congr_arg (Nat.cast : ℕ → ℝ) (by fin_cases b₁ <;> fin_cases r <;> fin_cases s <;> rfl)
    · simp only [specialMatrixA4_apply, hb, ↓reduceIte, specialBlockBi4_mul_other_transpose hb]
      have h6 : 6 * (Matrix.of ![![2, 4, 4, 2], ![4, 1, 1, 1], ![4, 1, 1, 1], ![2, 1, 1, 0]] :
            Matrix (Fin 4) (Fin 4) ℝ) r s = ((6 * a4OffDiagBlockNat r s : ℕ) : ℝ) := by
        fin_cases r <;> fin_cases s <;> simp [a4OffDiagBlockNat] <;> norm_num
      have hH : specialBlockH r s =
          ((Matrix.of ![![19, 24, 24, 24], ![24, 6, 6, 6], ![24, 6, 6, 6], ![24, 6, 6, 6]] :
            Matrix (Fin 4) (Fin 4) ℕ) r s : ℝ) := by
        fin_cases r <;> fin_cases s <;> simp [specialBlockH_def]
      rw [h6, hH, ← Nat.cast_add]
      refine congr_arg (Nat.cast : ℕ → ℝ) ?_
      fin_cases b₁ <;> fin_cases b₂ <;> try exact absurd rfl hb
      all_goals fin_cases r <;> fin_cases s <;> rfl

theorem isCompletelyPositive_specialMatrixA4 : specialMatrixA4.IsCompletelyPositiveMatrix :=
  isCPFFactor_specialMatrixA4.isCompletelyPositive

theorem isSymm_specialMatrixA4 : specialMatrixA4.IsSymm :=
  isCompletelyPositive_specialMatrixA4.isSymm

theorem isEntrywiseNonneg_specialMatrixA4 : specialMatrixA4.IsEntrywiseNonneg :=
  isCompletelyPositive_specialMatrixA4.isEntrywiseNonneg

theorem completelyPositiveRank_specialMatrixA4_le :
    specialMatrixA4.completelyPositiveRank ≤ 37 := by
  simpa using isCPFFactor_specialMatrixA4.completelyPositiveRank_le

/-! #### Lower Bound `37 ≤ r_cp(A_4)` and Strict-CPF Consequences -/

private def a4ColBlockSum {m : ℕ} (B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ)
    (i : Fin 3) (k : Fin m) : ℝ :=
  ∑ a : Fin 4, B (i, a) k

private theorem a4_block_entry_sum (i j : Fin 3) :
    ∑ a : Fin 4, ∑ b : Fin 4, specialMatrixA4 (i, a) (j, b) = 217 := by
  fin_cases i <;> fin_cases j <;>
    simp [specialMatrixA4_apply, specialBlockG_def, specialBlockH_def, Fin.sum_univ_four] <;>
    norm_num

private theorem sum_a4ColBlockSum_mul {m : ℕ} {B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ}
    (hAB : specialMatrixA4 = B * Bᵀ) (i j : Fin 3) :
    ∑ k : Fin m, a4ColBlockSum B i k * a4ColBlockSum B j k = 217 := by
  calc
    ∑ k : Fin m, a4ColBlockSum B i k * a4ColBlockSum B j k
      = ∑ k : Fin m, ∑ a : Fin 4, ∑ b : Fin 4, B (i, a) k * B (j, b) k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [a4ColBlockSum, a4ColBlockSum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ k : Fin m, B (i, a) k * B (j, b) k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ b : Fin 4, specialMatrixA4 (i, a) (j, b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simpa [Matrix.mul_apply] using (congr_fun (congr_fun hAB (i, a)) (j, b)).symm
    _ = 217 := a4_block_entry_sum i j

private theorem a4ColBlockSum_eq {m : ℕ} {B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ}
    (hAB : specialMatrixA4 = B * Bᵀ) (i j : Fin 3) (k : Fin m) :
    a4ColBlockSum B i k = a4ColBlockSum B j k := by
  have hsum : ∑ l : Fin m, (a4ColBlockSum B i l - a4ColBlockSum B j l) ^ 2 = 0 := by
    calc
      ∑ l : Fin m, (a4ColBlockSum B i l - a4ColBlockSum B j l) ^ 2
        = ∑ l : Fin m, (a4ColBlockSum B i l * a4ColBlockSum B i l -
            2 * (a4ColBlockSum B i l * a4ColBlockSum B j l) +
            a4ColBlockSum B j l * a4ColBlockSum B j l) :=
            Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (∑ l : Fin m, a4ColBlockSum B i l * a4ColBlockSum B i l) -
            2 * (∑ l : Fin m, a4ColBlockSum B i l * a4ColBlockSum B j l) +
            (∑ l : Fin m, a4ColBlockSum B j l * a4ColBlockSum B j l) := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 217 - 2 * 217 + 217 := by
            rw [sum_a4ColBlockSum_mul hAB i i, sum_a4ColBlockSum_mul hAB i j,
              sum_a4ColBlockSum_mul hAB j j]
      _ = 0 := by norm_num
  have hsq : (a4ColBlockSum B i k - a4ColBlockSum B j k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hsum k (Finset.mem_univ k)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private theorem a4_col_block_disjoint {m : ℕ} {B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ}
    (hB : B.IsEntrywiseNonneg) (hAB : specialMatrixA4 = B * Bᵀ)
    (i : Fin 3) {a b : Fin 4} (hab : a ≠ b) (k : Fin m) :
    B (i, a) k = 0 ∨ B (i, b) k = 0 := by
  have h0 : ∑ l : Fin m, B (i, a) l * B (i, b) l = 0 := by
    have hG : specialBlockG a b = 0 := by simp [specialBlockG_def, hab]
    simpa [specialMatrixA4_apply, hG, Matrix.mul_apply] using
      (congr_fun (congr_fun hAB (i, a)) (i, b)).symm
  exact mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    mul_nonneg (hB _ _) (hB _ _)).mp h0 k (Finset.mem_univ k))

private noncomputable def a4ActiveRow {m : ℕ} (B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ)
    (i : Fin 3) (k : Fin m) : Fin 4 :=
  if B (i, 0) k ≠ 0 then 0
  else if B (i, 1) k ≠ 0 then 1
  else if B (i, 2) k ≠ 0 then 2
  else 3

private theorem a4_entry_eq_ite_activeRow {m : ℕ} {B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ}
    (hB : B.IsEntrywiseNonneg) (hAB : specialMatrixA4 = B * Bᵀ)
    (i : Fin 3) (a : Fin 4) (k : Fin m) :
    B (i, a) k = if a4ActiveRow B i k = a then a4ColBlockSum B 0 k else 0 := by
  have hsum_eq : ∑ c : Fin 4, B (i, c) k = a4ColBlockSum B 0 k :=
    a4ColBlockSum_eq hAB i 0 k
  by_cases hs0 : a4ColBlockSum B 0 k = 0
  · rw [hs0, ite_id]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ hB (i, c) k).mp
      (hsum_eq.trans hs0) a (Finset.mem_univ a)
  · have hact_ne : B (i, a4ActiveRow B i k) k ≠ 0 := by
      dsimp only [a4ActiveRow]
      split_ifs with h0 h1 h2
      · exact h0
      · exact h1
      · exact h2
      · intro h3
        apply hs0
        rw [← hsum_eq, Fin.sum_univ_four]
        simp only [not_not] at h0 h1 h2
        rw [h0, h1, h2, h3]
        norm_num
    have hother_zero : ∀ c : Fin 4, c ≠ a4ActiveRow B i k → B (i, c) k = 0 := fun c hc ↦
      (a4_col_block_disjoint hB hAB i hc k).resolve_right hact_ne
    have hact_eq : B (i, a4ActiveRow B i k) k = a4ColBlockSum B 0 k := by
      rw [← hsum_eq]
      exact (Finset.sum_eq_single (a4ActiveRow B i k)
        (fun c _ hc ↦ hother_zero c hc) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)).symm
    by_cases ha : a4ActiveRow B i k = a
    · subst ha; simp [hact_eq]
    · simp [ha, hother_zero a (Ne.symm ha)]

private theorem a4_entry_eq_sum_pos {m : ℕ} {B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ}
    (hB : B.IsEntrywiseNonneg) (hAB : specialMatrixA4 = B * Bᵀ)
    (i j : Fin 3) (a b : Fin 4) :
    specialMatrixA4 (i, a) (j, b) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ 0 < a4ColBlockSum B 0 k),
        if a4ActiveRow B i k = a ∧ a4ActiveRow B j k = b then
          (a4ColBlockSum B 0 k) ^ 2 else 0 := by
  let K : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < a4ColBlockSum B 0 k
  have hmul :
      specialMatrixA4 (i, a) (j, b) =
        ∑ k : Fin m, if a4ActiveRow B i k = a ∧ a4ActiveRow B j k = b then
          (a4ColBlockSum B 0 k) ^ 2 else 0 := by
    have hEntry : specialMatrixA4 (i, a) (j, b) = ∑ k : Fin m, B (i, a) k * B (j, b) k := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hAB (i, a)) (j, b)
    rw [hEntry]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [a4_entry_eq_ite_activeRow hB hAB i a k, a4_entry_eq_ite_activeRow hB hAB j b k]
    by_cases ha : a4ActiveRow B i k = a <;> by_cases hb : a4ActiveRow B j k = b <;>
      simp [ha, hb, sq]
  rw [hmul]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
  have hs_nonneg : 0 ≤ a4ColBlockSum B 0 k := Finset.sum_nonneg fun c _ ↦ hB (0, c) k
  have hs_zero : a4ColBlockSum B 0 k = 0 := by
    have hnot : ¬ 0 < a4ColBlockSum B 0 k := by
      simpa [K, Finset.mem_filter, Finset.mem_univ] using hk
    linarith
  simp [hs_zero]

private noncomputable def a4ZeroCount {m : ℕ} (B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ)
    (k : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 ↦ a4ActiveRow B i k = 0).card

private theorem a4ZeroCount_le {m : ℕ} (B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ) (k : Fin m) :
    a4ZeroCount B k ≤ 3 := by
  calc
    a4ZeroCount B k ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
    _ = 3 := Fintype.card_fin 3

private theorem a4ZeroCount_add_nonZeroCount {m : ℕ} (B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ)
    (k : Fin m) :
    a4ZeroCount B k + (Finset.univ.filter fun i : Fin 3 ↦ a4ActiveRow B i k ≠ 0).card = 3 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
    (fun i : Fin 3 ↦ a4ActiveRow B i k = 0)
  simpa [a4ZeroCount, ne_eq] using h

private theorem a4_sum_fiberwise_four {m : ℕ} (K : Finset (Fin m)) (z : Fin m → ℕ)
    (hz : ∀ k ∈ K, z k ≤ 3) (w : Fin m → ℝ) (F : ℕ → ℝ) :
    ∑ k ∈ K, F (z k) * w k =
      F 0 * (∑ k ∈ K.filter (fun k ↦ z k = 0), w k) +
      F 1 * (∑ k ∈ K.filter (fun k ↦ z k = 1), w k) +
      F 2 * (∑ k ∈ K.filter (fun k ↦ z k = 2), w k) +
      F 3 * (∑ k ∈ K.filter (fun k ↦ z k = 3), w k) := by
  have hmaps : Set.MapsTo z (K : Set (Fin m)) (Finset.range 4 : Set ℕ) := fun k hk ↦ by
    simpa [Finset.mem_range] using Nat.lt_succ_of_le (hz k hk)
  have hfib := Finset.sum_fiberwise_of_maps_to (g := z) (t := Finset.range 4)
    (f := fun k ↦ F (z k) * w k) hmaps
  rw [← hfib]
  have hcongr : ∀ r ∈ Finset.range 4,
      ∑ k ∈ K.filter (fun k ↦ z k = r), F (z k) * w k =
        F r * ∑ k ∈ K.filter (fun k ↦ z k = r), w k := fun r _ ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [Finset.sum_congr rfl hcongr]
  simp [Finset.sum_range_succ, add_assoc]

private theorem a4_sum_fiberwise_three {m : ℕ} (K : Finset (Fin m)) (z : Fin m → ℕ)
    (hz : ∀ k ∈ K, z k ≤ 2) (w : Fin m → ℝ) (F : ℕ → ℝ) :
    ∑ k ∈ K, F (z k) * w k =
      F 0 * (∑ k ∈ K.filter (fun k ↦ z k = 0), w k) +
      F 1 * (∑ k ∈ K.filter (fun k ↦ z k = 1), w k) +
      F 2 * (∑ k ∈ K.filter (fun k ↦ z k = 2), w k) := by
  have hmaps : Set.MapsTo z (K : Set (Fin m)) (Finset.range 3 : Set ℕ) := fun k hk ↦ by
    simpa [Finset.mem_range] using Nat.lt_succ_of_le (hz k hk)
  have hfib := Finset.sum_fiberwise_of_maps_to (g := z) (t := Finset.range 3)
    (f := fun k ↦ F (z k) * w k) hmaps
  rw [← hfib]
  have hcongr : ∀ r ∈ Finset.range 3,
      ∑ k ∈ K.filter (fun k ↦ z k = r), F (z k) * w k =
        F r * ∑ k ∈ K.filter (fun k ↦ z k = r), w k := fun r _ ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [Finset.sum_congr rfl hcongr]
  simp [Finset.sum_range_succ, add_assoc]

private theorem thirtySeven_le_of_hasNonnegFactorization {m : ℕ}
    (hm : ∃ B : Matrix (Fin 3 × Fin 4) (Fin m) ℝ,
      B.IsEntrywiseNonneg ∧ specialMatrixA4 = B * Bᵀ) :
    37 ≤ m := by
  rcases hm with ⟨B, hB, hAB⟩
  let K : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < a4ColBlockSum B 0 k
  let w : Fin m → ℝ := fun k ↦ (a4ColBlockSum B 0 k) ^ 2
  have hw_nonneg : ∀ k : Fin m, 0 ≤ w k := fun k ↦ sq_nonneg _
  let K0 : Finset (Fin m) := K.filter fun k ↦ a4ZeroCount B k = 0
  let K1 : Finset (Fin m) := K.filter fun k ↦ a4ZeroCount B k = 1
  let K2 : Finset (Fin m) := K.filter fun k ↦ a4ZeroCount B k = 2
  let K3 : Finset (Fin m) := K.filter fun k ↦ a4ZeroCount B k = 3
  let W : ℕ → ℝ := fun r ↦ ∑ k ∈ K.filter (fun k ↦ a4ZeroCount B k = r), w k
  have hW_nonneg : ∀ r, 0 ≤ W r := fun r ↦ Finset.sum_nonneg fun k _ ↦ hw_nonneg k
  have hK_total : ∑ k ∈ K, w k = 217 := by
    have h217 : ∑ a : Fin 4, ∑ b : Fin 4, specialMatrixA4 (0, a) (1, b) = 217 :=
      a4_block_entry_sum 0 1
    have hrhs :
        (∑ a : Fin 4, ∑ b : Fin 4, specialMatrixA4 (0, a) (1, b)) = ∑ k ∈ K, w k := by
      simp_rw [a4_entry_eq_sum_pos hB hAB 0 1]
      calc
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ k ∈ K,
            (if a4ActiveRow B 0 k = a ∧ a4ActiveRow B 1 k = b then w k else 0)
          = ∑ a : Fin 4, ∑ k ∈ K, ∑ b : Fin 4,
              (if a4ActiveRow B 0 k = a ∧ a4ActiveRow B 1 k = b then w k else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k ∈ K, ∑ a : Fin 4, ∑ b : Fin 4,
              (if a4ActiveRow B 0 k = a ∧ a4ActiveRow B 1 k = b then w k else 0) :=
              Finset.sum_comm
        _ = ∑ k ∈ K, w k := Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.sum_eq_single (a4ActiveRow B 0 k)]
              · rw [Finset.sum_eq_single (a4ActiveRow B 1 k)]
                · simp
                · exact fun b _ hb ↦ by simp [Ne.symm hb]
                · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
              · exact fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha]
              · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    linarith
  have hz_sum :
      ∑ k ∈ K, (a4ZeroCount B k : ℝ) * w k = 273 := by
    have hdiag : ∑ i : Fin 3, specialMatrixA4 (i, 0) (i, 0) = 273 := by
      simp [specialMatrixA4_apply, specialBlockG_def]; norm_num
    have hrhs :
        (∑ i : Fin 3, specialMatrixA4 (i, 0) (i, 0)) =
          ∑ k ∈ K, (a4ZeroCount B k : ℝ) * w k := by
      simp_rw [a4_entry_eq_sum_pos hB hAB _ _ 0 0]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcnt :
          ∑ i : Fin 3, (if a4ActiveRow B i k = 0 ∧ a4ActiveRow B i k = 0 then w k else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ a4ActiveRow B i k = 0), w k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h0 : a4ActiveRow B i k = 0 <;> simp [h0]
      rw [hcnt, Finset.sum_const, nsmul_eq_mul]; rfl
    linarith
  have hz_sq_sum :
      ∑ k ∈ K, ((a4ZeroCount B k : ℝ) * (a4ZeroCount B k : ℝ)) * w k = 387 := by
    have hall : ∑ i : Fin 3, ∑ j : Fin 3, specialMatrixA4 (i, 0) (j, 0) = 387 := by
      simp [specialMatrixA4_apply, specialBlockG_def, specialBlockH_def, Fin.sum_univ_three]
      norm_num
    have hrhs :
        (∑ i : Fin 3, ∑ j : Fin 3, specialMatrixA4 (i, 0) (j, 0)) =
          ∑ k ∈ K, ((a4ZeroCount B k : ℝ) * (a4ZeroCount B k : ℝ)) * w k := by
      simp_rw [a4_entry_eq_sum_pos hB hAB _ _ 0 0]
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k ∈ K,
            (if a4ActiveRow B i k = 0 ∧ a4ActiveRow B j k = 0 then w k else 0)
          = ∑ i : Fin 3, ∑ k ∈ K, ∑ j : Fin 3,
              (if a4ActiveRow B i k = 0 ∧ a4ActiveRow B j k = 0 then w k else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k ∈ K, ∑ i : Fin 3, ∑ j : Fin 3,
              (if a4ActiveRow B i k = 0 ∧ a4ActiveRow B j k = 0 then w k else 0) :=
              Finset.sum_comm
        _ = ∑ k ∈ K, ((a4ZeroCount B k : ℝ) * (a4ZeroCount B k : ℝ)) * w k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hinner (i : Fin 3) :
                  (∑ j : Fin 3, if a4ActiveRow B i k = 0 ∧ a4ActiveRow B j k = 0 then w k else 0) =
                    if a4ActiveRow B i k = 0 then (a4ZeroCount B k : ℝ) * w k else 0 := by
                by_cases hi : a4ActiveRow B i k = 0
                · simp only [hi, true_and, ↓reduceIte]
                  rw [← Finset.sum_filter (p := fun j : Fin 3 ↦ a4ActiveRow B j k = 0),
                    Finset.sum_const, nsmul_eq_mul]; rfl
                · simp [hi]
              simp_rw [hinner]
              rw [← Finset.sum_filter (p := fun i : Fin 3 ↦ a4ActiveRow B i k = 0),
                Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; rfl
    linarith
  have hEq0 : W 0 + W 1 + W 2 + W 3 = 217 := by
    have hf := a4_sum_fiberwise_four K (a4ZeroCount B) (fun k _ ↦ a4ZeroCount_le B k) w
      (fun _ ↦ 1)
    simp only [one_mul] at hf
    linarith
  have hEq1 : W 1 + 2 * W 2 + 3 * W 3 = 273 := by
    have hf := a4_sum_fiberwise_four K (a4ZeroCount B) (fun k _ ↦ a4ZeroCount_le B k) w
      (fun r ↦ (r : ℝ))
    norm_num at hf
    linarith
  have hEq2 : W 1 + 4 * W 2 + 9 * W 3 = 387 := by
    have hf := a4_sum_fiberwise_four K (a4ZeroCount B) (fun k _ ↦ a4ZeroCount_le B k) w
      (fun r ↦ (r : ℝ) * (r : ℝ))
    norm_num at hf
    linarith
  -- Step 1: `1 ≤ K0.card + K3.card` from `W 0 + W 3 = 1`
  have hW03 : W 0 + W 3 = 1 := by linarith
  have hK03 : 1 ≤ K0.card + K3.card := by
    by_contra hlt
    have hk0 : K0 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hk3 : K3 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hz0 : W 0 = 0 := by dsimp [W]; change ∑ k ∈ K0, w k = 0; rw [hk0, Finset.sum_empty]
    have hz3 : W 3 = 0 := by dsimp [W]; change ∑ k ∈ K3, w k = 0; rw [hk3, Finset.sum_empty]
    linarith
  -- Step 2: `27 ≤ K1.card` from `159 ≤ W 1` and `∀ k ∈ K1, w k ≤ 6`
  have hW1_ge : 159 ≤ W 1 := by linarith [hW_nonneg 3]
  have hw_K1_le : ∀ k ∈ K1, w k ≤ 6 := fun k hk ↦ by
    have hkK : k ∈ K := (Finset.mem_filter.mp hk).1
    have hzc : a4ZeroCount B k = 1 := (Finset.mem_filter.mp hk).2
    let nz : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ a4ActiveRow B i k ≠ 0
    have hcard_nz : nz.card = 2 := by
      have hcomp := a4ZeroCount_add_nonZeroCount B k
      change a4ZeroCount B k + nz.card = 3 at hcomp
      omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < nz.card)
    have ha₁ : a4ActiveRow B i₁ k ≠ 0 := (Finset.mem_filter.mp hi₁).2
    have ha₂ : a4ActiveRow B i₂ k ≠ 0 := (Finset.mem_filter.mp hi₂).2
    have hH6 : specialMatrixA4 (i₁, a4ActiveRow B i₁ k) (i₂, a4ActiveRow B i₂ k) = 6 := by
      have hHb : specialBlockH (a4ActiveRow B i₁ k) (a4ActiveRow B i₂ k) = 6 := by
        generalize a4ActiveRow B i₁ k = a₁ at ha₁ ⊢
        generalize a4ActiveRow B i₂ k = a₂ at ha₂ ⊢
        fin_cases a₁ <;> fin_cases a₂ <;> first | exact absurd rfl ha₁ | exact absurd rfl ha₂ |
          simp [specialBlockH_def]
      simp [specialMatrixA4_apply, hi₁₂, hHb]
    rw [a4_entry_eq_sum_pos hB hAB] at hH6
    have hle := Finset.single_le_sum (f := fun l : Fin m ↦
      if a4ActiveRow B i₁ l = a4ActiveRow B i₁ k ∧ a4ActiveRow B i₂ l = a4ActiveRow B i₂ k then
        w l else 0) (fun l _ ↦ by split_ifs <;> [exact hw_nonneg l; exact le_rfl]) hkK
    simp only [and_self, ↓reduceIte] at hle
    linarith
  have hW1_le : W 1 ≤ 6 * (K1.card : ℝ) := by
    calc
      W 1 = ∑ k ∈ K1, w k := rfl
      _ ≤ ∑ _k ∈ K1, (6 : ℝ) := Finset.sum_le_sum hw_K1_le
      _ = 6 * (K1.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hK1 : 27 ≤ K1.card := by
    have hreal : (159 : ℝ) ≤ 6 * (K1.card : ℝ) := by linarith
    have hnat : 159 ≤ 6 * K1.card := by exact_mod_cast hreal
    omega
  -- Step 3: `9 ≤ K2.card` via injective choice from `Fin 3 × Fin 3` into `K2`
  have hex_K2 : ∀ p : Fin 3 × Fin 3,
      ∃ k ∈ K2, a4ActiveRow B p.1 k = p.2.succ := fun ⟨i, b⟩ ↦ by
    let a : Fin 4 := b.succ
    have ha0 : a ≠ 0 := Fin.succ_ne_zero b
    let Kia : Finset (Fin m) := K.filter fun k ↦ a4ActiveRow B i k = a
    have hzc_le : ∀ k ∈ Kia, a4ZeroCount B k ≤ 2 := fun k hk ↦ by
      have hik : a4ActiveRow B i k = a := (Finset.mem_filter.mp hk).2
      have hsub : (Finset.univ.filter fun j : Fin 3 ↦ a4ActiveRow B j k = 0) ⊆
          Finset.univ.erase i := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun hji ↦ ha0 (hik ▸ hji ▸ (Finset.mem_filter.mp hj).2),
          Finset.mem_univ j⟩
      calc
        a4ZeroCount B k ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
        _ = 2 := by simp [Finset.card_erase_of_mem]
    let U : ℕ → ℝ := fun r ↦ ∑ k ∈ Kia.filter (fun k ↦ a4ZeroCount B k = r), w k
    have hU0_nonneg : 0 ≤ U 0 := Finset.sum_nonneg fun k _ ↦ hw_nonneg k
    have hKia_total : ∑ k ∈ Kia, w k = 42 := by
      have hG42 : specialMatrixA4 (i, a) (i, a) = 42 := by
        have hGa : specialBlockG a a = 42 := by
          generalize ha_eq : a = a' at ha0 ⊢
          fin_cases a' <;> first | exact absurd rfl ha0 | simp [specialBlockG_def]
        simp [specialMatrixA4_apply, hGa]
      rw [a4_entry_eq_sum_pos hB hAB] at hG42
      have hsum_eq : ∑ k ∈ Kia, w k =
          ∑ k ∈ K, if a4ActiveRow B i k = a ∧ a4ActiveRow B i k = a then w k else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : a4ActiveRow B i k = a <;> simp [h]
      linarith
    have hKia_zero : ∑ k ∈ Kia, (a4ZeroCount B k : ℝ) * w k = 48 := by
      have hsum48 : ∑ j : Fin 3, specialMatrixA4 (j, 0) (i, a) = 48 := by
        have hG0 : specialBlockG 0 a = 0 := by simp [specialBlockG_def, ha0.symm]
        have hH24 : specialBlockH 0 a = 24 := by
          generalize ha_eq : a = a' at ha0 ⊢
          fin_cases a' <;> first | exact absurd rfl ha0 | simp [specialBlockH_def]
        fin_cases i <;>
          simp [specialMatrixA4_apply, Fin.sum_univ_three, hG0, hH24] <;> norm_num
      have hrhs :
          (∑ j : Fin 3, specialMatrixA4 (j, 0) (i, a)) =
            ∑ k ∈ Kia, (a4ZeroCount B k : ℝ) * w k := by
        simp_rw [a4_entry_eq_sum_pos hB hAB _ _ 0 a]
        calc
          ∑ j : Fin 3, ∑ k ∈ K,
              (if a4ActiveRow B j k = 0 ∧ a4ActiveRow B i k = a then w k else 0)
            = ∑ k ∈ K, ∑ j : Fin 3,
                (if a4ActiveRow B j k = 0 ∧ a4ActiveRow B i k = a then w k else 0) :=
                Finset.sum_comm
          _ = ∑ k ∈ K, if a4ActiveRow B i k = a then (a4ZeroCount B k : ℝ) * w k else 0 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                by_cases hik : a4ActiveRow B i k = a
                · simp only [hik, and_true, ↓reduceIte]
                  rw [← Finset.sum_filter (p := fun j : Fin 3 ↦ a4ActiveRow B j k = 0),
                    Finset.sum_const, nsmul_eq_mul]; rfl
                · simp [hik]
          _ = ∑ k ∈ Kia, (a4ZeroCount B k : ℝ) * w k := (Finset.sum_filter _ _).symm
      linarith
    have hUEq0 : U 0 + U 1 + U 2 = 42 := by
      have hf := a4_sum_fiberwise_three Kia (a4ZeroCount B) hzc_le w (fun _ ↦ 1)
      simp only [one_mul] at hf
      linarith
    have hUEq1 : U 1 + 2 * U 2 = 48 := by
      have hf := a4_sum_fiberwise_three Kia (a4ZeroCount B) hzc_le w (fun r ↦ (r : ℝ))
      norm_num at hf
      linarith
    have hU2_pos : 0 < U 2 := by linarith
    have hne : (Kia.filter (fun k ↦ a4ZeroCount B k = 2)).Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hz2 : U 2 = 0 := by dsimp [U]; rw [hmt, Finset.sum_empty]
      linarith
    rcases hne with ⟨k, hk⟩
    rw [Finset.mem_filter, Finset.mem_filter] at hk
    exact ⟨k, Finset.mem_filter.mpr ⟨hk.1.1, hk.2⟩, hk.1.2⟩
  choose fnK2 hfnK2_mem hfnK2_act using hex_K2
  have hinj_fnK2 : Function.Injective fnK2 := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
    let k : Fin m := fnK2 (i₂, b₂)
    have hk2 : a4ZeroCount B k = 2 := (Finset.mem_filter.mp (hfnK2_mem (i₂, b₂))).2
    let nz : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ a4ActiveRow B i k ≠ 0
    have hcard_nz : nz.card = 1 := by
      have hcomp := a4ZeroCount_add_nonZeroCount B k
      change a4ZeroCount B k + nz.card = 3 at hcomp
      omega
    have hi₁_mem : i₁ ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by
      have h1 := hfnK2_act (i₁, b₁)
      dsimp at heq h1 ⊢
      rw [heq] at h1
      rw [h1]
      exact Fin.succ_ne_zero b₁⟩
    have hi₂_mem : i₂ ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, by
      have h2 := hfnK2_act (i₂, b₂)
      dsimp [k] at h2 ⊢
      rw [h2]
      exact Fin.succ_ne_zero b₂⟩
    have hi_eq : i₁ = i₂ := Finset.card_le_one.mp (by omega) i₁ hi₁_mem i₂ hi₂_mem
    have hb_eq : b₁ = b₂ := by
      apply Fin.succ_inj.mp
      have h1 := hfnK2_act (i₁, b₁)
      have h2 := hfnK2_act (i₂, b₂)
      dsimp at heq h1 h2
      rw [heq] at h1
      have h12 : a4ActiveRow B i₂ k = b₁.succ := by
        simpa [k, hi_eq] using h1
      have h22 : a4ActiveRow B i₂ k = b₂.succ := h2
      exact h12.symm.trans h22
    exact Prod.ext hi_eq hb_eq
  have hK2 : 9 ≤ K2.card := by
    have hsub : (Finset.univ : Finset (Fin 3 × Fin 3)).image fnK2 ⊆ K2 := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨p, _, rfl⟩
      exact hfnK2_mem p
    have hcard : ((Finset.univ : Finset (Fin 3 × Fin 3)).image fnK2).card = 9 := by
      rw [Finset.card_image_of_injective _ hinj_fnK2, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    calc
      9 = ((Finset.univ : Finset (Fin 3 × Fin 3)).image fnK2).card := hcard.symm
      _ ≤ K2.card := Finset.card_le_card hsub
  -- Combine disjoint counts `K0, K1, K2, K3 ⊆ K ⊆ Finset.univ`
  have hcard_K : K0.card + K1.card + K2.card + K3.card = K.card := by
    have hmaps : Set.MapsTo (a4ZeroCount B) (K : Set (Fin m)) (Finset.range 4 : Set ℕ) :=
      fun k _ ↦ by simpa [Finset.mem_range] using Nat.lt_succ_of_le (a4ZeroCount_le B k)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := a4ZeroCount B)
      (t := Finset.range 4) hmaps
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hfib
    exact hfib.symm
  have hK_le_m : K.card ≤ m := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m))
      (fun k ↦ 0 < a4ColBlockSum B 0 k)
  omega

theorem le_completelyPositiveRank_specialMatrixA4 :
    37 ≤ specialMatrixA4.completelyPositiveRank := by
  obtain ⟨B, hB, hAB⟩ := Matrix.completelyPositiveRank_spec isCompletelyPositive_specialMatrixA4
  exact thirtySeven_le_of_hasNonnegFactorization ⟨B, Matrix.isEntrywiseNonneg_iff.mpr hB, hAB⟩

theorem completelyPositiveRank_specialMatrixA4 :
    specialMatrixA4.completelyPositiveRank = 37 :=
  le_antisymm completelyPositiveRank_specialMatrixA4_le le_completelyPositiveRank_specialMatrixA4

theorem isStrictCPF_specialMatrixA4 : IsStrictCPF specialMatrixA4 specialFactorB4 := by
  have hf := isCPFFactor_iff.mp isCPFFactor_specialMatrixA4
  exact isStrictCPF_iff.mpr ⟨hf.1, hf.2, by simp [completelyPositiveRank_specialMatrixA4]⟩

theorem rank_lt_completelyPositiveRank_specialMatrixA4 :
    specialMatrixA4.rank < specialMatrixA4.completelyPositiveRank := by
  rw [rank_specialMatrixA4, completelyPositiveRank_specialMatrixA4]; omega

theorem sq_div_four_lt_completelyPositiveRank_specialMatrixA4 :
    12 ^ 2 / 4 < specialMatrixA4.completelyPositiveRank := by
  rw [completelyPositiveRank_specialMatrixA4]; norm_num

theorem card_sq_div_four_lt_completelyPositiveRank_specialMatrixA4 :
    (Fintype.card (Fin 3 × Fin 4)) ^ 2 / 4 < specialMatrixA4.completelyPositiveRank := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    completelyPositiveRank_specialMatrixA4]
  norm_num

theorem isCPFFactor_specialMatrixA4Fin12 :
    IsCPFFactor specialMatrixA4Fin12 specialFactorB4Fin12 := by
  let e12 : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv
  have hf := isCPFFactor_iff.mp isCPFFactor_specialMatrixA4
  refine isCPFFactor_iff.mpr ⟨fun i c ↦ hf.1 _ c, ?_⟩
  ext i j; simpa [specialMatrixA4Fin12_def, specialFactorB4Fin12_def, e12, Matrix.mul_apply] using
    congr_fun (congr_fun hf.2 (e12.symm i)) (e12.symm j)

theorem isCompletelyPositive_specialMatrixA4Fin12 :
    specialMatrixA4Fin12.IsCompletelyPositiveMatrix :=
  isCPFFactor_specialMatrixA4Fin12.isCompletelyPositive

theorem rank_specialMatrixA4Fin12 : specialMatrixA4Fin12.rank = 10 := by
  rw [specialMatrixA4Fin12_def, Matrix.rank_submatrix, rank_specialMatrixA4]

theorem completelyPositiveRank_specialMatrixA4Fin12_le :
    specialMatrixA4Fin12.completelyPositiveRank ≤ 37 := by
  simpa using isCPFFactor_specialMatrixA4Fin12.completelyPositiveRank_le

theorem le_completelyPositiveRank_specialMatrixA4Fin12 :
    37 ≤ specialMatrixA4Fin12.completelyPositiveRank := by
  obtain ⟨B12, hB12, hAB12⟩ :=
    Matrix.completelyPositiveRank_spec isCompletelyPositive_specialMatrixA4Fin12
  let e12 : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv
  refine thirtySeven_le_of_hasNonnegFactorization ⟨B12.submatrix e12 id, fun p c ↦ hB12 _ c, ?_⟩
  ext p q
  have hsym := congr_fun (congr_fun hAB12 (e12 p)) (e12 q)
  simpa [specialMatrixA4Fin12_def, e12, Matrix.mul_apply] using hsym

theorem completelyPositiveRank_specialMatrixA4Fin12 :
    specialMatrixA4Fin12.completelyPositiveRank = 37 :=
  le_antisymm completelyPositiveRank_specialMatrixA4Fin12_le
    le_completelyPositiveRank_specialMatrixA4Fin12

theorem isStrictCPF_specialMatrixA4Fin12 :
    IsStrictCPF specialMatrixA4Fin12 specialFactorB4Fin12 := by
  have hf := isCPFFactor_iff.mp isCPFFactor_specialMatrixA4Fin12
  exact isStrictCPF_iff.mpr ⟨hf.1, hf.2, by simp [completelyPositiveRank_specialMatrixA4Fin12]⟩

theorem rank_lt_completelyPositiveRank_specialMatrixA4Fin12 :
    specialMatrixA4Fin12.rank < specialMatrixA4Fin12.completelyPositiveRank := by
  rw [rank_specialMatrixA4Fin12, completelyPositiveRank_specialMatrixA4Fin12]; omega

theorem sq_div_four_lt_completelyPositiveRank_specialMatrixA4Fin12 :
    12 ^ 2 / 4 < specialMatrixA4Fin12.completelyPositiveRank := by
  rw [completelyPositiveRank_specialMatrixA4Fin12]; norm_num

theorem card_sq_div_four_lt_completelyPositiveRank_specialMatrixA4Fin12 :
    (Fintype.card (Fin 12)) ^ 2 / 4 < specialMatrixA4Fin12.completelyPositiveRank := by
  rw [Fintype.card_fin, completelyPositiveRank_specialMatrixA4Fin12]; norm_num

end MatrixA4

end Papers.arxiv_2102_08048
