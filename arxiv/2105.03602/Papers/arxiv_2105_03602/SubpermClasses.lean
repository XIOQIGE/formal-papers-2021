module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $3\times3$ Invertible Matrices Modulo $n$", arXiv:2105.03602 (v1),
   https://arxiv.org/abs/2105.03602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2105_03602.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic Subpermanent Strata $G(p, 0, i, j)$ and Theorem 5 (Parts 1–4)

This module formalizes Subsection 4.2 (`subsec:gpoij`, Theorem 5, Parts 1–4 and the five-stratum
partition sum) of Ayush Bohra and A. Satyanarayana Reddy, *Permanents of $3 \times 3$ Invertible
Matrices Modulo $n$* (`arXiv:2105.03602v1`). Subsection 4.3 (`Independent proof of Part 5 of
Theorem 5`) is formalized in `Papers.arxiv_2105_03602.SubpermClassOneOne`.

## Indexing convention
`subPermClassSet p 1 0 i j` and `subPermClassCount p 1 0 i j` use 0-based indices `i j : Fin 3`,
corresponding to the paper's 1-based strata $G(p, 0, i + 1, j + 1)$ and counts
$g(p, 0, i + 1, j + 1)$:
- `(1, 1)` in Lean corresponds to $(2, 2)$ in the paper: $G(p, 0, 2, 2)$, $g(p, 0, 2, 2)$.
- `(1, 0)` in Lean corresponds to $(2, 1)$ in the paper: $G(p, 0, 2, 1)$, $g(p, 0, 2, 1)$.
- `(0, 2)` in Lean corresponds to $(1, 3)$ in the paper: $G(p, 0, 1, 3)$, $g(p, 0, 1, 3)$.
- `(0, 1)` in Lean corresponds to $(1, 2)$ in the paper: $G(p, 0, 1, 2)$, $g(p, 0, 1, 2)$.
- `(0, 0)` in Lean corresponds to $(1, 1)$ in the paper: $G(p, 0, 1, 1)$, $g(p, 0, 1, 1)$.

## Main declarations
- `Papers.arxiv_2105_03602.mem_subPermClassSet_one_one_imp_col0_zero`,
  `subPermClassCount_prime_one_one`: Theorem 5, Part 1 ($g(p, 0, 2, 2) = p(p - 1)^4$).
- `Papers.arxiv_2105_03602.mem_subPermClassSet_one_zero_col_forms`,
  `subPermClassCount_prime_one_zero_col0`, `subPermClassCount_prime_one_zero_col12`,
  `subPermClassCount_prime_one_zero`: Theorem 5, Part 2 ($g(p, 0, 2, 1) = (3p - 1)g(p, 0, 2, 2)$).
- `Papers.arxiv_2105_03602.mem_subPermClassSet_zero_two_structure`,
  `subPermClassCount_prime_zero_two`: Theorem 5, Part 3 ($g(p, 0, 1, 3) = (p - 1)g(p, 0, 2, 2)$).
- `Papers.arxiv_2105_03602.subPermClassCount_prime_zero_one_col2_zero`,
  `subPermClassCount_prime_zero_one_col2_ne_zero`,
  `subPermClassCount_prime_zero_one`: Theorem 5, Part 4 ($g(p, 0, 1, 2) = p(p + 1)g(p, 0, 2, 2)$).
- `Papers.arxiv_2105_03602.subPermClassCount_prime_zero_sum`:
  First-proof partition identity summing the five strata to $g(p, 0)$.

## Source correspondence
- `arXiv:2105.03602v1`, Subsection 4.2 (`subsec:gpoij`), Theorem 5 (`thm:th5`, Parts 1–4).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2105_03602

open Matrix

/-! ### Private Algebraic and Prime-Field Infrastructure -/

private abbrev GL3 (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin 3) R
private abbrev Mat3 (R : Type*) := Matrix (Fin 3) (Fin 3) R
private abbrev GL2 (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R
private abbrev Mat2 (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev Row12 (R : Type*) := R × R × R × R × R × R

private def zmodPowOneEquiv (p : ℕ) : ZMod (p ^ 1) ≃+* ZMod p :=
  { ZMod.castHom (pow_one p).symm.dvd (ZMod p) with
    invFun := ZMod.castHom (pow_one p).dvd (ZMod (p ^ 1))
    left_inv := fun x ↦ by
      change (ZMod.castHom (pow_one p).dvd (ZMod (p ^ 1))).comp
        (ZMod.castHom (pow_one p).symm.dvd (ZMod p)) x = x
      rw [ZMod.castHom_comp, ZMod.castHom_self]; rfl
    right_inv := fun x ↦ by
      change (ZMod.castHom (pow_one p).symm.dvd (ZMod p)).comp
        (ZMod.castHom (pow_one p).dvd (ZMod (p ^ 1))) x = x
      rw [ZMod.castHom_comp, ZMod.castHom_self]; rfl }

private theorem p_dvd_zmod_pow_one_iff (p : ℕ) (y : ZMod (p ^ 1)) :
    (p : ZMod (p ^ 1)) ∣ y ↔ zmodPowOneEquiv p y = 0 := by
  have hp : (p : ZMod (p ^ 1)) = 0 := by
    have hk : p ^ 1 = p := pow_one p; generalize hk' : p ^ 1 = k
    have hpk : k = p := hk'.symm.trans hk; subst hpk; exact ZMod.natCast_self k
  rw [hp, zero_dvd_iff]
  exact (map_eq_zero_iff (zmodPowOneEquiv p) (zmodPowOneEquiv p).injective).symm

private def ent {R : Type*} [CommRing R] (M : GL3 R) (i j : Fin 3) : R := (M : Mat3 R) i j
private def ent2 {R : Type*} [CommRing R] (B : GL2 R) (i j : Fin 2) : R := (B : Mat2 R) i j

private theorem gl3_ext_entries {R : Type*} [CommRing R] {M₁ M₂ : GL3 R}
    (h00 : ent M₁ 0 0 = ent M₂ 0 0) (h01 : ent M₁ 0 1 = ent M₂ 0 1)
    (h02 : ent M₁ 0 2 = ent M₂ 0 2) (h10 : ent M₁ 1 0 = ent M₂ 1 0)
    (h11 : ent M₁ 1 1 = ent M₂ 1 1) (h12 : ent M₁ 1 2 = ent M₂ 1 2)
    (h20 : ent M₁ 2 0 = ent M₂ 2 0) (h21 : ent M₁ 2 1 = ent M₂ 2 1)
    (h22 : ent M₁ 2 2 = ent M₂ 2 2) : M₁ = M₂ := by
  ext r c; fin_cases r <;> fin_cases c <;>
    first | exact h00 | exact h01 | exact h02 | exact h10 | exact h11 | exact h12
          | exact h20 | exact h21 | exact h22

private noncomputable def primeSubPermSet (p : ℕ) [Fact p.Prime] (i j : Fin 3) :
    Finset (GL3 (ZMod p)) := by
  classical
  exact Finset.univ.filter fun M : GL3 (ZMod p) ↦
    Matrix.permanent (M : Mat3 (ZMod p)) = 0 ∧
      (∀ i' j', lexLt (i', j') (i, j) → subPerm (M : Mat3 (ZMod p)) i' j' = 0) ∧
      subPerm (M : Mat3 (ZMod p)) i j ≠ 0

private theorem mem_primeSubPermSet_iff {p : ℕ} [Fact p.Prime] {i j : Fin 3}
    {M : GL3 (ZMod p)} :
    M ∈ primeSubPermSet p i j ↔
      Matrix.permanent (M : Mat3 (ZMod p)) = 0 ∧
        (∀ i' j', lexLt (i', j') (i, j) → subPerm (M : Mat3 (ZMod p)) i' j' = 0) ∧
        subPerm (M : Mat3 (ZMod p)) i j ≠ 0 := by
  unfold primeSubPermSet; simp

private noncomputable def toPrimeGL3 (p : ℕ) (M : GL3 (ZMod (p ^ 1))) : GL3 (ZMod p) :=
  Matrix.GeneralLinearGroup.map (zmodPowOneEquiv p).toRingHom M

private noncomputable def ofPrimeGL3 (p : ℕ) (M : GL3 (ZMod p)) : GL3 (ZMod (p ^ 1)) :=
  Matrix.GeneralLinearGroup.map (zmodPowOneEquiv p).symm.toRingHom M

private theorem ent_toPrimeGL3 (p : ℕ) (M : GL3 (ZMod (p ^ 1))) (i j : Fin 3) :
    ent (toPrimeGL3 p M) i j = zmodPowOneEquiv p (ent M i j) := rfl

private theorem zmodPowOne_entry_eq_zero_iff (p : ℕ) (M : GL3 (ZMod (p ^ 1))) (r c : Fin 3) :
    (M : Mat3 (ZMod (p ^ 1))) r c = 0 ↔ ent (toPrimeGL3 p M) r c = 0 :=
  (map_eq_zero_iff (zmodPowOneEquiv p) (zmodPowOneEquiv p).injective).symm

private theorem zmodPowOne_mul_eq_zero_iff (p : ℕ) [Fact p.Prime] (a b : ZMod (p ^ 1)) :
    a * b = 0 ↔ zmodPowOneEquiv p a = 0 ∨ zmodPowOneEquiv p b = 0 := by
  rw [← (map_eq_zero_iff (zmodPowOneEquiv p) (zmodPowOneEquiv p).injective), map_mul, mul_eq_zero]

private theorem zmodPowOne_det11_ne_zero_iff (p : ℕ) (M : GL3 (ZMod (p ^ 1))) :
    (M : Mat3 (ZMod (p ^ 1))) 1 1 * (M : Mat3 (ZMod (p ^ 1))) 2 2 -
      (M : Mat3 (ZMod (p ^ 1))) 1 2 * (M : Mat3 (ZMod (p ^ 1))) 2 1 ≠ 0 ↔
      ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 2 -
        ent (toPrimeGL3 p M) 1 2 * ent (toPrimeGL3 p M) 2 1 ≠ 0 := by
  let e := zmodPowOneEquiv p
  have h : e ((M : Mat3 (ZMod (p ^ 1))) 1 1 * (M : Mat3 (ZMod (p ^ 1))) 2 2 -
      (M : Mat3 (ZMod (p ^ 1))) 1 2 * (M : Mat3 (ZMod (p ^ 1))) 2 1) =
      ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 2 -
        ent (toPrimeGL3 p M) 1 2 * ent (toPrimeGL3 p M) 2 1 := by
    rw [map_sub, map_mul, map_mul]; rfl
  rw [← h]; exact not_congr (map_eq_zero_iff e e.injective).symm

private theorem mem_subPermClassSet_one_iff_toPrimeGL3 {p : ℕ} [Fact p.Prime] {i j : Fin 3}
    {M : GL3 (ZMod (p ^ 1))} :
    M ∈ subPermClassSet p 1 0 i j ↔ toPrimeGL3 p M ∈ primeSubPermSet p i j := by
  let e := zmodPowOneEquiv p
  rw [mem_subPermClassSet_iff, mem_primeSubPermSet_iff]
  have hperm : Matrix.permanent ((toPrimeGL3 p M : GL3 (ZMod p)) : Mat3 (ZMod p)) =
      e (Matrix.permanent (M : Mat3 (ZMod (p ^ 1)))) := by
    change Matrix.permanent ((M : Mat3 (ZMod (p ^ 1))).map e) = _
    simp [perm_fin_three, map_add, map_mul]
  have hsub : ∀ r c, subPerm ((toPrimeGL3 p M : GL3 (ZMod p)) : Mat3 (ZMod p)) r c =
      e (subPerm (M : Mat3 (ZMod (p ^ 1))) r c) := fun r c ↦ subPerm_map e.toRingHom _ r c
  have hz : ∀ y, zmodPowOneEquiv p y = 0 ↔ y = 0 :=
    fun y ↦ map_eq_zero_iff (zmodPowOneEquiv p) (zmodPowOneEquiv p).injective
  rw [hperm]; simp only [e, hsub, p_dvd_zmod_pow_one_iff, ne_eq, hz]

private theorem card_subPermClassSet_one_filter_eq (p : ℕ) [Fact p.Prime] (i j : Fin 3)
    (P : GL3 (ZMod (p ^ 1)) → Prop) [DecidablePred P]
    (Q : GL3 (ZMod p) → Prop) [DecidablePred Q] (hPQ : ∀ M, P M ↔ Q (toPrimeGL3 p M)) :
    ((subPermClassSet p 1 0 i j).filter P).card = ((primeSubPermSet p i j).filter Q).card := by
  let e := zmodPowOneEquiv p
  refine Finset.card_bij (fun M _ ↦ toPrimeGL3 p M)
    (fun M hM ↦ by
      rw [Finset.mem_filter] at hM ⊢
      exact ⟨mem_subPermClassSet_one_iff_toPrimeGL3.mp hM.1, (hPQ M).mp hM.2⟩)
    (fun _ _ _ _ h ↦ by
      ext r c; apply e.injective
      exact congrFun (congrFun (congrArg (fun N : GL3 (ZMod p) ↦ (N : Mat3 (ZMod p))) h) r) c)
    (fun N hN ↦ by
      rw [Finset.mem_filter] at hN
      have hinv : toPrimeGL3 p (ofPrimeGL3 p N) = N := by ext r c; exact e.apply_symm_apply _
      refine ⟨ofPrimeGL3 p N, ?_, hinv⟩; rw [Finset.mem_filter]
      exact ⟨mem_subPermClassSet_one_iff_toPrimeGL3.mpr (hinv.symm ▸ hN.1),
        (hPQ _).mpr (hinv.symm ▸ hN.2)⟩)

private theorem subPermClassCount_one_eq_card_primeSubPermSet (p : ℕ) [Fact p.Prime]
    (i j : Fin 3) : subPermClassCount p 1 0 i j = (primeSubPermSet p i j).card := by
  classical
  simpa [subPermClassCount_def] using
    card_subPermClassSet_one_filter_eq p i j (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ Iff.rfl)

private theorem prime_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : Nat.Prime p := Fact.out; intro h2
  exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2)).symm

private theorem card_erase_zero (p : ℕ) [Fact p.Prime] :
    ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by simp [ZMod.card]

private theorem det_fin_three_ent {R : Type*} [CommRing R] (M : GL3 R) :
    Matrix.det (M : Mat3 R) =
      ent M 0 0 * (ent M 1 1 * ent M 2 2 - ent M 1 2 * ent M 2 1) -
        ent M 0 1 * (ent M 1 0 * ent M 2 2 - ent M 1 2 * ent M 2 0) +
        ent M 0 2 * (ent M 1 0 * ent M 2 1 - ent M 1 1 * ent M 2 0) := by
  rw [Matrix.det_fin_three]; dsimp only [ent]; ring

private theorem perm_fin_three_ent {R : Type*} [CommRing R] (M : GL3 R) :
    Matrix.permanent (M : Mat3 R) =
      ent M 0 0 * (ent M 1 1 * ent M 2 2 + ent M 1 2 * ent M 2 1) +
        ent M 0 1 * (ent M 1 0 * ent M 2 2 + ent M 1 2 * ent M 2 0) +
        ent M 0 2 * (ent M 1 0 * ent M 2 1 + ent M 1 1 * ent M 2 0) := by
  rw [perm_fin_three]; dsimp only [ent]; ring

private theorem gl3_det_ne_zero {F : Type*} [Field F] (M : GL3 F) :
    ent M 0 0 * (ent M 1 1 * ent M 2 2 - ent M 1 2 * ent M 2 1) -
      ent M 0 1 * (ent M 1 0 * ent M 2 2 - ent M 1 2 * ent M 2 0) +
      ent M 0 2 * (ent M 1 0 * ent M 2 1 - ent M 1 1 * ent M 2 0) ≠ 0 := by
  rw [← det_fin_three_ent]; exact (Matrix.GeneralLinearGroup.det M).ne_zero

private theorem subPerm_lt00 {F : Type*} [Field F] {N : GL3 F} {i j : Fin 3}
    (hlt : ∀ i' j', lexLt (i', j') (i, j) → subPerm (N : Mat3 F) i' j' = 0)
    (hij : lexLt (0, 0) (i, j)) :
    ent N 1 1 * ent N 2 2 + ent N 1 2 * ent N 2 1 = 0 := by
  simpa [ent, subPerm_00] using hlt 0 0 hij

private theorem subPerm_lt01 {F : Type*} [Field F] {N : GL3 F} {i j : Fin 3}
    (hlt : ∀ i' j', lexLt (i', j') (i, j) → subPerm (N : Mat3 F) i' j' = 0)
    (hij : lexLt (0, 1) (i, j)) :
    ent N 1 0 * ent N 2 2 + ent N 1 2 * ent N 2 0 = 0 := by
  simpa [ent, subPerm_01] using hlt 0 1 hij

private theorem subPerm_lt02 {F : Type*} [Field F] {N : GL3 F} {i j : Fin 3}
    (hlt : ∀ i' j', lexLt (i', j') (i, j) → subPerm (N : Mat3 F) i' j' = 0)
    (hij : lexLt (0, 2) (i, j)) :
    ent N 1 0 * ent N 2 1 + ent N 1 1 * ent N 2 0 = 0 := by
  simpa [ent, subPerm_02] using hlt 0 2 hij

private theorem subPerm_lt10 {F : Type*} [Field F] {N : GL3 F} {i j : Fin 3}
    (hlt : ∀ i' j', lexLt (i', j') (i, j) → subPerm (N : Mat3 F) i' j' = 0)
    (hij : lexLt (1, 0) (i, j)) :
    ent N 0 1 * ent N 2 2 + ent N 0 2 * ent N 2 1 = 0 := by
  simpa [ent, subPerm_10] using hlt 1 0 hij

private theorem det11_swap_ne_zero {R : Type*} [CommRing R] (b1 b2 c1 c2 : R) :
    b1 * c2 - b2 * c1 ≠ 0 ↔ c1 * b2 - c2 * b1 ≠ 0 :=
  ⟨fun h h0 ↦ h (by linear_combination -h0), fun h h0 ↦ h (by linear_combination -h0)⟩

private theorem nat_two_sq_le_cube (p : ℕ) (hp : 3 ≤ p) : 2 * (p - 1) ^ 2 ≤ (p - 1) ^ 3 := by
  calc 2 * (p - 1) ^ 2 ≤ (p - 1) * (p - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (p - 1) ^ 3 := by ring

private theorem nat_two_lin_le_cube_sub (p : ℕ) (hp : 5 ≤ p) :
    2 * (p - 1) ≤ (p - 1) ^ 3 - 2 * (p - 1) ^ 2 := by
  have : 2 * (p - 1) ^ 2 + 2 * (p - 1) ≤ (p - 1) ^ 3 := by
    have h4 : 4 ≤ p - 1 := by omega
    calc 2 * (p - 1) ^ 2 + 2 * (p - 1) ≤ 2 * (p - 1) ^ 2 + (p - 1) ^ 2 := by nlinarith
      _ = 3 * (p - 1) ^ 2 := by ring
      _ ≤ (p - 1) * (p - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (p - 1) ^ 3 := by ring
  omega

private noncomputable def mkGL3 {F : Type*} [Field F] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : F)
    (hdet : Matrix.det (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) ≠ 0) :
    GL3 F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) hdet

private theorem coe_mkGL3 {F : Type*} [Field F] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : F)
    (hdet : Matrix.det (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) ≠ 0) :
    (mkGL3 a00 a01 a02 a10 a11 a12 a20 a21 a22 hdet : Mat3 F) =
      Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] := rfl

private theorem det_of_three {R : Type*} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    Matrix.det (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) =
      a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private theorem perm_of_three {R : Type*} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    Matrix.permanent (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) =
      a00 * (a11 * a22 + a12 * a21) + a01 * (a10 * a22 + a12 * a20) +
        a02 * (a10 * a21 + a11 * a20) := by
  rw [perm_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private noncomputable def permuteGL3 {F : Type*} [Field F]
    (σ τ : Equiv.Perm (Fin 3)) (N : GL3 F) : GL3 F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((N : Mat3 F).submatrix σ τ) (by
    have h1 : ((N : Mat3 F).submatrix σ τ) =
        (((N : Mat3 F).submatrix σ id)ᵀ.submatrix τ id)ᵀ := by ext r c; rfl
    rw [h1, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose, Matrix.det_permute]
    exact mul_ne_zero (Units.map (Int.castRingHom F).toMonoidHom (Equiv.Perm.sign τ)).ne_zero
      (mul_ne_zero (Units.map (Int.castRingHom F).toMonoidHom (Equiv.Perm.sign σ)).ne_zero
        (Matrix.GeneralLinearGroup.det N).ne_zero))

private theorem ent_permuteGL3 {F : Type*} [Field F] (σ τ : Equiv.Perm (Fin 3))
    (N : GL3 F) (r c : Fin 3) : ent (permuteGL3 σ τ N) r c = ent N (σ r) (τ c) := rfl

private theorem permuteGL3_inv {F : Type*} [Field F] (σ τ : Equiv.Perm (Fin 3)) (N : GL3 F) :
    permuteGL3 σ.symm τ.symm (permuteGL3 σ τ N) = N := by ext r c; simp [permuteGL3]

private theorem permuteGL3_inj {F : Type*} [Field F] (σ τ : Equiv.Perm (Fin 3))
    {N₁ N₂ : GL3 F} (h : permuteGL3 σ τ N₁ = permuteGL3 σ τ N₂) : N₁ = N₂ := by
  have h1 := congrArg (permuteGL3 σ.symm τ.symm) h; simpa [permuteGL3_inv] using h1

private theorem card_row12_perm_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter fun t ↦
      t.1 * t.2.2.2 + t.2.1 * t.2.2.1 = 0 ∧ t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0).card =
      (p - 1) ^ 3 := by
  classical
  rw [← permCount2_prime_zero p hp2, permCount2_def, eq_comm]
  refine Finset.card_bij
    (fun (B : GL2 (ZMod p)) _ ↦ (ent2 B 0 0, ent2 B 0 1, ent2 B 1 0, ent2 B 1 1))
    (fun B hB ↦ by
      rw [mem_permSet2_iff, perm_fin_two] at hB
      have hdet : ent2 B 0 0 * ent2 B 1 1 - ent2 B 0 1 * ent2 B 1 0 ≠ 0 := by
        simpa [ent2, Matrix.det_fin_two] using (Matrix.GeneralLinearGroup.det B).ne_zero
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hB, hdet⟩)
    (fun _ _ _ _ h ↦ by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨h00, h01, h10, h11⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        first | exact h00 | exact h01 | exact h10 | exact h11)
    (fun ⟨b1, b2, c1, c2⟩ ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![b1, b2], ![c1, c2]])
        (by simpa [Matrix.det_fin_two] using ht.2), ?_, rfl⟩
      rw [mem_permSet2_iff, perm_fin_two]; exact ht.1)

attribute [local instance] Classical.propDecidable in
private theorem card_col0_zero_gl3 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (P0 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → Prop) (k : ℕ)
    (hk : ∀ a00 b1 b2 c1 c2 : ZMod p,
      a00 ≠ 0 → b1 * c2 + b2 * c1 = 0 → b1 * c2 - b2 * c1 ≠ 0 →
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        fun a12 : ZMod p × ZMod p ↦ P0 a00 a12.1 a12.2 b1 b2 c1 c2).card = k) :
    ((Finset.univ : Finset (GL3 (ZMod p))).filter fun N ↦
      ent N 1 0 = 0 ∧ ent N 2 0 = 0 ∧
      ent N 1 1 * ent N 2 2 + ent N 1 2 * ent N 2 1 = 0 ∧
      P0 (ent N 0 0) (ent N 0 1) (ent N 0 2) (ent N 1 1) (ent N 1 2) (ent N 2 1) (ent N 2 2)).card =
      (p - 1) ^ 4 * k := by
  classical
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let R2 := (Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter fun t ↦
    t.1 * t.2.2.2 + t.2.1 * t.2.2.1 = 0 ∧ t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0
  have hT : (U ×ˢ R2).card = (p - 1) ^ 4 := by
    rw [Finset.card_product, card_erase_zero, card_row12_perm_zero p hp2]; ring
  let proj : GL3 (ZMod p) → ZMod p × ZMod p × ZMod p × ZMod p × ZMod p := fun N ↦
    (ent N 0 0, ent N 1 1, ent N 1 2, ent N 2 1, ent N 2 2)
  let dom := (Finset.univ : Finset (GL3 (ZMod p))).filter fun N ↦
    ent N 1 0 = 0 ∧ ent N 2 0 = 0 ∧
    ent N 1 1 * ent N 2 2 + ent N 1 2 * ent N 2 1 = 0 ∧
    P0 (ent N 0 0) (ent N 0 1) (ent N 0 2) (ent N 1 1) (ent N 1 2) (ent N 2 1) (ent N 2 2)
  have hsum := Finset.sum_fiberwise_of_maps_to (s := dom) (g := proj) (t := U ×ˢ R2)
    (f := fun _ ↦ (1 : ℕ)) (fun N hN ↦ by
      simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at hN
      have hdet := gl3_det_ne_zero N; rw [hN.1, hN.2.1] at hdet
      simp only [zero_mul, sub_zero, mul_zero, add_zero] at hdet
      simp [proj, U, R2, left_ne_zero_of_mul hdet, right_ne_zero_of_mul hdet, hN.2.2.1])
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum; change dom.card = _; rw [← hsum]
  have hfib : ∀ t ∈ U ×ˢ R2, (dom.filter fun N ↦ proj N = t).card = k := by
    rintro ⟨a00, b1, b2, c1, c2⟩ ht
    simp only [U, R2, Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht
    rw [← hk a00 b1 b2 c1 c2 ht.1.1 ht.2.1 ht.2.2]
    refine Finset.card_bij (fun N _ ↦ (ent N 0 1, ent N 0 2))
      (fun N hN ↦ by
        simp only [dom, proj, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hN
        rcases hN with ⟨⟨_, _, _, hP0⟩, h00, h11, h12, h21, h22⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [h00, h11, h12, h21, h22] at hP0)
      (fun N₁ hN₁ N₂ hN₂ h ↦ by
        simp only [dom, proj, Finset.mem_filter, Finset.mem_univ, true_and] at hN₁ hN₂
        simp only [Prod.mk.injEq] at h; rcases h with ⟨h01, h02⟩
        have hp := hN₁.2.trans hN₂.2.symm; simp only [Prod.mk.injEq] at hp
        rcases hp with ⟨h00, h11, h12, h21, h22⟩
        exact gl3_ext_entries h00 h01 h02 (hN₁.1.1.trans hN₂.1.1.symm) h11 h12
          (hN₁.1.2.1.trans hN₂.1.2.1.symm) h21 h22)
      (fun ⟨a01, a02⟩ ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        let N := mkGL3 a00 a01 a02 0 b1 b2 0 c1 c2 (by
          rw [det_of_three]; simp only [zero_mul, sub_zero, mul_zero, add_zero]
          exact mul_ne_zero ht.1.1 ht.2.2)
        refine ⟨N, ?_, ?_⟩
        · simp only [dom, proj, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          have hent : ∀ r c : Fin 3, ent N r c =
              (Matrix.of ![![a00, a01, a02], ![0, b1, b2], ![0, c1, c2]]) r c := fun r c ↦ by
            dsimp only [N, ent]; rw [coe_mkGL3]
          simp only [hent, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨⟨trivial, trivial, ht.2.1, ha⟩, trivial, trivial, trivial, trivial, trivial⟩
        · dsimp only [N, ent]; rw [coe_mkGL3]; rfl)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hT]

private theorem card_linear_ne_zero (p : ℕ) [Fact p.Prime] (α β : ZMod p) (h : α ≠ 0 ∨ β ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun x ↦ α * x.1 + β * x.2 ≠ 0).card =
      p * (p - 1) := by
  classical
  let T := (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ.erase (0 : ZMod p))
  rw [← show T.card = p * (p - 1) by simp [T, Finset.card_product, ZMod.card]]
  by_cases hα : α ≠ 0
  · refine Finset.card_bij (fun x _ ↦ (x.2, α * x.1 + β * x.2))
      (fun x hx ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [T, hx])
      (fun x₁ _ x₂ _ h12 ↦ by
        simp only [Prod.mk.injEq] at h12
        exact Prod.ext (mul_left_cancel₀ hα (by linear_combination h12.2 - β * h12.1)) h12.1) ?_
    rintro ⟨y, u⟩ hu
    simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_erase] at hu
    have heq : α * ((u - β * y) * α⁻¹) + β * y = u := by
      rw [← mul_assoc, mul_comm α, mul_assoc, mul_inv_cancel₀ hα]; ring
    exact ⟨((u - β * y) * α⁻¹, y), by simp [heq, hu.1], Prod.ext rfl heq⟩
  · have hβ : β ≠ 0 := h.resolve_left hα; have hα0 : α = 0 := not_not.mp hα
    refine Finset.card_bij (fun x _ ↦ (x.1, x.2))
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hα0, zero_mul, zero_add] at hx
        simp [T, right_ne_zero_of_mul hx])
      (fun _ _ _ _ h12 ↦ by simp only [Prod.mk.injEq] at h12; exact Prod.ext h12.1 h12.2) ?_
    rintro ⟨x1, x2⟩ hx
    simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_erase] at hx
    refine ⟨(x1, x2), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hα0, zero_mul, zero_add]
    exact mul_ne_zero hβ hx.1

/-! ### Subsection 4.2: Theorem 5 (`thm:th5`, Parts 1–4) -/

private theorem mem_primeSubPermSet_one_one_col0_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {N : GL3 (ZMod p)} (hN : N ∈ primeSubPermSet p 1 1) :
    ent N 1 0 = 0 ∧ ent N 2 0 = 0 := by
  rw [mem_primeSubPermSet_iff] at hN; have htwo : (2 : ZMod p) ≠ 0 := prime_two_ne_zero p hp2
  rcases hN with ⟨_, hlt, hge⟩
  have hP00 := subPerm_lt00 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
  have hP01 := subPerm_lt01 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
  have hP02 := subPerm_lt02 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
  have hP10 := subPerm_lt10 hlt ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
  have hP11 : ent N 0 0 * ent N 2 2 + ent N 0 2 * ent N 2 0 ≠ 0 := by
    simpa [ent, subPerm_11] using hge
  have hdetA := gl3_det_ne_zero N
  have hD00 : ent N 1 1 * ent N 2 2 - ent N 1 2 * ent N 2 1 ≠ 0 := fun hD0 ↦ by
    have hprod1 : ent N 1 1 * ent N 2 2 = 0 :=
      mul_left_cancel₀ htwo (by linear_combination hP00 + hD0)
    have hprod2 : ent N 1 2 * ent N 2 1 = 0 :=
      mul_left_cancel₀ htwo (by linear_combination hP00 - hD0)
    rcases mul_eq_zero.mp hprod1 with ha11 | ha22 <;> rcases mul_eq_zero.mp hprod2 with ha12 | ha21
    · rw [ha11, ha12] at hdetA; rw [ha12] at hP01
      simp only [zero_mul, sub_zero, add_zero] at hP01 hdetA
      rcases mul_eq_zero.mp hP01 with h | h
      · simp [h] at hdetA
      · rw [h] at hP10 hP11 hdetA; simp only [mul_zero, zero_add] at hP10 hP11 hdetA
        rcases mul_eq_zero.mp hP10 with h' | h' <;> simp [h'] at hP11 hdetA
    · rw [ha11] at hdetA; rw [ha21] at hP10 hdetA
      simp only [zero_mul, mul_zero, add_zero, sub_zero] at hP10 hdetA
      rcases mul_eq_zero.mp hP10 with h | h
      · simp [h] at hdetA
      · rw [h] at hP01 hP11 hdetA; simp only [mul_zero, zero_add] at hP01 hP11 hdetA
        rcases mul_eq_zero.mp hP01 with h' | h' <;> simp [h'] at hP11 hdetA
    · rw [ha22] at hP01 hP10 hP11 hdetA; rw [ha12] at hdetA
      simp only [mul_zero, zero_mul, zero_add, sub_zero] at hP01 hP02 hP10 hP11 hdetA
      rcases mul_eq_zero.mp hP10 with h | h
      · simp [h] at hP11
      · rw [h] at hP02 hdetA; simp only [mul_zero, zero_add] at hP02 hdetA
        rcases mul_eq_zero.mp hP02 with h' | h' <;> simp [h'] at hP01 hdetA
    · rw [ha22] at hP01 hP11; rw [ha21] at hP02
      simp only [mul_zero, zero_add] at hP01 hP02 hP11
      have hc0 : ent N 2 0 ≠ 0 := right_ne_zero_of_mul hP11
      have ha12 : ent N 1 2 = 0 := (mul_eq_zero.mp hP01).resolve_right hc0
      have ha11 : ent N 1 1 = 0 := (mul_eq_zero.mp hP02).resolve_right hc0
      simp [ha11, ha12, ha21, ha22] at hdetA
  exact ⟨mul_left_cancel₀ hD00 (by linear_combination ent N 1 1 * hP01 - ent N 1 2 * hP02),
    mul_left_cancel₀ hD00 (by linear_combination ent N 2 2 * hP02 - ent N 2 1 * hP01)⟩

/-- Structural characterization in Theorem 5, Part 1 (`thm:th5:1`): every matrix in
$G(p, 0, 2, 2)$ (`subPermClassSet p 1 0 1 1`) has zero entries in positions `(1, 0)` and
`(2, 0)` (the bottom two entries of the first column). -/
theorem mem_subPermClassSet_one_one_imp_col0_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1))}
    (hM : M ∈ subPermClassSet p 1 0 1 1) :
    (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1))) 1 0 = 0 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1))) 2 0 = 0 := by
  have hc :=
    mem_primeSubPermSet_one_one_col0_zero hp2 (mem_subPermClassSet_one_iff_toPrimeGL3.mp hM)
  exact ⟨(zmodPowOne_entry_eq_zero_iff p M 1 0).mpr hc.1,
    (zmodPowOne_entry_eq_zero_iff p M 2 0).mpr hc.2⟩

/-- **Theorem 5, Part 1** (`thm:th5:1`): for any odd prime $p$,
$g(p, 0, 2, 2) = p(p - 1)^4$ (`subPermClassCount p 1 0 1 1 = p * (p - 1) ^ 4`). -/
theorem subPermClassCount_prime_one_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    subPermClassCount p 1 0 1 1 = p * (p - 1) ^ 4 := by
  classical
  rw [subPermClassCount_one_eq_card_primeSubPermSet]
  have hset : primeSubPermSet p 1 1 =
      (Finset.univ : Finset (GL3 (ZMod p))).filter fun N ↦
        ent N 1 0 = 0 ∧ ent N 2 0 = 0 ∧
        ent N 1 1 * ent N 2 2 + ent N 1 2 * ent N 2 1 = 0 ∧
        ent N 0 1 * ent N 2 2 + ent N 0 2 * ent N 2 1 = 0 := by
    ext N; simp only [mem_primeSubPermSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hN
      rcases mem_primeSubPermSet_one_one_col0_zero hp2 (mem_primeSubPermSet_iff.mpr hN) with
        ⟨ha10, ha20⟩
      exact ⟨ha10, ha20, subPerm_lt00 hN.2.1 ((lexLt_iff _ _).mpr (Or.inl (by decide))),
        subPerm_lt10 hN.2.1 ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))⟩
    · rintro ⟨ha10, ha20, hP00, hP10⟩
      have hdetA := gl3_det_ne_zero N; rw [ha10, ha20] at hdetA
      simp only [zero_mul, sub_zero, mul_zero, add_zero] at hdetA
      have hb22_ne : ent N 2 2 ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, zero_add] at hP00; rw [h0, mul_zero, zero_sub] at hdetA
        exact hdetA (mul_eq_zero_of_right _ (neg_eq_zero.mpr hP00))
      refine ⟨by rw [perm_fin_three_ent]; simp [ha10, ha20, hP00], ?_, ?_⟩
      · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; dsimp only [ent] at *
        · rw [subPerm_00]; exact hP00
        · rw [subPerm_01]; simp [ha10, ha20]
        · rw [subPerm_02]; simp [ha10, ha20]
        · rw [subPerm_10]; exact hP10
      · dsimp only [ent] at ha20 hdetA hb22_ne
        rw [subPerm_11, ha20, mul_zero, add_zero]
        exact mul_ne_zero (left_ne_zero_of_mul hdetA) hb22_ne
  rw [hset, mul_comm]
  convert card_col0_zero_gl3 p hp2 (fun _ a01 a02 _ _ c1 c2 ↦ a01 * c2 + a02 * c1 = 0) p ?_
  intro _ b1 b2 c1 c2 _ hpermB hdetB
  have hc1 : c1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, add_zero] at hpermB; rw [h0, mul_zero, sub_zero] at hdetB; exact hdetB hpermB
  refine (Finset.card_bij (fun t _ ↦ t.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ ht₁ t₂ ht₂ h01 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact Prod.ext h01 (mul_right_cancel₀ hc1 (by linear_combination ht₁ - ht₂ - h01 * c2)))
    (fun a01 _ ↦ ⟨(a01, -(a01 * c2) * c1⁻¹), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mul_assoc, inv_mul_cancel₀ hc1]; ring, rfl⟩)).trans ?_
  simp [ZMod.card]

/-- Structural characterization in Theorem 5, Part 2 (`thm:th5:2`): every matrix in
$G(p, 0, 2, 1)$ (`subPermClassSet p 1 0 1 0`) has one of the three columns of its lower
$2 \times 3$ submatrix identically zero. -/
theorem mem_subPermClassSet_one_zero_col_forms {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1))}
    (hM : M ∈ subPermClassSet p 1 0 1 0) :
    let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
    (A 1 0 = 0 ∧ A 2 0 = 0) ∨ (A 1 1 = 0 ∧ A 2 1 = 0) ∨ (A 1 2 = 0 ∧ A 2 2 = 0) := by
  let N := toPrimeGL3 p M
  have hN := mem_primeSubPermSet_iff.mp (mem_subPermClassSet_one_iff_toPrimeGL3.mp hM)
  have htwo : (2 : ZMod p) ≠ 0 := prime_two_ne_zero p hp2
  rcases hN with ⟨_, hlt, _⟩
  have hP00 := subPerm_lt00 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
  have hP01 := subPerm_lt01 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
  have hP02 := subPerm_lt02 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
  have hdetA := gl3_det_ne_zero N
  have hcol0 : ent N 1 0 = 0 → ent N 2 0 = 0 := fun hb0 ↦ by
    rw [hb0, zero_mul, zero_add] at hP01 hP02; by_contra hc0
    have ha12 := (mul_eq_zero.mp hP01).resolve_right hc0
    have ha11 := (mul_eq_zero.mp hP02).resolve_right hc0
    dsimp only [N] at hb0 hdetA; simp [hb0, ha11, ha12] at hdetA
  have hcol0' : ent N 2 0 = 0 → ent N 1 0 = 0 := fun hc0 ↦ by
    rw [hc0, mul_zero, add_zero] at hP01 hP02; by_contra hb0
    have ha22 := (mul_eq_zero.mp hP01).resolve_left hb0
    have ha21 := (mul_eq_zero.mp hP02).resolve_left hb0
    dsimp only [N] at hc0 hdetA; simp [hc0, ha21, ha22] at hdetA
  have hcol1 : ent N 1 1 = 0 → ent N 2 1 = 0 := fun hb1 ↦ by
    rw [hb1, zero_mul, zero_add] at hP00; rw [hb1, zero_mul, add_zero] at hP02; by_contra hc1
    have ha12 := (mul_eq_zero.mp hP00).resolve_right hc1
    have ha10 := (mul_eq_zero.mp hP02).resolve_right hc1
    dsimp only [N] at hb1 hdetA; simp [hb1, ha10, ha12] at hdetA
  have hcol1' : ent N 2 1 = 0 → ent N 1 1 = 0 := fun hc1 ↦ by
    rw [hc1, mul_zero, add_zero] at hP00; rw [hc1, mul_zero, zero_add] at hP02; by_contra hb1
    have ha22 := (mul_eq_zero.mp hP00).resolve_left hb1
    have ha20 := (mul_eq_zero.mp hP02).resolve_left hb1
    dsimp only [N] at hc1 hdetA; simp [hc1, ha20, ha22] at hdetA
  have lift0 : ∀ r c, ent N r c = 0 → (M : Mat3 (ZMod (p ^ 1))) r c = 0 :=
    fun r c h ↦ (zmodPowOne_entry_eq_zero_iff p M r c).mpr h
  by_cases hb0 : ent N 1 0 = 0
  · exact Or.inl ⟨lift0 1 0 hb0, lift0 2 0 (hcol0 hb0)⟩
  · by_cases hb1 : ent N 1 1 = 0
    · exact Or.inr (Or.inl ⟨lift0 1 1 hb1, lift0 2 1 (hcol1 hb1)⟩)
    · have hc0 : ent N 2 0 ≠ 0 := fun h ↦ hb0 (hcol0' h)
      have hc1 : ent N 2 1 ≠ 0 := fun h ↦ hb1 (hcol1' h)
      have hD02 : ent N 1 0 * ent N 2 1 - ent N 1 1 * ent N 2 0 ≠ 0 := fun h0 ↦
        mul_ne_zero htwo (mul_ne_zero hb0 hc1) (by linear_combination hP02 + h0)
      exact Or.inr (Or.inr
        ⟨lift0 1 2 (mul_left_cancel₀ hD02
            (by linear_combination ent N 1 0 * hP00 - ent N 1 1 * hP01)),
         lift0 2 2 (mul_left_cancel₀ hD02
            (by linear_combination ent N 2 1 * hP01 - ent N 2 0 * hP00))⟩)

/-- First column-zero form in Theorem 5, Part 2 (`thm:th5:2`): matrices in $G(p, 0, 2, 1)$
with $a_{21} = a_{31} = 0$ have cardinality $p(p - 1)^5$. -/
theorem subPermClassCount_prime_one_zero_col0 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((subPermClassSet p 1 0 1 0).filter
      fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1)) ↦
        (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1))) 1 0 = 0 ∧
          (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1))) 2 0 = 0).card =
      p * (p - 1) ^ 5 := by
  classical
  rw [card_subPermClassSet_one_filter_eq p 1 0 _ (fun N ↦ ent N 1 0 = 0 ∧ ent N 2 0 = 0)
    (fun M ↦ and_congr (zmodPowOne_entry_eq_zero_iff p M 1 0)
      (zmodPowOne_entry_eq_zero_iff p M 2 0))]
  have hset : ((primeSubPermSet p 1 0).filter fun N ↦ ent N 1 0 = 0 ∧ ent N 2 0 = 0) =
      (Finset.univ : Finset (GL3 (ZMod p))).filter fun N ↦
        ent N 1 0 = 0 ∧ ent N 2 0 = 0 ∧
        ent N 1 1 * ent N 2 2 + ent N 1 2 * ent N 2 1 = 0 ∧
        ent N 0 1 * ent N 2 2 + ent N 0 2 * ent N 2 1 ≠ 0 := by
    ext N; simp only [mem_primeSubPermSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hlt, hge⟩, ha10, ha20⟩
      exact ⟨ha10, ha20, subPerm_lt00 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide))),
        by simpa [ent, subPerm_10] using hge⟩
    · rintro ⟨ha10, ha20, hP00, hP10⟩
      refine ⟨⟨by rw [perm_fin_three_ent]; simp [ha10, ha20, hP00], ?_,
        by simpa [ent, subPerm_10] using hP10⟩, ha10, ha20⟩
      intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; dsimp only [ent] at *
      · rw [subPerm_00]; exact hP00
      · rw [subPerm_01]; simp [ha10, ha20]
      · rw [subPerm_02]; simp [ha10, ha20]
  rw [hset]; trans ((p - 1) ^ 4 * (p * (p - 1)))
  · convert card_col0_zero_gl3 p hp2 (fun _ a01 a02 _ _ c1 c2 ↦ a01 * c2 + a02 * c1 ≠ 0)
      (p * (p - 1)) ?_
    intro _ b1 b2 c1 c2 _ hpermB hdetB
    have hc1 : c1 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, add_zero] at hpermB; rw [h0, mul_zero, sub_zero] at hdetB
      exact hdetB hpermB
    simpa only [mul_comm] using card_linear_ne_zero p c2 c1 (Or.inr hc1)
  · ring

/-- Second and third column-zero forms in Theorem 5, Part 2 (`thm:th5:2`): matrices in
$G(p, 0, 2, 1)$ with $a_{22} = a_{32} = 0$ or $a_{23} = a_{33} = 0$ each contribute
$p^2(p - 1)^4$, giving $2p^2(p - 1)^4$ in total. -/
theorem subPermClassCount_prime_one_zero_col12 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((subPermClassSet p 1 0 1 0).filter
      fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1)) ↦
        ((M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1))) 1 1 = 0 ∧
           (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1))) 2 1 = 0) ∨
          ((M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1))) 1 2 = 0 ∧
           (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1))) 2 2 = 0)).card =
      2 * p ^ 2 * (p - 1) ^ 4 := by
  classical
  let S1 := (primeSubPermSet p 1 0).filter fun N ↦ ent N 1 1 = 0 ∧ ent N 2 1 = 0
  let S2 := (primeSubPermSet p 1 0).filter fun N ↦ ent N 1 2 = 0 ∧ ent N 2 2 = 0
  rw [card_subPermClassSet_one_filter_eq p 1 0 _
    (fun N ↦ (ent N 1 1 = 0 ∧ ent N 2 1 = 0) ∨ (ent N 1 2 = 0 ∧ ent N 2 2 = 0))
    (fun M ↦ or_congr
      (and_congr (zmodPowOne_entry_eq_zero_iff p M 1 1) (zmodPowOne_entry_eq_zero_iff p M 2 1))
      (and_congr (zmodPowOne_entry_eq_zero_iff p M 1 2) (zmodPowOne_entry_eq_zero_iff p M 2 2)))]
  have hunion : ((primeSubPermSet p 1 0).filter fun N ↦
      (ent N 1 1 = 0 ∧ ent N 2 1 = 0) ∨ (ent N 1 2 = 0 ∧ ent N 2 2 = 0)) = S1 ∪ S2 := by
    ext N; simp [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro N h1 h2; simp only [S1, S2, Finset.mem_filter] at h1 h2
    have hdet := gl3_det_ne_zero N; rw [h1.2.1, h1.2.2, h2.2.1, h2.2.2] at hdet; simp at hdet
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  let swap01 : GL3 (ZMod p) → GL3 (ZMod p) :=
    permuteGL3 (Equiv.refl (Fin 3)) (Equiv.swap (0 : Fin 3) 1)
  let T0 := (Finset.univ : Finset (GL3 (ZMod p))).filter fun M ↦
    ent M 1 0 = 0 ∧ ent M 2 0 = 0 ∧
    ent M 1 1 * ent M 2 2 + ent M 1 2 * ent M 2 1 = 0 ∧ ent M 0 0 * ent M 2 2 ≠ 0
  have hS1_eq_T0 : S1.card = T0.card := by
    refine Finset.card_bij (fun N _ ↦ swap01 N) ?_
      (fun _ _ _ _ h ↦ permuteGL3_inj (Equiv.refl (Fin 3)) (Equiv.swap (0 : Fin 3) 1) h) ?_
    · intro N hN; simp only [S1, Finset.mem_filter, mem_primeSubPermSet_iff] at hN
      rcases hN with ⟨⟨_, hlt, hge⟩, ha11, ha21⟩
      have hP01 := subPerm_lt01 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
      have hP10 : ent N 0 1 * ent N 2 2 + ent N 0 2 * ent N 2 1 ≠ 0 := by
        simpa [ent, subPerm_10] using hge
      rw [ha21, mul_zero, add_zero] at hP10
      simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha11, ha21, hP01, hP10⟩
    · intro M hM; simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      rcases hM with ⟨hm10, hm20, hP00, h0022⟩
      have hswap01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have hsw : ∀ r c : Fin 3, ent (swap01 M) r c = ent M r (Equiv.swap (0 : Fin 3) 1 c) :=
        fun _ _ ↦ rfl
      refine ⟨swap01 M, ?_, by
        simpa [swap01] using
          permuteGL3_inv (Equiv.refl (Fin 3)) (Equiv.swap (0 : Fin 3) 1) M⟩
      simp only [S1, Finset.mem_filter, mem_primeSubPermSet_iff]
      refine ⟨⟨by
          rw [perm_fin_three_ent]
          simp only [hsw, Equiv.swap_apply_left, Equiv.swap_apply_right, hswap01_2,
            hm10, hm20, zero_mul, add_zero, mul_zero, zero_add]
          linear_combination ent M 0 0 * hP00, ?_, ?_⟩,
        by simp only [hsw, Equiv.swap_apply_right, hm10],
        by simp only [hsw, Equiv.swap_apply_right, hm20]⟩
      · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
        · simp only [Fin.zero_eta, subPerm_00]
          change ent (swap01 M) 1 1 * ent (swap01 M) 2 2 +
            ent (swap01 M) 1 2 * ent (swap01 M) 2 1 = 0
          simp only [hsw, Equiv.swap_apply_right, hswap01_2, hm10, hm20]; ring
        · simp only [Fin.zero_eta, Fin.mk_one, subPerm_01]
          change ent (swap01 M) 1 0 * ent (swap01 M) 2 2 +
            ent (swap01 M) 1 2 * ent (swap01 M) 2 0 = 0
          simp only [hsw, Equiv.swap_apply_left, hswap01_2]; exact hP00
        · simp only [Fin.zero_eta, Fin.reduceFinMk, subPerm_02]
          change ent (swap01 M) 1 0 * ent (swap01 M) 2 1 +
            ent (swap01 M) 1 1 * ent (swap01 M) 2 0 = 0
          simp only [hsw, Equiv.swap_apply_left, Equiv.swap_apply_right, hm10, hm20]; ring
      · simp only [subPerm_10]
        change ent (swap01 M) 0 1 * ent (swap01 M) 2 2 +
          ent (swap01 M) 0 2 * ent (swap01 M) 2 1 ≠ 0
        simp only [hsw, Equiv.swap_apply_right, hswap01_2, hm20, mul_zero, add_zero]
        exact h0022
  have hT0_card : T0.card = (p - 1) ^ 4 * p ^ 2 := by
    convert card_col0_zero_gl3 p hp2 (fun a00 _ _ _ _ _ c2 ↦ a00 * c2 ≠ 0) (p ^ 2) ?_
    intro a00 b1 b2 c1 c2 ha00 hpermB hdetB
    have hc2 : c2 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_add] at hpermB; rw [h0, mul_zero, zero_sub] at hdetB
      exact hdetB (neg_eq_zero.mpr hpermB)
    simp [mul_ne_zero ha00 hc2, Finset.card_univ, Fintype.card_prod, ZMod.card]; ring
  let swap12 : GL3 (ZMod p) → GL3 (ZMod p) :=
    permuteGL3 (Equiv.refl (Fin 3)) (Equiv.swap (1 : Fin 3) 2)
  have hswap12_mem : ∀ N, N ∈ primeSubPermSet p 1 0 → swap12 N ∈ primeSubPermSet p 1 0 := by
    intro N hN; rw [mem_primeSubPermSet_iff] at hN ⊢; rcases hN with ⟨hperm, hlt, hge⟩
    have hP00 := subPerm_lt00 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
    have hP01 := subPerm_lt01 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
    have hP02 := subPerm_lt02 hlt ((lexLt_iff _ _).mpr (Or.inl (by decide)))
    have hP10 : ent N 0 1 * ent N 2 2 + ent N 0 2 * ent N 2 1 ≠ 0 := by
      simpa [ent, subPerm_10] using hge
    have hswap12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hsw : ∀ r c : Fin 3, ent (swap12 N) r c = ent N r (Equiv.swap (1 : Fin 3) 2 c) :=
      fun _ _ ↦ rfl
    rw [perm_fin_three_ent] at hperm
    refine ⟨by
        rw [perm_fin_three_ent]
        simp only [hsw, hswap12_0, Equiv.swap_apply_left, Equiv.swap_apply_right]
        linear_combination hperm,
      ?_, ?_⟩
    · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
      · simp only [Fin.zero_eta, subPerm_00]
        change ent (swap12 N) 1 1 * ent (swap12 N) 2 2 +
          ent (swap12 N) 1 2 * ent (swap12 N) 2 1 = 0
        simp only [hsw, Equiv.swap_apply_left, Equiv.swap_apply_right]
        linear_combination hP00
      · simp only [Fin.zero_eta, Fin.mk_one, subPerm_01]
        change ent (swap12 N) 1 0 * ent (swap12 N) 2 2 +
          ent (swap12 N) 1 2 * ent (swap12 N) 2 0 = 0
        simp only [hsw, hswap12_0, Equiv.swap_apply_right]; exact hP02
      · simp only [Fin.zero_eta, Fin.reduceFinMk, subPerm_02]
        change ent (swap12 N) 1 0 * ent (swap12 N) 2 1 +
          ent (swap12 N) 1 1 * ent (swap12 N) 2 0 = 0
        simp only [hsw, hswap12_0, Equiv.swap_apply_left]; exact hP01
    · simp only [subPerm_10]
      change ent (swap12 N) 0 1 * ent (swap12 N) 2 2 +
        ent (swap12 N) 0 2 * ent (swap12 N) 2 1 ≠ 0
      simp only [hsw, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [add_comm]; exact hP10
  have hS2_eq_S1 : S2.card = S1.card := by
    refine Finset.card_bij (fun N _ ↦ swap12 N)
      (fun N hN ↦ by
        simp only [S1, S2, Finset.mem_filter] at hN ⊢; exact ⟨hswap12_mem N hN.1, hN.2⟩)
      (fun _ _ _ _ h ↦ permuteGL3_inj (Equiv.refl (Fin 3)) (Equiv.swap (1 : Fin 3) 2) h)
      (fun N hN ↦ by
        simp only [S1, S2, Finset.mem_filter] at hN ⊢
        exact ⟨swap12 N, ⟨hswap12_mem N hN.1, hN.2⟩, by
          simpa [swap12] using
            permuteGL3_inv (Equiv.refl (Fin 3)) (Equiv.swap (1 : Fin 3) 2) N⟩)
  rw [hS2_eq_S1, hS1_eq_T0, hT0_card]; ring

/-- **Theorem 5, Part 2** (`thm:th5:2`): for any odd prime $p$,
$g(p, 0, 2, 1) = (3p - 1)g(p, 0, 2, 2)$
(`subPermClassCount p 1 0 1 0 = (3 * p - 1) * subPermClassCount p 1 0 1 1`). -/
theorem subPermClassCount_prime_one_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    subPermClassCount p 1 0 1 0 = (3 * p - 1) * subPermClassCount p 1 0 1 1 := by
  classical
  have hp : Nat.Prime p := Fact.out
  let S := subPermClassSet p 1 0 1 0
  let P0 : GL3 (ZMod (p ^ 1)) → Prop := fun M ↦
    (M : Mat3 (ZMod (p ^ 1))) 1 0 = 0 ∧ (M : Mat3 (ZMod (p ^ 1))) 2 0 = 0
  let P12 : GL3 (ZMod (p ^ 1)) → Prop := fun M ↦
    ((M : Mat3 (ZMod (p ^ 1))) 1 1 = 0 ∧ (M : Mat3 (ZMod (p ^ 1))) 2 1 = 0) ∨
      ((M : Mat3 (ZMod (p ^ 1))) 1 2 = 0 ∧ (M : Mat3 (ZMod (p ^ 1))) 2 2 = 0)
  have hpart : S = S.filter P0 ∪ S.filter P12 := by
    ext M; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hM; rcases mem_subPermClassSet_one_zero_col_forms hp2 hM with h0 | h1 | h2
      · exact Or.inl ⟨hM, h0⟩
      · exact Or.inr ⟨hM, Or.inl h1⟩
      · exact Or.inr ⟨hM, Or.inr h2⟩
    · rintro (⟨hM, _⟩ | ⟨hM, _⟩) <;> exact hM
  have hdisj : Disjoint (S.filter P0) (S.filter P12) := by
    rw [Finset.disjoint_left]; intro M h1 h2; simp only [Finset.mem_filter] at h1 h2
    have hdet := gl3_det_ne_zero (toPrimeGL3 p M)
    have z := zmodPowOne_entry_eq_zero_iff p M
    rcases h1.2 with ⟨ha10, ha20⟩; rw [z] at ha10 ha20
    rcases h2.2 with ⟨ha11, ha21⟩ | ⟨ha12, ha22⟩
    · rw [z] at ha11 ha21; simp [ha10, ha20, ha11, ha21] at hdet
    · rw [z] at ha12 ha22; simp [ha10, ha20, ha12, ha22] at hdet
  have hcard_S : S.card = (S.filter P0).card + (S.filter P12).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
  dsimp only [S] at hcard_S
  rw [subPermClassCount_def, hcard_S, subPermClassCount_prime_one_zero_col0 p hp2,
    subPermClassCount_prime_one_zero_col12 p hp2, subPermClassCount_prime_one_one p hp2]
  apply Int.ofNat.inj
  change ((p * (p - 1) ^ 5 + 2 * p ^ 2 * (p - 1) ^ 4 : ℕ) : ℤ) =
    (((3 * p - 1) * (p * (p - 1) ^ 4) : ℕ) : ℤ)
  have h3p : 1 ≤ 3 * p := Nat.mul_pos (by decide) hp.pos
  zify [hp.one_lt.le, h3p]; ring

private theorem mem_primeSubPermSet_zero_two_imp {p : ℕ} [Fact p.Prime]
    {N : GL3 (ZMod p)} (hN : N ∈ primeSubPermSet p 0 2) :
    ent N 0 2 = 0 ∧ ent N 1 0 * ent N 2 1 - ent N 1 1 * ent N 2 0 = 0 := by
  rw [mem_primeSubPermSet_iff] at hN; rcases hN with ⟨hperm, hlt, hge⟩
  have hP00 := subPerm_lt00 hlt ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
  have hP01 := subPerm_lt01 hlt ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
  have hP02 : ent N 1 0 * ent N 2 1 + ent N 1 1 * ent N 2 0 ≠ 0 := by
    simpa [ent, subPerm_02] using hge
  rw [perm_fin_three_ent, hP00, hP01] at hperm; simp only [mul_zero, zero_add] at hperm
  have ha02 : ent N 0 2 = 0 := (mul_eq_zero.mp hperm).resolve_right hP02
  have hdetA := gl3_det_ne_zero N; rw [ha02] at hdetA; simp only [zero_mul, add_zero] at hdetA
  have hc2 : ent N 2 2 ≠ 0 := fun h0 ↦ by
    rw [h0] at hP00 hP01 hdetA; simp only [mul_zero, zero_add] at hP00 hP01
    simp [hP00, hP01] at hdetA
  exact ⟨ha02, mul_left_cancel₀ hc2 (by linear_combination ent N 2 1 * hP01 - ent N 2 0 * hP00)⟩

/-- Structural characterization in Theorem 5, Part 3 (`thm:th5:3`): every matrix in
$G(p, 0, 1, 3)$ (`subPermClassSet p 1 0 0 2`) satisfies $a_{13} = 0$ and
$a_{21}a_{32} - a_{22}a_{31} = 0$. -/
theorem mem_subPermClassSet_zero_two_structure {p : ℕ} [Fact p.Prime] (_hp2 : p ≠ 2)
    {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1))}
    (hM : M ∈ subPermClassSet p 1 0 0 2) :
    let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
    A 0 2 = 0 ∧ A 1 0 * A 2 1 - A 1 1 * A 2 0 = 0 := by
  rcases mem_primeSubPermSet_zero_two_imp (mem_subPermClassSet_one_iff_toPrimeGL3.mp hM) with
    ⟨ha02, hrank1⟩
  let e := zmodPowOneEquiv p
  exact ⟨(zmodPowOne_entry_eq_zero_iff p M 0 2).mpr ha02,
    e.injective (by
      rw [map_sub, map_mul, map_mul]
      change zmodPowOneEquiv p (ent M 1 0) * zmodPowOneEquiv p (ent M 2 1) -
        zmodPowOneEquiv p (ent M 1 1) * zmodPowOneEquiv p (ent M 2 0) = _
      simp only [← ent_toPrimeGL3]; rw [hrank1, map_zero])⟩

/-- **Theorem 5, Part 3** (`thm:th5:3`): for any odd prime $p$,
$g(p, 0, 1, 3) = (p - 1)g(p, 0, 2, 2)$
(`subPermClassCount p 1 0 0 2 = (p - 1) * subPermClassCount p 1 0 1 1`). -/
theorem subPermClassCount_prime_zero_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    subPermClassCount p 1 0 0 2 = (p - 1) * subPermClassCount p 1 0 1 1 := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := prime_two_ne_zero p hp2
  rw [subPermClassCount_one_eq_card_primeSubPermSet, subPermClassCount_prime_one_one p hp2]
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let T := U ×ˢ (U ×ˢ (U ×ˢ (U ×ˢ ((Finset.univ : Finset (ZMod p)) ×ˢ U))))
  rw [← show T.card = (p - 1) * (p * (p - 1) ^ 4) by
    simp only [T, U, Finset.card_product, card_erase_zero, Finset.card_univ, ZMod.card]; ring]
  refine Finset.card_bij
    (fun N _ ↦ (ent N 1 0, ent N 1 1, ent N 2 0 * (ent N 1 0)⁻¹, ent N 1 2, ent N 0 0,
      ent N 0 1 * ent N 1 0 - ent N 0 0 * ent N 1 1)) ?_ ?_ ?_
  · intro N hN; rcases mem_primeSubPermSet_zero_two_imp hN with ⟨ha02, hrank1⟩
    rw [mem_primeSubPermSet_iff] at hN
    have hP00 := subPerm_lt00 hN.2.1 ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
    have hP02 : ent N 1 0 * ent N 2 1 + ent N 1 1 * ent N 2 0 ≠ 0 := by
      simpa [ent, subPerm_02] using hN.2.2
    have hdetA := gl3_det_ne_zero N; rw [ha02] at hdetA; simp only [zero_mul, add_zero] at hdetA
    have hb0 : ent N 1 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hP02; rw [h0, zero_mul, zero_sub] at hrank1
      exact hP02 (neg_eq_zero.mp hrank1)
    have hb1 : ent N 1 1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, add_zero] at hP02; rw [h0, zero_mul, sub_zero] at hrank1; exact hP02 hrank1
    have hc0 : ent N 2 0 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, add_zero] at hP02; rw [h0, mul_zero, sub_zero] at hrank1; exact hP02 hrank1
    have hb2 : ent N 1 2 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, add_zero] at hP00
      exact (mul_eq_zero.mp hP00).elim hb1 (fun hc2 ↦ by rw [h0, hc2] at hdetA; simp at hdetA)
    have hu : ent N 0 1 * ent N 1 0 - ent N 0 0 * ent N 1 1 ≠ 0 := fun hu0 ↦ by
      apply hdetA
      have hdet_id : ent N 0 0 * (ent N 1 1 * ent N 2 2 - ent N 1 2 * ent N 2 1) -
          ent N 0 1 * (ent N 1 0 * ent N 2 2 - ent N 1 2 * ent N 2 0) =
          ent N 1 2 * (ent N 0 1 * ent N 2 0 - ent N 0 0 * ent N 2 1) -
          ent N 2 2 * (ent N 0 1 * ent N 1 0 - ent N 0 0 * ent N 1 1) := by ring
      rw [hdet_id, hu0, mul_zero, sub_zero]; apply mul_eq_zero_of_right
      exact mul_left_cancel₀ hb0 (by linear_combination ent N 2 0 * hu0 - ent N 0 0 * hrank1)
    simp [T, U, hb0, hb1, mul_ne_zero hc0 (inv_ne_zero hb0), hb2, hu]
  · intro N₁ hN₁ N₂ hN₂ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨hb0, hb1, hr, hb2, ha00, hu⟩
    rcases mem_primeSubPermSet_zero_two_imp hN₁ with ⟨ha02_1, hrk₁⟩
    rcases mem_primeSubPermSet_zero_two_imp hN₂ with ⟨ha02_2, hrk₂⟩
    rw [mem_primeSubPermSet_iff] at hN₁ hN₂
    have hP01_1 := subPerm_lt01 hN₁.2.1 ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
    have hP01_2 := subPerm_lt01 hN₂.2.1 ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
    have hP02_1 : ent N₁ 1 0 * ent N₁ 2 1 + ent N₁ 1 1 * ent N₁ 2 0 ≠ 0 := by
      simpa [ent, subPerm_02] using hN₁.2.2
    have hb0_ne : ent N₁ 1 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hP02_1; rw [h0, zero_mul, zero_sub] at hrk₁
      exact hP02_1 (neg_eq_zero.mp hrk₁)
    have ha01 : ent N₁ 0 1 = ent N₂ 0 1 := by
      rw [hb0, hb1, ha00] at hu; exact mul_right_cancel₀ (hb0 ▸ hb0_ne) (sub_left_inj.mp hu)
    have hc0 : ent N₁ 2 0 = ent N₂ 2 0 := mul_right_cancel₀ (inv_ne_zero hb0_ne) (by rw [hr, hb0])
    have hc1 : ent N₁ 2 1 = ent N₂ 2 1 := by
      rw [hb0, hb1, hc0] at hrk₁
      exact mul_left_cancel₀ (hb0 ▸ hb0_ne) (sub_left_inj.mp (hrk₁.trans hrk₂.symm))
    have hc2 : ent N₁ 2 2 = ent N₂ 2 2 := by
      rw [hb0, hb2, hc0] at hP01_1
      exact mul_left_cancel₀ (hb0 ▸ hb0_ne)
        ((add_left_inj (ent N₂ 1 2 * ent N₂ 2 0)).mp (hP01_1.trans hP01_2.symm))
    exact gl3_ext_entries ha00 ha01 (ha02_1.trans ha02_2.symm) hb0 hb1 hb2 hc0 hc1 hc2
  · rintro ⟨b0, b1, r, b2, a00, u⟩ hy
    simp only [T, U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
    rcases hy with ⟨hb0, hb1, hr, hb2, _, hu⟩
    let a01 := (u + a00 * b1) * b0⁻¹
    have ha01_eq : a01 * b0 - a00 * b1 = u := by
      dsimp only [a01]; rw [mul_assoc, inv_mul_cancel₀ hb0]; ring
    let N := mkGL3 a00 a01 0 b0 b1 b2 (r * b0) (r * b1) (-(b2 * r)) (by
      rw [det_of_three]
      have hid : a00 * (b1 * -(b2 * r) - b2 * (r * b1)) - a01 * (b0 * -(b2 * r) - b2 * (r * b0)) +
          0 * (b0 * (r * b1) - b1 * (r * b0)) = 2 * r * b2 * (a01 * b0 - a00 * b1) := by ring
      rw [hid, ha01_eq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero htwo hr) hb2) hu)
    refine ⟨N, ?_, ?_⟩
    · rw [mem_primeSubPermSet_iff]
      refine ⟨by dsimp only [N]; rw [coe_mkGL3, perm_of_three]; ring, ?_,
        by dsimp only [N]; rw [coe_mkGL3]; simp only [subPerm_02, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
           rw [show b0 * (r * b1) + b1 * (r * b0) = 2 * b0 * b1 * r by ring]
           exact mul_ne_zero (mul_ne_zero (mul_ne_zero htwo hb0) hb1) hr⟩
      intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
      all_goals dsimp only [N]; rw [coe_mkGL3]
      all_goals simp only [Fin.zero_eta, Fin.mk_one, subPerm_00, subPerm_01,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp [ent, N, coe_mkGL3, mul_assoc, mul_inv_cancel₀ hb0, ha01_eq]

/-- First case of Theorem 5, Part 4 (`thm:th5:4`): matrices in $G(p, 0, 1, 2)$ with
$a_{23}a_{33} = 0$ have cardinality $2p^2(p - 1)^4$. -/
theorem subPermClassCount_prime_zero_one_col2_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((subPermClassSet p 1 0 0 1).filter
      fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1)) ↦
        let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
        A 1 2 * A 2 2 = 0).card = 2 * p ^ 2 * (p - 1) ^ 4 := by
  classical
  rw [card_subPermClassSet_one_filter_eq p 0 1 _ (fun N ↦ ent N 1 2 * ent N 2 2 = 0)
    (fun M ↦ by dsimp only; rw [zmodPowOne_mul_eq_zero_iff p, mul_eq_zero]; rfl)]
  let S1 := (primeSubPermSet p 0 1).filter fun N ↦ ent N 2 2 = 0
  let S2 := (primeSubPermSet p 0 1).filter fun N ↦ ent N 1 2 = 0
  have hunion : ((primeSubPermSet p 0 1).filter fun N ↦ ent N 1 2 * ent N 2 2 = 0) = S1 ∪ S2 := by
    ext N; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, mul_eq_zero]; tauto
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro N h1 h2
    simp only [S1, S2, Finset.mem_filter, mem_primeSubPermSet_iff] at h1 h2
    have hP01 : ent N 1 0 * ent N 2 2 + ent N 1 2 * ent N 2 0 ≠ 0 := by
      simpa [ent, subPerm_01] using h1.1.2.2
    simp [h1.2, h2.2] at hP01
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  let trSw : GL3 (ZMod p) → GL3 (ZMod p) := fun N ↦
    mkGL3 (ent N 2 0) (ent N 1 0) (ent N 0 0)
          (ent N 2 1) (ent N 1 1) (ent N 0 1)
          (ent N 2 2) (ent N 1 2) (ent N 0 2) (by
      rw [det_of_three]
      have hdet := gl3_det_ne_zero N
      intro h0; apply hdet; linear_combination -h0)
  let trSwInv : GL3 (ZMod p) → GL3 (ZMod p) := fun M ↦
    mkGL3 (ent M 0 2) (ent M 1 2) (ent M 2 2)
          (ent M 0 1) (ent M 1 1) (ent M 2 1)
          (ent M 0 0) (ent M 1 0) (ent M 2 0) (by
      rw [det_of_three]
      have hdet := gl3_det_ne_zero M
      intro h0; apply hdet; linear_combination -h0)
  have htrSw_left : ∀ N : GL3 (ZMod p), trSwInv (trSw N) = N := fun _ ↦ by
    ext r c; fin_cases r <;> fin_cases c <;> simp [trSw, trSwInv, mkGL3, ent]
  have htrSw_right : ∀ M : GL3 (ZMod p), trSw (trSwInv M) = M := fun _ ↦ by
    ext r c; fin_cases r <;> fin_cases c <;> simp [trSw, trSwInv, mkGL3, ent]
  let T0 := (Finset.univ : Finset (GL3 (ZMod p))).filter fun M ↦
    ent M 1 0 = 0 ∧ ent M 2 0 = 0 ∧ ent M 1 1 * ent M 2 2 + ent M 1 2 * ent M 2 1 = 0 ∧ True
  have hS1_eq_T0 : S1.card = T0.card := by
    refine Finset.card_bij (fun N _ ↦ trSw N) ?_
      (fun N₁ _ N₂ _ h ↦ by
        have h' := congrArg trSwInv h; simpa [htrSw_left] using h') ?_
    · intro N hN; simp only [S1, Finset.mem_filter, mem_primeSubPermSet_iff] at hN
      rcases hN with ⟨⟨hperm, hlt, hge⟩, hc2⟩
      have hP00 := subPerm_lt00 hlt ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
      have hP01 : ent N 1 0 * ent N 2 2 + ent N 1 2 * ent N 2 0 ≠ 0 := by
        simpa [ent, subPerm_01] using hge
      rw [hc2, mul_zero, zero_add] at hP00; rw [hc2, mul_zero, zero_add] at hP01
      have hc1 : ent N 2 1 = 0 := (mul_eq_zero.mp hP00).resolve_left (left_ne_zero_of_mul hP01)
      have hc0 : ent N 2 0 ≠ 0 := right_ne_zero_of_mul hP01
      rw [perm_fin_three_ent] at hperm
      simp only [hc2, hc1, mul_zero, zero_add, add_zero] at hperm
      have hmid : ent N 0 1 * ent N 1 2 + ent N 0 2 * ent N 1 1 = 0 :=
        mul_right_cancel₀ hc0 (by linear_combination hperm)
      simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hc1, hc2, ?_, trivial⟩
      change ent N 1 1 * ent N 0 2 + ent N 0 1 * ent N 1 2 = 0
      linear_combination hmid
    · intro M hM; simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      rcases hM with ⟨hm10, hm20, hP00, _⟩
      have hdetM := gl3_det_ne_zero M; rw [hm10, hm20] at hdetM
      simp only [zero_mul, sub_zero, mul_zero, add_zero] at hdetM
      have hc1_ne : ent M 2 1 ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, add_zero] at hP00; rw [h0, mul_zero, sub_zero] at hdetM
        exact hdetM (mul_eq_zero_of_right _ hP00)
      refine ⟨trSwInv M, ?_, htrSw_right M⟩
      simp only [S1, Finset.mem_filter, mem_primeSubPermSet_iff]
      refine ⟨⟨by
          rw [perm_fin_three_ent]
          change ent M 0 2 * (ent M 1 1 * ent M 2 0 + ent M 2 1 * ent M 1 0) +
            ent M 1 2 * (ent M 0 1 * ent M 2 0 + ent M 2 1 * ent M 0 0) +
            ent M 2 2 * (ent M 0 1 * ent M 1 0 + ent M 1 1 * ent M 0 0) = 0
          rw [hm10, hm20]; simp only [mul_zero, add_zero, zero_add]
          linear_combination ent M 0 0 * hP00, ?_, ?_⟩, hm20⟩
      · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
        simp only [Fin.zero_eta, subPerm_00]
        change ent M 1 1 * ent M 2 0 + ent M 2 1 * ent M 1 0 = 0
        rw [hm10, hm20]; ring
      · simp only [subPerm_01]
        change ent M 0 1 * ent M 2 0 + ent M 2 1 * ent M 0 0 ≠ 0
        rw [hm20, mul_zero, zero_add]
        exact mul_ne_zero hc1_ne (left_ne_zero_of_mul hdetM)
  have hT0_card : T0.card = (p - 1) ^ 4 * p ^ 2 := by
    convert card_col0_zero_gl3 p hp2 (fun _ _ _ _ _ _ _ ↦ True) (p ^ 2)
      (fun _ _ _ _ _ _ _ _ ↦ by simp [Finset.card_univ, Fintype.card_prod, ZMod.card]; ring)
  let swapRow : GL3 (ZMod p) → GL3 (ZMod p) :=
    permuteGL3 (Equiv.swap (1 : Fin 3) 2) (Equiv.refl (Fin 3))
  have hswapR_mem : ∀ N, N ∈ primeSubPermSet p 0 1 → swapRow N ∈ primeSubPermSet p 0 1 := by
    intro N hN; rw [mem_primeSubPermSet_iff] at hN ⊢; rcases hN with ⟨hperm, hlt, hge⟩
    have hP00 := subPerm_lt00 hlt ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
    have hP01 : ent N 1 0 * ent N 2 2 + ent N 1 2 * ent N 2 0 ≠ 0 := by
      simpa [ent, subPerm_01] using hge
    have hswapR_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hsw : ∀ r c : Fin 3, ent (swapRow N) r c = ent N (Equiv.swap (1 : Fin 3) 2 r) c :=
      fun _ _ ↦ rfl
    rw [perm_fin_three_ent] at hperm
    refine ⟨by
        rw [perm_fin_three_ent]
        simp only [hsw, hswapR_0, Equiv.swap_apply_left, Equiv.swap_apply_right]
        linear_combination hperm,
      ?_, ?_⟩
    · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
      simp only [Fin.zero_eta, subPerm_00]
      change ent (swapRow N) 1 1 * ent (swapRow N) 2 2 +
        ent (swapRow N) 1 2 * ent (swapRow N) 2 1 = 0
      simp only [hsw, Equiv.swap_apply_left, Equiv.swap_apply_right]
      linear_combination hP00
    · simp only [subPerm_01]
      change ent (swapRow N) 1 0 * ent (swapRow N) 2 2 +
        ent (swapRow N) 1 2 * ent (swapRow N) 2 0 ≠ 0
      simp only [hsw, Equiv.swap_apply_left, Equiv.swap_apply_right]
      simpa [add_comm, mul_comm] using hP01
  have hS2_eq_S1 : S2.card = S1.card := by
    refine Finset.card_bij (fun N _ ↦ swapRow N)
      (fun N hN ↦ by
        simp only [S1, S2, Finset.mem_filter] at hN ⊢; exact ⟨hswapR_mem N hN.1, hN.2⟩)
      (fun _ _ _ _ h ↦ permuteGL3_inj (Equiv.swap (1 : Fin 3) 2) (Equiv.refl (Fin 3)) h)
      (fun N hN ↦ by
        simp only [S1, S2, Finset.mem_filter] at hN ⊢
        exact ⟨swapRow N, ⟨hswapR_mem N hN.1, hN.2⟩, by
          simpa [swapRow] using
            permuteGL3_inv (Equiv.swap (1 : Fin 3) 2) (Equiv.refl (Fin 3)) N⟩)
  rw [hS2_eq_S1, hS1_eq_T0, hT0_card]; ring

/-- Second case of Theorem 5, Part 4 (`thm:th5:4`): matrices in $G(p, 0, 1, 2)$ with
$a_{23}a_{33} \ne 0$ have cardinality $p^2(p - 1)^5$. -/
theorem subPermClassCount_prime_zero_one_col2_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((subPermClassSet p 1 0 0 1).filter
      fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1)) ↦
        let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
        A 1 2 * A 2 2 ≠ 0).card = p ^ 2 * (p - 1) ^ 5 := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := prime_two_ne_zero p hp2
  rw [card_subPermClassSet_one_filter_eq p 0 1 _ (fun N ↦ ent N 1 2 * ent N 2 2 ≠ 0)
    (fun M ↦ by
      dsimp only; exact not_congr (by rw [zmodPowOne_mul_eq_zero_iff p, mul_eq_zero]; rfl))]
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let T := (U ×ˢ (U ×ˢ (U ×ˢ (Finset.univ : Finset (ZMod p))))) ×ˢ
    (U ×ˢ ((Finset.univ : Finset (ZMod p)) ×ˢ U))
  rw [← show T.card = p ^ 2 * (p - 1) ^ 5 by
    simp only [T, U, Finset.card_product, card_erase_zero, Finset.card_univ, ZMod.card]; ring]
  let det3 : GL3 (ZMod p) → ZMod p := fun N ↦
    ent N 0 0 * (ent N 1 1 * ent N 2 2 - ent N 1 2 * ent N 2 1) -
      ent N 0 1 * (ent N 1 0 * ent N 2 2 - ent N 1 2 * ent N 2 0) +
      ent N 0 2 * (ent N 1 0 * ent N 2 1 - ent N 1 1 * ent N 2 0)
  refine Finset.card_bij
    (fun N _ ↦ ((ent N 1 2, ent N 2 2, ent N 1 1, ent N 1 0),
      (ent N 1 0 * ent N 2 2 + ent N 1 2 * ent N 2 0, ent N 0 2, det3 N))) ?_ ?_ ?_
  · intro N hN; simp only [Finset.mem_filter, mem_primeSubPermSet_iff] at hN
    rcases hN with ⟨⟨hperm, hlt, hge⟩, hb2c2⟩
    have hP00 := subPerm_lt00 hlt ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
    have hP01 : ent N 1 0 * ent N 2 2 + ent N 1 2 * ent N 2 0 ≠ 0 := by
      simpa [ent, subPerm_01] using hge
    have hdetA : det3 N ≠ 0 := gl3_det_ne_zero N
    have hb1 : ent N 1 1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hP00
      have hc1 := (mul_eq_zero.mp hP00).resolve_left (left_ne_zero_of_mul hb2c2)
      rw [perm_fin_three_ent] at hperm; simp [h0, hc1, hP01] at hperm
      simp [det3, h0, hc1, hperm] at hdetA
    simp [T, U, left_ne_zero_of_mul hb2c2, right_ne_zero_of_mul hb2c2, hb1, hP01, hdetA]
  · intro N₁ hN₁ N₂ hN₂ h; simp only [Finset.mem_filter, mem_primeSubPermSet_iff] at hN₁ hN₂
    simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨hb2, hc2, hb1, hb0⟩, ⟨hP01_eq, ha02, hdet_eq⟩⟩
    have hb2_ne := left_ne_zero_of_mul hN₁.2; have hc2_ne := right_ne_zero_of_mul hN₁.2
    have hP00_1 := subPerm_lt00 hN₁.1.2.1 ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
    have hP00_2 := subPerm_lt00 hN₂.1.2.1 ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩))
    have hc1 : ent N₁ 2 1 = ent N₂ 2 1 := mul_left_cancel₀ hb2_ne (by
      linear_combination hP00_1 - hP00_2 - hb1 * ent N₁ 2 2 - ent N₂ 1 1 * hc2 - ent N₂ 2 1 * hb2)
    have hc0 : ent N₁ 2 0 = ent N₂ 2 0 := mul_left_cancel₀ hb2_ne
      (by linear_combination hP01_eq - hb0 * ent N₁ 2 2 - ent N₂ 1 0 * hc2 - ent N₂ 2 0 * hb2)
    have hP01_ne : ent N₁ 1 0 * ent N₁ 2 2 + ent N₁ 1 2 * ent N₁ 2 0 ≠ 0 := by
      simpa [ent, subPerm_01] using hN₁.1.2.2
    have hp1 := hN₁.1.1; have hp2' := hN₂.1.1
    rw [perm_fin_three_ent, hP00_1] at hp1; rw [perm_fin_three_ent, hP00_2] at hp2'
    have ha01 : ent N₁ 0 1 = ent N₂ 0 1 := by
      rw [hb0, hb1, hb2, hc0, hc1, hc2, ha02] at hp1
      exact mul_right_cancel₀ (by rwa [hb0, hb2, hc0, hc2] at hP01_ne)
        (by linear_combination hp1 - hp2')
    have hb1_ne : ent N₁ 1 1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hP00_1
      have hc1_0 := (mul_eq_zero.mp hP00_1).resolve_left hb2_ne
      have hp1' := hN₁.1.1; rw [perm_fin_three_ent, hP00_1] at hp1'
      simp [h0, hc1_0, hP01_ne] at hp1'
      have hd := gl3_det_ne_zero N₁; simp [h0, hc1_0, hp1'] at hd
    have hD11_ne : ent N₁ 1 1 * ent N₁ 2 2 - ent N₁ 1 2 * ent N₁ 2 1 ≠ 0 := fun h0 ↦
      mul_ne_zero htwo (mul_ne_zero hb1_ne hc2_ne) (by linear_combination hP00_1 + h0)
    have ha00 : ent N₁ 0 0 = ent N₂ 0 0 := by
      dsimp only [det3] at hdet_eq; rw [hb0, hb1, hb2, hc0, hc1, hc2, ha01, ha02] at hdet_eq
      exact mul_right_cancel₀ (by rwa [hb1, hb2, hc1, hc2] at hD11_ne)
        (by linear_combination hdet_eq)
    exact gl3_ext_entries ha00 ha01 ha02 hb0 hb1 hb2 hc0 hc1 hc2
  · rintro ⟨⟨b2, c2, b1, b0⟩, ⟨p01, a02, d⟩⟩ hy
    simp only [T, U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
    rcases hy with ⟨⟨hb2, hc2, hb1⟩, ⟨hp01, _, hd⟩⟩
    let c1 := -(b1 * c2) * b2⁻¹; let c0 := (p01 - b0 * c2) * b2⁻¹
    have hP00 : b1 * c2 + b2 * c1 = 0 := by
      dsimp only [c1]; rw [← mul_assoc, mul_comm b2, mul_assoc, mul_inv_cancel₀ hb2]; ring
    have hP01 : b0 * c2 + b2 * c0 = p01 := by
      dsimp only [c0]; rw [← mul_assoc, mul_comm b2, mul_assoc, mul_inv_cancel₀ hb2]; ring
    let P02 := b0 * c1 + b1 * c0; let a01 := -(a02 * P02) * p01⁻¹
    have hperm01 : a01 * p01 + a02 * P02 = 0 := by
      dsimp only [a01]; rw [mul_assoc, inv_mul_cancel₀ hp01]; ring
    have hD11 : b1 * c2 - b2 * c1 ≠ 0 := fun h0 ↦
      mul_ne_zero htwo (mul_ne_zero hb1 hc2) (by linear_combination hP00 + h0)
    let a00 := (d + a01 * (b0 * c2 - b2 * c0) - a02 * (b0 * c1 - b1 * c0)) * (b1 * c2 - b2 * c1)⁻¹
    have hdet_val : a00 * (b1 * c2 - b2 * c1) - a01 * (b0 * c2 - b2 * c0) +
        a02 * (b0 * c1 - b1 * c0) = d := by
      dsimp only [a00]; rw [mul_assoc, inv_mul_cancel₀ hD11]; ring
    let N := mkGL3 a00 a01 a02 b0 b1 b2 c0 c1 c2 (by rw [det_of_three, hdet_val]; exact hd)
    refine ⟨N, ?_, by simp [ent, N, coe_mkGL3, det3, hP01, hdet_val]⟩
    simp only [Finset.mem_filter, mem_primeSubPermSet_iff]
    refine ⟨⟨by dsimp only [N]; rw [coe_mkGL3, perm_of_three, hP00, hP01]
                dsimp only [P02] at hperm01; linear_combination hperm01, ?_,
      by dsimp only [N]; rw [coe_mkGL3]; simpa [subPerm_01, hP01] using hp01⟩, mul_ne_zero hb2 hc2⟩
    intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
    simp only [Fin.zero_eta, subPerm_00]; exact hP00

/-- **Theorem 5, Part 4** (`thm:th5:4`): for any odd prime $p$,
$g(p, 0, 1, 2) = p(p + 1)g(p, 0, 2, 2)$
(`subPermClassCount p 1 0 0 1 = p * (p + 1) * subPermClassCount p 1 0 1 1`). -/
theorem subPermClassCount_prime_zero_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    subPermClassCount p 1 0 0 1 = p * (p + 1) * subPermClassCount p 1 0 1 1 := by
  classical
  have hp : Nat.Prime p := Fact.out
  rw [subPermClassCount_def,
    ← Finset.card_filter_add_card_filter_not
      (fun M : GL3 (ZMod (p ^ 1)) ↦
        let A := (M : Mat3 (ZMod (p ^ 1)))
        A 1 2 * A 2 2 = 0),
    subPermClassCount_prime_zero_one_col2_zero p hp2,
    subPermClassCount_prime_zero_one_col2_ne_zero p hp2,
    subPermClassCount_prime_one_one p hp2]
  zify [hp.one_lt.le]; ring

/-- First-proof partition identity for Theorem 5, Part 5 (`thm:th5:5`): for any prime $p$,
the five strata $G(p, 0, 1, 1), G(p, 0, 1, 2), G(p, 0, 1, 3), G(p, 0, 2, 1), G(p, 0, 2, 2)$
partition $G_3(p, 0)$, so their counts sum to $g_3(p, 0)$. -/
theorem subPermClassCount_prime_zero_sum (p : ℕ) [Fact p.Prime] :
    subPermClassCount p 1 0 0 0 + subPermClassCount p 1 0 0 1 +
      subPermClassCount p 1 0 0 2 + subPermClassCount p 1 0 1 0 +
      subPermClassCount p 1 0 1 1 = permCount p 0 := by
  classical
  rw [subPermClassCount_one_eq_card_primeSubPermSet,
    subPermClassCount_one_eq_card_primeSubPermSet,
    subPermClassCount_one_eq_card_primeSubPermSet,
    subPermClassCount_one_eq_card_primeSubPermSet,
    subPermClassCount_one_eq_card_primeSubPermSet, permCount_def]
  let idxSet : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}
  have hsum_idx : (idxSet.biUnion fun ij ↦ primeSubPermSet p ij.1 ij.2).card =
      (primeSubPermSet p 0 0).card + (primeSubPermSet p 0 1).card +
      (primeSubPermSet p 0 2).card + (primeSubPermSet p 1 0).card +
      (primeSubPermSet p 1 1).card := by
    rw [Finset.card_biUnion]
    · simp [idxSet, Finset.sum_insert, add_assoc]
    · rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ _
      change Disjoint (primeSubPermSet p i1 j1) (primeSubPermSet p i2 j2)
      rw [Finset.disjoint_left]; intro N hNa hNb; rw [mem_primeSubPermSet_iff] at hNa hNb
      have htot : lexLt (i1, j1) (i2, j2) ∨ lexLt (i2, j2) (i1, j1) := by
        fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;> simp_all [lexLt_iff]
      exact htot.elim (fun hab ↦ hNa.2.2 (hNb.2.1 i1 j1 hab))
        (fun hba ↦ hNb.2.2 (hNa.2.1 i2 j2 hba))
  rw [← hsum_idx]; apply congrArg Finset.card; ext N
  simp only [Finset.mem_biUnion, idxSet, Finset.mem_insert, Finset.mem_singleton,
    mem_primeSubPermSet_iff, mem_permSet_iff]
  refine ⟨fun ⟨_, _, hp0, _⟩ ↦ hp0, fun hp0 ↦ ?_⟩
  by_cases h00 : subPerm (N : Mat3 (ZMod p)) 0 0 ≠ 0
  · exact ⟨(0, 0), Or.inl rfl, hp0, fun i' j' hij ↦ by
      fin_cases i' <;> fin_cases j' <;> exact absurd hij (by decide), h00⟩
  push Not at h00
  by_cases h01 : subPerm (N : Mat3 (ZMod p)) 0 1 ≠ 0
  · exact ⟨(0, 1), Or.inr (Or.inl rfl), hp0, fun i' j' hij ↦ by
      fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
      exact h00, h01⟩
  push Not at h01
  by_cases h02 : subPerm (N : Mat3 (ZMod p)) 0 2 ≠ 0
  · exact ⟨(0, 2), Or.inr (Or.inr (Or.inl rfl)), hp0, fun i' j' hij ↦ by
      fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
      exacts [h00, h01], h02⟩
  push Not at h02
  by_cases h10 : subPerm (N : Mat3 (ZMod p)) 1 0 ≠ 0
  · exact ⟨(1, 0), Or.inr (Or.inr (Or.inr (Or.inl rfl))), hp0, fun i' j' hij ↦ by
      fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
      exacts [h00, h01, h02], h10⟩
  push Not at h10
  refine ⟨(1, 1), Or.inr (Or.inr (Or.inr (Or.inr rfl))), hp0, fun i' j' hij ↦ by
    fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
    exacts [h00, h01, h02, h10], fun h11 ↦ ?_⟩
  have hdet := gl3_det_ne_zero N
  rw [subPerm_00] at h00; rw [subPerm_01] at h01; rw [subPerm_02] at h02
  rw [subPerm_10] at h10; rw [subPerm_11] at h11
  change ent N 1 1 * ent N 2 2 + ent N 1 2 * ent N 2 1 = 0 at h00
  change ent N 1 0 * ent N 2 2 + ent N 1 2 * ent N 2 0 = 0 at h01
  change ent N 1 0 * ent N 2 1 + ent N 1 1 * ent N 2 0 = 0 at h02
  change ent N 0 1 * ent N 2 2 + ent N 0 2 * ent N 2 1 = 0 at h10
  change ent N 0 0 * ent N 2 2 + ent N 0 2 * ent N 2 0 = 0 at h11
  by_cases hc2 : ent N 2 2 = 0
  · rw [hc2] at h00 h01 h10 h11 hdet; simp only [mul_zero, zero_add] at h00 h01 h10 h11
    by_cases hc0 : ent N 2 0 = 0
    · rw [hc0] at h01 h02 h11 hdet; simp only [mul_zero, add_zero] at h02
      by_cases hc1 : ent N 2 1 = 0
      · simp [hc1] at hdet
      · simp [(mul_eq_zero.mp h00).resolve_right hc1,
          (mul_eq_zero.mp h10).resolve_right hc1] at hdet
    · simp [(mul_eq_zero.mp h01).resolve_right hc0,
        (mul_eq_zero.mp h11).resolve_right hc0] at hdet
  · have hb1 : ent N 1 1 = -(ent N 1 2 * ent N 2 1) * (ent N 2 2)⁻¹ := mul_right_cancel₀ hc2
      (by rw [mul_assoc, inv_mul_cancel₀ hc2]; linear_combination h00)
    have hb0 : ent N 1 0 = -(ent N 1 2 * ent N 2 0) * (ent N 2 2)⁻¹ := mul_right_cancel₀ hc2
      (by rw [mul_assoc, inv_mul_cancel₀ hc2]; linear_combination h01)
    have ha01 : ent N 0 1 = -(ent N 0 2 * ent N 2 1) * (ent N 2 2)⁻¹ := mul_right_cancel₀ hc2
      (by rw [mul_assoc, inv_mul_cancel₀ hc2]; linear_combination h10)
    have ha00 : ent N 0 0 = -(ent N 0 2 * ent N 2 0) * (ent N 2 2)⁻¹ := mul_right_cancel₀ hc2
      (by rw [mul_assoc, inv_mul_cancel₀ hc2]; linear_combination h11)
    apply hdet; rw [ha00, ha01, hb0, hb1]; field_simp [hc2]; ring

end Papers.arxiv_2105_03602
