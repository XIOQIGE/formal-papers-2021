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
public import Papers.arxiv_2105_03602.SubpermClasses
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent Constructive Enumeration of $G(p, 0, 1, 1)$ (Theorem 5, Part 5)

This module formalizes Subsection 4.3 (`Independent proof of Part 5 of Theorem 5`) of Ayush Bohra
and A. Satyanarayana Reddy, *Permanents of $3 \times 3$ Invertible Matrices Modulo $n$*
(`arXiv:2105.03602v1`), partitioning $G(p, 0, 1, 1)$ (`subPermClassSet p 1 0 0 0`) into five
disjoint strata according to $D_{11} = a_{22}a_{33} - a_{23}a_{32}$ and row-2/row-3 zero patterns,
and summing their cardinalities to obtain Theorem 5, Part 5 (`thm:th5:5`).

## Main declarations
- `Papers.arxiv_2105_03602.zeroZeroStratum1Set` through `zeroZeroStratum5Set`,
  `zeroZeroStratum1Count` through `zeroZeroStratum5Count`: the five disjoint strata of
  $G(p, 0, 1, 1)$ in Subsection 4.3 and their cardinalities.
- `Papers.arxiv_2105_03602.zeroZeroStratum1Count_eq` through `zeroZeroStratum5Count_eq`:
  exact cardinality formulas for each of the five strata.
- `Papers.arxiv_2105_03602.subPermClassCount_zero_zero_eq_sum_strata`,
  `subPermClassCount_zero_zero_strata_sum`: partition and algebraic sum of the five strata.
- `Papers.arxiv_2105_03602.subPermClassCount_prime_zero_zero`: **Theorem 5, Part 5**
  (`thm:th5:5`), evaluating $g(p, 0, 1, 1)$ for every odd prime $p$.

## Source correspondence
- `arXiv:2105.03602v1`, Subsection 4.2 (`subsec:gpoij`), Theorem 5, Part 5 (`thm:th5:5`).
- `arXiv:2105.03602v1`, Subsection 4.3 (`Independent proof of Part 5 of Theorem 5`).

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

private theorem card_gl2_perm_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Finset.univ.filter fun B : GL2 (ZMod p) ↦
      Matrix.permanent (B : Mat2 (ZMod p)) ≠ 0).card = (p - 1) ^ 2 * (p ^ 2 + 1) := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (GL2 (ZMod p))))
    (p := fun B ↦ Matrix.permanent (B : Mat2 (ZMod p)) = 0)
  have hset : (Finset.univ.filter fun B : GL2 (ZMod p) ↦
      Matrix.permanent (B : Mat2 (ZMod p)) = 0) = permSet2 p 0 := by
    ext B; simp [mem_permSet2_iff]
  have hzero : (Finset.univ.filter fun B : GL2 (ZMod p) ↦
      Matrix.permanent (B : Mat2 (ZMod p)) = 0).card = (p - 1) ^ 3 := by
    rw [hset, ← permCount2_def, permCount2_prime_zero p hp2]
  rw [hzero, Finset.card_univ, card_GL2_field, ZMod.card] at hcomp
  have h1 : (p ^ 2 - 1) * (p ^ 2 - p) = (p - 1) ^ 3 + (p - 1) ^ 2 * (p ^ 2 + 1) := by
    zify [hp.one_lt.le, Nat.one_le_pow 2 p hp.pos, show p ≤ p ^ 2 by nlinarith]; ring
  rw [h1] at hcomp; exact Nat.add_left_cancel hcomp

private theorem perm_three_det_identity {R : Type*} [CommRing R] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : R)
    (hperm : a0 * (b1 * c2 + b2 * c1) + a1 * (b0 * c2 + b2 * c0) + a2 * (b0 * c1 + b1 * c0) = 0) :
    (b1 * c2 + b2 * c1) *
      (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) =
      -(2 : R) * ((b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1) * a1 +
        (b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2) * a2) := by
  have ha0 : a0 * (b1 * c2 + b2 * c1) =
      -(a1 * (b0 * c2 + b2 * c0) + a2 * (b0 * c1 + b1 * c0)) := by linear_combination hperm
  calc (b1 * c2 + b2 * c1) *
        (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0))
      = (a0 * (b1 * c2 + b2 * c1)) * (b1 * c2 - b2 * c1) -
        (b1 * c2 + b2 * c1) * (a1 * (b0 * c2 - b2 * c0) - a2 * (b0 * c1 - b1 * c0)) := by ring
    _ = -(a1 * (b0 * c2 + b2 * c0) + a2 * (b0 * c1 + b1 * c0)) * (b1 * c2 - b2 * c1) -
        (b1 * c2 + b2 * c1) * (a1 * (b0 * c2 - b2 * c0) - a2 * (b0 * c1 - b1 * c0)) := by rw [ha0]
    _ = -(2 : R) * ((b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1) * a1 +
        (b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2) * a2) := by ring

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

private theorem card_first_row_of_P00_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (b0 b1 b2 c0 c1 c2 : ZMod p) (hP00 : b1 * c2 + b2 * c1 ≠ 0)
    (hC : (b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1 ≠ 0) ∨
      (b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2 ≠ 0)) :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun t ↦
      let (a0, a1, a2) := t
      a0 * (b1 * c2 + b2 * c1) + a1 * (b0 * c2 + b2 * c0) + a2 * (b0 * c1 + b1 * c0) = 0 ∧
        a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) +
          a2 * (b0 * c1 - b1 * c0) ≠ 0).card = p * (p - 1) := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := prime_two_ne_zero p hp2
  let P00 := b1 * c2 + b2 * c1; let P01 := b0 * c2 + b2 * c0; let P02 := b0 * c1 + b1 * c0
  let C1 := b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1; let C2 := b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2
  let solveA0 := fun a1 a2 : ZMod p ↦ -(a1 * P01 + a2 * P02) * P00⁻¹
  have hsolve : ∀ a1 a2, solveA0 a1 a2 * P00 + a1 * P01 + a2 * P02 = 0 := fun a1 a2 ↦ by
    dsimp only [solveA0]; rw [mul_assoc, inv_mul_cancel₀ hP00]; ring
  rw [← card_linear_ne_zero p C1 C2 hC]
  refine Finset.card_bij (fun t _ ↦ (t.2.1, t.2.2)) ?_ ?_ ?_
  · rintro ⟨a0, a1, a2⟩ ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have h0 := perm_three_det_identity a0 a1 a2 b0 b1 b2 c0 c1 c2 ht.1
    intro hC0; rw [hC0, mul_zero] at h0; exact (mul_eq_zero.mp h0).elim hP00 ht.2
  · rintro ⟨a0, a1, a2⟩ ht₁ ⟨a0', a1', a2'⟩ ht₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    simp only [Prod.mk.injEq] at h; rcases h with ⟨ha1, ha2⟩
    have ha0 : a0 = a0' := mul_right_cancel₀ hP00
      (by linear_combination ht₁.1 - ht₂.1 - P01 * ha1 - P02 * ha2)
    simp [ha0, ha1, ha2]
  · rintro ⟨a1, a2⟩ ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨(solveA0 a1 a2, a1, a2), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hsolve a1 a2, fun h0 ↦ ?_⟩
    have h1 := perm_three_det_identity (solveA0 a1 a2) a1 a2 b0 b1 b2 c0 c1 c2 (hsolve a1 a2)
    rw [h0, mul_zero] at h1; exact mul_ne_zero (neg_ne_zero.mpr htwo) ha h1.symm

attribute [local instance] Classical.propDecidable in
private theorem card_gl3_of_row12_set (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (S12 : Finset (Row12 (ZMod p)))
    (hS12 : ∀ t ∈ S12, let (b0, b1, b2, c0, c1, c2) := t
      b1 * c2 + b2 * c1 ≠ 0 ∧
        ((b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1 ≠ 0) ∨
         (b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2 ≠ 0))) :
    ((Finset.univ : Finset (GL3 (ZMod p))).filter fun M : GL3 (ZMod p) ↦
      Matrix.permanent (M : Mat3 (ZMod p)) = 0 ∧
        (ent M 1 0, ent M 1 1, ent M 1 2, ent M 2 0, ent M 2 1, ent M 2 2) ∈ S12).card =
      S12.card * (p * (p - 1)) := by
  classical
  let proj : GL3 (ZMod p) → Row12 (ZMod p) := fun M ↦
    (ent M 1 0, ent M 1 1, ent M 1 2, ent M 2 0, ent M 2 1, ent M 2 2)
  let dom := (Finset.univ : Finset (GL3 (ZMod p))).filter fun M : GL3 (ZMod p) ↦
    Matrix.permanent (M : Mat3 (ZMod p)) = 0 ∧ proj M ∈ S12
  have hsum := Finset.sum_fiberwise_of_maps_to (s := dom) (g := proj) (t := S12)
    (f := fun _ ↦ (1 : ℕ)) (fun M hM ↦ by simp only [dom, Finset.mem_filter] at hM; exact hM.2.2)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum; change dom.card = _; rw [← hsum]
  have hfib : ∀ t ∈ S12, (dom.filter fun M ↦ proj M = t).card = p * (p - 1) := by
    rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht; rcases hS12 _ ht with ⟨hP00, hC⟩
    rw [← card_first_row_of_P00_ne_zero p hp2 b0 b1 b2 c0 c1 c2 hP00 hC]
    refine Finset.card_bij (fun M _ ↦ (ent M 0 0, ent M 0 1, ent M 0 2))
      (fun M hM ↦ by
        simp only [dom, proj, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hM
        rcases hM with ⟨⟨hperm, _⟩, hb0, hb1, hb2, hc0, hc1, hc2⟩
        have hdet := gl3_det_ne_zero M
        rw [perm_fin_three_ent, hb0, hb1, hb2, hc0, hc1, hc2] at hperm
        rw [hb0, hb1, hb2, hc0, hc1, hc2] at hdet
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hperm, hdet⟩)
      (fun M₁ hM₁ M₂ hM₂ h ↦ by
        simp only [dom, proj, Finset.mem_filter, Finset.mem_univ, true_and] at hM₁ hM₂
        simp only [Prod.mk.injEq] at h; rcases h with ⟨ha0, ha1, ha2⟩
        have hp := hM₁.2.trans hM₂.2.symm; simp only [Prod.mk.injEq] at hp
        rcases hp with ⟨hb0, hb1, hb2, hc0, hc1, hc2⟩
        exact gl3_ext_entries ha0 ha1 ha2 hb0 hb1 hb2 hc0 hc1 hc2)
      (fun ⟨a0, a1, a2⟩ ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        let M := mkGL3 a0 a1 a2 b0 b1 b2 c0 c1 c2 (by rw [det_of_three]; exact ha.2)
        refine ⟨M, ?_, rfl⟩
        simp only [dom, proj, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ht⟩, rfl⟩
        change Matrix.permanent (Matrix.of ![![a0, a1, a2], ![b0, b1, b2], ![c0, c1, c2]]) = 0
        rw [perm_of_three]; exact ha.1)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private theorem card_quad_roots_ne_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (ZMod p)).filter fun r ↦ r ^ 2 + r + 1 = 0 ∧ r ≠ 1).card =
      if legendreSym p ((p : ℤ) - 3) = 1 then 2 else 0 := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := prime_two_ne_zero p hp2
  have hd_cast : (((p : ℤ) - 3 : ℤ) : ZMod p) = -(3 : ZMod p) := by push_cast; simp
  have hquad_iff : ∀ r : ZMod p,
      r ^ 2 + r + 1 = 0 ↔ (2 * r + 1) ^ 2 = (((p : ℤ) - 3 : ℤ) : ZMod p) := fun r ↦ by
    rw [hd_cast]; constructor
    · intro hr; linear_combination (4 : ZMod p) * hr
    · intro hu; apply mul_left_cancel₀ (mul_ne_zero htwo htwo); linear_combination hu
  let sqSet := (Finset.univ : Finset (ZMod p)).filter fun u ↦ u ^ 2 = (((p : ℤ) - 3 : ℤ) : ZMod p)
  have hsq_card : (sqSet.card : ℤ) = legendreSym p ((p : ℤ) - 3) + 1 := by
    have h1 := legendreSym.card_sqrts (p := p) hp2 ((p : ℤ) - 3)
    have hset : {x : ZMod p | x ^ 2 = (((p : ℤ) - 3 : ℤ) : ZMod p)}.toFinset = sqSet := by
      ext x; simp [sqSet]
    rwa [hset] at h1
  let allRoots := (Finset.univ : Finset (ZMod p)).filter fun r ↦ r ^ 2 + r + 1 = 0
  have hall_eq_sq : allRoots.card = sqSet.card := by
    refine Finset.card_bij (fun r _ ↦ 2 * r + 1)
      (fun r hr ↦ by
        dsimp only [allRoots, sqSet] at hr ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact (hquad_iff r).mp hr)
      (fun r₁ _ r₂ _ h ↦ mul_left_cancel₀ htwo (by linear_combination h)) ?_
    intro u hu; simp only [sqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let r : ZMod p := (u - 1) * (2 : ZMod p)⁻¹
    have hr_u : 2 * r + 1 = u := by dsimp only [r]; field_simp [htwo]; ring
    refine ⟨r, ?_, hr_u⟩; simp only [allRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hquad_iff r).mpr (by rw [hr_u]; exact hu)
  by_cases hleg : legendreSym p ((p : ℤ) - 3) = 1
  · simp only [hleg, ↓reduceIte]
    have hp3 : p ≠ 3 := by rintro rfl; simp at hleg
    have h1_not : (1 : ZMod p) ∉ allRoots := by
      simp only [allRoots, Finset.mem_filter, Finset.mem_univ, true_and]; intro h3
      have h3' : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h3
      have hp : Nat.Prime p := Fact.out
      exact hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp
        ((ZMod.natCast_eq_zero_iff 3 p).mp h3')).symm
    have hfilt : ((Finset.univ : Finset (ZMod p)).filter fun r ↦ r ^ 2 + r + 1 = 0 ∧ r ≠ 1) =
        allRoots := by
      ext r; simp only [allRoots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, fun h1 ↦ h1_not (by simpa [allRoots, h1] using hr)⟩⟩
    rw [hfilt, hall_eq_sq]
    exact Int.ofNat.inj (by linarith [hsq_card, hleg] : (sqSet.card : ℤ) = 2)
  · simp only [hleg, ↓reduceIte, Finset.card_eq_zero]
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hr, hr1⟩
    by_cases hp3 : p = 3
    · subst hp3
      fin_cases r <;> (first
        | exact hr1 rfl
        | exact absurd hr (by simp only [Fin.zero_eta, Fin.reduceFinMk]; decide +revert))
    · have hd0 : (((p : ℤ) - 3 : ℤ) : ZMod p) ≠ 0 := by
        rw [hd_cast]; intro h3
        have h3' : ((3 : ℕ) : ZMod p) = 0 := by push_cast; exact neg_eq_zero.mp h3
        have hp : Nat.Prime p := Fact.out
        exact hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp
          ((ZMod.natCast_eq_zero_iff 3 p).mp h3')).symm
      exact hleg ((legendreSym.eq_one_iff p hd0).mpr
        ⟨2 * r + 1, by rw [← sq]; exact ((hquad_iff r).mp hr).symm⟩)

/-! ### Subsection 4.3: Independent Proof of Part 5 of Theorem 5 -/

/-- Stratum 1 of $G(p, 0, 1, 1)$ in Subsection 4.3: $D_{11} = a_{22}a_{33} - a_{23}a_{32} = 0$. -/
noncomputable def zeroZeroStratum1Set (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1))) := by
  classical
  exact (subPermClassSet p 1 0 0 0).filter fun M ↦
    let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
    A 1 1 * A 2 2 - A 1 2 * A 2 1 = 0

/-- Cardinality of Stratum 1 ($D_{11} = 0$) of $G(p, 0, 1, 1)$. -/
noncomputable def zeroZeroStratum1Count (p : ℕ) [Fact p.Prime] : ℕ :=
  (zeroZeroStratum1Set p).card

/-- Stratum 2 of $G(p, 0, 1, 1)$ in Subsection 4.3: $D_{11} \ne 0$ and $p \mid a_{21}a_{31}$. -/
noncomputable def zeroZeroStratum2Set (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1))) := by
  classical
  exact (subPermClassSet p 1 0 0 0).filter fun M ↦
    let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
    A 1 1 * A 2 2 - A 1 2 * A 2 1 ≠ 0 ∧ A 1 0 * A 2 0 = 0

/-- Cardinality of Stratum 2 ($D_{11} \ne 0$, $p \mid a_{21}a_{31}$) of $G(p, 0, 1, 1)$. -/
noncomputable def zeroZeroStratum2Count (p : ℕ) [Fact p.Prime] : ℕ :=
  (zeroZeroStratum2Set p).card

/-- Stratum 3 of $G(p, 0, 1, 1)$ in Subsection 4.3: $D_{11} \ne 0$, $p \nmid a_{21}a_{31}$, and
$p \mid a_{22}a_{32}$ (equivalently, exactly one of $a_{22}, a_{32}$ is $0$). -/
noncomputable def zeroZeroStratum3Set (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1))) := by
  classical
  exact (subPermClassSet p 1 0 0 0).filter fun M ↦
    let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
    A 1 1 * A 2 2 - A 1 2 * A 2 1 ≠ 0 ∧ A 1 0 * A 2 0 ≠ 0 ∧ A 1 1 * A 2 1 = 0

/-- Cardinality of Stratum 3 ($D_{11} \ne 0$, $p \nmid a_{21}a_{31}$, $p \mid a_{22}a_{32}$) of
$G(p, 0, 1, 1)$. -/
noncomputable def zeroZeroStratum3Count (p : ℕ) [Fact p.Prime] : ℕ :=
  (zeroZeroStratum3Set p).card

/-- Stratum 4 of $G(p, 0, 1, 1)$ in Subsection 4.3: $D_{11} \ne 0$,
$p \nmid a_{21}a_{31}a_{22}a_{32}$, and $p \mid a_{23}a_{33}$. -/
noncomputable def zeroZeroStratum4Set (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1))) := by
  classical
  exact (subPermClassSet p 1 0 0 0).filter fun M ↦
    let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
    A 1 1 * A 2 2 - A 1 2 * A 2 1 ≠ 0 ∧ A 1 0 * A 2 0 * A 1 1 * A 2 1 ≠ 0 ∧
      A 1 2 * A 2 2 = 0

/-- Cardinality of Stratum 4 ($D_{11} \ne 0$, $p \nmid a_{21}a_{31}a_{22}a_{32}$,
$p \mid a_{23}a_{33}$) of $G(p, 0, 1, 1)$. -/
noncomputable def zeroZeroStratum4Count (p : ℕ) [Fact p.Prime] : ℕ :=
  (zeroZeroStratum4Set p).card

/-- Stratum 5 of $G(p, 0, 1, 1)$ in Subsection 4.3: $D_{11} \ne 0$ and all entries of the second
and third rows are nonzero modulo $p$. -/
noncomputable def zeroZeroStratum5Set (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ 1))) := by
  classical
  exact (subPermClassSet p 1 0 0 0).filter fun M ↦
    let A := (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 1)))
    A 1 1 * A 2 2 - A 1 2 * A 2 1 ≠ 0 ∧
      A 1 0 * A 2 0 * A 1 1 * A 2 1 * A 1 2 * A 2 2 ≠ 0

/-- Cardinality of Stratum 5 ($D_{11} \ne 0$, all entries of rows 2 and 3 nonzero) of
$G(p, 0, 1, 1)$. -/
noncomputable def zeroZeroStratum5Count (p : ℕ) [Fact p.Prime] : ℕ :=
  (zeroZeroStratum5Set p).card

private noncomputable def zeroZeroRow12Set (p : ℕ) [Fact p.Prime]
    (Q : Row12 (ZMod p) → Prop) : Finset (Row12 (ZMod p)) := by
  classical
  exact Finset.univ.filter fun t ↦
    let (b0, b1, b2, c0, c1, c2) := t
    b1 * c2 + b2 * c1 ≠ 0 ∧
      ((b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1 ≠ 0) ∨
       (b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2 ≠ 0)) ∧ Q t

private theorem card_zeroZeroRow12Set_swapRows (p : ℕ) [Fact p.Prime]
    (Q1 Q2 : Row12 (ZMod p) → Prop)
    (hQ : ∀ b0 b1 b2 c0 c1 c2, Q1 (b0, b1, b2, c0, c1, c2) ↔ Q2 (c0, c1, c2, b0, b1, b2)) :
    (zeroZeroRow12Set p Q1).card = (zeroZeroRow12Set p Q2).card := by
  classical
  refine Finset.card_bij (fun t _ ↦ (t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, t.1, t.2.1, t.2.2.1))
    ?_ (fun ⟨a, b, c, d, f, g⟩ _ ⟨a', b', c', d', f', g'⟩ _ h ↦ by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨hd, hf, hg, ha, hb, hc⟩
      simp [ha, hb, hc, hd, hf, hg]) ?_
  · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht
    simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with ⟨hP00, hC, hq⟩
    refine ⟨fun h0 ↦ hP00 (by linear_combination h0), ?_, (hQ b0 b1 b2 c0 c1 c2).mp hq⟩
    exact hC.elim (fun h1 ↦ Or.inl (fun h0 ↦ h1 (by linear_combination -h0)))
      (fun h2 ↦ Or.inr (fun h0 ↦ h2 (by linear_combination -h0)))
  · rintro ⟨c0, c1, c2, b0, b1, b2⟩ ht
    simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hP00, hC, hq⟩
    refine ⟨(b0, b1, b2, c0, c1, c2), ?_, rfl⟩
    simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h0 ↦ hP00 (by linear_combination h0), ?_, (hQ b0 b1 b2 c0 c1 c2).mpr hq⟩
    exact hC.elim (fun h1 ↦ Or.inl (fun h0 ↦ h1 (by linear_combination -h0)))
      (fun h2 ↦ Or.inr (fun h0 ↦ h2 (by linear_combination -h0)))

private theorem card_zeroZeroRow12Set_split_zero (p : ℕ) [Fact p.Prime]
    (Q : Row12 (ZMod p) → Prop) (f g : Row12 (ZMod p) → ZMod p)
    (hQ : ∀ t, Q t → f t * g t = 0)
    (hdisj : ∀ t ∈ zeroZeroRow12Set p Q, f t = 0 → g t = 0 → False)
    (hswap : ∀ b0 b1 b2 c0 c1 c2,
      (Q (b0, b1, b2, c0, c1, c2) ∧ g (b0, b1, b2, c0, c1, c2) = 0) ↔
      (Q (c0, c1, c2, b0, b1, b2) ∧ f (c0, c1, c2, b0, b1, b2) = 0)) :
    (zeroZeroRow12Set p Q).card = 2 * (zeroZeroRow12Set p fun t ↦ Q t ∧ f t = 0).card := by
  classical
  let Sf := zeroZeroRow12Set p fun t ↦ Q t ∧ f t = 0
  let Sg := zeroZeroRow12Set p fun t ↦ Q t ∧ g t = 0
  have hunion : zeroZeroRow12Set p Q = Sf ∪ Sg := by
    ext t; simp only [Sf, Sg, zeroZeroRow12Set, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, hq⟩ ↦ (mul_eq_zero.mp (hQ t hq)).elim
      (fun hf ↦ Or.inl ⟨h1, h2, hq, hf⟩) (fun hg ↦ Or.inr ⟨h1, h2, hq, hg⟩),
      fun h ↦ h.elim (fun ⟨h1, h2, hq, _⟩ ↦ ⟨h1, h2, hq⟩) (fun ⟨h1, h2, hq, _⟩ ↦ ⟨h1, h2, hq⟩)⟩
  have hdj : Disjoint Sf Sg := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Sf, Sg, zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hdisj t (by simp [zeroZeroRow12Set, h1.1, h1.2.1, h1.2.2.1]) h1.2.2.2 h2.2.2.2
  rw [hunion, Finset.card_union_of_disjoint hdj,
    card_zeroZeroRow12Set_swapRows p (fun t ↦ Q t ∧ g t = 0) (fun t ↦ Q t ∧ f t = 0) hswap,
    two_mul]

private theorem card_zeroZeroStratum_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (P : GL3 (ZMod (p ^ 1)) → Prop) [DecidablePred P] (Q : Row12 (ZMod p) → Prop)
    (hPQ : ∀ M, P M ↔ Q (ent (toPrimeGL3 p M) 1 0, ent (toPrimeGL3 p M) 1 1,
      ent (toPrimeGL3 p M) 1 2, ent (toPrimeGL3 p M) 2 0, ent (toPrimeGL3 p M) 2 1,
      ent (toPrimeGL3 p M) 2 2)) :
    ((subPermClassSet p 1 0 0 0).filter P).card = (zeroZeroRow12Set p Q).card * (p * (p - 1)) := by
  classical
  rw [card_subPermClassSet_one_filter_eq p 0 0 P
    (fun N ↦ Q (ent N 1 0, ent N 1 1, ent N 1 2, ent N 2 0, ent N 2 1, ent N 2 2)) hPQ,
    ← card_gl3_of_row12_set p hp2 (zeroZeroRow12Set p Q) (fun t ht ↦ by
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases t with ⟨b0, b1, b2, c0, c1, c2⟩; exact ⟨ht.1, ht.2.1⟩)]
  apply congrArg Finset.card; ext N
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_primeSubPermSet_iff,
    zeroZeroRow12Set]
  constructor
  · rintro ⟨⟨hperm, _, hge⟩, hQ⟩
    have hP00 : ent N 1 1 * ent N 2 2 + ent N 1 2 * ent N 2 1 ≠ 0 := by
      simpa [ent, subPerm_00] using hge
    have hdet := gl3_det_ne_zero N; have hperm' := hperm; rw [perm_fin_three_ent] at hperm'
    have hkey := perm_three_det_identity (ent N 0 0) (ent N 0 1) (ent N 0 2)
      (ent N 1 0) (ent N 1 1) (ent N 1 2) (ent N 2 0) (ent N 2 1) (ent N 2 2) hperm'
    have hC : (ent N 1 0 * ent N 1 1 * ent N 2 2 ^ 2 - ent N 1 2 ^ 2 * ent N 2 0 * ent N 2 1 ≠ 0) ∨
        (ent N 1 1 ^ 2 * ent N 2 0 * ent N 2 2 - ent N 1 0 * ent N 1 2 * ent N 2 1 ^ 2 ≠ 0) := by
      by_contra h0; push Not at h0
      rw [h0.1, h0.2, zero_mul, zero_mul, add_zero, mul_zero] at hkey
      exact mul_ne_zero hP00 hdet hkey
    exact ⟨hperm, ⟨hP00, hC, hQ⟩⟩
  · rintro ⟨hperm, hP00, _, hQ⟩
    exact ⟨⟨hperm, (fun i' j' hij ↦ by {
      fin_cases i' <;> fin_cases j' <;> exact absurd hij (by decide) }),
      by simpa [ent, subPerm_00] using hP00⟩, hQ⟩

private theorem zmodPowOne_s2_iff (p : ℕ) [Fact p.Prime] (M : GL3 (ZMod (p ^ 1))) :
    let A := (M : Mat3 (ZMod (p ^ 1)))
    (A 1 1 * A 2 2 - A 1 2 * A 2 1 ≠ 0 ∧ A 1 0 * A 2 0 = 0) ↔
      ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 2 -
        ent (toPrimeGL3 p M) 1 2 * ent (toPrimeGL3 p M) 2 1 ≠ 0 ∧
      ent (toPrimeGL3 p M) 1 0 * ent (toPrimeGL3 p M) 2 0 = 0 := by
  dsimp only; rw [zmodPowOne_det11_ne_zero_iff p M, zmodPowOne_mul_eq_zero_iff p, mul_eq_zero]; rfl

private theorem zmodPowOne_s3_iff (p : ℕ) [Fact p.Prime] (M : GL3 (ZMod (p ^ 1))) :
    let A := (M : Mat3 (ZMod (p ^ 1)))
    (A 1 1 * A 2 2 - A 1 2 * A 2 1 ≠ 0 ∧ A 1 0 * A 2 0 ≠ 0 ∧ A 1 1 * A 2 1 = 0) ↔
      ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 2 -
        ent (toPrimeGL3 p M) 1 2 * ent (toPrimeGL3 p M) 2 1 ≠ 0 ∧
      ent (toPrimeGL3 p M) 1 0 * ent (toPrimeGL3 p M) 2 0 ≠ 0 ∧
      ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 1 = 0 := by
  dsimp only; rw [zmodPowOne_det11_ne_zero_iff p M]
  refine and_congr Iff.rfl (and_congr (not_congr ?_) ?_)
  · rw [zmodPowOne_mul_eq_zero_iff p, mul_eq_zero]; rfl
  · rw [zmodPowOne_mul_eq_zero_iff p, mul_eq_zero]; rfl

private theorem zmodPowOne_s4_iff (p : ℕ) [Fact p.Prime] (M : GL3 (ZMod (p ^ 1))) :
    let A := (M : Mat3 (ZMod (p ^ 1)))
    (A 1 1 * A 2 2 - A 1 2 * A 2 1 ≠ 0 ∧
      A 1 0 * A 2 0 * A 1 1 * A 2 1 ≠ 0 ∧ A 1 2 * A 2 2 = 0) ↔
      ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 2 -
        ent (toPrimeGL3 p M) 1 2 * ent (toPrimeGL3 p M) 2 1 ≠ 0 ∧
      ent (toPrimeGL3 p M) 1 0 * ent (toPrimeGL3 p M) 2 0 *
        ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 1 ≠ 0 ∧
      ent (toPrimeGL3 p M) 1 2 * ent (toPrimeGL3 p M) 2 2 = 0 := by
  dsimp only; rw [zmodPowOne_det11_ne_zero_iff p M]
  refine and_congr Iff.rfl (and_congr (not_congr ?_) ?_)
  · simp only [map_mul, zmodPowOne_mul_eq_zero_iff p, mul_eq_zero]; rfl
  · rw [zmodPowOne_mul_eq_zero_iff p, mul_eq_zero]; rfl

private theorem zmodPowOne_s5_iff (p : ℕ) [Fact p.Prime] (M : GL3 (ZMod (p ^ 1))) :
    let A := (M : Mat3 (ZMod (p ^ 1)))
    (A 1 1 * A 2 2 - A 1 2 * A 2 1 ≠ 0 ∧
      A 1 0 * A 2 0 * A 1 1 * A 2 1 * A 1 2 * A 2 2 ≠ 0) ↔
      ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 2 -
        ent (toPrimeGL3 p M) 1 2 * ent (toPrimeGL3 p M) 2 1 ≠ 0 ∧
      ent (toPrimeGL3 p M) 1 0 * ent (toPrimeGL3 p M) 2 0 *
        ent (toPrimeGL3 p M) 1 1 * ent (toPrimeGL3 p M) 2 1 *
        ent (toPrimeGL3 p M) 1 2 * ent (toPrimeGL3 p M) 2 2 ≠ 0 := by
  dsimp only; rw [zmodPowOne_det11_ne_zero_iff p M]; refine and_congr Iff.rfl (not_congr ?_)
  simp only [map_mul, zmodPowOne_mul_eq_zero_iff p, mul_eq_zero]; rfl

/-- **Subsection 4.3, Stratum 1**: for any odd prime $p$, the number of matrices in
$G(p, 0, 1, 1)$ with $D_{11} = a_{22}a_{33} - a_{23}a_{32} = 0$ is $p^2(p - 1)^5$. -/
theorem zeroZeroStratum1Count_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    zeroZeroStratum1Count p = p ^ 2 * (p - 1) ^ 5 := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := prime_two_ne_zero p hp2
  rw [zeroZeroStratum1Count, zeroZeroStratum1Set, card_zeroZeroStratum_eq p hp2 _
    (fun ⟨_, b1, b2, _, c1, c2⟩ ↦ b1 * c2 - b2 * c1 = 0)
    (fun M ↦ not_iff_not.mp (zmodPowOne_det11_ne_zero_iff p M))]
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let T := U ×ˢ (U ×ˢ (U ×ˢ ((Finset.univ : Finset (ZMod p)) ×ˢ U)))
  have hrow : (zeroZeroRow12Set p fun ⟨_, b1, b2, _, c1, c2⟩ ↦ b1 * c2 - b2 * c1 = 0).card =
      p * (p - 1) ^ 4 := by
    rw [← show T.card = p * (p - 1) ^ 4 by
      simp only [T, U, Finset.card_product, card_erase_zero, Finset.card_univ, ZMod.card]; ring]
    refine Finset.card_bij
      (fun t _ ↦ (t.2.1, t.2.2.1, t.2.2.2.2.2, t.2.2.2.1,
        t.1 - (t.2.2.1 * t.2.2.2.1) * t.2.2.2.2.2⁻¹)) ?_ ?_ ?_
    · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hP00, hC, hD0⟩
      have h2 : (2 : ZMod p) * (b1 * c2) ≠ 0 := fun h0 ↦ hP00 (by linear_combination h0 - hD0)
      have hb1 := left_ne_zero_of_mul (right_ne_zero_of_mul h2)
      have hc2 := right_ne_zero_of_mul (right_ne_zero_of_mul h2)
      have hb2 : b2 ≠ 0 := fun h0 ↦ by simp [h0, hb1, hc2] at hD0
      have hc1_eq : c1 = (b1 * c2) * b2⁻¹ := mul_right_cancel₀ hb2
        (by rw [mul_assoc, inv_mul_cancel₀ hb2, mul_one]; linear_combination -hD0)
      have hdet02 : b0 * c2 - b2 * c0 ≠ 0 := fun h0 ↦ by
        have hC1 : b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1 = 0 := by
          rw [hc1_eq]; field_simp [hb2]; linear_combination b1 * c2 * h0
        have hC2 : b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2 = 0 := by
          rw [hc1_eq]; field_simp [hb2]; linear_combination -b1 ^ 2 * c2 * h0
        exact hC.elim (fun h ↦ h hC1) (fun h ↦ h hC2)
      have hu : b0 - (b2 * c0) * c2⁻¹ ≠ 0 := fun h0 ↦ by
        apply hdet02; have h' := congrArg (· * c2) h0; simp only [sub_mul, zero_mul] at h'
        rw [mul_assoc, inv_mul_cancel₀ hc2, mul_one] at h'; exact h'
      simp [T, U, hb1, hb2, hc2, hu]
    · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht₁ ⟨b0', b1', b2', c0', c1', c2'⟩ ht₂ h
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      simp only [Prod.mk.injEq] at h; rcases h with ⟨hb1, hb2, hc2, hc0, hb0_eq⟩
      rw [hb2, hc0, hc2] at hb0_eq; have hb0 : b0 = b0' := sub_left_inj.mp hb0_eq
      have h2' : (2 : ZMod p) * (b1 * c2) ≠ 0 := fun h0 ↦ ht₁.1 (by linear_combination h0 - ht₁.2.2)
      have hb2_ne : b2 ≠ 0 := fun h0 ↦ by
        simp [h0, left_ne_zero_of_mul (right_ne_zero_of_mul h2'),
          right_ne_zero_of_mul (right_ne_zero_of_mul h2')] at ht₁
      have hc1 : c1 = c1' := mul_left_cancel₀ hb2_ne
        (by linear_combination -ht₁.2.2 + ht₂.2.2 + hb1 * c2 + b1' * hc2 - hb2 * c1')
      simp [hb0, hb1, hb2, hc0, hc1, hc2]
    · rintro ⟨b1, b2, c2, c0, u⟩ hy
      simp only [T, U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
        true_and] at hy
      rcases hy with ⟨hb1, hb2, hc2, hu⟩
      let c1 := (b1 * c2) * b2⁻¹; let b0 := u + (b2 * c0) * c2⁻¹
      have hD0 : b1 * c2 - b2 * c1 = 0 := by
        dsimp only [c1]; rw [← mul_assoc, mul_comm b2, mul_assoc, mul_inv_cancel₀ hb2]; ring
      have hP00 : b1 * c2 + b2 * c1 ≠ 0 := by
        rw [show b1 * c2 + b2 * c1 = 2 * (b1 * c2) - (b1 * c2 - b2 * c1) by ring, hD0, sub_zero]
        exact mul_ne_zero htwo (mul_ne_zero hb1 hc2)
      have hC1 : b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1 ≠ 0 := by
        rw [show b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1 = u * b1 * c2 ^ 2 by
          dsimp only [b0, c1]; field_simp [hb2, hc2]; ring]
        exact mul_ne_zero (mul_ne_zero hu hb1) (pow_ne_zero 2 hc2)
      refine ⟨(b0, b1, b2, c0, c1, c2), ?_, by simp [b0]⟩
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hP00, Or.inl hC1, hD0⟩
  rw [hrow]; ring

/-- **Subsection 4.3, Stratum 2**: for any odd prime $p$, the number of matrices in
$G(p, 0, 1, 1)$ with $D_{11} \ne 0$ and $p \mid a_{21}a_{31}$ is $2p(p - 1)^4(p^2 + 1)$. -/
theorem zeroZeroStratum2Count_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    zeroZeroStratum2Count p = 2 * p * (p - 1) ^ 4 * (p ^ 2 + 1) := by
  classical
  rw [zeroZeroStratum2Count, zeroZeroStratum2Set, card_zeroZeroStratum_eq p hp2 _
    (fun ⟨b0, b1, b2, c0, c1, c2⟩ ↦ b1 * c2 - b2 * c1 ≠ 0 ∧ b0 * c0 = 0) (zmodPowOne_s2_iff p),
    card_zeroZeroRow12Set_split_zero p _ (fun t ↦ t.1) (fun t ↦ t.2.2.2.1)
      (fun _ h ↦ h.2)
      (fun t ht hb0 hc0 ↦ by
        simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [hb0, hc0] at ht)
      (fun b0 b1 b2 c0 c1 c2 ↦ by
        simp only []; rw [det11_swap_ne_zero]; simp only [mul_comm, and_left_comm, and_assoc])]
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let GL2Ne : Finset (GL2 (ZMod p)) :=
    Finset.univ.filter fun B ↦ Matrix.permanent (B : Mat2 (ZMod p)) ≠ 0
  have hSb0 : (zeroZeroRow12Set p fun t ↦
      (t.2.1 * t.2.2.2.2.2 - t.2.2.1 * t.2.2.2.2.1 ≠ 0 ∧ t.1 * t.2.2.2.1 = 0) ∧ t.1 = 0).card =
      (p - 1) ^ 3 * (p ^ 2 + 1) := by
    rw [← show (U ×ˢ GL2Ne).card = (p - 1) ^ 3 * (p ^ 2 + 1) by
      rw [Finset.card_product, card_erase_zero, card_gl2_perm_ne_zero p hp2]; ring]
    refine Finset.card_bij
      (fun t _ ↦ (t.2.2.2.1, if hB : t.2.1 * t.2.2.2.2.2 - t.2.2.1 * t.2.2.2.2.1 ≠ 0 then
        Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.of ![![t.2.1, t.2.2.1], ![t.2.2.2.2.1, t.2.2.2.2.2]])
          (by simpa [Matrix.det_fin_two] using hB) else 1)) ?_ ?_ ?_
    · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hP00, hC, ⟨hD11, _⟩, hb0⟩
      have hc0 : c0 ≠ 0 := fun h0 ↦ by simp [hb0, h0] at hC
      simp only [U, GL2Ne, Finset.mem_product, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, and_true]
      refine ⟨hc0, ?_⟩; rw [dite_eq_left_of_eq_true (eq_true hD11)]
      simpa [perm_fin_two] using hP00
    · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht₁ ⟨b0', b1', b2', c0', c1', c2'⟩ ht₂ h
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      simp only [Prod.mk.injEq] at h; rcases h with ⟨hc0, hB_eq⟩
      rw [dite_eq_left_of_eq_true (eq_true ht₁.2.2.1.1),
        dite_eq_left_of_eq_true (eq_true ht₂.2.2.1.1)] at hB_eq
      have hmat := congrArg (fun B : GL2 (ZMod p) ↦ (B : Mat2 (ZMod p))) hB_eq
      simp only [ht₁.2.2.2, ht₂.2.2.2, hc0,
        show b1 = b1' from congrFun (congrFun hmat 0) 0,
        show b2 = b2' from congrFun (congrFun hmat 0) 1,
        show c1 = c1' from congrFun (congrFun hmat 1) 0,
        show c2 = c2' from congrFun (congrFun hmat 1) 1]
    · rintro ⟨c0, B⟩ hy
      simp only [U, GL2Ne, Finset.mem_product, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, and_true] at hy
      rcases hy with ⟨hc0, hpermB⟩
      have hdetB : ent2 B 0 0 * ent2 B 1 1 - ent2 B 0 1 * ent2 B 1 0 ≠ 0 := by
        simpa [ent2, Matrix.det_fin_two] using (Matrix.GeneralLinearGroup.det B).ne_zero
      have hpermB' : ent2 B 0 0 * ent2 B 1 1 + ent2 B 0 1 * ent2 B 1 0 ≠ 0 := by
        simpa [ent2, perm_fin_two] using hpermB
      have hC : (-ent2 B 0 1 ^ 2 * c0 * ent2 B 1 0 ≠ 0) ∨
          (ent2 B 0 0 ^ 2 * c0 * ent2 B 1 1 ≠ 0) := by
        by_contra h0; push Not at h0
        have hb2c1 : ent2 B 0 1 * ent2 B 1 0 = 0 := by
          rcases mul_eq_zero.mp h0.1 with h1 | hb2
          · rcases mul_eq_zero.mp h1 with h2 | h0c
            · have hb01 : ent2 B 0 1 = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp h2)
              simp [hb01]
            · exact absurd h0c hc0
          · exact mul_eq_zero_of_right _ hb2
        have hb1c2 : ent2 B 0 0 * ent2 B 1 1 = 0 := by
          rcases mul_eq_zero.mp h0.2 with h1 | hc2
          · rcases mul_eq_zero.mp h1 with h2 | h0c
            · have hb00 : ent2 B 0 0 = 0 := sq_eq_zero_iff.mp h2
              simp [hb00]
            · exact absurd h0c hc0
          · exact mul_eq_zero_of_right _ hc2
        simp [hb1c2, hb2c1] at hdetB
      refine ⟨(0, ent2 B 0 0, ent2 B 0 1, c0, ent2 B 1 0, ent2 B 1 1), ?_, ?_⟩
      · simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hpermB', by simpa using hC, ⟨⟨hdetB, by simp⟩, trivial⟩⟩
      · refine Prod.ext rfl ?_; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hdetB)]
        ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hSb0]; ring

/-- **Subsection 4.3, Stratum 3**: for any odd prime $p$, the number of matrices in
$G(p, 0, 1, 1)$ with $D_{11} \ne 0$, $p \nmid a_{21}a_{31}$, and $p \mid a_{22}a_{32}$ is
$2p^2(p - 1)^5$. -/
theorem zeroZeroStratum3Count_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    zeroZeroStratum3Count p = 2 * p ^ 2 * (p - 1) ^ 5 := by
  classical
  rw [zeroZeroStratum3Count, zeroZeroStratum3Set, card_zeroZeroStratum_eq p hp2 _
    (fun ⟨b0, b1, b2, c0, c1, c2⟩ ↦ b1 * c2 - b2 * c1 ≠ 0 ∧ b0 * c0 ≠ 0 ∧ b1 * c1 = 0)
    (zmodPowOne_s3_iff p),
    card_zeroZeroRow12Set_split_zero p _ (fun t ↦ t.2.1) (fun t ↦ t.2.2.2.2.1)
      (fun _ h ↦ h.2.2)
      (fun t ht hb1 hc1 ↦ by
        simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [hb1, hc1] at ht)
      (fun b0 b1 b2 c0 c1 c2 ↦ by
        simp only []; rw [det11_swap_ne_zero]; simp only [mul_comm, and_left_comm, and_assoc])]
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let T := U ×ˢ (U ×ˢ (U ×ˢ (U ×ˢ (Finset.univ : Finset (ZMod p)))))
  have hSb1 : (zeroZeroRow12Set p fun t ↦
      (t.2.1 * t.2.2.2.2.2 - t.2.2.1 * t.2.2.2.2.1 ≠ 0 ∧ t.1 * t.2.2.2.1 ≠ 0 ∧
        t.2.1 * t.2.2.2.2.1 = 0) ∧ t.2.1 = 0).card = p * (p - 1) ^ 4 := by
    rw [← show T.card = p * (p - 1) ^ 4 by
      simp only [T, U, Finset.card_product, card_erase_zero, Finset.card_univ, ZMod.card]; ring]
    refine Finset.card_bij
      (fun t _ ↦ (t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2)) ?_ ?_ ?_
    · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hP00, _, ⟨_, hb0c0, _⟩, hb1⟩; rw [hb1, zero_mul, zero_add] at hP00
      simp [T, U, left_ne_zero_of_mul hb0c0, right_ne_zero_of_mul hb0c0,
        left_ne_zero_of_mul hP00, right_ne_zero_of_mul hP00]
    · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht₁ ⟨b0', b1', b2', c0', c1', c2'⟩ ht₂ h
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      simp only [Prod.mk.injEq] at h; rcases h with ⟨hb0, hb2, hc0, hc1, hc2⟩
      simp [hb0, ht₁.2.2.2.trans ht₂.2.2.2.symm, hb2, hc0, hc1, hc2]
    · rintro ⟨b0, b2, c0, c1, c2⟩ hy
      simp only [T, U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      rcases hy with ⟨hb0, hb2, hc0, hc1⟩
      refine ⟨(b0, 0, b2, c0, c1, c2), ?_, rfl⟩
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [mul_ne_zero hb2 hc1], Or.inl (by
        simp [mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb2) hc0) hc1]),
        ⟨⟨by simp [mul_ne_zero hb2 hc1], mul_ne_zero hb0 hc0, by simp⟩, trivial⟩⟩
  rw [hSb1]; ring

/-- **Subsection 4.3, Stratum 4**: for any odd prime $p$, the number of matrices in
$G(p, 0, 1, 1)$ with $D_{11} \ne 0$, $p \nmid a_{21}a_{31}a_{22}a_{32}$, and
$p \mid a_{23}a_{33}$ is $2p(p - 1)^6$. -/
theorem zeroZeroStratum4Count_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    zeroZeroStratum4Count p = 2 * p * (p - 1) ^ 6 := by
  classical
  rw [zeroZeroStratum4Count, zeroZeroStratum4Set, card_zeroZeroStratum_eq p hp2 _
    (fun ⟨b0, b1, b2, c0, c1, c2⟩ ↦ b1 * c2 - b2 * c1 ≠ 0 ∧ b0 * c0 * b1 * c1 ≠ 0 ∧ b2 * c2 = 0)
    (zmodPowOne_s4_iff p),
    card_zeroZeroRow12Set_split_zero p _ (fun t ↦ t.2.2.1) (fun t ↦ t.2.2.2.2.2)
      (fun _ h ↦ h.2.2)
      (fun t ht hb2 hc2 ↦ by
        simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [hb2, hc2] at ht)
      (fun b0 b1 b2 c0 c1 c2 ↦ by
        have hmul : (b0 * c0 * b1 * c1 ≠ 0) ↔ (c0 * b0 * c1 * b1 ≠ 0) := by
          simp only [ne_eq, mul_eq_zero]; tauto
        dsimp only; rw [hmul, det11_swap_ne_zero]; simp only [mul_comm, and_left_comm, and_assoc])]
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let T := U ×ˢ (U ×ˢ (U ×ˢ (U ×ˢ U)))
  have hSb2 : (zeroZeroRow12Set p fun t ↦
      (t.2.1 * t.2.2.2.2.2 - t.2.2.1 * t.2.2.2.2.1 ≠ 0 ∧
        t.1 * t.2.2.2.1 * t.2.1 * t.2.2.2.2.1 ≠ 0 ∧ t.2.2.1 * t.2.2.2.2.2 = 0) ∧
      t.2.2.1 = 0).card = (p - 1) ^ 5 := by
    rw [← show T.card = (p - 1) ^ 5 by simp only [T, U, Finset.card_product, card_erase_zero]; ring]
    refine Finset.card_bij
      (fun t _ ↦ (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2)) ?_ ?_ ?_
    · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hP00, _, ⟨_, h4, _⟩, hb2⟩; rw [hb2, zero_mul, add_zero] at hP00
      simp only [ne_eq, mul_eq_zero, not_or] at h4
      simp [T, U, h4.1.1.1, h4.1.1.2, h4.1.2, h4.2, right_ne_zero_of_mul hP00]
    · rintro ⟨b0, b1, b2, c0, c1, c2⟩ ht₁ ⟨b0', b1', b2', c0', c1', c2'⟩ ht₂ h
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      simp only [Prod.mk.injEq] at h; rcases h with ⟨hb0, hb1, hc0, hc1, hc2⟩
      simp [hb0, hb1, ht₁.2.2.2.trans ht₂.2.2.2.symm, hc0, hc1, hc2]
    · rintro ⟨b0, b1, c0, c1, c2⟩ hy
      simp only [T, U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      rcases hy with ⟨hb0, hb1, hc0, hc1, hc2⟩
      refine ⟨(b0, b1, 0, c0, c1, c2), ?_, rfl⟩
      simp only [zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [mul_ne_zero hb1 hc2], Or.inr (by
        simp [mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb1) hc0) hc2]),
        ⟨⟨by simp [mul_ne_zero hb1 hc2],
          mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hc0) hb1) hc1, by simp⟩, trivial⟩⟩
  rw [hSb2]; ring

/-- **Subsection 4.3, Stratum 5**: for any odd prime $p$, the number of matrices in
$G(p, 0, 1, 1)$ with $D_{11} \ne 0$ and all entries of the second and third rows nonzero is
$p(p - 1)^4[(p - 1)^3 - 2(p - 1)^2 - 2(p - 1)]$ if $p - 3$ is a quadratic residue modulo $p$,
and $p(p - 1)^4[(p - 1)^3 - 2(p - 1)^2]$ otherwise. -/
theorem zeroZeroStratum5Count_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    zeroZeroStratum5Count p =
      if legendreSym p ((p : ℤ) - 3) = 1 then
        p * (p - 1) ^ 4 * ((p - 1) ^ 3 - 2 * (p - 1) ^ 2 - 2 * (p - 1))
      else
        p * (p - 1) ^ 4 * ((p - 1) ^ 3 - 2 * (p - 1) ^ 2) := by
  classical
  have hp : Nat.Prime p := Fact.out; have hp3 : 3 ≤ p := by have := hp.one_lt; omega
  have htwo : (2 : ZMod p) ≠ 0 := prime_two_ne_zero p hp2
  rw [zeroZeroStratum5Count, zeroZeroStratum5Set, card_zeroZeroStratum_eq p hp2 _
    (fun ⟨b0, b1, b2, c0, c1, c2⟩ ↦
      b1 * c2 - b2 * c1 ≠ 0 ∧ b0 * c0 * b1 * c1 * b2 * c2 ≠ 0) (zmodPowOne_s5_iff p)]
  let S := zeroZeroRow12Set p fun ⟨b0, b1, b2, c0, c1, c2⟩ ↦
    b1 * c2 - b2 * c1 ≠ 0 ∧ b0 * c0 * b1 * c1 * b2 * c2 ≠ 0
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let RAll := (U.erase 1).erase (-1)
  have hRAll_card : RAll.card = p - 3 := by
    have h1 : (1 : ZMod p) ∈ U := by simp [U]
    have hm1 : (-1 : ZMod p) ∈ U.erase 1 := by
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ htwo (by linear_combination -h), neg_ne_zero.mpr one_ne_zero⟩
    rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem h1, card_erase_zero]; omega
  let RQuad := RAll.filter fun r ↦ r ^ 2 + r + 1 = 0
  have hRQuad_card : RQuad.card = if legendreSym p ((p : ℤ) - 3) = 1 then 2 else 0 := by
    have heq : RQuad =
        (Finset.univ : Finset (ZMod p)).filter fun r ↦ r ^ 2 + r + 1 = 0 ∧ r ≠ 1 := by
      ext r; simp only [RQuad, RAll, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and]
      exact ⟨fun ⟨⟨_, hr1, _⟩, hq⟩ ↦ ⟨hq, hr1⟩,
        fun ⟨hq, hr1⟩ ↦ ⟨⟨fun h ↦ by rw [h] at hq; norm_num at hq, hr1,
          by rintro rfl; norm_num at hq⟩, hq⟩⟩
    rw [heq, card_quad_roots_ne_one p hp2]
  have hC_key : ∀ b0 b1 b2 c0 c1 c2 : ZMod p,
      b1 * c2 + b2 * c1 ≠ 0 → b1 * c2 - b2 * c1 ≠ 0 →
      b0 ≠ 0 → c0 ≠ 0 → b1 ≠ 0 → c1 ≠ 0 → b2 ≠ 0 → c2 ≠ 0 →
      (((b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1 ≠ 0) ∨
       (b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2 ≠ 0)) ↔
      let r := (b2 * c1) * (b1 * c2)⁻¹
      r ^ 2 + r + 1 ≠ 0 ∨ b0 ≠ -(b1 * b2 * c0) * (b1 * c2 + b2 * c1)⁻¹) := by
    intro b0 b1 b2 c0 c1 c2 hP00 hD11 _ hc0 hb1 _ _ hc2
    let C1 := b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1; let C2 := b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2
    let r := (b2 * c1) * (b1 * c2)⁻¹
    have hr_quad : r ^ 2 + r + 1 = 0 ↔ (b1 * c2 + b2 * c1) ^ 2 - b1 * b2 * c1 * c2 = 0 := by
      dsimp only [r]; field_simp [hb1, hc2]; constructor <;> (intro h; linear_combination h)
    constructor
    · intro hC; by_cases hq : r ^ 2 + r + 1 = 0
      · refine Or.inr fun hb0_eq ↦ ?_; have hq' := hr_quad.mp hq
        have hC1 : C1 = 0 := by
          dsimp only [C1]; rw [hb0_eq]; field_simp [hP00]; linear_combination -b2 * c0 * hq'
        have hC2 : C2 = 0 := by
          dsimp only [C2]; rw [hb0_eq]; field_simp [hP00]; linear_combination b1 * c0 * hq'
        exact hC.elim (fun h ↦ h hC1) (fun h ↦ h hC2)
      · exact Or.inl hq
    · intro hor; by_contra hC0; push Not at hC0; rcases hC0 with ⟨hC1, hC2⟩
      have hid1 : c1 * C1 + c2 * C2 =
          (b1 * c2 - b2 * c1) * (b0 * c1 * c2 + c0 * (b1 * c2 + b2 * c1)) := by
        dsimp only [C1, C2]; ring
      have hid2 : b1 * C1 + b2 * C2 =
          (b1 * c2 - b2 * c1) * (b0 * (b1 * c2 + b2 * c1) + b1 * b2 * c0) := by
        dsimp only [C1, C2]; ring
      dsimp only [C1, C2] at hid1 hid2
      rw [hC1, hC2, mul_zero, mul_zero, zero_add] at hid1 hid2
      have h1 := (mul_eq_zero.mp hid1.symm).resolve_left hD11
      have h2 := (mul_eq_zero.mp hid2.symm).resolve_left hD11
      have hq' : (b1 * c2 + b2 * c1) ^ 2 - b1 * b2 * c1 * c2 = 0 :=
        mul_left_cancel₀ hc0 (by linear_combination (b1 * c2 + b2 * c1) * h1 - c1 * c2 * h2)
      rcases hor with hnq | hb0_ne
      · exact hnq (hr_quad.mpr hq')
      · apply hb0_ne; apply mul_right_cancel₀ hP00
        rw [mul_assoc, inv_mul_cancel₀ hP00]; linear_combination h2
  let proj : Row12 (ZMod p) → ZMod p × ZMod p × ZMod p × ZMod p × ZMod p := fun t ↦
    (t.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, (t.2.2.1 * t.2.2.2.2.1) * (t.2.1 * t.2.2.2.2.2)⁻¹)
  let B := U ×ˢ (U ×ˢ (U ×ˢ (U ×ˢ RAll)))
  have hsum := Finset.sum_fiberwise_of_maps_to (s := S) (g := proj) (t := B) (f := fun _ ↦ (1 : ℕ))
    (fun t ht ↦ by
      rcases t with ⟨b0, b1, b2, c0, c1, c2⟩
      simp only [S, zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        mul_eq_zero, not_or] at ht
      rcases ht with ⟨hP00, _, hD11, ⟨⟨⟨⟨_, hc0⟩, hb1⟩, hc1⟩, hb2⟩, hc2⟩
      let r := (b2 * c1) * (b1 * c2)⁻¹
      have hr0 : r ≠ 0 := mul_ne_zero (mul_ne_zero hb2 hc1) (inv_ne_zero (mul_ne_zero hb1 hc2))
      have hr1 : r ≠ 1 := fun h1 ↦ hD11 (by
        have h' := congrArg (· * (b1 * c2)) h1
        dsimp only [r] at h'
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hb1 hc2), mul_one, one_mul] at h'
        linear_combination -h')
      have hrm1 : r ≠ -1 := fun h1 ↦ hP00 (by
        have h' := congrArg (· * (b1 * c2)) h1
        dsimp only [r] at h'; rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hb1 hc2), mul_one] at h'
        linear_combination h')
      dsimp only [proj]
      simp only [B, RAll, U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hb1, hc0, hc1, hc2, hrm1, hr1, hr0⟩)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hfib : ∀ w ∈ B, (S.filter fun t ↦ proj t = w).card =
      if w.2.2.2.2 ^ 2 + w.2.2.2.2 + 1 = 0 then p - 2 else p - 1 := by
    rintro ⟨b1, c0, c1, c2, r⟩ hw
    simp only [B, RAll, U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hw
    rcases hw with ⟨hb1, hc0, hc1, hc2, hrm1, hr1, hr0⟩
    let b2 := r * b1 * c2 * c1⁻¹
    have hb2 : b2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hr0 hb1) hc2) (inv_ne_zero hc1)
    have hr_eq : (b2 * c1) * (b1 * c2)⁻¹ = r := by dsimp only [b2]; field_simp [hb1, hc1, hc2]
    have hP00 : b1 * c2 + b2 * c1 ≠ 0 := by
      rw [show b1 * c2 + b2 * c1 = (b1 * c2) * (r + 1) by dsimp only [b2]; field_simp [hc1]; ring]
      exact mul_ne_zero (mul_ne_zero hb1 hc2) (fun h ↦ hrm1 (eq_neg_of_add_eq_zero_left h))
    have hD11 : b1 * c2 - b2 * c1 ≠ 0 := by
      rw [show b1 * c2 - b2 * c1 = (b1 * c2) * (1 - r) by dsimp only [b2]; field_simp [hc1]]
      exact mul_ne_zero (mul_ne_zero hb1 hc2) (sub_ne_zero.mpr hr1.symm)
    let bad := -(b1 * b2 * c0) * (b1 * c2 + b2 * c1)⁻¹
    have hbad_mem : bad ∈ U := by simp [U, bad, hb1, hb2, hc0, inv_ne_zero hP00]
    let domB := if r ^ 2 + r + 1 = 0 then U.erase bad else U
    have hdomB_card : domB.card = if r ^ 2 + r + 1 = 0 then p - 2 else p - 1 := by
      dsimp only [domB]; split_ifs
      · rw [Finset.card_erase_of_mem hbad_mem, card_erase_zero]; omega
      · exact card_erase_zero p
    rw [← hdomB_card]
    refine Finset.card_bij (fun t _ ↦ t.1) ?_ ?_ ?_
    · rintro ⟨b0, b1', b2', c0', c1', c2'⟩ ht
      simp only [S, proj, zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq, ne_eq, mul_eq_zero, not_or] at ht
      rcases ht with ⟨⟨_, hC, _, ⟨⟨⟨⟨hb0, _⟩, _⟩, _⟩, _⟩, _⟩,
        hb1_eq, hc0_eq, hc1_eq, hc2_eq, hr_eq'⟩
      rw [hb1_eq, hc0_eq, hc1_eq, hc2_eq] at hC
      rw [hb1_eq, hc1_eq, hc2_eq] at hr_eq'
      have hb2_eq : b2' = b2 := mul_right_cancel₀ hc1
        (mul_right_cancel₀ (inv_ne_zero (mul_ne_zero hb1 hc2)) (hr_eq'.trans hr_eq.symm))
      rw [hb2_eq] at hC
      have hhor := (hC_key b0 b1 b2 c0 c1 c2 hP00 hD11 hb0 hc0 hb1 hc1 hb2 hc2).mp hC
      dsimp only at hhor; rw [hr_eq] at hhor
      dsimp only [domB, bad]; split_ifs with hq
      · have hb0_ne := hhor.resolve_left (not_not.mpr hq)
        rw [neg_mul] at hb0_ne
        simp [U, hb0, hb0_ne]
      · simp [U, hb0]
    · rintro ⟨b0, b1', b2', c0', c1', c2'⟩ ht₁ ⟨b0', b1'', b2'', c0'', c1'', c2''⟩ ht₂ hb0_eq
      dsimp only at hb0_eq
      simp only [S, proj, Finset.mem_filter, Prod.mk.injEq] at ht₁ ht₂
      rcases ht₁ with ⟨_, hb1_eq, hc0_eq, hc1_eq, hc2_eq, hr1'⟩
      rcases ht₂ with ⟨_, hb1_eq', hc0_eq', hc1_eq', hc2_eq', hr2'⟩
      rw [hb1_eq, hc1_eq, hc2_eq] at hr1'; rw [hb1_eq', hc1_eq', hc2_eq'] at hr2'
      have hb2_eq : b2' = b2'' := mul_right_cancel₀ hc1
        (mul_right_cancel₀ (inv_ne_zero (mul_ne_zero hb1 hc2)) (hr1'.trans hr2'.symm))
      simp [hb0_eq, hb1_eq, hb1_eq', hb2_eq, hc0_eq, hc0_eq', hc1_eq, hc1_eq', hc2_eq, hc2_eq']
    · intro b0 hb0
      have hb0_ne : b0 ≠ 0 := by
        dsimp only [domB] at hb0
        split_ifs at hb0 <;>
          simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hb0 <;> tauto
      have hhor : r ^ 2 + r + 1 ≠ 0 ∨ b0 ≠ bad := by
        dsimp only [domB] at hb0; split_ifs at hb0 with hq
        · simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hb0
          exact Or.inr hb0.1
        · exact Or.inl hq
      have hC : (b0 * b1 * c2 ^ 2 - b2 ^ 2 * c0 * c1 ≠ 0) ∨
          (b1 ^ 2 * c0 * c2 - b0 * b2 * c1 ^ 2 ≠ 0) :=
        (hC_key b0 b1 b2 c0 c1 c2 hP00 hD11 hb0_ne hc0 hb1 hc1 hb2 hc2).mpr
          (by dsimp only; rw [hr_eq]; dsimp only [bad] at hhor; exact hhor)
      refine ⟨(b0, b1, b2, c0, c1, c2), ?_, rfl⟩
      simp only [S, proj, zeroZeroRow12Set, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq, hr_eq, and_true]
      exact ⟨hP00, hC, hD11, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hb0_ne hc0) hb1) hc1) hb2) hc2⟩
  change S.card * (p * (p - 1)) = _
  rw [← hsum, Finset.sum_congr rfl hfib]
  have hsum_ite : (∑ w ∈ B, if w.2.2.2.2 ^ 2 + w.2.2.2.2 + 1 = 0 then p - 2 else p - 1) =
      (B.filter fun w ↦ w.2.2.2.2 ^ 2 + w.2.2.2.2 + 1 = 0).card * (p - 2) +
      (B.filter fun w ↦ ¬(w.2.2.2.2 ^ 2 + w.2.2.2.2 + 1 = 0)).card * (p - 1) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hBq : (B.filter fun w ↦ w.2.2.2.2 ^ 2 + w.2.2.2.2 + 1 = 0) =
      U ×ˢ (U ×ˢ (U ×ˢ (U ×ˢ RQuad))) := by
    ext ⟨b1, c0, c1, c2, r⟩; simp [B, RQuad, Finset.mem_filter, Finset.mem_product]; tauto
  have hBnq : (B.filter fun w ↦ ¬(w.2.2.2.2 ^ 2 + w.2.2.2.2 + 1 = 0)) =
      U ×ˢ (U ×ˢ (U ×ˢ (U ×ˢ (RAll.filter fun r ↦ ¬(r ^ 2 + r + 1 = 0))))) := by
    ext ⟨b1, c0, c1, c2, r⟩; simp [B, Finset.mem_filter, Finset.mem_product]; tauto
  have hRnq_card : (RAll.filter fun r ↦ ¬(r ^ 2 + r + 1 = 0)).card =
      (p - 3) - if legendreSym p ((p : ℤ) - 3) = 1 then 2 else 0 := by
    have hcomp :=
      Finset.card_filter_add_card_filter_not (s := RAll) (p := fun r ↦ r ^ 2 + r + 1 = 0)
    rw [hRAll_card, hRQuad_card] at hcomp; omega
  rw [hsum_ite, hBq, hBnq, Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_product, card_erase_zero, hRQuad_card, hRnq_card]
  by_cases hleg : legendreSym p ((p : ℤ) - 3) = 1
  · simp only [hleg, ↓reduceIte]
    have hp5 : 5 ≤ p := by
      have hp_ne3 : p ≠ 3 := by rintro rfl; simp at hleg
      have hp_ne4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      omega
    have hsub : (((p - 1) ^ 3 - 2 * (p - 1) ^ 2 - 2 * (p - 1) : ℕ) : ℤ) =
        ((p : ℤ) - 1) ^ 3 - 2 * ((p : ℤ) - 1) ^ 2 - 2 * ((p : ℤ) - 1) := by
      rw [Nat.cast_sub (nat_two_lin_le_cube_sub p hp5), Nat.cast_sub (nat_two_sq_le_cube p hp3)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    apply Int.ofNat.inj
    change (((p - 1) * ((p - 1) * ((p - 1) * ((p - 1) * 2))) * (p - 2) +
        (p - 1) * ((p - 1) * ((p - 1) * ((p - 1) * ((p - 3) - 2)))) * (p - 1)) *
        (p * (p - 1)) : ℕ) =
      ((p * (p - 1) ^ 4 * ((p - 1) ^ 3 - 2 * (p - 1) ^ 2 - 2 * (p - 1)) : ℕ) : ℤ)
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p),
      Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_sub (by omega : 2 ≤ p - 3), hsub]; ring
  · simp only [hleg, ↓reduceIte]
    have hsub : (((p - 1) ^ 3 - 2 * (p - 1) ^ 2 : ℕ) : ℤ) =
        ((p : ℤ) - 1) ^ 3 - 2 * ((p : ℤ) - 1) ^ 2 := by
      rw [Nat.cast_sub (nat_two_sq_le_cube p hp3)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    apply Int.ofNat.inj
    change (((p - 1) * ((p - 1) * ((p - 1) * ((p - 1) * 0))) * (p - 2) +
        (p - 1) * ((p - 1) * ((p - 1) * ((p - 1) * ((p - 3) - 0)))) * (p - 1)) *
        (p * (p - 1)) : ℕ) =
      ((p * (p - 1) ^ 4 * ((p - 1) ^ 3 - 2 * (p - 1) ^ 2) : ℕ) : ℤ)
    push_cast [Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p),
      Nat.cast_sub (by omega : 3 ≤ p), hsub]; ring

/-- **Subsection 4.3, Partition of $G(p, 0, 1, 1)$**: for any prime $p$,
$g(p, 0, 1, 1)$ equals the sum of the cardinalities of the five disjoint strata
in Subsection 4.3. -/
theorem subPermClassCount_zero_zero_eq_sum_strata (p : ℕ) [Fact p.Prime] :
    subPermClassCount p 1 0 0 0 =
      zeroZeroStratum1Count p + zeroZeroStratum2Count p +
        zeroZeroStratum3Count p + zeroZeroStratum4Count p +
        zeroZeroStratum5Count p := by
  classical
  rw [subPermClassCount_def, zeroZeroStratum1Count, zeroZeroStratum2Count,
    zeroZeroStratum3Count, zeroZeroStratum4Count, zeroZeroStratum5Count]
  let S := subPermClassSet p 1 0 0 0
  let D : GL3 (ZMod (p ^ 1)) → ZMod (p ^ 1) := fun M ↦
    let A := (M : Mat3 (ZMod (p ^ 1))); A 1 1 * A 2 2 - A 1 2 * A 2 1
  let c0p : GL3 (ZMod (p ^ 1)) → ZMod (p ^ 1) := fun M ↦
    let A := (M : Mat3 (ZMod (p ^ 1))); A 1 0 * A 2 0
  let c1p : GL3 (ZMod (p ^ 1)) → ZMod (p ^ 1) := fun M ↦
    let A := (M : Mat3 (ZMod (p ^ 1))); A 1 1 * A 2 1
  let c2p : GL3 (ZMod (p ^ 1)) → ZMod (p ^ 1) := fun M ↦
    let A := (M : Mat3 (ZMod (p ^ 1))); A 1 2 * A 2 2
  have h1 : S.card = (zeroZeroStratum1Set p).card + (S.filter fun M ↦ D M ≠ 0).card :=
    (Finset.card_filter_add_card_filter_not (fun M ↦ D M = 0)).symm
  have h2 : (S.filter fun M ↦ D M ≠ 0).card =
      (zeroZeroStratum2Set p).card + (S.filter fun M ↦ D M ≠ 0 ∧ c0p M ≠ 0).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun M ↦ c0p M = 0)]
    refine congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_)
      <;> ext M <;> simp [zeroZeroStratum2Set, S, D, c0p] <;> tauto
  have h3 : (S.filter fun M ↦ D M ≠ 0 ∧ c0p M ≠ 0).card =
      (zeroZeroStratum3Set p).card +
        (S.filter fun M ↦ D M ≠ 0 ∧ c0p M * c1p M ≠ 0).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun M ↦ c1p M = 0)]
    refine congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_)
      <;> ext M <;>
      · dsimp only [D, c0p, c1p]
        simp only [zeroZeroStratum3Set, S, Finset.mem_filter, ne_eq, map_mul,
          zmodPowOne_mul_eq_zero_iff p, mul_eq_zero, not_or]; tauto
  have h4 : (S.filter fun M ↦ D M ≠ 0 ∧ c0p M * c1p M ≠ 0).card =
      (zeroZeroStratum4Set p).card + (zeroZeroStratum5Set p).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun M ↦ c2p M = 0)]
    refine congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_)
      <;> ext M <;>
      · dsimp only [D, c0p, c1p, c2p]
        simp only [zeroZeroStratum4Set, zeroZeroStratum5Set, S, Finset.mem_filter, ne_eq,
          map_mul, zmodPowOne_mul_eq_zero_iff p, mul_eq_zero, not_or]; tauto
  change S.card = _; omega

/-- **Subsection 4.3, Sum of the Five Strata**: for any odd prime $p$, the sum of the five
stratum formulas in Subsection 4.3 simplifies to the closed form in Theorem 5, Part 5. -/
theorem subPermClassCount_zero_zero_strata_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    zeroZeroStratum1Count p + zeroZeroStratum2Count p +
      zeroZeroStratum3Count p + zeroZeroStratum4Count p +
      zeroZeroStratum5Count p =
    if legendreSym p ((p : ℤ) - 3) = 1 then
      (p + 3) * (p ^ 2 - p + 1) * subPermClassCount p 1 0 1 1
    else
      (p ^ 3 + 2 * p ^ 2 + 1) * subPermClassCount p 1 0 1 1 := by
  have hp : Nat.Prime p := Fact.out; have hp3 : 3 ≤ p := by have := hp.one_lt; omega
  rw [zeroZeroStratum1Count_eq p hp2, zeroZeroStratum2Count_eq p hp2,
    zeroZeroStratum3Count_eq p hp2, zeroZeroStratum4Count_eq p hp2,
    zeroZeroStratum5Count_eq p hp2, subPermClassCount_prime_one_one p hp2]
  by_cases hleg : legendreSym p ((p : ℤ) - 3) = 1
  · simp only [hleg, ↓reduceIte]
    have hp5 : 5 ≤ p := by
      have hp_ne3 : p ≠ 3 := by rintro rfl; simp at hleg
      have hp_ne4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      omega
    have hsub : (((p - 1) ^ 3 - 2 * (p - 1) ^ 2 - 2 * (p - 1) : ℕ) : ℤ) =
        ((p : ℤ) - 1) ^ 3 - 2 * ((p : ℤ) - 1) ^ 2 - 2 * ((p : ℤ) - 1) := by
      rw [Nat.cast_sub (nat_two_lin_le_cube_sub p hp5), Nat.cast_sub (nat_two_sq_le_cube p hp3)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    apply Int.ofNat.inj
    change ((p ^ 2 * (p - 1) ^ 5 + 2 * p * (p - 1) ^ 4 * (p ^ 2 + 1) +
        2 * p ^ 2 * (p - 1) ^ 5 + 2 * p * (p - 1) ^ 6 +
        p * (p - 1) ^ 4 * ((p - 1) ^ 3 - 2 * (p - 1) ^ 2 - 2 * (p - 1)) : ℕ) : ℤ) =
      (((p + 3) * (p ^ 2 - p + 1) * (p * (p - 1) ^ 4) : ℕ) : ℤ)
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by nlinarith : p ≤ p ^ 2), hsub]; ring
  · simp only [hleg, ↓reduceIte]
    have hsub : (((p - 1) ^ 3 - 2 * (p - 1) ^ 2 : ℕ) : ℤ) =
        ((p : ℤ) - 1) ^ 3 - 2 * ((p : ℤ) - 1) ^ 2 := by
      rw [Nat.cast_sub (nat_two_sq_le_cube p hp3)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    apply Int.ofNat.inj
    change ((p ^ 2 * (p - 1) ^ 5 + 2 * p * (p - 1) ^ 4 * (p ^ 2 + 1) +
        2 * p ^ 2 * (p - 1) ^ 5 + 2 * p * (p - 1) ^ 6 +
        p * (p - 1) ^ 4 * ((p - 1) ^ 3 - 2 * (p - 1) ^ 2) : ℕ) : ℤ) =
      (((p ^ 3 + 2 * p ^ 2 + 1) * (p * (p - 1) ^ 4) : ℕ) : ℤ)
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), hsub]; ring

/-- **Theorem 5, Part 5** (`thm:th5:5`): for any odd prime $p$,
$g(p, 0, 1, 1) = (p + 3)(p^2 - p + 1)g(p, 0, 2, 2)$ if $p - 3$ is a quadratic residue modulo $p$,
and $(p^3 + 2p^2 + 1)g(p, 0, 2, 2)$ otherwise. -/
theorem subPermClassCount_prime_zero_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    subPermClassCount p 1 0 0 0 =
      if legendreSym p ((p : ℤ) - 3) = 1 then
        (p + 3) * (p ^ 2 - p + 1) * subPermClassCount p 1 0 1 1
      else
        (p ^ 3 + 2 * p ^ 2 + 1) * subPermClassCount p 1 0 1 1 := by
  rw [subPermClassCount_zero_zero_eq_sum_strata p,
    subPermClassCount_zero_zero_strata_sum p hp2]

end Papers.arxiv_2105_03602
