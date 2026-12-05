module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2103_16763.CyclicFibers
public import Papers.arxiv_2103_16763.Defs
public import Papers.arxiv_2103_16763.Dim4MinDist
public import Papers.arxiv_2103_16763.Dim4Unimodular

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fixed-$t$ Classification of Four-Dimensional Toric Codes (`thm:class2` and Corollary 3.3)

This module formalizes the fixed-$t$ classification of $4$-dimensional toric codes on White's
empty tetrahedra $T(s, t)$ from Section 3 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`):

* **Theorem `thm:class2` (repaired sharp classification)**
  (`isMonomialEquivalent_emptyTetrahedron_left`): for fixed $t \ge 1$ and $q \ge 3$ with
  $\gcd(s_1, t) = \gcd(s_2, t) = 1$, $C_{T(s_1, t)}$ and $C_{T(s_2, t)}$ are monomially
  equivalent if and only if
  $$s_1 \equiv \pm s_2^{\pm 1} \pmod{\gcd(t, q - 1)}$$
  (`ModPMInv (Nat.gcd t.natAbs (Fintype.card F - 1)) s₁ s₂`).
* **Source Erratum 1** (`not_paper_thm_class2_zmod13`): over $\mathbb{F}_{13}$ with $t = 8$,
  $s_1 = 1$, $s_2 = 3$, the codes $C_{T(1, 8)}$ and $C_{T(3, 8)}$ are monomially equivalent
  (since $1 \equiv -3 \pmod{\gcd(8, 12) = 4}$), even though $1 \not\equiv 3 \pmod{4}$ and
  $1 \not\equiv \pm 3^{\pm 1} \pmod{8}$, refuting the literal necessity statement of
  Theorem `thm:class2` in `arXiv:2103.16763`.
* **Corollary 3.3** (`isMonomialEquivalent_emptyTetrahedron_of_gcd_eq_one`): when
  $\gcd(t, q - 1) = 1$, all codes $C_{T(s, t)}$ are monomially equivalent.
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

/-! ### 1. Sharp classification with fixed $t$ (`thm:class2` repaired) and Corollary 3.3 -/

section FixedTClassification

variable (F : Type*) [Field F] [Fintype F]

private lemma exists_equiv_zpow_gcd_eq (t : ℤ) :
    ∃ τ : Fˣ ≃ Fˣ,
      ∀ y : Fˣ, (τ y) ^ t = y ^ ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) := by
  have hgcd_tl :
      Nat.gcd ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ).natAbs (Fintype.card F - 1) =
        Nat.gcd t.natAbs (Fintype.card F - 1) := by
    rw [Int.natAbs_natCast]
    exact Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)
  exact exists_equiv_zpow_eq_of_gcd_eq F hgcd_tl

private lemma vertex_top_ne_base {s t : ℤ} (ht : 1 ≤ t) :
    (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] ∧
      (![s, t, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] ∧
      (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have h2 := congrFun h 2; simp at h2
  · intro h; have h2 := congrFun h 2; simp at h2
  · intro h; have h1 := congrFun h 1; simp at h1; omega

private def emptyTetrahedronVerticesEquiv {s₁ s₂ t : ℤ}
    (mapPt invPt : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (hmap : mapPt ![0, 0, 0] ∈ emptyTetrahedronVertices s₂ t ∧
      mapPt ![1, 0, 0] ∈ emptyTetrahedronVertices s₂ t ∧
      mapPt ![0, 0, 1] ∈ emptyTetrahedronVertices s₂ t ∧
      mapPt ![s₁, t, 1] ∈ emptyTetrahedronVertices s₂ t)
    (hinv : invPt ![0, 0, 0] ∈ emptyTetrahedronVertices s₁ t ∧
      invPt ![1, 0, 0] ∈ emptyTetrahedronVertices s₁ t ∧
      invPt ![0, 0, 1] ∈ emptyTetrahedronVertices s₁ t ∧
      invPt ![s₂, t, 1] ∈ emptyTetrahedronVertices s₁ t)
    (hleft : invPt (mapPt ![0, 0, 0]) = ![0, 0, 0] ∧
      invPt (mapPt ![1, 0, 0]) = ![1, 0, 0] ∧
      invPt (mapPt ![0, 0, 1]) = ![0, 0, 1] ∧
      invPt (mapPt ![s₁, t, 1]) = ![s₁, t, 1])
    (hright : mapPt (invPt ![0, 0, 0]) = ![0, 0, 0] ∧
      mapPt (invPt ![1, 0, 0]) = ![1, 0, 0] ∧
      mapPt (invPt ![0, 0, 1]) = ![0, 0, 1] ∧
      mapPt (invPt ![s₂, t, 1]) = ![s₂, t, 1]) :
    emptyTetrahedronVertices s₁ t ≃ emptyTetrahedronVertices s₂ t where
  toFun p := ⟨mapPt p.1, by
    have hp := p.2
    simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h <;> rw [h]
    · exact hmap.1
    · exact hmap.2.1
    · exact hmap.2.2.1
    · exact hmap.2.2.2⟩
  invFun q := ⟨invPt q.1, by
    have hq := q.2
    simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h | h <;> rw [h]
    · exact hinv.1
    · exact hinv.2.1
    · exact hinv.2.2.1
    · exact hinv.2.2.2⟩
  left_inv := by
    rintro ⟨p, hp⟩
    apply Subtype.ext
    simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hleft.1
    · exact hleft.2.1
    · exact hleft.2.2.1
    · exact hleft.2.2.2
  right_inv := by
    rintro ⟨q, hq⟩
    apply Subtype.ext
    simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hright.1
    · exact hright.2.1
    · exact hright.2.2.1
    · exact hright.2.2.2

omit [Fintype F] in
private lemma isMonomialEquivalent_emptyTetrahedron_of_four_vertices
    {s₁ s₂ t : ℤ}
    (u : (Fin 3 → Fˣ) → Fˣ) (e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ))
    (σ : emptyTetrahedronVertices s₁ t ≃ emptyTetrahedronVertices s₂ t)
    (h0 : ∀ x : Fin 3 → Fˣ,
      (u (e.symm x) : F) * toricMonomial F ![0, 0, 0] (e.symm x) =
        toricMonomial F (σ ⟨![0, 0, 0], by simp [emptyTetrahedronVertices_def]⟩).1 x)
    (h1 : ∀ x : Fin 3 → Fˣ,
      (u (e.symm x) : F) * toricMonomial F ![1, 0, 0] (e.symm x) =
        toricMonomial F (σ ⟨![1, 0, 0], by simp [emptyTetrahedronVertices_def]⟩).1 x)
    (h2 : ∀ x : Fin 3 → Fˣ,
      (u (e.symm x) : F) * toricMonomial F ![0, 0, 1] (e.symm x) =
        toricMonomial F (σ ⟨![0, 0, 1], by simp [emptyTetrahedronVertices_def]⟩).1 x)
    (h3 : ∀ x : Fin 3 → Fˣ,
      (u (e.symm x) : F) * toricMonomial F ![s₁, t, 1] (e.symm x) =
        toricMonomial F (σ ⟨![s₁, t, 1], by simp [emptyTetrahedronVertices_def]⟩).1 x) :
    IsMonomialEquivalent
      (toricCode F (emptyTetrahedronVertices s₁ t))
      (toricCode F (emptyTetrahedronVertices s₂ t)) := by
  refine isMonomialEquivalent_toricCode_of_row_equiv u e σ ?_
  rintro ⟨p, hp⟩ x
  simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h0 x
  · exact h1 x
  · exact h2 x
  · exact h3 x

private lemma isMonomialEquivalent_emptyTetrahedron_of_sub_mod_gcd
    {s₁ s₂ t : ℤ} (ht : 1 ≤ t)
    (hdvd : ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) ∣ (s₁ - s₂)) :
    IsMonomialEquivalent
      (toricCode F (emptyTetrahedronVertices s₁ t))
      (toricCode F (emptyTetrahedronVertices s₂ t)) := by
  classical
  let l : ℕ := Nat.gcd t.natAbs (Fintype.card F - 1)
  obtain ⟨τ, hτ⟩ := exists_equiv_zpow_gcd_eq F t
  obtain ⟨k, hk⟩ := hdvd
  let e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ) :=
    { toFun := fun x ↦ ![x 0, τ (τ.symm (x 1) * (x 0) ^ k), x 2]
      invFun := fun y ↦ ![y 0, τ (τ.symm (y 1) * (y 0) ^ (-k)), y 2]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp [_root_.zpow_neg, mul_assoc]
      right_inv := fun y ↦ by
        ext i; fin_cases i <;> simp [_root_.zpow_neg, mul_assoc] }
  let u : (Fin 3 → Fˣ) → Fˣ := fun _ ↦ 1
  let mapPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun p ↦
    if p = ![s₁, t, 1] then ![s₂, t, 1] else p
  let invPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun q ↦
    if q = ![s₂, t, 1] then ![s₁, t, 1] else q
  obtain ⟨h30_1, h31_1, h32_1⟩ := vertex_top_ne_base (s := s₁) ht
  obtain ⟨h30_2, h31_2, h32_2⟩ := vertex_top_ne_base (s := s₂) ht
  let σ : emptyTetrahedronVertices s₁ t ≃ emptyTetrahedronVertices s₂ t :=
    emptyTetrahedronVerticesEquiv mapPt invPt
      (by simp [emptyTetrahedronVertices_def, mapPt, h30_1.symm, h31_1.symm, h32_1.symm])
      (by simp [emptyTetrahedronVertices_def, invPt, h30_2.symm, h31_2.symm, h32_2.symm])
      (by simp [mapPt, invPt, h30_1.symm, h31_1.symm, h32_1.symm,
        h30_2.symm, h31_2.symm, h32_2.symm])
      (by simp [mapPt, invPt, h30_1.symm, h31_1.symm, h32_1.symm,
        h30_2.symm, h31_2.symm, h32_2.symm])
  refine isMonomialEquivalent_emptyTetrahedron_of_four_vertices F u e σ
    (fun x ↦ by simp [u, σ, emptyTetrahedronVerticesEquiv, mapPt, h30_1.symm,
      toricMonomialUnit_def, Fin.prod_univ_three])
    (fun x ↦ by simp [u, σ, emptyTetrahedronVerticesEquiv, mapPt, h31_1.symm, e,
      toricMonomialUnit_def, Fin.prod_univ_three])
    (fun x ↦ by simp [u, σ, emptyTetrahedronVerticesEquiv, mapPt, h32_1.symm, e,
      toricMonomialUnit_def, Fin.prod_univ_three])
    (fun x ↦ ?_)
  have hy_pow : (τ (τ.symm (x 1) * (x 0) ^ (-k))) ^ t =
      (x 1) ^ t * (x 0) ^ (-((l : ℤ) * k)) := by
    rw [hτ (τ.symm (x 1) * (x 0) ^ (-k)), mul_zpow, ← hτ, Equiv.apply_symm_apply,
      ← _root_.zpow_mul, neg_mul, mul_comm k]
  have hs_eq : s₁ - (l : ℤ) * k = s₂ := by dsimp only [l] at *; linarith
  have hσ3 : (σ ⟨![s₁, t, 1], by simp [emptyTetrahedronVertices_def]⟩).1 = ![s₂, t, 1] := by
    simp only [σ, emptyTetrahedronVerticesEquiv, Equiv.coe_fn_mk, mapPt, ↓reduceIte]
  simp only [u, Units.val_one, one_mul, hσ3, e, Equiv.coe_fn_symm_mk,
    toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_one, Units.val_mul]
  rw [hy_pow]
  have hunit : (x 0) ^ s₁ * ((x 1) ^ t * (x 0) ^ (-((l : ℤ) * k))) * x 2 =
      (x 0) ^ s₂ * (x 1) ^ t * x 2 := by
    rw [← hs_eq, _root_.zpow_sub, ← _root_.zpow_neg]
    simp only [mul_comm ((x 1) ^ t), mul_assoc]
  exact congrArg Units.val hunit

private lemma isMonomialEquivalent_emptyTetrahedron_of_add_mod_gcd
    {s₁ s₂ t : ℤ} (ht : 1 ≤ t)
    (hdvd : ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) ∣ (s₁ + s₂)) :
    IsMonomialEquivalent
      (toricCode F (emptyTetrahedronVertices s₁ t))
      (toricCode F (emptyTetrahedronVertices s₂ t)) := by
  classical
  let l : ℕ := Nat.gcd t.natAbs (Fintype.card F - 1)
  obtain ⟨τ, hτ⟩ := exists_equiv_zpow_gcd_eq F t
  obtain ⟨k, hk⟩ := hdvd
  let e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ) :=
    { toFun := fun x ↦ ![(x 0)⁻¹, τ (τ.symm (x 1) * (x 0) ^ k), (x 0)⁻¹ * x 2]
      invFun := fun y ↦ ![(y 0)⁻¹, τ (τ.symm (y 1) * (y 0) ^ k), (y 0)⁻¹ * y 2]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp [_root_.zpow_neg, mul_assoc]
      right_inv := fun y ↦ by
        ext i; fin_cases i <;> simp [_root_.zpow_neg, mul_assoc] }
  let u : (Fin 3 → Fˣ) → Fˣ := fun y ↦ (y 0)⁻¹
  let mapPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun p ↦
    if p = ![0, 0, 0] then ![1, 0, 0]
    else if p = ![1, 0, 0] then ![0, 0, 0]
    else if p = ![0, 0, 1] then ![0, 0, 1]
    else ![s₂, t, 1]
  let invPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun q ↦
    if q = ![0, 0, 0] then ![1, 0, 0]
    else if q = ![1, 0, 0] then ![0, 0, 0]
    else if q = ![0, 0, 1] then ![0, 0, 1]
    else ![s₁, t, 1]
  have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h20 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h21 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  obtain ⟨h30_1, h31_1, h32_1⟩ := vertex_top_ne_base (s := s₁) ht
  obtain ⟨h30_2, h31_2, h32_2⟩ := vertex_top_ne_base (s := s₂) ht
  let σ : emptyTetrahedronVertices s₁ t ≃ emptyTetrahedronVertices s₂ t :=
    emptyTetrahedronVerticesEquiv mapPt invPt
      (by simp [emptyTetrahedronVertices_def, mapPt, h10, h20, h21, h30_1, h31_1, h32_1])
      (by simp [emptyTetrahedronVertices_def, invPt, h10, h20, h21, h30_2, h31_2, h32_2])
      (by simp [mapPt, invPt, h10, h20, h21, h30_1, h31_1, h32_1, h30_2, h31_2, h32_2])
      (by simp [mapPt, invPt, h10, h20, h21, h30_1, h31_1, h32_1, h30_2, h31_2, h32_2])
  refine isMonomialEquivalent_emptyTetrahedron_of_four_vertices F u e σ
    (fun x ↦ by simp [u, σ, emptyTetrahedronVerticesEquiv, mapPt, e,
      toricMonomialUnit_def, Fin.prod_univ_three])
    (fun x ↦ by simp [u, σ, emptyTetrahedronVerticesEquiv, mapPt, h10, e,
      toricMonomialUnit_def, Fin.prod_univ_three])
    (fun x ↦ by simp [u, σ, emptyTetrahedronVerticesEquiv, mapPt, h20, h21, e,
      toricMonomialUnit_def, Fin.prod_univ_three])
    (fun x ↦ ?_)
  have hy_pow : (τ (τ.symm (x 1) * (x 0) ^ k)) ^ t =
      (x 1) ^ t * (x 0) ^ ((l : ℤ) * k) := by
    rw [hτ (τ.symm (x 1) * (x 0) ^ k), mul_zpow, ← hτ, Equiv.apply_symm_apply,
      ← _root_.zpow_mul, mul_comm k]
  have hs_eq : -s₁ + (l : ℤ) * k = s₂ := by dsimp only [l] at hk ⊢; linarith
  have hσ3 : (σ ⟨![s₁, t, 1], by simp [emptyTetrahedronVertices_def]⟩).1 = ![s₂, t, 1] := by
    simp only [σ, emptyTetrahedronVerticesEquiv, Equiv.coe_fn_mk, mapPt,
      h30_1, h31_1, h32_1, ↓reduceIte]
  simp only [u, hσ3, e, Equiv.coe_fn_symm_mk,
    toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_one, inv_inv, Units.val_mul]
  rw [hy_pow]
  have hunit : x 0 * (((x 0)⁻¹) ^ s₁ * ((x 1) ^ t * (x 0) ^ ((l : ℤ) * k)) *
      ((x 0)⁻¹ * x 2)) = (x 0) ^ s₂ * (x 1) ^ t * x 2 := by
    rw [inv_zpow, ← _root_.zpow_neg, ← hs_eq, _root_.zpow_add, _root_.zpow_neg]
    simp only [mul_comm ((x 1) ^ t), mul_assoc, mul_left_comm]
    group
  exact congrArg Units.val hunit

private lemma isMonomialEquivalent_emptyTetrahedron_of_mul_sub_one_mod_gcd
    {s₁ s₂ t : ℤ} (ht : 1 ≤ t)
    (hdvd : ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) ∣ (s₁ * s₂ - 1)) :
    IsMonomialEquivalent
      (toricCode F (emptyTetrahedronVertices s₁ t))
      (toricCode F (emptyTetrahedronVertices s₂ t)) := by
  classical
  let l : ℕ := Nat.gcd t.natAbs (Fintype.card F - 1)
  obtain ⟨τ, hτ⟩ := exists_equiv_zpow_gcd_eq F t
  obtain ⟨k', hk'⟩ := hdvd
  let k : ℤ := -k'
  have hk : s₁ * s₂ + k * (l : ℤ) = 1 := by dsimp only [k]; linarith
  have hk2 : (l : ℤ) * k + (-s₂) * (-s₁) = 1 := by linear_combination hk
  dsimp only [l] at hk hk2
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![s₁, k; (l : ℤ), -s₂]
  let Binv : Matrix (Fin 2) (Fin 2) ℤ := !![s₂, k; (l : ℤ), -s₁]
  have hB1 : B * Binv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  have hB2 : Binv * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  let gB : Matrix.GeneralLinearGroup (Fin 2) ℤ := ⟨B, Binv, hB1, hB2⟩
  let e2 : (Fin 2 → Fˣ) ≃ (Fin 2 → Fˣ) := torusGLEquiv gB
  let e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ) :=
    { toFun := fun x ↦
        let uv := e2 ![x 0, τ.symm (x 1)]
        ![uv 0, τ (uv 1), (x 2)⁻¹]
      invFun := fun y ↦
        let uv := e2.symm ![y 0, τ.symm (y 1)]
        ![uv 0, τ (uv 1), (y 2)⁻¹]
      left_inv := fun x ↦ by
        dsimp only
        have huv : ![e2 ![x 0, τ.symm (x 1)] 0, e2 ![x 0, τ.symm (x 1)] 1] =
            e2 ![x 0, τ.symm (x 1)] := by ext j; fin_cases j <;> rfl
        ext i; fin_cases i
        · simp [huv]
        · simp [huv]
        · simp
      right_inv := fun y ↦ by
        dsimp only
        have huv : ![e2.symm ![y 0, τ.symm (y 1)] 0, e2.symm ![y 0, τ.symm (y 1)] 1] =
            e2.symm ![y 0, τ.symm (y 1)] := by ext j; fin_cases j <;> rfl
        ext i; fin_cases i
        · simp [huv]
        · simp [huv]
        · simp }
  let u : (Fin 3 → Fˣ) → Fˣ := fun y ↦ (y 2)⁻¹
  let mapPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun p ↦
    if p = ![0, 0, 0] then ![0, 0, 1]
    else if p = ![1, 0, 0] then ![s₂, t, 1]
    else if p = ![0, 0, 1] then ![0, 0, 0]
    else ![1, 0, 0]
  let invPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun q ↦
    if q = ![0, 0, 0] then ![0, 0, 1]
    else if q = ![1, 0, 0] then ![s₁, t, 1]
    else if q = ![0, 0, 1] then ![0, 0, 0]
    else ![1, 0, 0]
  have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h20 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h21 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  obtain ⟨h30_1, h31_1, h32_1⟩ := vertex_top_ne_base (s := s₁) ht
  obtain ⟨h30_2, h31_2, h32_2⟩ := vertex_top_ne_base (s := s₂) ht
  let σ : emptyTetrahedronVertices s₁ t ≃ emptyTetrahedronVertices s₂ t :=
    emptyTetrahedronVerticesEquiv mapPt invPt
      (by simp [emptyTetrahedronVertices_def, mapPt, h10, h20, h21, h30_1, h31_1, h32_1])
      (by simp [emptyTetrahedronVertices_def, invPt, h10, h20, h21, h30_2, h31_2, h32_2])
      (by simp [mapPt, invPt, h10, h20, h21, h30_1, h31_1, h32_1, h30_2, h31_2, h32_2])
      (by simp [mapPt, invPt, h10, h20, h21, h30_1, h31_1, h32_1, h30_2, h31_2, h32_2])
  have he_symm0 : ∀ x : Fin 3 → Fˣ,
      (e.symm x) 0 = (x 0) ^ s₂ * (τ.symm (x 1)) ^ (l : ℤ) := fun x ↦ by
    simp [e, e2, torusGLMap_def, gB, Binv, Fin.prod_univ_two]
  have he_symm1 : ∀ x : Fin 3 → Fˣ,
      (e.symm x) 1 = τ ((x 0) ^ k * (τ.symm (x 1)) ^ (-s₁)) := fun x ↦ by
    simp [e, e2, torusGLMap_def, gB, Binv, Fin.prod_univ_two]
  have he_symm2 : ∀ x : Fin 3 → Fˣ, (e.symm x) 2 = (x 2)⁻¹ := fun _ ↦ rfl
  refine isMonomialEquivalent_emptyTetrahedron_of_four_vertices F u e σ
    (fun x ↦ by simp [u, σ, emptyTetrahedronVerticesEquiv, mapPt, he_symm2,
      toricMonomialUnit_def, Fin.prod_univ_three])
    (fun x ↦ by
      have hσ1 : (σ ⟨![1, 0, 0], by simp [emptyTetrahedronVertices_def]⟩).1 = ![s₂, t, 1] := by
        simp only [σ, emptyTetrahedronVerticesEquiv, Equiv.coe_fn_mk, mapPt, h10, ↓reduceIte]
      simp only [u, hσ1, toricMonomial_eq_coe_unit, toricMonomialUnit_def,
        Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zpow_one, zpow_zero, mul_one, Units.val_mul]
      rw [he_symm0, he_symm2, ← hτ (τ.symm (x 1)), Equiv.apply_symm_apply, inv_inv]
      exact congrArg Units.val (mul_comm (x 2) _))
    (fun x ↦ by simp [u, σ, emptyTetrahedronVerticesEquiv, mapPt, h20, h21, he_symm2,
      toricMonomialUnit_def, Fin.prod_univ_three])
    (fun x ↦ ?_)
  have hσ3 : (σ ⟨![s₁, t, 1], by simp [emptyTetrahedronVertices_def]⟩).1 = ![1, 0, 0] := by
    simp only [σ, emptyTetrahedronVerticesEquiv, Equiv.coe_fn_mk, mapPt,
      h30_1, h31_1, h32_1, ↓reduceIte]
  simp only [u, hσ3, toricMonomial_eq_coe_unit, toricMonomialUnit_def,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_one, zpow_zero, mul_one, Units.val_mul]
  rw [he_symm0, he_symm1, he_symm2, hτ, inv_inv]
  have hunit : x 2 * (((x 0) ^ s₂ * (τ.symm (x 1)) ^ (l : ℤ)) ^ s₁ *
      ((x 0) ^ k * (τ.symm (x 1)) ^ (-s₁)) ^ (l : ℤ) * (x 2)⁻¹) = x 0 := by
    rw [mul_zpow, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_mul,
      ← _root_.zpow_mul]
    have hexp1 : s₂ * s₁ + k * (l : ℤ) = 1 := by linarith
    have hexp2 : (l : ℤ) * s₁ + (-s₁) * (l : ℤ) = 0 := by ring
    calc
      x 2 * (((x 0) ^ (s₂ * s₁) * (τ.symm (x 1)) ^ ((l : ℤ) * s₁)) *
          ((x 0) ^ (k * (l : ℤ)) * (τ.symm (x 1)) ^ ((-s₁) * (l : ℤ))) * (x 2)⁻¹)
          = (x 0) ^ (s₂ * s₁ + k * (l : ℤ)) *
              (τ.symm (x 1)) ^ ((l : ℤ) * s₁ + (-s₁) * (l : ℤ)) * (x 2 * (x 2)⁻¹) := by
            rw [_root_.zpow_add, _root_.zpow_add]
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = x 0 := by
            rw [hexp1, hexp2, zpow_one, zpow_zero, mul_inv_cancel, mul_one, mul_one]
  exact congrArg Units.val hunit

/-- Over $\mathbb{F}_q$ with $q \ge 4$, any linear combination $a + b x + c z + d x^s y^t z$
that never vanishes on $(\mathbb{F}_q^*)^3$ has at most one nonzero coefficient. -/
private lemma at_most_one_ne_zero_of_emptyTetrahedronPoly_ne_zero
    (hq : 4 ≤ Fintype.card F) {s t : ℤ} (hcop : IsCoprime s t)
    {a b c d : F} (hnever : ∀ x y z : Fˣ, emptyTetrahedronPoly F s t a b c d x y z ≠ 0) :
    (b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0) := by
  classical
  have habcd : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnever 1 1 1
      (by simp [emptyTetrahedronPoly_def, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2])
  have hnot_all : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) := by
    rintro ⟨ha, hb, hc, hd⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      have h1 : IsUnit s := isCoprime_zero_right.mp hcop
      have hx : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
      have : 3 ≤ (Finset.univ : Finset Fˣ).card := by rw [Finset.card_univ, hx]; omega
      let x₀ : Fˣ := Units.mk0 (-a * b⁻¹) (by simp [ha, hb])
      by_cases hcd : c + d * ((x₀ ^ s : Fˣ) : F) = 0
      · exact hnever x₀ 1 1 (by
          simp only [emptyTetrahedronPoly_def, zpow_zero, mul_one, Units.val_one]
          have : a + b * (x₀ : F) = 0 := by
            simp only [x₀, Units.val_mk0]; field_simp [hb]; ring
          linear_combination this + hcd)
      · obtain ⟨x₁, hx₁⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset Fˣ)) (by omega) x₀
        have hab1 : a + b * (x₁ : F) ≠ 0 := by
          intro h0
          apply hx₁.2
          apply Units.ext
          change (x₁ : F) = -a * b⁻¹
          have hbx : b * (x₁ : F) = -a := by linear_combination h0
          calc
            (x₁ : F) = b⁻¹ * (b * (x₁ : F)) := by rw [inv_mul_cancel_left₀ hb]
            _ = b⁻¹ * (-a) := by rw [hbx]
            _ = -a * b⁻¹ := by ring
        by_cases hcd1 : c + d * ((x₁ ^ s : Fˣ) : F) = 0
        · obtain ⟨u_s, hu_s⟩ := h1
          obtain ⟨x₂, hx₂⟩ := Finset.exists_mem_ne
            (s := (Finset.univ : Finset Fˣ).erase x₀)
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_units]; omega) x₁
          have hx₂_ne0 : x₂ ≠ x₀ := (Finset.mem_erase.mp hx₂.1).1
          have hx₂_ne1 : x₂ ≠ x₁ := hx₂.2
          have hxs_ne : x₁ ^ s ≠ x₂ ^ s := by
            intro heq
            apply hx₂_ne1
            have hpow := congrArg (fun w : Fˣ ↦ w ^ (u_s⁻¹ : ℤˣ).1) heq
            simp only [← _root_.zpow_mul, ← hu_s, Units.mul_inv, zpow_one] at hpow
            exact hpow.symm
          have hcd2 : c + d * ((x₂ ^ s : Fˣ) : F) ≠ 0 := by
            intro h0
            have : d * ((x₁ ^ s : Fˣ) : F) = d * ((x₂ ^ s : Fˣ) : F) := by
              linear_combination hcd1 - h0
            exact hxs_ne (Units.ext (mul_left_cancel₀ hd this))
          have hab2 : a + b * (x₂ : F) ≠ 0 := by
            intro h0
            apply hx₂_ne0
            apply Units.ext
            change (x₂ : F) = -a * b⁻¹
            have hbx : b * (x₂ : F) = -a := by linear_combination h0
            calc
              (x₂ : F) = b⁻¹ * (b * (x₂ : F)) := by rw [inv_mul_cancel_left₀ hb]
              _ = b⁻¹ * (-a) := by rw [hbx]
              _ = -a * b⁻¹ := by ring
          let z₂ : Fˣ := Units.mk0 (-(a + b * (x₂ : F)) * (c + d * ((x₂ ^ s : Fˣ) : F))⁻¹)
            (mul_ne_zero (neg_ne_zero.mpr hab2) (inv_ne_zero hcd2))
          exact hnever x₂ 1 z₂ (by
            simp only [emptyTetrahedronPoly_def, zpow_zero, mul_one, Units.val_mul,
              z₂, Units.val_mk0]
            field_simp [hcd2]; ring)
        · let z₁ : Fˣ := Units.mk0 (-(a + b * (x₁ : F)) * (c + d * ((x₁ ^ s : Fˣ) : F))⁻¹)
            (mul_ne_zero (neg_ne_zero.mpr hab1) (inv_ne_zero hcd1))
          exact hnever x₁ 1 z₁ (by
            simp only [emptyTetrahedronPoly_def, zpow_zero, mul_one, Units.val_mul,
              z₁, Units.val_mk0]
            field_simp [hcd1]; ring)
    have hpos : 0 < toricZeroCount F (emptyTetrahedronVertices s t)
        (emptyTetrahedronCoeff F s t a b c d) := by
      by_contra h0
      have hzero_all : ∀ x y z : Fˣ,
          toricPolyEval F (emptyTetrahedronCoeff F s t a b c d) ![x, y, z] ≠ 0 := by
        intro x y z hev
        have hmem : ![x, y, z] ∈ Finset.univ.filter fun v : Fin 3 → Fˣ ↦
            toricPolyEval F (emptyTetrahedronCoeff F s t a b c d) v = 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩
        rw [toricZeroCount_def] at h0
        exact absurd (Finset.card_pos.mpr ⟨_, hmem⟩) h0
      exact hzero_all 1 1 1 (by
        exfalso
        let x₀ : Fˣ := Units.mk0 (-a * b⁻¹) (by simp [ha, hb])
        obtain ⟨x₁, hx₁⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset Fˣ))
          (by rw [Finset.card_univ, Fintype.card_units]; omega) x₀
        have hab1 : a + b * (x₁ : F) ≠ 0 := by
          intro h1
          apply hx₁.2
          apply Units.ext
          change (x₁ : F) = -a * b⁻¹
          have hbx : b * (x₁ : F) = -a := by linear_combination h1
          calc
            (x₁ : F) = b⁻¹ * (b * (x₁ : F)) := by rw [inv_mul_cancel_left₀ hb]
            _ = b⁻¹ * (-a) := by rw [hbx]
            _ = -a * b⁻¹ := by ring
        by_cases hcd1 : ∃ y₁ : Fˣ, c + d * ((x₁ ^ s * y₁ ^ t : Fˣ) : F) ≠ 0
        · obtain ⟨y₁, hy₁⟩ := hcd1
          let q₁ : F := -(a + b * (x₁ : F)) * (c + d * ((x₁ ^ s * y₁ ^ t : Fˣ) : F))⁻¹
          let z₁ : Fˣ := Units.mk0 q₁ (mul_ne_zero (neg_ne_zero.mpr hab1) (inv_ne_zero hy₁))
          have hz₁_val : (z₁ : F) = q₁ := rfl
          exact hnever x₁ y₁ z₁ (by
            simp only [emptyTetrahedronPoly_def]
            rw [Units.val_mul (x₁ ^ s * y₁ ^ t) z₁, hz₁_val]
            dsimp only [q₁]
            field_simp [hy₁]; ring)
        · push Not at hcd1
          have hy_one : ∀ y : Fˣ, y ^ t = 1 := fun y ↦ by
            have h1 := hcd1 1
            have hy := hcd1 y
            simp only [one_zpow, mul_one] at h1
            have hmul : d * ((x₁ ^ s : Fˣ) : F) * ((y ^ t : Fˣ) : F) =
                d * ((x₁ ^ s : Fˣ) : F) * 1 := by
              rw [Units.val_mul] at hy
              linear_combination hy - h1
            exact Units.ext (mul_left_cancel₀ (mul_ne_zero hd (Units.ne_zero _)) hmul)
          obtain ⟨x₂, hx₂⟩ := Finset.exists_mem_ne
            (s := (Finset.univ : Finset Fˣ).erase x₀)
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_units]; omega) x₁
          have hx₂_ne0 : x₂ ≠ x₀ := (Finset.mem_erase.mp hx₂.1).1
          have hx₂_ne1 : x₂ ≠ x₁ := hx₂.2
          have hab2 : a + b * (x₂ : F) ≠ 0 := by
            intro h2
            apply hx₂_ne0
            apply Units.ext
            change (x₂ : F) = -a * b⁻¹
            have hbx : b * (x₂ : F) = -a := by linear_combination h2
            calc
              (x₂ : F) = b⁻¹ * (b * (x₂ : F)) := by rw [inv_mul_cancel_left₀ hb]
              _ = b⁻¹ * (-a) := by rw [hbx]
              _ = -a * b⁻¹ := by ring
          have hxs_ne : x₁ ^ s ≠ x₂ ^ s := by
            intro heq
            obtain ⟨u, v, huv⟩ := hcop
            have hpow : x₁ ^ (u * s + v * t) = x₂ ^ (u * s + v * t) := by
              simp only [_root_.zpow_add, mul_comm u s, mul_comm v t, _root_.zpow_mul, heq, hy_one]
            rw [huv, zpow_one, zpow_one] at hpow
            exact hx₂_ne1 hpow.symm
          have hcd2 : c + d * ((x₂ ^ s * (1 : Fˣ) ^ t : Fˣ) : F) ≠ 0 := by
            intro h2
            have h1 := hcd1 1
            simp only [one_zpow, mul_one] at h1 h2
            have hmul : d * ((x₁ ^ s : Fˣ) : F) = d * ((x₂ ^ s : Fˣ) : F) := by
              linear_combination h1 - h2
            exact hxs_ne (Units.ext (mul_left_cancel₀ hd hmul))
          let z₂ : Fˣ := Units.mk0
            (-(a + b * (x₂ : F)) * (c + d * ((x₂ ^ s * (1 : Fˣ) ^ t : Fˣ) : F))⁻¹)
            (mul_ne_zero (neg_ne_zero.mpr hab2) (inv_ne_zero hcd2))
          exact hnever x₂ 1 z₂ (by
            simp only [one_zpow, mul_one] at hcd2
            simp only [emptyTetrahedronPoly_def, one_zpow, mul_one, Units.val_mul,
              z₂, Units.val_mk0]
            field_simp [hcd2]; ring))
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hv0 : toricPolyEval F (emptyTetrahedronCoeff F s t a b c d) v = 0 :=
      (Finset.mem_filter.mp hv).2
    have hveq : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
    rw [← hveq, toricPolyEval_emptyTetrahedronCoeff F ht0] at hv0
    exact hnever (v 0) (v 1) (v 2) hv0
  have huniv_gt1 : 1 < (Finset.univ : Finset Fˣ).card := by
    rw [Finset.card_univ, Fintype.card_units]; omega
  by_cases hd0 : d = 0
  · by_cases hc0 : c = 0
    · by_cases hb0 : b = 0
      · exact Or.inl ⟨hb0, hc0, hd0⟩
      · by_cases ha0 : a = 0
        · exact Or.inr (Or.inl ⟨ha0, hc0, hd0⟩)
        · exfalso
          let x₀ : Fˣ := Units.mk0 (-a * b⁻¹) (by simp [ha0, hb0])
          exact hnever x₀ 1 1 (by
            simp only [emptyTetrahedronPoly_def, hc0, hd0, zero_mul, add_zero, x₀, Units.val_mk0]
            field_simp [hb0]; ring)
    · by_cases hb0 : b = 0
      · by_cases ha0 : a = 0
        · exact Or.inr (Or.inr (Or.inl ⟨ha0, hb0, hd0⟩))
        · exfalso
          let z₀ : Fˣ := Units.mk0 (-a * c⁻¹) (by simp [ha0, hc0])
          exact hnever 1 1 z₀ (by
            simp only [emptyTetrahedronPoly_def, hb0, hd0, zero_mul, add_zero, z₀, Units.val_mk0]
            field_simp [hc0]; ring)
      · exfalso
        obtain ⟨z₁, hz₁⟩ : ∃ z₁ : Fˣ, a + c * (z₁ : F) ≠ 0 := by
          by_cases ha0 : a = 0
          · exact ⟨1, by simp [ha0, hc0]⟩
          · let zbad : Fˣ := Units.mk0 (-a * c⁻¹) (by simp [ha0, hc0])
            obtain ⟨z₁, hz₁⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset Fˣ)) huniv_gt1 zbad
            refine ⟨z₁, fun h0 ↦ hz₁.2 (Units.ext ?_)⟩
            change (z₁ : F) = -a * c⁻¹
            have hcz : c * (z₁ : F) = -a := by linear_combination h0
            calc
              (z₁ : F) = c⁻¹ * (c * (z₁ : F)) := by rw [inv_mul_cancel_left₀ hc0]
              _ = c⁻¹ * (-a) := by rw [hcz]
              _ = -a * c⁻¹ := by ring
        let x₁ : Fˣ := Units.mk0 (-(a + c * (z₁ : F)) * b⁻¹)
          (mul_ne_zero (neg_ne_zero.mpr hz₁) (inv_ne_zero hb0))
        exact hnever x₁ 1 z₁ (by
          simp only [emptyTetrahedronPoly_def, hd0, zero_mul, add_zero, x₁, Units.val_mk0]
          field_simp [hb0]; ring)
  · by_cases hc0 : c = 0
    · by_cases hab0 : a = 0 ∧ b = 0
      · exact Or.inr (Or.inr (Or.inr ⟨hab0.1, hab0.2, hc0⟩))
      · exfalso
        obtain ⟨x₁, hx₁⟩ : ∃ x₁ : Fˣ, a + b * (x₁ : F) ≠ 0 := by
          by_cases hb0 : b = 0
          · have ha0 : a ≠ 0 := by tauto
            exact ⟨1, by simp [hb0, ha0]⟩
          · by_cases ha0 : a = 0
            · exact ⟨1, by simp [ha0, hb0]⟩
            · let xbad : Fˣ := Units.mk0 (-a * b⁻¹) (by simp [ha0, hb0])
              obtain ⟨x₁, hx₁⟩ :=
                Finset.exists_mem_ne (s := (Finset.univ : Finset Fˣ)) huniv_gt1 xbad
              refine ⟨x₁, fun h0 ↦ hx₁.2 (Units.ext ?_)⟩
              change (x₁ : F) = -a * b⁻¹
              have hbx : b * (x₁ : F) = -a := by linear_combination h0
              calc
                (x₁ : F) = b⁻¹ * (b * (x₁ : F)) := by rw [inv_mul_cancel_left₀ hb0]
                _ = b⁻¹ * (-a) := by rw [hbx]
                _ = -a * b⁻¹ := by ring
        let z₁ : Fˣ := Units.mk0 (-(a + b * (x₁ : F)) * (d * ((x₁ ^ s : Fˣ) : F))⁻¹)
          (mul_ne_zero (neg_ne_zero.mpr hx₁)
            (inv_ne_zero (mul_ne_zero hd0 (Units.ne_zero _))))
        exact hnever x₁ 1 z₁ (by
          simp only [emptyTetrahedronPoly_def, hc0, one_zpow, mul_one,
            Units.val_mul, z₁, Units.val_mk0]
          have hxs : ((x₁ ^ s : Fˣ) : F) ≠ 0 := Units.ne_zero _
          field_simp [hd0, hxs]; ring)
    · exfalso
      have hab_zero : a = 0 ∨ b = 0 := by tauto
      by_cases hab_both : a = 0 ∧ b = 0
      · obtain ⟨u, v, huv⟩ := hcop
        let r : Fˣ := Units.mk0 (-c * d⁻¹) (by simp [hc0, hd0])
        have hr : ((r ^ u) ^ s * (r ^ v) ^ t * 1 : Fˣ) = r := by
          rw [mul_one, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add]
          have hexp : u * s + v * t = 1 := huv
          rw [hexp, zpow_one]
        exact hnever (r ^ u) (r ^ v) 1 (by
          simp only [emptyTetrahedronPoly_def, hab_both.1, hab_both.2, zero_mul, add_zero,
            zero_add, Units.val_one]
          rw [hr]
          simp only [r, Units.val_mk0]
          field_simp [hd0]; ring)
      · have h_ab_ne_of_ne : ∃ xbad : Fˣ, ∀ x : Fˣ, x ≠ xbad → a + b * (x : F) ≠ 0 := by
          rcases hab_zero with ha0 | hb0
          · have hb0 : b ≠ 0 := by tauto
            exact ⟨1, fun x _ ↦ by simp [ha0, hb0]⟩
          · have ha0 : a ≠ 0 := by tauto
            exact ⟨1, fun x _ ↦ by simp [hb0, ha0]⟩
        obtain ⟨xbad, hxbad⟩ := h_ab_ne_of_ne
        by_cases hs0 : s = 0
        · subst hs0
          have ht_unit : IsUnit t := isCoprime_zero_left.mp hcop
          obtain ⟨ut, hut⟩ := ht_unit
          have hab_one : a + b * (1 : F) ≠ 0 := by
            rcases hab_zero with rfl | rfl
            · have hb0 : b ≠ 0 := by tauto
              simp [hb0]
            · have ha0 : a ≠ 0 := by tauto
              simp [ha0]
          let wbad : Fˣ := Units.mk0 (-c * d⁻¹) (by simp [hc0, hd0])
          obtain ⟨w, hw⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset Fˣ)) huniv_gt1 wbad
          have hcdw : c + d * (w : F) ≠ 0 := by
            intro h0
            apply hw.2
            apply Units.ext
            change (w : F) = -c * d⁻¹
            have hdw : d * (w : F) = -c := by linear_combination h0
            calc
              (w : F) = d⁻¹ * (d * (w : F)) := by rw [inv_mul_cancel_left₀ hd0]
              _ = d⁻¹ * (-c) := by rw [hdw]
              _ = -c * d⁻¹ := by ring
          let y₁ : Fˣ := w ^ (ut⁻¹ : ℤˣ).1
          have hy₁_pow : y₁ ^ t = w := by
            dsimp only [y₁]
            rw [← _root_.zpow_mul, ← hut, Units.inv_mul, zpow_one]
          let z₁ : Fˣ := Units.mk0 (-(a + b * (1 : F)) * (c + d * (w : F))⁻¹)
            (mul_ne_zero (neg_ne_zero.mpr hab_one) (inv_ne_zero hcdw))
          exact hnever 1 y₁ z₁ (by
            simp only [emptyTetrahedronPoly_def, zpow_zero, one_mul, Units.val_one, Units.val_mul,
              hy₁_pow, z₁, Units.val_mk0]
            field_simp [hcdw]; ring)
        · obtain ⟨x₁, hx₁⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset Fˣ)) huniv_gt1 xbad
          have hab1 := hxbad x₁ hx₁.2
          by_cases hcd1 : c + d * ((x₁ ^ s : Fˣ) : F) = 0
          · by_cases hq_dvd_s : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ s
            · have hgcd1 : Nat.gcd t.natAbs (Fintype.card F - 1) = 1 := by
                have hcop_nat : Nat.Coprime s.natAbs t.natAbs :=
                  Nat.coprime_of_dvd fun p hp hps hpt ↦ by
                    have hp_two : 2 ≤ p := hp.two_le
                    have hpz : (p : ℤ) ∣ s := Int.ofNat_dvd_left.mpr hps
                    have hpz' : (p : ℤ) ∣ t := Int.ofNat_dvd_left.mpr hpt
                    have hu : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpz hpz'
                    rcases Int.isUnit_iff.mp hu with h | h <;> omega
                have hdvd_nat : (Fintype.card F - 1) ∣ s.natAbs := Int.ofNat_dvd_left.mp hq_dvd_s
                exact Nat.Coprime.symm (Nat.Coprime.coprime_dvd_left hdvd_nat hcop_nat)
              obtain ⟨ey, hey⟩ := exists_equiv_zpow_eq_of_gcd_eq F (t₁ := 1) (t₂ := t)
                (by simpa using hgcd1.symm)
              obtain ⟨w, hw⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset Fˣ)) huniv_gt1 1
              let y₁ : Fˣ := ey w
              have hy₁_ne : y₁ ^ t ≠ 1 := by
                have hyt : y₁ ^ t = w ^ (1 : ℤ) := hey w
                rw [hyt, zpow_one]
                exact hw.2
              have hcd_ne : c + d * ((x₁ ^ s * y₁ ^ t : Fˣ) : F) ≠ 0 := by
                intro h0
                have hmul : d * ((x₁ ^ s : Fˣ) : F) * ((y₁ ^ t : Fˣ) : F) =
                    d * ((x₁ ^ s : Fˣ) : F) * 1 := by
                  rw [Units.val_mul] at h0
                  linear_combination h0 - hcd1
                exact hy₁_ne (Units.ext (mul_left_cancel₀ (mul_ne_zero hd0 (Units.ne_zero _)) hmul))
              let q₁ : F := -(a + b * (x₁ : F)) * (c + d * ((x₁ ^ s * y₁ ^ t : Fˣ) : F))⁻¹
              let z₁ : Fˣ := Units.mk0 q₁
                (mul_ne_zero (neg_ne_zero.mpr hab1) (inv_ne_zero hcd_ne))
              have hz₁_val : (z₁ : F) = q₁ := rfl
              exact hnever x₁ y₁ z₁ (by
                simp only [emptyTetrahedronPoly_def]
                rw [Units.val_mul (x₁ ^ s * y₁ ^ t) z₁, hz₁_val]
                dsimp only [q₁]
                field_simp [hcd_ne]; ring)
            · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
              have hord : orderOf g = Fintype.card F - 1 := by
                have h := orderOf_eq_card_of_forall_mem_zpowers hg
                rwa [Nat.card_eq_fintype_card, Fintype.card_units F] at h
              have hgs_ne : g ^ s ≠ 1 := by
                intro hgs1
                apply hq_dvd_s
                rw [← hord]
                exact orderOf_dvd_iff_zpow_eq_one.mpr hgs1
              have hx2_s_ne : (x₁ * g) ^ s ≠ x₁ ^ s := by
                rw [mul_zpow]
                intro h
                have : (x₁ ^ s) * (g ^ s) = (x₁ ^ s) * 1 := by simpa using h
                exact hgs_ne (mul_left_cancel this)
              have hcd2 : c + d * (((x₁ * g) ^ s : Fˣ) : F) ≠ 0 := by
                intro h0
                have hmul : d * ((x₁ ^ s : Fˣ) : F) = d * (((x₁ * g) ^ s : Fˣ) : F) := by
                  linear_combination hcd1 - h0
                exact hx2_s_ne (Units.ext (mul_left_cancel₀ hd0 hmul).symm)
              by_cases hx2_bad : x₁ * g = xbad
              · have hg2_ne : g ^ (2 : ℤ) ≠ 1 := by
                  intro hg2
                  have hdvd2 : orderOf g ∣ 2 := by
                    have : g ^ (2 : ℕ) = 1 := by simpa using hg2
                    exact orderOf_dvd_of_pow_eq_one this
                  have hle2 : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
                  omega
                have hx3_ne : x₁ * g⁻¹ ≠ xbad := by
                  intro h3
                  have hmul : x₁ * g = x₁ * g⁻¹ := hx2_bad.trans h3.symm
                  have : g = g⁻¹ := mul_left_cancel hmul
                  apply hg2_ne
                  calc
                    g ^ (2 : ℤ) = g * g := by norm_num [sq]
                    _ = g * g⁻¹ := by conv_rhs => rw [← this]
                    _ = 1 := mul_inv_cancel g
                have hx3_s_ne : (x₁ * g⁻¹) ^ s ≠ x₁ ^ s := by
                  rw [mul_zpow, inv_zpow]
                  intro h
                  have : (x₁ ^ s) * (g ^ s)⁻¹ = (x₁ ^ s) * 1 := by simpa using h
                  exact hgs_ne (inv_eq_one.mp (mul_left_cancel this))
                have hcd3 : c + d * (((x₁ * g⁻¹) ^ s : Fˣ) : F) ≠ 0 := by
                  intro h0
                  have hmul : d * ((x₁ ^ s : Fˣ) : F) = d * (((x₁ * g⁻¹) ^ s : Fˣ) : F) := by
                    linear_combination hcd1 - h0
                  exact hx3_s_ne (Units.ext (mul_left_cancel₀ hd0 hmul).symm)
                have hab3 := hxbad (x₁ * g⁻¹) hx3_ne
                let z₃ : Fˣ := Units.mk0
                  (-(a + b * ((x₁ * g⁻¹ : Fˣ) : F)) * (c + d * (((x₁ * g⁻¹) ^ s : Fˣ) : F))⁻¹)
                  (mul_ne_zero (neg_ne_zero.mpr hab3) (inv_ne_zero hcd3))
                exact hnever (x₁ * g⁻¹) 1 z₃ (by
                  simp only [emptyTetrahedronPoly_def, one_zpow, mul_one, Units.val_mul,
                    z₃, Units.val_mk0]
                  field_simp [hcd3]; ring)
              · have hab2 := hxbad (x₁ * g) hx2_bad
                let z₂ : Fˣ := Units.mk0
                  (-(a + b * ((x₁ * g : Fˣ) : F)) * (c + d * (((x₁ * g) ^ s : Fˣ) : F))⁻¹)
                  (mul_ne_zero (neg_ne_zero.mpr hab2) (inv_ne_zero hcd2))
                exact hnever (x₁ * g) 1 z₂ (by
                  simp only [emptyTetrahedronPoly_def, one_zpow, mul_one, Units.val_mul,
                    z₂, Units.val_mk0]
                  field_simp [hcd2]; ring)
          · let z₁ : Fˣ := Units.mk0
              (-(a + b * (x₁ : F)) * (c + d * ((x₁ ^ s : Fˣ) : F))⁻¹)
              (mul_ne_zero (neg_ne_zero.mpr hab1) (inv_ne_zero hcd1))
            exact hnever x₁ 1 z₁ (by
              simp only [emptyTetrahedronPoly_def, one_zpow, mul_one, Units.val_mul,
                z₁, Units.val_mk0]
              field_simp [hcd1]; ring)

private def emptyTetrahedronExpOf (s₁ : ℤ) : Fin 4 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (s₁, 1)

private lemma modPMInv_of_perm24 (l : ℕ) (s₁ s₂ : ℤ) (i₀ i₁ i₂ i₃ : Fin 4)
    (hd01 : i₀ ≠ i₁) (hd02 : i₀ ≠ i₂) (hd03 : i₀ ≠ i₃)
    (hd12 : i₁ ≠ i₂) (hd13 : i₁ ≠ i₃) (hd23 : i₂ ≠ i₃)
    (hE₀ : (l : ℤ) ∣
      ((emptyTetrahedronExpOf s₁ i₃).1 + s₂ * (emptyTetrahedronExpOf s₁ i₀).1 -
        s₂ * (emptyTetrahedronExpOf s₁ i₁).1 - (emptyTetrahedronExpOf s₁ i₂).1))
    (hE₂ : (l : ℤ) ∣
      ((emptyTetrahedronExpOf s₁ i₃).2 + s₂ * (emptyTetrahedronExpOf s₁ i₀).2 -
        s₂ * (emptyTetrahedronExpOf s₁ i₁).2 - (emptyTetrahedronExpOf s₁ i₂).2)) :
    ModPMInv l s₁ s₂ := by
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    simp only [ne_eq, not_true_eq_false] at hd01 hd02 hd03 hd12 hd13 hd23
  all_goals
    dsimp only [emptyTetrahedronExpOf] at hE₀ hE₂
    norm_num at hE₀ hE₂
    obtain ⟨a, ha⟩ := hE₀
    solve
    | exact ModPMInv.of_dvd_sub ⟨a, ha⟩
    | exact ModPMInv.of_dvd_sub ⟨-a, by linear_combination -ha⟩
    | exact ModPMInv.of_dvd_add ⟨a, ha⟩
    | exact ModPMInv.of_dvd_add ⟨-a, by linear_combination -ha⟩
    | exact ModPMInv.of_dvd_mul_sub_one ⟨a, by linear_combination ha⟩
    | exact ModPMInv.of_dvd_mul_sub_one ⟨-a, by linear_combination -ha⟩
    | exact ModPMInv.of_dvd_mul_add_one ⟨a, by linear_combination ha⟩
    | exact ModPMInv.of_dvd_mul_add_one ⟨-a, by linear_combination -ha⟩
    | (obtain ⟨b, hb⟩ := hE₂
       exact ModPMInv.of_dvd_add ⟨a - s₁ * b, by linear_combination ha - s₁ * hb⟩)
    | (obtain ⟨b, hb⟩ := hE₂
       exact ModPMInv.of_dvd_sub ⟨a - s₁ * b, by linear_combination ha - s₁ * hb⟩)
    | (obtain ⟨b, hb⟩ := hE₂
       exact ModPMInv.of_dvd_add ⟨-a - b, by linear_combination -ha - hb⟩)
    | (obtain ⟨b, hb⟩ := hE₂
       exact ModPMInv.of_dvd_sub ⟨-a - b, by linear_combination -ha - hb⟩)
    | (obtain ⟨b, hb⟩ := hE₂
       exact ModPMInv.of_dvd_mul_sub_one ⟨-a - b, by linear_combination -ha - hb⟩)
    | (obtain ⟨b, hb⟩ := hE₂
       exact ModPMInv.of_dvd_mul_add_one ⟨a + b, by linear_combination ha + hb⟩)
    | (obtain ⟨b, hb⟩ := hE₂
       exact ModPMInv.of_dvd_sub ⟨a + b, by linear_combination ha + hb⟩)
    | (obtain ⟨b, hb⟩ := hE₂
       exact ModPMInv.of_dvd_add ⟨a + b, by linear_combination ha + hb⟩)

private lemma unit_ratio_identity {G : Type*} [CommGroup G]
    (μ₀ μ₁ μ₂ μ₃ m₀ m₁ m₂ m₃ : G) (s₂ : ℤ) :
    (μ₃ * μ₀⁻¹ * m₃ * m₀⁻¹) * (μ₂ * μ₀⁻¹ * m₂ * m₀⁻¹)⁻¹ *
        ((μ₁ * μ₀⁻¹ * m₁ * m₀⁻¹) ^ s₂)⁻¹ =
      (μ₃ * μ₀⁻¹ * ((μ₁ * μ₀⁻¹) ^ s₂)⁻¹ * (μ₂ * μ₀⁻¹)⁻¹) *
        m₃ * m₀ ^ s₂ * (m₁ ^ s₂)⁻¹ * m₂⁻¹ := by
  simp only [mul_zpow, inv_zpow, mul_inv, inv_inv]
  have hm₀ : m₀⁻¹ * m₀ = 1 := inv_mul_cancel m₀
  calc
    μ₃ * μ₀⁻¹ * m₃ * m₀⁻¹ * ((μ₂⁻¹ * μ₀) * m₂⁻¹ * m₀) *
        (((μ₁ ^ s₂)⁻¹ * μ₀ ^ s₂) * (m₁ ^ s₂)⁻¹ * m₀ ^ s₂)
      = (μ₃ * μ₀⁻¹ * ((μ₁ ^ s₂)⁻¹ * μ₀ ^ s₂) * (μ₂⁻¹ * μ₀)) *
          m₃ * m₀ ^ s₂ * (m₁ ^ s₂)⁻¹ * m₂⁻¹ * (m₀⁻¹ * m₀) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = μ₃ * μ₀⁻¹ * ((μ₁ ^ s₂)⁻¹ * μ₀ ^ s₂) * (μ₂⁻¹ * μ₀) *
          m₃ * m₀ ^ s₂ * (m₁ ^ s₂)⁻¹ * m₂⁻¹ := by
        rw [hm₀, mul_one]

private lemma unit_exp_split_identity {G : Type*} [CommGroup G]
    (C x₀ x₂ : G) (a₃ a₀ a₁ a₂ b₃ b₀ b₁ b₂ s₂ : ℤ) :
    C * (x₀ ^ a₃ * x₂ ^ b₃) * (x₀ ^ a₀ * x₂ ^ b₀) ^ s₂ *
        ((x₀ ^ a₁ * x₂ ^ b₁) ^ s₂)⁻¹ * (x₀ ^ a₂ * x₂ ^ b₂)⁻¹ =
      C * x₀ ^ (a₃ + s₂ * a₀ - s₂ * a₁ - a₂) *
        x₂ ^ (b₃ + s₂ * b₀ - s₂ * b₁ - b₂) := by
  simp only [mul_zpow, mul_inv, ← _root_.zpow_mul, sub_eq_add_neg, _root_.zpow_add,
    _root_.zpow_neg, mul_comm s₂, mul_assoc, mul_left_comm, mul_comm]

/-- **Theorem `thm:class2` (repaired sharp classification)**: for any finite field $\mathbb{F}_q$
with $q \ge 3$ and any integers $s_1, s_2, t$ with $t \ge 1$ and $\gcd(s_1, t) = \gcd(s_2, t) = 1$,
the $4$-dimensional toric codes $C_{T(s_1, t)}$ and $C_{T(s_2, t)}$ are monomially equivalent if
and only if
$$s_1 \equiv \pm s_2^{\pm 1} \pmod{\gcd(t, q - 1)}$$
(`ModPMInv (Nat.gcd t.natAbs (Fintype.card F - 1)) s₁ s₂`). -/
theorem isMonomialEquivalent_emptyTetrahedron_left (hq : 3 ≤ Fintype.card F)
    {s₁ s₂ t : ℤ} (ht : 1 ≤ t) (hcop₁ : IsCoprime s₁ t) (hcop₂ : IsCoprime s₂ t) :
    IsMonomialEquivalent
      (toricCode F (emptyTetrahedronVertices s₁ t))
      (toricCode F (emptyTetrahedronVertices s₂ t)) ↔
    ModPMInv (Nat.gcd t.natAbs (Fintype.card F - 1)) s₁ s₂ := by
  classical
  let l : ℕ := Nat.gcd t.natAbs (Fintype.card F - 1)
  have hl_dvd_t : (l : ℤ) ∣ t :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left t.natAbs (Fintype.card F - 1))
  constructor
  · intro heq
    by_cases hq3 : Fintype.card F = 3
    · have hl_dvd2 : l ∣ 2 := by
        have : Fintype.card F - 1 = 2 := by omega
        simpa [l, this] using Nat.gcd_dvd_right t.natAbs 2
      have hl_le2 : l ≤ 2 := Nat.le_of_dvd (by decide) hl_dvd2
      have hl_cases : l = 1 ∨ l = 2 := by
        have hpos : 0 < l := Nat.pos_of_dvd_of_pos hl_dvd2 (by decide)
        omega
      rcases hl_cases with hl1 | hl2
      · dsimp only [l] at hl1
        exact ModPMInv.of_dvd_sub (by simp [hl1])
      · have h2t : (2 : ℤ) ∣ t := by
          have : ((2 : ℕ) : ℤ) ∣ t := hl2 ▸ hl_dvd_t
          simpa using this
        have h2s₁ : ¬ ((2 : ℤ) ∣ s₁) := fun h2 ↦ by
          have hu : IsUnit (2 : ℤ) := hcop₁.isUnit_of_dvd' h2 h2t
          rcases Int.isUnit_iff.mp hu with h | h <;> omega
        have h2s₂ : ¬ ((2 : ℤ) ∣ s₂) := fun h2 ↦ by
          have hu : IsUnit (2 : ℤ) := hcop₂.isUnit_of_dvd' h2 h2t
          rcases Int.isUnit_iff.mp hu with h | h <;> omega
        have hsub2 : (2 : ℤ) ∣ (s₁ - s₂) := by omega
        dsimp only [l] at hl2
        exact ModPMInv.of_dvd_sub (by simp [hl2, hsub2])
    · have hq4 : 4 ≤ Fintype.card F := by omega
      rw [isMonomialEquivalent_iff] at heq
      obtain ⟨u, e, hmap⟩ := heq
      have hrow_in : ∀ idx : Fin 4,
          ∃ a b c d : F,
            (∀ y : Fin 3 → Fˣ,
              (match idx with
              | 0 => (1 : F)
              | 1 => (y 0 : F)
              | 2 => (y 2 : F)
              | 3 => ((y 0 ^ s₂ * y 1 ^ t * y 2 : Fˣ) : F)) =
              (u (e.symm y) : F) *
                emptyTetrahedronPoly F s₁ t a b c d
                  ((e.symm y) 0) ((e.symm y) 1) ((e.symm y) 2)) := by
        intro idx
        let p₂ : emptyTetrahedronVertices s₂ t :=
          match idx with
          | 0 => ⟨![0, 0, 0], by simp [emptyTetrahedronVertices_def]⟩
          | 1 => ⟨![1, 0, 0], by simp [emptyTetrahedronVertices_def]⟩
          | 2 => ⟨![0, 0, 1], by simp [emptyTetrahedronVertices_def]⟩
          | 3 => ⟨![s₂, t, 1], by simp [emptyTetrahedronVertices_def]⟩
        let w₂ : (Fin 3 → Fˣ) → F := toricPolyEval F (Pi.single p₂ 1)
        have hw₂_mem : w₂ ∈ toricCode F (emptyTetrahedronVertices s₂ t) := by
          rw [mem_toricCode_iff]
          exact ⟨Pi.single p₂ 1, rfl⟩
        rw [← hmap, Submodule.mem_map] at hw₂_mem
        obtain ⟨w₁, hw₁_mem, hw₁_eq⟩ := hw₂_mem
        rw [mem_toricCode_iff] at hw₁_mem
        obtain ⟨coeff₁, rfl⟩ := hw₁_mem
        obtain ⟨a, b, c, d, rfl, _⟩ := eq_emptyTetrahedronCoeff F (by omega : t ≠ 0) coeff₁
        refine ⟨a, b, c, d, fun y ↦ ?_⟩
        have hy := congrFun hw₁_eq y
        simp only [monomialEquiv_apply, LinearEquiv.coe_coe] at hy
        have hw₂_val : w₂ y =
            match idx with
            | 0 => (1 : F)
            | 1 => (y 0 : F)
            | 2 => (y 2 : F)
            | 3 => ((y 0 ^ s₂ * y 1 ^ t * y 2 : Fˣ) : F) := by
          dsimp only [w₂]
          rw [toricPolyEval_apply, Finset.sum_eq_single p₂]
          · simp only [Pi.single_eq_same, one_mul]
            cases idx using Fin.cases with
            | zero => simp [p₂, toricMonomialUnit_def, Fin.prod_univ_three]
            | succ j =>
              cases j using Fin.cases with
              | zero => simp [p₂, toricMonomialUnit_def, Fin.prod_univ_three]
              | succ k =>
                cases k using Fin.cases with
                | zero => simp [p₂, toricMonomialUnit_def, Fin.prod_univ_three]
                | succ m =>
                  fin_cases m
                  simp [p₂, toricMonomialUnit_def, Fin.prod_univ_three, mul_assoc]
          · intro q _ hq_ne
            simp [Pi.single_eq_of_ne hq_ne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        rw [← hw₂_val, ← hy]
        have hx : ![(e.symm y) 0, (e.symm y) 1, (e.symm y) 2] = e.symm y := by
          ext i; fin_cases i <;> rfl
        conv_lhs => rw [← hx]
        rw [toricPolyEval_emptyTetrahedronCoeff F (by omega : t ≠ 0), hx]
      obtain ⟨a₀, b₀, c₀, d₀, hL₀⟩ := hrow_in 0
      obtain ⟨a₁, b₁, c₁, d₁, hL₁⟩ := hrow_in 1
      obtain ⟨a₂, b₂, c₂, d₂, hL₂⟩ := hrow_in 2
      obtain ⟨a₃, b₃, c₃, d₃, hL₃⟩ := hrow_in 3
      have hne₀ : ∀ x₀ x₁ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a₀ b₀ c₀ d₀ x₀ x₁ x₂ ≠ 0 := by
        intro x₀ x₁ x₂ h0
        have hy := hL₀ (e ![x₀, x₁, x₂])
        have hx : e.symm (e ![x₀, x₁, x₂]) = ![x₀, x₁, x₂] := e.symm_apply_apply _
        have hvec : (![x₀, x₁, x₂] : Fin 3 → Fˣ) 2 = x₂ := rfl
        rw [hx] at hy
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hvec, h0, mul_zero] at hy
        exact one_ne_zero hy
      have hne₁ : ∀ x₀ x₁ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a₁ b₁ c₁ d₁ x₀ x₁ x₂ ≠ 0 := by
        intro x₀ x₁ x₂ h0
        have hy := hL₁ (e ![x₀, x₁, x₂])
        have hx : e.symm (e ![x₀, x₁, x₂]) = ![x₀, x₁, x₂] := e.symm_apply_apply _
        have hvec : (![x₀, x₁, x₂] : Fin 3 → Fˣ) 2 = x₂ := rfl
        rw [hx] at hy
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hvec, h0, mul_zero] at hy
        exact Units.ne_zero _ hy
      have hne₂ : ∀ x₀ x₁ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a₂ b₂ c₂ d₂ x₀ x₁ x₂ ≠ 0 := by
        intro x₀ x₁ x₂ h0
        have hy := hL₂ (e ![x₀, x₁, x₂])
        have hx : e.symm (e ![x₀, x₁, x₂]) = ![x₀, x₁, x₂] := e.symm_apply_apply _
        have hvec : (![x₀, x₁, x₂] : Fin 3 → Fˣ) 2 = x₂ := rfl
        rw [hx] at hy
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hvec, h0, mul_zero] at hy
        exact Units.ne_zero _ hy
      have hne₃ : ∀ x₀ x₁ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a₃ b₃ c₃ d₃ x₀ x₁ x₂ ≠ 0 := by
        intro x₀ x₁ x₂ h0
        have hy := hL₃ (e ![x₀, x₁, x₂])
        have hx : e.symm (e ![x₀, x₁, x₂]) = ![x₀, x₁, x₂] := e.symm_apply_apply _
        have hvec : (![x₀, x₁, x₂] : Fin 3 → Fˣ) 2 = x₂ := rfl
        rw [hx] at hy
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hvec, h0, mul_zero] at hy
        exact Units.ne_zero _ hy
      have hfull : ∀ (a b c d : F),
          (∀ x₀ x₁ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a b c d x₀ x₁ x₂ ≠ 0) →
          ∃ (idx : Fin 4) (μ : Fˣ), ∀ x₀ x₁ x₂ : Fˣ,
            emptyTetrahedronPoly F s₁ t a b c d x₀ x₁ x₂ =
              (μ : F) * (match idx with
                | 0 => (1 : F)
                | 1 => (x₀ : F)
                | 2 => (x₂ : F)
                | 3 => ((x₀ ^ s₁ * x₁ ^ t * x₂ : Fˣ) : F)) := by
        intro a b c d hnev
        rcases at_most_one_ne_zero_of_emptyTetrahedronPoly_ne_zero F hq4 hcop₁ hnev with
          ⟨hb, hc, hd⟩ | ⟨ha, hc, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hc⟩
        · have ha : a ≠ 0 := fun h0 ↦ hnev 1 1 1
            (by simp [emptyTetrahedronPoly_def, h0, hb, hc, hd])
          exact ⟨0, Units.mk0 a ha, fun x₀ x₁ x₂ ↦
            by simp [emptyTetrahedronPoly_def, hb, hc, hd]⟩
        · have hb : b ≠ 0 := fun h0 ↦ hnev 1 1 1
            (by simp [emptyTetrahedronPoly_def, ha, h0, hc, hd])
          exact ⟨1, Units.mk0 b hb, fun x₀ x₁ x₂ ↦
            by simp [emptyTetrahedronPoly_def, ha, hc, hd]⟩
        · have hc : c ≠ 0 := fun h0 ↦ hnev 1 1 1
            (by simp [emptyTetrahedronPoly_def, ha, hb, h0, hd])
          exact ⟨2, Units.mk0 c hc, fun x₀ x₁ x₂ ↦
            by simp [emptyTetrahedronPoly_def, ha, hb, hd]⟩
        · have hd : d ≠ 0 := fun h0 ↦ hnev 1 1 1
            (by simp [emptyTetrahedronPoly_def, ha, hb, hc, h0])
          exact ⟨3, Units.mk0 d hd, fun x₀ x₁ x₂ ↦
            by simp [emptyTetrahedronPoly_def, ha, hb, hc]⟩
      obtain ⟨i₀, μ₀, hf₀⟩ := hfull a₀ b₀ c₀ d₀ hne₀
      obtain ⟨i₁, μ₁, hf₁⟩ := hfull a₁ b₁ c₁ d₁ hne₁
      obtain ⟨i₂, μ₂, hf₂⟩ := hfull a₂ b₂ c₂ d₂ hne₂
      obtain ⟨i₃, μ₃, hf₃⟩ := hfull a₃ b₃ c₃ d₃ hne₃
      have hm₀ : ∀ x₀ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a₀ b₀ c₀ d₀ x₀ 1 x₂ =
          (μ₀ : F) * (match i₀ with
            | 0 => (1 : F) | 1 => (x₀ : F) | 2 => (x₂ : F) | 3 => ((x₀ ^ s₁ * x₂ : Fˣ) : F)) :=
        fun x₀ x₂ ↦ by fin_cases i₀ <;> simpa only [one_zpow, mul_one] using hf₀ x₀ 1 x₂
      have hm₁ : ∀ x₀ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a₁ b₁ c₁ d₁ x₀ 1 x₂ =
          (μ₁ : F) * (match i₁ with
            | 0 => (1 : F) | 1 => (x₀ : F) | 2 => (x₂ : F) | 3 => ((x₀ ^ s₁ * x₂ : Fˣ) : F)) :=
        fun x₀ x₂ ↦ by fin_cases i₁ <;> simpa only [one_zpow, mul_one] using hf₁ x₀ 1 x₂
      have hm₂ : ∀ x₀ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a₂ b₂ c₂ d₂ x₀ 1 x₂ =
          (μ₂ : F) * (match i₂ with
            | 0 => (1 : F) | 1 => (x₀ : F) | 2 => (x₂ : F) | 3 => ((x₀ ^ s₁ * x₂ : Fˣ) : F)) :=
        fun x₀ x₂ ↦ by fin_cases i₂ <;> simpa only [one_zpow, mul_one] using hf₂ x₀ 1 x₂
      have hm₃ : ∀ x₀ x₂ : Fˣ, emptyTetrahedronPoly F s₁ t a₃ b₃ c₃ d₃ x₀ 1 x₂ =
          (μ₃ : F) * (match i₃ with
            | 0 => (1 : F) | 1 => (x₀ : F) | 2 => (x₂ : F) | 3 => ((x₀ ^ s₁ * x₂ : Fˣ) : F)) :=
        fun x₀ x₂ ↦ by fin_cases i₃ <;> simpa only [one_zpow, mul_one] using hf₃ x₀ 1 x₂
      have hdistinct : ∀ (r s : Fin 4), r ≠ s →
          (![i₀, i₁, i₂, i₃] r) ≠ (![i₀, i₁, i₂, i₃] s) := by
        have hinj2 := injective_toricPolyEval_emptyTetrahedron F hq ht hcop₂
        have ht2 : t ≠ 0 := by omega
        -- Helper: if two distinct rows `r ≠ s` have the same `i`, their linear combination is 0:
        intro r s hrs heq_j
        let rowVal : Fin 4 → (Fin 3 → Fˣ) → F := fun k y ↦
          match k with
          | 0 => (1 : F)
          | 1 => (y 0 : F)
          | 2 => (y 2 : F)
          | 3 => ((y 0 ^ s₂ * y 1 ^ t * y 2 : Fˣ) : F)
        let rowCoeff : Fin 4 → emptyTetrahedronVertices s₂ t → F := fun k ↦
          match k with
          | 0 => emptyTetrahedronCoeff F s₂ t 1 0 0 0
          | 1 => emptyTetrahedronCoeff F s₂ t 0 1 0 0
          | 2 => emptyTetrahedronCoeff F s₂ t 0 0 1 0
          | 3 => emptyTetrahedronCoeff F s₂ t 0 0 0 1
        have hrc_eval : ∀ (k : Fin 4) (y : Fin 3 → Fˣ),
            toricPolyEval F (rowCoeff k) y = rowVal k y := by
          intro k y
          have hy : ![y 0, y 1, y 2] = y := by ext i; fin_cases i <;> rfl
          rw [← hy]
          fin_cases k <;>
            (dsimp only [rowCoeff, rowVal]
             rw [toricPolyEval_emptyTetrahedronCoeff F ht2]
             simp [emptyTetrahedronPoly_def])
        let νOf : Fin 4 → Fˣ := ![μ₀, μ₁, μ₂, μ₃]
        have hrow_eq : ∀ (k : Fin 4) (y : Fin 3 → Fˣ),
            rowVal k y = (u (e.symm y) : F) * (νOf k : F) *
              (match ![i₀, i₁, i₂, i₃] k with
              | 0 => (1 : F)
              | 1 => ((e.symm y) 0 : F)
              | 2 => ((e.symm y) 2 : F)
              | 3 => (((e.symm y) 0 ^ s₁ * (e.symm y) 1 ^ t * (e.symm y) 2 : Fˣ) : F)) := by
          intro k y
          fin_cases k
          · fin_cases i₀ <;>
              (have h := (hL₀ y).trans (by rw [hf₀])
               simpa [rowVal, νOf, mul_assoc] using h)
          · fin_cases i₁ <;>
              (have h := (hL₁ y).trans (by rw [hf₁])
               simpa [rowVal, νOf, mul_assoc] using h)
          · fin_cases i₂ <;>
              (have h := (hL₂ y).trans (by rw [hf₂])
               simpa [rowVal, νOf, mul_assoc] using h)
          · fin_cases i₃ <;>
              (have h := (hL₃ y).trans (by rw [hf₃])
               simpa [rowVal, νOf, mul_assoc] using h)
        have heval_zero : toricPolyEval F
            ((νOf s : F) • rowCoeff r - (νOf r : F) • rowCoeff s) = 0 := by
          ext y
          simp only [toricPolyEval_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.zero_apply]
          change (νOf s : F) * toricPolyEval F (rowCoeff r) y -
            (νOf r : F) * toricPolyEval F (rowCoeff s) y = 0
          rw [hrc_eval r y, hrc_eval s y, hrow_eq r y, hrow_eq s y, heq_j]
          ring
        have hcoeff_eq : (νOf s : F) • rowCoeff r = (νOf r : F) • rowCoeff s :=
          sub_eq_zero.mp (hinj2 (heval_zero.trans (by ext y; simp)))
        -- Evaluate at the vertex corresponding to `r` to get `νOf s = 0`, contradiction!
        have hv3_ne0 : (![s₂, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := fun h ↦ ht2 (congrFun h 1)
        have hv3_ne1 : (![s₂, t, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := fun h ↦ ht2 (congrFun h 1)
        have hv3_ne2 : (![s₂, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := fun h ↦ ht2 (congrFun h 1)
        let vert : Fin 4 → emptyTetrahedronVertices s₂ t :=
          ![⟨![0, 0, 0], by simp [emptyTetrahedronVertices_def]⟩,
            ⟨![1, 0, 0], by simp [emptyTetrahedronVertices_def]⟩,
            ⟨![0, 0, 1], by simp [emptyTetrahedronVertices_def]⟩,
            ⟨![s₂, t, 1], by simp [emptyTetrahedronVertices_def]⟩]
        have hrow_vert : ∀ k j : Fin 4, rowCoeff k (vert j) = if k = j then 1 else 0 := by
          intro k j
          fin_cases k <;> fin_cases j <;>
            simp [rowCoeff, vert, emptyTetrahedronCoeff_def, hv3_ne0, hv3_ne1, hv3_ne2]
        have hcontra : (νOf s : F) = 0 := by
          have h := congrFun hcoeff_eq (vert r)
          simp only [Pi.smul_apply, smul_eq_mul, hrow_vert, ↓reduceIte, mul_one,
            hrs.symm, mul_zero] at h
          exact h
        exact Units.ne_zero _ hcontra
      -- Now evaluate at `x = ![g ^ n₀, 1, g ^ n₂]` where `g` is a cyclic generator of `Fˣ`:
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hord : orderOf g = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      -- Divisibility relation from `(y 1)^t = C * m_{i₃} * m_{i₀}^s₂ * (m_{i₁}^s₂)⁻¹ * (m_{i₂})⁻¹`:
      let C : Fˣ := μ₃ * μ₀⁻¹ * ((μ₁ * μ₀⁻¹) ^ s₂)⁻¹ * (μ₂ * μ₀⁻¹)⁻¹
      let mVal : Fin 4 → Fˣ → Fˣ → Fˣ := fun idx x₀ x₂ ↦
        match idx with
        | 0 => 1
        | 1 => x₀
        | 2 => x₂
        | 3 => x₀ ^ s₁ * x₂
      have hy_pow_t : ∀ x₀ x₂ : Fˣ, ∃ y₁ : Fˣ,
          y₁ ^ t = C * mVal i₃ x₀ x₂ * (mVal i₀ x₀ x₂) ^ s₂ *
            ((mVal i₁ x₀ x₂) ^ s₂)⁻¹ * (mVal i₂ x₀ x₂)⁻¹ := by
        intro x₀ x₂
        let y : Fin 3 → Fˣ := e ![x₀, 1, x₂]
        have hx : e.symm y = ![x₀, 1, x₂] := e.symm_apply_apply _
        have h0 : (1 : F) = (u ![x₀, 1, x₂] : F) * ((μ₀ : F) * (mVal i₀ x₀ x₂ : F)) := by
          have h := hL₀ y
          simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
          rw [hm₀] at h
          fin_cases i₀ <;> simpa [mVal] using h
        have h1 : (y 0 : F) = (u ![x₀, 1, x₂] : F) * ((μ₁ : F) * (mVal i₁ x₀ x₂ : F)) := by
          have h := hL₁ y
          simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
          rw [hm₁] at h
          fin_cases i₁ <;> simpa [mVal] using h
        have h2 : (y 2 : F) = (u ![x₀, 1, x₂] : F) * ((μ₂ : F) * (mVal i₂ x₀ x₂ : F)) := by
          have h := hL₂ y
          simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
          rw [hm₂] at h
          fin_cases i₂ <;> simpa [mVal] using h
        have h3 : ((y 0 ^ s₂ * y 1 ^ t * y 2 : Fˣ) : F) =
            (u ![x₀, 1, x₂] : F) * ((μ₃ : F) * (mVal i₃ x₀ x₂ : F)) := by
          have h := hL₃ y
          simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
          rw [hm₃] at h
          fin_cases i₃ <;> simpa [mVal] using h
        have hu0 : u ![x₀, 1, x₂] = (μ₀ * mVal i₀ x₀ x₂)⁻¹ := by
          apply Units.ext
          have h1' : (u ![x₀, 1, x₂] : F) * ((μ₀ : F) * (mVal i₀ x₀ x₂ : F)) = 1 := h0.symm
          calc
            (u ![x₀, 1, x₂] : F) = (u ![x₀, 1, x₂] : F) *
                ((μ₀ : F) * (mVal i₀ x₀ x₂ : F)) * ((μ₀ : F) * (mVal i₀ x₀ x₂ : F))⁻¹ := by
              rw [mul_inv_cancel_right₀ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))]
            _ = ((μ₀ * mVal i₀ x₀ x₂)⁻¹ : Fˣ) := by
              rw [h1', one_mul, Units.val_inv_eq_inv_val, Units.val_mul]
        have hy0_eq : y 0 = μ₁ * μ₀⁻¹ * mVal i₁ x₀ x₂ * (mVal i₀ x₀ x₂)⁻¹ := by
          apply Units.ext
          rw [h1, hu0]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
          ring
        have hy2_eq : y 2 = μ₂ * μ₀⁻¹ * mVal i₂ x₀ x₂ * (mVal i₀ x₀ x₂)⁻¹ := by
          apply Units.ext
          rw [h2, hu0]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
          ring
        refine ⟨y 1, ?_⟩
        have h3' : y 0 ^ s₂ * y 1 ^ t * y 2 =
            μ₃ * μ₀⁻¹ * mVal i₃ x₀ x₂ * (mVal i₀ x₀ x₂)⁻¹ := by
          apply Units.ext
          rw [h3, hu0]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
          ring
        calc
          y 1 ^ t = (y 0 ^ s₂ * y 1 ^ t * y 2) * (y 2)⁻¹ * (y 0 ^ s₂)⁻¹ := by
            rw [mul_inv_cancel_right, mul_comm (y 0 ^ s₂), mul_inv_cancel_right]
          _ = (μ₃ * μ₀⁻¹ * mVal i₃ x₀ x₂ * (mVal i₀ x₀ x₂)⁻¹) *
                (μ₂ * μ₀⁻¹ * mVal i₂ x₀ x₂ * (mVal i₀ x₀ x₂)⁻¹)⁻¹ *
                ((μ₁ * μ₀⁻¹ * mVal i₁ x₀ x₂ * (mVal i₀ x₀ x₂)⁻¹) ^ s₂)⁻¹ := by
              rw [h3', hy0_eq, hy2_eq]
          _ = C * mVal i₃ x₀ x₂ * (mVal i₀ x₀ x₂) ^ s₂ *
                ((mVal i₁ x₀ x₂) ^ s₂)⁻¹ * (mVal i₂ x₀ x₂)⁻¹ :=
              unit_ratio_identity μ₀ μ₁ μ₂ μ₃
                (mVal i₀ x₀ x₂) (mVal i₁ x₀ x₂) (mVal i₂ x₀ x₂) (mVal i₃ x₀ x₂) s₂
      have hmVal_eq : ∀ (idx : Fin 4) (x₀ x₂ : Fˣ),
          mVal idx x₀ x₂ = x₀ ^ (emptyTetrahedronExpOf s₁ idx).1 *
            x₂ ^ (emptyTetrahedronExpOf s₁ idx).2 := by
        intro idx x₀ x₂
        fin_cases idx <;> simp [mVal, emptyTetrahedronExpOf]
      let E₀ : ℤ := (emptyTetrahedronExpOf s₁ i₃).1 + s₂ * (emptyTetrahedronExpOf s₁ i₀).1 -
        s₂ * (emptyTetrahedronExpOf s₁ i₁).1 - (emptyTetrahedronExpOf s₁ i₂).1
      let E₂ : ℤ := (emptyTetrahedronExpOf s₁ i₃).2 + s₂ * (emptyTetrahedronExpOf s₁ i₀).2 -
        s₂ * (emptyTetrahedronExpOf s₁ i₁).2 - (emptyTetrahedronExpOf s₁ i₂).2
      have hy_pow_E : ∀ x₀ x₂ : Fˣ, ∃ y₁ : Fˣ, y₁ ^ t = C * x₀ ^ E₀ * x₂ ^ E₂ := by
        intro x₀ x₂
        obtain ⟨y₁, hy₁⟩ := hy_pow_t x₀ x₂
        refine ⟨y₁, ?_⟩
        rw [hy₁, hmVal_eq i₃, hmVal_eq i₀, hmVal_eq i₁, hmVal_eq i₂]
        exact unit_exp_split_identity C x₀ x₂
          (emptyTetrahedronExpOf s₁ i₃).1 (emptyTetrahedronExpOf s₁ i₀).1
          (emptyTetrahedronExpOf s₁ i₁).1 (emptyTetrahedronExpOf s₁ i₂).1
          (emptyTetrahedronExpOf s₁ i₃).2 (emptyTetrahedronExpOf s₁ i₀).2
          (emptyTetrahedronExpOf s₁ i₁).2 (emptyTetrahedronExpOf s₁ i₂).2 s₂
      have hdvd_of_pow_range : ∀ E : ℤ,
          (∀ x : Fˣ, ∃ y : Fˣ, y ^ t = C * x ^ E) → ((l : ℤ) ∣ E) := by
        intro E hex
        obtain ⟨y₀, hy₀⟩ := hex 1
        obtain ⟨yg, hyg⟩ := hex g
        simp only [one_zpow, mul_one] at hy₀
        have hdiff : (yg * y₀⁻¹) ^ t = g ^ E := by
          rw [mul_zpow, inv_zpow, hyg, hy₀, mul_comm C, mul_inv_cancel_right]
        let k₃ : ℕ := (Fintype.card F - 1) / l
        have hlk₃ : l * k₃ = Fintype.card F - 1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        obtain ⟨k₁, hk₁⟩ := hl_dvd_t
        have hpow_one : g ^ (E * (k₃ : ℤ)) = 1 := by
          rw [_root_.zpow_mul, ← hdiff, ← _root_.zpow_mul, hk₁]
          have hexp : (l : ℤ) * k₁ * (k₃ : ℤ) = ((Fintype.card F - 1 : ℕ) : ℤ) * k₁ := by
            have hcast : ((l * k₃ : ℕ) : ℤ) = ((Fintype.card F - 1 : ℕ) : ℤ) :=
              congrArg Nat.cast hlk₃
            push_cast at hcast
            linear_combination k₁ * hcast
          rw [hexp, _root_.zpow_mul, _root_.zpow_natCast]
          have hcard_u : (yg * y₀⁻¹) ^ (Fintype.card F - 1) = 1 := by
            rw [← Fintype.card_units]
            exact pow_card_eq_one
          rw [hcard_u, one_zpow]
        have hdvd_ord : ((orderOf g : ℕ) : ℤ) ∣ (E * (k₃ : ℤ)) :=
          orderOf_dvd_iff_zpow_eq_one.mpr hpow_one
        rw [hord, ← hlk₃, Nat.cast_mul] at hdvd_ord
        have hk₃_pos : 1 ≤ k₃ := by
          have hl_le : l ≤ Fintype.card F - 1 := Nat.gcd_le_right _ (by omega)
          have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦ by
            have : Fintype.card F - 1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).2; omega
          exact Nat.div_pos hl_le hl_pos
        have hk₃_ne : (k₃ : ℤ) ≠ 0 := by omega
        exact (mul_dvd_mul_iff_right hk₃_ne).mp hdvd_ord
      have hE₀ : (l : ℤ) ∣ E₀ := hdvd_of_pow_range E₀ fun x₀ ↦ by
        obtain ⟨y₁, hy₁⟩ := hy_pow_E x₀ 1
        exact ⟨y₁, by simpa only [one_zpow, mul_one] using hy₁⟩
      have hE₂ : (l : ℤ) ∣ E₂ := hdvd_of_pow_range E₂ fun x₂ ↦ by
        obtain ⟨y₁, hy₁⟩ := hy_pow_E 1 x₂
        exact ⟨y₁, by simpa only [one_zpow, mul_one] using hy₁⟩
      exact modPMInv_of_perm24 l s₁ s₂ i₀ i₁ i₂ i₃
        (hdistinct 0 1 (by decide)) (hdistinct 0 2 (by decide)) (hdistinct 0 3 (by decide))
        (hdistinct 1 2 (by decide)) (hdistinct 1 3 (by decide)) (hdistinct 2 3 (by decide))
        hE₀ hE₂
  · intro hmod
    rcases hmod with hsub | hadd | hmul1 | hmulm1
    · exact isMonomialEquivalent_emptyTetrahedron_of_sub_mod_gcd F ht hsub
    · exact isMonomialEquivalent_emptyTetrahedron_of_add_mod_gcd F ht hadd
    · exact isMonomialEquivalent_emptyTetrahedron_of_mul_sub_one_mod_gcd F ht hmul1
    · have hadd : ((l : ℕ) : ℤ) ∣ (s₁ + (-s₁)) := ⟨0, by ring⟩
      have hmul : ((l : ℕ) : ℤ) ∣ ((-s₁) * s₂ - 1) := by
        obtain ⟨k, hk⟩ := hmulm1
        exact ⟨-k, by linear_combination -hk⟩
      exact (isMonomialEquivalent_emptyTetrahedron_of_add_mod_gcd F ht hadd).trans
        (isMonomialEquivalent_emptyTetrahedron_of_mul_sub_one_mod_gcd F ht hmul)

/-- **Corollary 3.3**: for $q \ge 3$, $t \ge 1$, and $\gcd(s_1, t) = \gcd(s_2, t) = 1$, if
$\gcd(t, q - 1) = 1$, then $C_{T(s_1, t)}$ and $C_{T(s_2, t)}$ are monomially equivalent. -/
theorem isMonomialEquivalent_emptyTetrahedron_of_gcd_eq_one (hq : 3 ≤ Fintype.card F)
    {s₁ s₂ t : ℤ} (ht : 1 ≤ t) (hcop₁ : IsCoprime s₁ t) (hcop₂ : IsCoprime s₂ t)
    (hgcd : Nat.gcd t.natAbs (Fintype.card F - 1) = 1) :
    IsMonomialEquivalent
      (toricCode F (emptyTetrahedronVertices s₁ t))
      (toricCode F (emptyTetrahedronVertices s₂ t)) :=
  (isMonomialEquivalent_emptyTetrahedron_left F hq ht hcop₁ hcop₂).mpr
    (ModPMInv.of_dvd_sub (by simp [hgcd]))

end FixedTClassification

/-! ### 2. Counterexample to literal necessity of `thm:class2` on $\mathbb{F}_{13}$ (Erratum 1) -/

section Class2Counterexample

/-- **Source Erratum 1 (`thm:class2`, lines 149–157 & 437–444)**: over $\mathbb{F}_{13}$
(`ZMod 13`) with $t = 8$, $s_1 = 1$, $s_2 = 3$ (both satisfying $\gcd(s_i, 8) = 1$), the
$4$-dimensional toric codes $C_{T(1, 8)}$ and $C_{T(3, 8)}$ are monomially equivalent (since
$1 \equiv -3 \pmod{\gcd(8, 12) = 4}$), whereas $1 \not\equiv 3 \pmod{4}$ and
$1 \not\equiv \pm 3^{\pm 1} \pmod{8}$, refuting the literal necessity statement of
Theorem `thm:class2` in `arXiv:2103.16763`. -/
theorem not_paper_thm_class2_zmod13 :
    let : Fact (Nat.Prime 13) := ⟨by decide⟩
    IsMonomialEquivalent
      (toricCode (ZMod 13) (emptyTetrahedronVertices 1 8))
      (toricCode (ZMod 13) (emptyTetrahedronVertices 3 8)) ∧
    ¬ (((Nat.gcd (8 : ℤ).natAbs (Fintype.card (ZMod 13) - 1) : ℕ) : ℤ) ∣ (1 - 3)) ∧
    ¬ ModPMInv (8 : ℤ).natAbs 1 3 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isMonomialEquivalent_emptyTetrahedron_left (ZMod 13)
      (by decide : 3 ≤ Fintype.card (ZMod 13)) (by decide : (1 : ℤ) ≤ 8)
      (by decide : IsCoprime (1 : ℤ) 8) (by decide : IsCoprime (3 : ℤ) 8)]
    exact ModPMInv.of_dvd_add (by decide)
  · decide
  · simp only [modPMInv_def, not_or]
    decide

end Class2Counterexample

end

end Papers.arxiv_2103_16763
