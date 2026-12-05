module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, Alex Iosevich, "A
   multi-linear geometric estimate", arXiv:2112.00810, https://arxiv.org/abs/2112.00810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2112_00810.Defs

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Finiteness.Cardinality
import Papers.arxiv_2112_00810.TensorCounting

/-!
# Proof of the Main Multi-Linear Geometric Estimate

This module formalizes Theorem 1 (`thm:generalized_result`, `main.tex:199-209`) and its proof in
Section 2 (`sec:proof_main_thm`, `main.tex:213-306`) of Charlotte Aten and Alex Iosevich,
*A multi-linear geometric estimate* (`arXiv:2112.00810v1`).

## Main declarations

* `Papers.arxiv_2112_00810.kLast`, `tensorReindex`, `swapLastEquiv`, and `swapLastForm`:
  coordinate-permutation symmetry reducing $(A, B)$-non-degeneracy in an arbitrary coordinate
  `k : Fin n` to the last coordinate `kLast`.
* `Papers.arxiv_2112_00810.levelCount_pos_of_generalized_hyp`: strictly positive level-set count
  $\nu(t) > 0$ for every $t \in F^\times$ when $(A, B)$-non-degeneracy holds in the last
  coordinate.
* `Papers.arxiv_2112_00810.generalized_result`: the main theorem over an arbitrary
  finite-dimensional vector space $V$ over a finite field $F$.
* `Papers.arxiv_2112_00810.thm_generalized_result`: specialization of `generalized_result` to
  $V = F^d$ (`main.tex:199-209`).

## Source correspondence

* `main.tex` (`arXiv:2112.00810v1`):
  * Coordinate symmetry reduction (`main.tex:218`): `tensorReindex`, `swapLastEquiv`,
    `swapLastForm`, `swapLastForm_exists_tprod_iff`.
  * Character expansion, Cauchy-Schwarz, $U + V$ and $C + D$ splits, and final bound
    (`main.tex:219-304`): `levelCount_pos_of_generalized_hyp`, `generalized_result`.
  * Theorem 1 (`thm:generalized_result`, `main.tex:199-209`): `thm_generalized_result`.
-/

namespace Papers.arxiv_2112_00810

open scoped TensorProduct

public section

/-! ### 1. Coordinate symmetry reduction -/

section Symmetry

/-- The last index `⟨n - 1, _⟩ : Fin n` when `1 ≤ n`. -/
def kLast {n : ℕ} (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

lemma kLast_def {n : ℕ} (hn : 1 ≤ n) :
    kLast hn = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by rfl

@[simp]
lemma kLast_val {n : ℕ} (hn : 1 ≤ n) : (kLast hn).val = n - 1 := by rfl

/-- Linear equivalence on `⨂[F]^m V` reindexing pure tensors via `π : Fin m ≃ Fin m`, sending
`tprod F x` to `tprod F (x ∘ π.symm)`. -/
noncomputable def tensorReindex (F V : Type*) [CommSemiring F] [AddCommMonoid V] [Module F V]
    {m : ℕ} (π : Fin m ≃ Fin m) : (⨂[F]^m V) ≃ₗ[F] (⨂[F]^m V) :=
  PiTensorProduct.reindex F (fun _ : Fin m ↦ V) π

lemma tensorReindex_def (F V : Type*) [CommSemiring F] [AddCommMonoid V] [Module F V]
    {m : ℕ} (π : Fin m ≃ Fin m) :
    tensorReindex F V π = PiTensorProduct.reindex F (fun _ : Fin m ↦ V) π := by rfl

@[simp]
lemma tensorReindex_tprod {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {m : ℕ} (π : Fin m ≃ Fin m) (x : Fin m → V) :
    tensorReindex F V π (PiTensorProduct.tprod F x) = PiTensorProduct.tprod F (x ∘ π.symm) := by
  rw [tensorReindex_def]; exact PiTensorProduct.reindex_tprod π x

@[simp]
lemma tensorReindex_symm {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {m : ℕ} (π : Fin m ≃ Fin m) :
    (tensorReindex F V π).symm = tensorReindex F V π.symm := by
  rw [tensorReindex_def, tensorReindex_def]; exact PiTensorProduct.reindex_symm π

/-- Linear equivalence on `⨂[F]^n V` swapping coordinate `k` with `kLast`. -/
noncomputable def swapLastEquiv (F V : Type*) [CommSemiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (k : Fin n) : (⨂[F]^n V) ≃ₗ[F] (⨂[F]^n V) :=
  tensorReindex F V (Equiv.swap k (kLast k.pos))

lemma swapLastEquiv_def {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (k : Fin n) :
    swapLastEquiv F V k = tensorReindex F V (Equiv.swap k (kLast k.pos)) := by rfl

@[simp]
lemma swapLastEquiv_tprod {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (k : Fin n) (x : Fin n → V) :
    swapLastEquiv F V k (PiTensorProduct.tprod F x) =
      PiTensorProduct.tprod F (x ∘ Equiv.swap k (kLast k.pos)) := by
  rw [swapLastEquiv_def, tensorReindex_tprod, Equiv.symm_swap]

/-- Multi-linear form obtained by swapping coordinate `k` with `kLast` in `ϖ`. -/
noncomputable def swapLastForm {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (k : Fin n) (ϖ : Form F V n) : Form F V n :=
  ϖ.comp (swapLastEquiv F V k).symm.toLinearMap

lemma swapLastForm_def {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (k : Fin n) (ϖ : Form F V n) :
    swapLastForm k ϖ = ϖ.comp (swapLastEquiv F V k).symm.toLinearMap := by rfl

@[simp]
lemma swapLastForm_tprod {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (k : Fin n) (ϖ : Form F V n) (x : Fin n → V) :
    swapLastForm k ϖ (PiTensorProduct.tprod F x) =
      ϖ (PiTensorProduct.tprod F (x ∘ Equiv.swap k (kLast k.pos))) := by
  rw [swapLastForm_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    swapLastEquiv_def, tensorReindex_symm, Equiv.symm_swap, tensorReindex_tprod, Equiv.symm_swap]

private def swapSubtypeEquiv {m : ℕ} (k l : Fin (m + 1)) :
    { x : Fin (m + 1) // x ≠ k } ≃ { y : Fin (m + 1) // y ≠ l } where
  toFun p := ⟨Equiv.swap k l p.1, fun h ↦ p.2 ((Equiv.swap k l).injective (by
    simpa [Equiv.swap_apply_left] using h))⟩
  invFun q := ⟨Equiv.swap k l q.1, fun h ↦ q.2 ((Equiv.swap k l).injective (by
    simpa [Equiv.swap_apply_right] using h))⟩
  left_inv p := Subtype.ext (Equiv.swap_apply_self k l p.1)
  right_inv q := Subtype.ext (Equiv.swap_apply_self k l q.1)

private def swapSubPerm {n : ℕ} (k : Fin n) : Fin (n - 1) ≃ Fin (n - 1) :=
  let h : (n - 1) + 1 = n := Nat.succ_pred_eq_of_pos k.pos
  ((finSuccAboveEquiv (k.cast h.symm)).trans
    (swapSubtypeEquiv (k.cast h.symm) ((kLast k.pos).cast h.symm))).trans
    (finSuccAboveEquiv ((kLast k.pos).cast h.symm)).symm

private lemma succAbove_swapSubPerm_symm {n : ℕ} (k : Fin n) (i : Fin (n - 1)) :
    (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm).succAbove ((swapSubPerm k).symm i) =
      Equiv.swap (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm)
        ((kLast k.pos).cast (Nat.succ_pred_eq_of_pos k.pos).symm)
        (((kLast k.pos).cast (Nat.succ_pred_eq_of_pos k.pos).symm).succAbove i) := by
  have h1 : (finSuccAboveEquiv ((kLast k.pos).cast (Nat.succ_pred_eq_of_pos k.pos).symm)
      (swapSubPerm k ((swapSubPerm k).symm i))).1 =
      (swapSubtypeEquiv (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm)
        ((kLast k.pos).cast (Nat.succ_pred_eq_of_pos k.pos).symm)
        (finSuccAboveEquiv (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm)
          ((swapSubPerm k).symm i))).1 := by
    rw [swapSubPerm, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [(swapSubPerm k).apply_symm_apply] at h1
  simp only [finSuccAboveEquiv_apply, swapSubtypeEquiv, Equiv.coe_fn_mk] at h1
  have h2 := congrArg (Equiv.swap (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm)
    ((kLast k.pos).cast (Nat.succ_pred_eq_of_pos k.pos).symm)) h1.symm
  simpa [Equiv.swap_apply_self] using h2

private lemma insertVec_comp_swap_symm {V : Type*} {n : ℕ} (k : Fin n) (y : V)
    (x : Fin (n - 1) → V) :
    insertVec k y x ∘ (Equiv.swap k (kLast k.pos)).symm =
      insertVec (kLast k.pos) y (x ∘ (swapSubPerm k).symm) := by
  have h : (n - 1) + 1 = n := Nat.succ_pred_eq_of_pos k.pos
  ext j; simp only [Function.comp_apply, Equiv.symm_swap]
  by_cases hj : j = kLast k.pos
  · subst hj; rw [Equiv.swap_apply_right, insertVec_self, insertVec_self]
  · have hj' : j.cast h.symm ≠ (kLast k.pos).cast h.symm := fun eq ↦
      hj (Fin.ext (by simpa using congrArg Fin.val eq))
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    have hj_eq : j = (((kLast k.pos).cast h.symm).succAbove i).cast h :=
      Fin.ext (by simpa using congrArg Fin.val hi.symm)
    have hrhs : insertVec (kLast k.pos) y (x ∘ (swapSubPerm k).symm) j =
        x ((swapSubPerm k).symm i) := by
      rw [hj_eq]; exact insertVec_succAbove (kLast k.pos) y (x ∘ (swapSubPerm k).symm) i
    have hswap : Equiv.swap k (kLast k.pos) j =
        ((k.cast h.symm).succAbove ((swapSubPerm k).symm i)).cast h := by
      ext
      have hsub := congrArg Fin.val (succAbove_swapSubPerm_symm k i)
      have hs : (Equiv.swap k (kLast k.pos) j).val =
          (Equiv.swap (k.cast h.symm) ((kLast k.pos).cast h.symm) (j.cast h.symm)).val := by
        by_cases hjk : j = k
        · subst hjk; simp [Equiv.swap_apply_left]
        · have hjk' : j.cast h.symm ≠ k.cast h.symm := fun eq ↦
            hjk (Fin.ext (by simpa using congrArg Fin.val eq))
          rw [Equiv.swap_apply_of_ne_of_ne hjk hj, Equiv.swap_apply_of_ne_of_ne hjk' hj']; rfl
      rw [hs]; simpa [hi] using hsub.symm
    rw [hrhs, hswap]; exact insertVec_succAbove k y x ((swapSubPerm k).symm i)

private lemma swapLastForm_insertSlot_tensorReindex {F V : Type*} [CommSemiring F]
    [AddCommMonoid V] [Module F V] {n : ℕ} (k : Fin n) (ϖ : Form F V n) (y : V)
    (z : ⨂[F]^(n - 1) V) :
    swapLastForm k ϖ
        (insertSlot F V (kLast k.pos) y (tensorReindex F V (swapSubPerm k) z)) =
      ϖ (insertSlot F V k y z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x =>
      rw [map_smul, map_smul, map_smul, map_smul, map_smul, tensorReindex_tprod,
        insertSlot_tprod, insertSlot_tprod, swapLastForm_tprod, ← Equiv.symm_swap,
        ← insertVec_comp_swap_symm k y x, Function.comp_assoc, Equiv.symm_swap]
      simp [Function.comp_def, Equiv.swap_apply_self]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]

private lemma swapLastForm_reduction {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n r : ℕ} {ϖ : Form F V n} {E : Set V} {A : Submodule F (⨂[F]^(n - 1) V)}
    {B : Submodule F V} (k : Fin n)
    (hEA : boxtimesSet F E (n - 1) ⊆ (A : Set (⨂[F]^(n - 1) V)))
    (hr : Module.finrank F A = r) (hnd : IsABNonDegenerateAt ϖ A B k) :
    let A' := A.map (tensorReindex F V (swapSubPerm k)).toLinearMap
    Module.finrank F A' = r ∧
      boxtimesSet F E (n - 1) ⊆ (A' : Set (⨂[F]^(n - 1) V)) ∧
      IsABNonDegenerateAt (swapLastForm k ϖ) A' B (kLast k.pos) := by
  intro A'; refine ⟨?_, ?_, ?_⟩
  · rw [← hr]; exact LinearEquiv.finrank_map_eq (tensorReindex F V (swapSubPerm k)) A
  · intro z hz; obtain ⟨x, hxE, rfl⟩ := mem_boxtimesSet_iff.mp hz
    refine ⟨PiTensorProduct.tprod F (x ∘ swapSubPerm k),
      hEA (tprod_mem_boxtimesSet fun i ↦ hxE (swapSubPerm k i)), ?_⟩
    simp only [LinearEquiv.coe_toLinearMap, tensorReindex_tprod, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]
  · rw [isABNonDegenerateAt_iff] at hnd ⊢
    intro y hyB hy0; obtain ⟨z, hzA, hnz⟩ := hnd y hyB hy0
    refine ⟨tensorReindex F V (swapSubPerm k) z, ⟨z, hzA, rfl⟩, ?_⟩
    rwa [swapLastForm_insertSlot_tensorReindex]

/-- Equivalence between representations of `t` by `swapLastForm k ϖ` and by `ϖ` on `E^n`. -/
theorem swapLastForm_exists_tprod_iff {F V : Type*} [CommSemiring F] [AddCommMonoid V]
    [Module F V] {n : ℕ} (k : Fin n) (ϖ : Form F V n) (E : Set V) (t : F) :
    (∃ x : Fin n → V, (∀ i, x i ∈ E) ∧ swapLastForm k ϖ (PiTensorProduct.tprod F x) = t) ↔
      (∃ x : Fin n → V, (∀ i, x i ∈ E) ∧ ϖ (PiTensorProduct.tprod F x) = t) := by
  constructor
  · rintro ⟨x, hxE, hxt⟩
    exact ⟨x ∘ Equiv.swap k (kLast k.pos), fun i ↦ hxE _, by rwa [← swapLastForm_tprod k ϖ x]⟩
  · rintro ⟨x, hxE, hxt⟩
    refine ⟨x ∘ Equiv.swap k (kLast k.pos), fun i ↦ hxE _, ?_⟩
    rw [swapLastForm_tprod]; simpa [Function.comp_def, Equiv.swap_apply_self] using hxt

end Symmetry

/-! ### 2. Additive character expansion and real error term -/

section CharacterExpansion

private noncomputable def charErrorTerm {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 1 ≤ n) (ϖ : Form F V n)
    (E : Finset V) (t : F) (z : ⨂[F]^(n - 1) V) : ℝ :=
  ∑ w ∈ E, if ϖ (insertSlot F V (kLast hn) w z) - t = 0
    then (Fintype.card F : ℝ) - 1 else -1

private noncomputable def totalErrorTerm {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 1 ≤ n) (ϖ : Form F V n)
    (E : Finset V) (t : F) : ℝ :=
  ∑ z ∈ boxtimesFinset F E (n - 1), (Fintype.card F : ℝ)⁻¹ * charErrorTerm hn ϖ E t z

private lemma sum_erase_zero_stdAddChar_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : F) :
    ∑ s ∈ Finset.univ.erase (0 : F), AddChar.FiniteField.stdAddChar F (s * u) =
      if u = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  by_cases hu : u = 0
  · subst hu
    simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      ↓reduceIte, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    rw [Nat.cast_sub (Nat.le_of_lt Fintype.one_lt_card), Nat.cast_one]
  · simp only [hu, ↓reduceIte]
    exact AddChar.sum_mulShift_erase_zero_of_ne_zero
      (AddChar.FiniteField.isPrimitive_stdAddChar F) hu

private lemma sum_stdAddChar_mul_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : F) :
    (∑ s : F, AddChar.FiniteField.stdAddChar F (s * u)) =
      if u = 0 then (Fintype.card F : ℂ) else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_mul,
    AddChar.map_zero_eq_one, sum_erase_zero_stdAddChar_mul]
  split_ifs <;> ring

private lemma charErrorTerm_ofReal {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 1 ≤ n) (ϖ : Form F V n)
    (E : Finset V) (t : F) (z : ⨂[F]^(n - 1) V) :
    (charErrorTerm hn ϖ E t z : ℂ) =
      ∑ w ∈ E, ∑ s ∈ Finset.univ.erase (0 : F),
        AddChar.FiniteField.stdAddChar F (s * (ϖ (insertSlot F V (kLast hn) w z) - t)) := by
  dsimp only [charErrorTerm]; push_cast
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [sum_erase_zero_stdAddChar_mul]; split_ifs <;> simp

private lemma levelCount_eq_main_add_error {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 1 ≤ n) (ϖ : Form F V n)
    (E : Finset V) (t : F) :
    (levelCount hn ϖ E t : ℝ) =
      (Fintype.card F : ℝ)⁻¹ * ((boxtimesFinset F E (n - 1)).card : ℝ) * (E.card : ℝ) +
        totalErrorTerm hn ϖ E t := by
  apply Complex.ofReal_injective
  have hfilter : levelSet hn ϖ E t =
      (boxtimesFinset F E (n - 1) ×ˢ E).filter
        (fun p ↦ ϖ (insertSlot F V (kLast hn) p.2 p.1) = t) := by
    ext p; simp [mem_levelSet_iff, Finset.mem_filter, Finset.mem_product, kLast_def, and_assoc]
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ z ∈ boxtimesFinset F E (n - 1), ∀ w ∈ E,
      (((if ϖ (insertSlot F V (kLast hn) w z) = t then 1 else 0 : ℕ) : ℝ) : ℂ) =
        (Fintype.card F : ℂ)⁻¹ * (1 + ∑ s ∈ Finset.univ.erase (0 : F),
          AddChar.FiniteField.stdAddChar F (s * (ϖ (insertSlot F V (kLast hn) w z) - t))) := by
    intro z _ w _
    have hs := sum_stdAddChar_mul_eq_ite (ϖ (insertSlot F V (kLast hn) w z) - t)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_mul,
      AddChar.map_zero_eq_one] at hs
    rw [hs]; by_cases h : ϖ (insertSlot F V (kLast hn) w z) = t
    · simp [h, hq0]
    · simp [h, sub_ne_zero.mpr h]
  rw [levelCount_def, hfilter, Finset.card_filter, Finset.sum_product]
  simp only [Nat.cast_sum, Complex.ofReal_sum]
  have hrew :
      (∑ x ∈ boxtimesFinset F E (n - 1), ∑ y ∈ E,
        (((if ϖ (insertSlot F V (kLast hn) y x) = t then 1 else 0 : ℕ) : ℝ) : ℂ)) =
      ∑ z ∈ boxtimesFinset F E (n - 1),
        ((Fintype.card F : ℂ)⁻¹ * (E.card : ℂ) +
          (Fintype.card F : ℂ)⁻¹ * (charErrorTerm hn ϖ E t z : ℂ)) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.sum_congr rfl fun w hw ↦ hterm z hz w hw]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add,
      ← Finset.mul_sum, charErrorTerm_ofReal]
    ring
  rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  dsimp only [totalErrorTerm]; push_cast; ring

end CharacterExpansion

/-! ### 3. Cauchy-Schwarz, $U + V$ decomposition, and $C + D$ bounds -/

section ErrorBound

private lemma card_submodule_eq_pow {F M : Type*} [Field F] [Fintype F] [AddCommGroup M]
    [Module F M] {A : Submodule F M} [Module.Finite F A] [Fintype A] {r : ℕ}
    (hr : Module.finrank F A = r) :
    Fintype.card A = Fintype.card F ^ r := by
  let e : A ≃ (Fin r → F) := (Module.finBasisOfFinrankEq F A hr).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

private lemma charErrorTerm_sq_eq {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 1 ≤ n) (ϖ : Form F V n)
    (E : Finset V) (t : F) (z : ⨂[F]^(n - 1) V) :
    (charErrorTerm hn ϖ E t z : ℂ) ^ 2 =
      ∑ p ∈ (Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)) ×ˢ (E ×ˢ E),
        AddChar.FiniteField.stdAddChar F
          (ϖ (insertSlot F V (kLast hn) (p.1.1 • p.2.1 - p.1.2 • p.2.2) z)) *
        AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) := by
  let χ := AddChar.FiniteField.stdAddChar F
  let Fstar := Finset.univ.erase (0 : F)
  have h1 : (charErrorTerm hn ϖ E t z : ℂ) =
      ∑ s ∈ Fstar, ∑ w ∈ E, χ (s * (ϖ (insertSlot F V (kLast hn) w z) - t)) := by
    rw [charErrorTerm_ofReal, Finset.sum_comm]
  have h2 : (charErrorTerm hn ϖ E t z : ℂ) =
      ∑ s' ∈ Fstar, ∑ w' ∈ E, χ ((-s') * (ϖ (insertSlot F V (kLast hn) w' z) - t)) := by
    rw [h1]
    exact Finset.sum_equiv (Equiv.neg F) (fun s' ↦ by simp [Fstar, Finset.mem_erase])
      (fun _ _ ↦ by simp)
  rw [sq]; nth_rw 1 [h1]; rw [h2]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun w _ ↦
    Finset.sum_congr rfl fun w' _ ↦ ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1; simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma sum_stdAddChar_submodule_eq_zero {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 1 ≤ n) {ϖ : Form F V n}
    {A : Submodule F (⨂[F]^(n - 1) V)} {B : Submodule F V} [Fintype A]
    (hnd : IsABNonDegenerateAt ϖ A B (kLast hn)) {y : V} (hyB : y ∈ B) (hy0 : y ≠ 0) :
    ∑ z : A, AddChar.FiniteField.stdAddChar F (ϖ (insertSlot F V (kLast hn) y z.1)) = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  let f : A →+ F :=
    { toFun := fun z ↦ ϖ (insertSlot F V (kLast hn) y z.1)
      map_zero' := by simp
      map_add' := fun z₁ z₂ ↦ by simp }
  let ψ : AddChar A ℂ := (AddChar.FiniteField.stdAddChar F).compAddMonoidHom f
  change ∑ z : A, ψ z = 0
  refine AddChar.sum_eq_zero_of_ne_one ?_
  obtain ⟨z₀, hz₀A, hnz⟩ := isABNonDegenerateAt_iff.mp hnd y hyB hy0
  obtain ⟨u, hu⟩ := AddChar.ne_one_iff.mp (AddChar.FiniteField.stdAddChar_ne_one F)
  let c : F := ϖ (insertSlot F V (kLast hn) y z₀)
  let z' : A := (u * c⁻¹) • ⟨z₀, hz₀A⟩
  refine AddChar.ne_one_iff.mpr ⟨z', ?_⟩
  have hfz' : f z' = u := by
    change ϖ (insertSlot F V (kLast hn) y ((u * c⁻¹) • z₀)) = u
    rw [map_smul, map_smul, smul_eq_mul]
    change (u * c⁻¹) * c = u
    rw [mul_assoc, inv_mul_cancel₀ hnz, mul_one]
  simpa [ψ, hfz'] using hu

private lemma sum_diag_eq {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] (E : Finset V) (t : F) :
    ∑ p ∈ ((Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)) ×ˢ (E ×ˢ E)).filter
        (fun p ↦ p.1.1 • p.2.1 = p.1.2 • p.2.2 ∧ p.1.1 = p.1.2),
      AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) =
      ((Fintype.card F - 1 : ℕ) : ℂ) * (E.card : ℂ) := by
  let D := ((Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)) ×ˢ (E ×ˢ E)).filter
    (fun p ↦ p.1.1 • p.2.1 = p.1.2 • p.2.2 ∧ p.1.1 = p.1.2)
  have hconst : ∀ p ∈ D, AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) = 1 := fun p hp ↦
    by rw [(Finset.mem_filter.mp hp).2.2, sub_self, mul_zero, AddChar.map_zero_eq_one]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : D.card = (Finset.univ.erase (0 : F) ×ˢ E).card := by
    refine Finset.card_nbij' (fun p ↦ (p.1.1, p.2.1)) (fun q ↦ ((q.1, q.1), (q.2, q.2)))
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      simp only [Finset.mem_coe, Finset.mem_product] at hmem ⊢
      exact ⟨hmem.1.1, hmem.2.1⟩
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_product] at hq
      simp only [D, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hq.1, hq.1⟩, ⟨hq.2, hq.2⟩⟩, trivial, trivial⟩
    · intro p hp
      obtain ⟨hmem, hsm, hss⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      simp only [Finset.mem_product, Finset.mem_erase] at hmem
      have hww : p.2.1 = p.2.2 := smul_right_injective V hmem.1.1.1 (by simpa [hss] using hsm)
      ext <;> simp [hss, hww]
  rw [hcard, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
    Finset.card_univ]
  push_cast; rfl

private lemma sum_offDiag_eq {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] (E : Finset V) {t : F} (ht : t ≠ 0) :
    ∑ p ∈ ((Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)) ×ˢ (E ×ˢ E)).filter
        (fun p ↦ p.1.1 • p.2.1 = p.1.2 • p.2.2 ∧ p.1.1 ≠ p.1.2),
      AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) =
      -(projectivePairCount (F := F) E : ℂ) := by
  let C := ((Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)) ×ˢ (E ×ˢ E)).filter
    (fun p ↦ p.1.1 • p.2.1 = p.1.2 • p.2.2 ∧ p.1.1 ≠ p.1.2)
  let pairs := ((Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1) ×ˢ E).filter
    fun q : F × V ↦ q.1 • q.2 ∈ E
  have hbij : ∑ p ∈ C, AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) =
      ∑ r ∈ pairs ×ˢ Finset.univ.erase (0 : F),
        AddChar.FiniteField.stdAddChar F (r.2 * (t * (1 - r.1.1))) := by
    refine Finset.sum_nbij' (fun p ↦ ((p.1.1 / p.1.2, p.2.1), p.1.2))
      (fun r ↦ ((r.1.1 * r.2, r.2), (r.1.2, r.1.1 • r.1.2))) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hsm, hne⟩ := Finset.mem_filter.mp hp
      simp only [Finset.mem_product, Finset.mem_erase] at hmem
      have haw : (p.1.1 / p.1.2) • p.2.1 = p.2.2 := by
        rw [div_eq_inv_mul, mul_smul, hsm, inv_smul_smul₀ hmem.1.2.1]
      simp only [pairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      exact ⟨⟨⟨⟨div_ne_zero hmem.1.1.1 hmem.1.2.1,
        fun heq ↦ hne ((div_eq_one_iff_eq hmem.1.2.1).mp heq)⟩, hmem.2.1⟩,
        haw.symm ▸ hmem.2.2⟩, hmem.1.2.1, trivial⟩
    · intro r hr
      simp only [pairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hr
      obtain ⟨⟨⟨⟨ha0, ha1⟩, hw⟩, haw⟩, hb0, _⟩ := hr
      simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact ⟨⟨⟨mul_ne_zero ha0 hb0, hb0⟩, ⟨hw, haw⟩⟩,
        by rw [mul_comm, mul_smul], fun heq ↦ ha1 ((mul_eq_right₀ hb0).mp heq)⟩
    · intro p hp
      obtain ⟨hmem, hsm, _⟩ := Finset.mem_filter.mp hp
      simp only [Finset.mem_product, Finset.mem_erase] at hmem
      ext
      · exact div_mul_cancel₀ _ hmem.1.2.1
      · rfl
      · rfl
      · simp [div_eq_inv_mul, mul_smul, hsm, inv_smul_smul₀ hmem.1.2.1]
    · intro r hr
      simp only [pairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hr
      ext <;> simp [mul_div_cancel_right₀ _ hr.2.1]
    · intro p hp
      obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hp
      simp only [Finset.mem_product, Finset.mem_erase] at hmem
      congr 1; field_simp [hmem.1.2.1]
  rw [hbij, Finset.sum_product]
  have hinner : ∀ q ∈ pairs,
      ∑ b ∈ Finset.univ.erase (0 : F),
        AddChar.FiniteField.stdAddChar F (b * (t * (1 - q.1))) = -1 := fun q hq ↦ by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    have hnz : t * (1 - q.1) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr hq.1.1.2.symm)
    exact AddChar.sum_mulShift_erase_zero_of_ne_zero
      (AddChar.FiniteField.isPrimitive_stdAddChar F) hnz
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  congr 1; rw [projectivePairCount_def]

private lemma sum_submodule_charErrorTerm_sq_eq {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [DecidableEq V] {n r : ℕ} (hn : 1 ≤ n)
    {ϖ : Form F V n} (E : Finset V) {A : Submodule F (⨂[F]^(n - 1) V)}
    {B : Submodule F V} [Module.Finite F A] [Fintype A]
    (hEB : (E : Set V) ⊆ (B : Set V)) (hr : Module.finrank F A = r)
    (hnd : IsABNonDegenerateAt ϖ A B (kLast hn)) {t : F} (ht : t ≠ 0) :
    ∑ z : A, charErrorTerm hn ϖ E t z.1 ^ 2 =
      (Fintype.card F : ℝ) ^ r *
        (((Fintype.card F : ℝ) - 1) * (E.card : ℝ) - (projectivePairCount (F := F) E : ℝ)) := by
  apply Complex.ofReal_injective; push_cast
  let Ω := (Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)) ×ˢ (E ×ˢ E)
  have hexp :
      ∑ z : A, (charErrorTerm hn ϖ E t z.1 : ℂ) ^ 2 =
        ∑ p ∈ Ω, AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) *
          ∑ z : A, AddChar.FiniteField.stdAddChar F
            (ϖ (insertSlot F V (kLast hn) (p.1.1 • p.2.1 - p.1.2 • p.2.2) z.1)) := by
    simp_rw [charErrorTerm_sq_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not Ω (fun p ↦ p.1.1 • p.2.1 = p.1.2 • p.2.2)]
  have hV : ∑ p ∈ Ω.filter (fun p ↦ ¬p.1.1 • p.2.1 = p.1.2 • p.2.2),
      AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) *
        ∑ z : A, AddChar.FiniteField.stdAddChar F
          (ϖ (insertSlot F V (kLast hn) (p.1.1 • p.2.1 - p.1.2 • p.2.2) z.1)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
    simp only [Ω, Finset.mem_product] at hmem
    have hyB := B.sub_mem (B.smul_mem p.1.1 (hEB hmem.2.1)) (B.smul_mem p.1.2 (hEB hmem.2.2))
    rw [sum_stdAddChar_submodule_eq_zero hn hnd hyB (sub_ne_zero.mpr hne), mul_zero]
  have hU : ∀ p ∈ Ω.filter (fun p ↦ p.1.1 • p.2.1 = p.1.2 • p.2.2),
      AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) *
        ∑ z : A, AddChar.FiniteField.stdAddChar F
          (ϖ (insertSlot F V (kLast hn) (p.1.1 • p.2.1 - p.1.2 • p.2.2) z.1)) =
      (Fintype.card F : ℂ) ^ r * AddChar.FiniteField.stdAddChar F (t * (p.1.2 - p.1.1)) := by
    intro p hp; rw [sub_eq_zero.mpr (Finset.mem_filter.mp hp).2]
    simp only [map_zero, LinearMap.zero_apply, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, card_submodule_eq_pow hr]
    push_cast; exact mul_comm _ _
  rw [hV, add_zero, Finset.sum_congr rfl hU, ← Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ p.1.1 = p.1.2),
    Finset.filter_filter, Finset.filter_filter, sum_diag_eq, sum_offDiag_eq E ht,
    Nat.cast_sub (Nat.le_of_lt Fintype.one_lt_card), Nat.cast_one]
  ring

private lemma totalErrorTerm_sq_le {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] {n r : ℕ} (hn : 1 ≤ n)
    {ϖ : Form F V n} (E : Finset V) {α : ℝ} (hα : HasProjectiveIndex (F := F) E α)
    {A : Submodule F (⨂[F]^(n - 1) V)} {B : Submodule F V} [Module.Finite F A]
    (hEA : boxtimesSet F (E : Set V) (n - 1) ⊆ (A : Set (⨂[F]^(n - 1) V)))
    (hEB : (E : Set V) ⊆ (B : Set V)) (hr : Module.finrank F A = r)
    (hnd : IsABNonDegenerateAt ϖ A B (kLast hn)) {t : F} (ht : t ≠ 0) :
    totalErrorTerm hn ϖ E t ^ 2 ≤
      ((boxtimesFinset F E (n - 1)).card : ℝ) * (E.card : ℝ) *
        (Fintype.card F : ℝ) ^ ((r : ℤ) - 1) * (1 - α * (1 - 2 / (Fintype.card F : ℝ))) := by
  classical
  have _ : Finite A := Module.finite_of_finite F
  let _ : Fintype A := Fintype.ofFinite A
  let q : ℝ := Fintype.card F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast (by omega : 0 < Fintype.card F)
  have hcs :
      (∑ z ∈ boxtimesFinset F E (n - 1), charErrorTerm hn ϖ E t z) ^ 2 ≤
        ((boxtimesFinset F E (n - 1)).card : ℝ) *
          ∑ z ∈ boxtimesFinset F E (n - 1), charErrorTerm hn ϖ E t z ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := boxtimesFinset F E (n - 1))
      (f := charErrorTerm hn ϖ E t)
  have hsubA :
      ∑ z ∈ boxtimesFinset F E (n - 1), charErrorTerm hn ϖ E t z ^ 2 ≤
        ∑ z : A, charErrorTerm hn ϖ E t z.1 ^ 2 := by
    have hsub : boxtimesFinset F E (n - 1) ⊆ Finset.univ.image (Subtype.val : A → _) := fun z hz ↦
      Finset.mem_image.mpr
        ⟨⟨z, hEA (by simpa [coe_boxtimesFinset] using hz)⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans_eq
      (Finset.sum_image fun _ _ _ _ hab ↦ Subtype.ext hab)
  have hcsA := hcs.trans (mul_le_mul_of_nonneg_left hsubA (Nat.cast_nonneg _))
  have hpair : α * (q * (E.card : ℝ) * (1 - 2 / q)) ≤ (projectivePairCount (F := F) E : ℝ) := by
    rcases eq_or_lt_of_le hq2 with hqeq2 | hqgt2
    · have hqR : q = 2 := by dsimp only [q]; exact_mod_cast hqeq2.symm
      rw [hqR]; norm_num
    · rcases E.eq_empty_or_nonempty with rfl | hEne
      · simp [projectivePairCount_def]
      · have hqgt2R : 2 < q := by dsimp only [q]; exact_mod_cast hqgt2
        have hden : 0 < (q - 2) * (E.card : ℝ) :=
          mul_pos (sub_pos.mpr hqgt2R) (by exact_mod_cast hEne.card_pos)
        have hα' := (le_div_iff₀ hden).mp (hasProjectiveIndex_iff.mp hα)
        rwa [show q * (E.card : ℝ) * (1 - 2 / q) = (q - 2) * (E.card : ℝ) by
          field_simp [hq_pos.ne']]
  have hinner : (q - 1) * (E.card : ℝ) - (projectivePairCount (F := F) E : ℝ) ≤
      q * (E.card : ℝ) * (1 - α * (1 - 2 / q)) := by
    calc
      (q - 1) * (E.card : ℝ) - (projectivePairCount (F := F) E : ℝ)
          ≤ (q - 1) * (E.card : ℝ) - α * (q * (E.card : ℝ) * (1 - 2 / q)) := by linarith
      _ = q * (E.card : ℝ) * (1 - α * (1 - 2 / q)) - (E.card : ℝ) := by ring
      _ ≤ q * (E.card : ℝ) * (1 - α * (1 - 2 / q)) := sub_le_self _ (Nat.cast_nonneg _)
  have hpow_id : q ^ (-2 : ℤ) * q ^ r * q = q ^ ((r : ℤ) - 1) := by
    rw [← zpow_natCast q r]; conv_lhs => arg 2; rw [← zpow_one q]
    rw [← zpow_add₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne']; congr 1; omega
  have hq2_inv : (q ^ 2)⁻¹ = q ^ (-2 : ℤ) := by rw [← zpow_natCast q 2, ← zpow_neg]; norm_num
  calc
    totalErrorTerm hn ϖ E t ^ 2
        = q ^ (-2 : ℤ) * (∑ z ∈ boxtimesFinset F E (n - 1), charErrorTerm hn ϖ E t z) ^ 2 := by
          dsimp only [totalErrorTerm]; rw [← Finset.mul_sum, mul_pow, inv_pow, hq2_inv]
    _ ≤ q ^ (-2 : ℤ) * (((boxtimesFinset F E (n - 1)).card : ℝ) *
          ∑ z : A, charErrorTerm hn ϖ E t z.1 ^ 2) := by gcongr
    _ = ((boxtimesFinset F E (n - 1)).card : ℝ) * (q ^ (-2 : ℤ) * q ^ r *
          ((q - 1) * (E.card : ℝ) - (projectivePairCount (F := F) E : ℝ))) := by
          rw [sum_submodule_charErrorTerm_sq_eq hn E hEB hr hnd ht]; dsimp only [q]; ring
    _ ≤ ((boxtimesFinset F E (n - 1)).card : ℝ) *
          (q ^ (-2 : ℤ) * q ^ r * (q * (E.card : ℝ) * (1 - α * (1 - 2 / q)))) := by gcongr
    _ = ((boxtimesFinset F E (n - 1)).card : ℝ) * (E.card : ℝ) *
          q ^ ((r : ℤ) - 1) * (1 - α * (1 - 2 / q)) := by rw [← hpow_id]; ring

end ErrorBound

/-! ### 4. Main theorem -/

section MainTheorem

/-- Under the generalized multi-linear estimate hypotheses with $(A, B)$-non-degeneracy in
the last coordinate, every nonzero element $t \in F^\times$ has strictly positive level-set count
$\nu(t) > 0$. -/
theorem levelCount_pos_of_generalized_hyp {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {n r : ℕ} (hn : 2 ≤ n) {ϖ : Form F V n} {E : Finset V} {α : ℝ}
    (hα : HasProjectiveIndex (F := F) E α)
    {A : Submodule F (⨂[F]^(n - 1) V)} {B : Submodule F V}
    (hEA : boxtimesSet F (E : Set V) (n - 1) ⊆ (A : Set (⨂[F]^(n - 1) V)))
    (hEB : (E : Set V) ⊆ (B : Set V)) (hr : Module.finrank F A = r)
    (hnd : IsABNonDegenerateAt ϖ A B ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩)
    (hE : (Fintype.card F : ℝ) ^ (((r : ℝ) + (n : ℝ) - 1) / (n : ℝ)) *
      (1 - α * (1 - 2 / (Fintype.card F : ℝ))) ^ (1 / (n : ℝ)) < (E.card : ℝ))
    {t : F} (ht : t ≠ 0) :
    0 < levelCount (by omega : 1 ≤ n) ϖ E t := by
  have hn1 : 1 ≤ n := by omega
  have _ : Module.Finite F (⨂[F]^(n - 1) V) := PiTensorProduct.finite
  have _ : Finite A := Module.finite_of_finite F
  let _ : Fintype A := Fintype.ofFinite A
  let q : ℝ := Fintype.card F
  let e : ℝ := E.card
  let m : ℝ := (boxtimesFinset F E (n - 1)).card
  let c : ℝ := 1 - α * (1 - 2 / q)
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hc_pos : 0 < c := one_sub_mul_one_sub_two_div_pos hα
  have hrhs_pos : 0 < q ^ (((r : ℝ) + (n : ℝ) - 1) / (n : ℝ)) * c ^ (1 / (n : ℝ)) :=
    mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hc_pos _)
  have he_pos : 0 < e := lt_trans hrhs_pos hE
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : q ^ ((r : ℝ) + (n : ℝ) - 1) * c < e ^ n := by
    have hlt := pow_lt_pow_left₀ hE hrhs_pos.le (by omega : n ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_mul hc_pos.le] at hlt
    rwa [show (((r : ℝ) + (n : ℝ) - 1) / (n : ℝ)) * (n : ℝ) = (r : ℝ) + (n : ℝ) - 1 by
      field_simp [hn_ne], show (1 / (n : ℝ)) * (n : ℝ) = 1 by field_simp [hn_ne],
      Real.rpow_one] at hlt
  have hbox : e ^ (n - 1) / q ^ (n - 2) ≤ m := card_boxtimesFinset_ge (F := F) hn E
  have hm_pos : 0 < m := lt_of_lt_of_le (div_pos (pow_pos he_pos _) (pow_pos hq_pos _)) hbox
  have hnd' : IsABNonDegenerateAt ϖ A B (kLast hn1) := by simpa [kLast_def] using hnd
  have herr_sq := totalErrorTerm_sq_le hn1 E hα hEA hEB hr hnd' ht
  have hq_exp : q ^ ((r : ℤ) - 1) * c < m * e * q ^ (-2 : ℤ) := by
    refine lt_of_mul_lt_mul_right ?_ (pow_pos hq_pos n).le
    have hlhs : q ^ ((r : ℤ) - 1) * c * q ^ (n : ℕ) = q ^ ((r : ℝ) + (n : ℝ) - 1) * c := by
      rw [← zpow_natCast q n, mul_right_comm, ← zpow_add₀ hq_pos.ne', ← Real.rpow_intCast q]
      congr 2; push_cast; ring
    have he_pow : e ^ (n - 1) * e = e ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hq_pow : q ^ (-((n - 2 : ℕ) : ℤ)) * (q ^ (-2 : ℤ) * q ^ (n : ℕ)) = 1 := by
      rw [← zpow_natCast q n, ← zpow_add₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne']
      rw [show -((n - 2 : ℕ) : ℤ) + (-2 + (n : ℤ)) = 0 by omega, zpow_zero]
    have hrhs_eq : e ^ n = (e ^ (n - 1) / q ^ (n - 2)) * e * (q ^ (-2 : ℤ) * q ^ (n : ℕ)) := by
      rw [div_eq_mul_inv, ← zpow_natCast q (n - 2), ← zpow_neg]
      calc
        e ^ n = (e ^ (n - 1) * e) * (q ^ (-((n - 2 : ℕ) : ℤ)) * (q ^ (-2 : ℤ) * q ^ (n : ℕ))) :=
          by rw [he_pow, hq_pow, mul_one]
        _ = e ^ (n - 1) * q ^ (-((n - 2 : ℕ) : ℤ)) * e * (q ^ (-2 : ℤ) * q ^ (n : ℕ)) := by ring
    have hrhs_le : (e ^ (n - 1) / q ^ (n - 2)) * e * (q ^ (-2 : ℤ) * q ^ (n : ℕ)) ≤
        m * e * q ^ (-2 : ℤ) * q ^ (n : ℕ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbox he_pos.le)
        (mul_nonneg (zpow_nonneg hq_pos.le _) (pow_nonneg hq_pos.le _))).trans_eq (by ring)
    linarith [hlhs, hpow, hrhs_eq, hrhs_le]
  have hmain_pos : 0 < q⁻¹ * m * e := mul_pos (mul_pos (inv_pos.mpr hq_pos) hm_pos) he_pos
  have herr_lt_sq : totalErrorTerm hn1 ϖ E t ^ 2 < (q⁻¹ * m * e) ^ 2 := by
    calc
      totalErrorTerm hn1 ϖ E t ^ 2 ≤ m * e * q ^ ((r : ℤ) - 1) * c := herr_sq
      _ = (m * e) * (q ^ ((r : ℤ) - 1) * c) := by ring
      _ < (m * e) * (m * e * q ^ (-2 : ℤ)) :=
        mul_lt_mul_of_pos_left hq_exp (mul_pos hm_pos he_pos)
      _ = (q⁻¹ * m * e) ^ 2 := by
        rw [mul_pow, mul_pow, inv_pow, ← zpow_natCast q 2, ← zpow_neg]; norm_num; ring
  have hneg : -(q⁻¹ * m * e) < totalErrorTerm hn1 ϖ E t :=
    (abs_lt_of_sq_lt_sq' herr_lt_sq hmain_pos.le).1
  have hreal_pos : (0 : ℝ) < (levelCount hn1 ϖ E t : ℝ) := by
    rw [levelCount_eq_main_add_error]; dsimp only [q, m, e] at hneg ⊢; linarith
  exact Nat.cast_pos.mp hreal_pos

/-- **Generalized multi-linear geometric estimate** over an arbitrary finite-dimensional vector
space $V$ over a finite field $F$. -/
theorem generalized_result {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {n r : ℕ} (hn : 2 ≤ n) (ϖ : Form F V n) (E : Finset V) {α : ℝ}
    (hα : HasProjectiveIndex (F := F) E α)
    {A : Submodule F (⨂[F]^(n - 1) V)} {B : Submodule F V}
    (hEA : boxtimesSet F (E : Set V) (n - 1) ⊆ (A : Set (⨂[F]^(n - 1) V)))
    (hEB : (E : Set V) ⊆ (B : Set V)) (hr : Module.finrank F A = r)
    (hnd : IsABNonDegenerate ϖ A B)
    (hE : (Fintype.card F : ℝ) ^ (((r : ℝ) + (n : ℝ) - 1) / (n : ℝ)) *
      (1 - α * (1 - 2 / (Fintype.card F : ℝ))) ^ (1 / (n : ℝ)) < (E.card : ℝ)) :
    ∀ t : F, t ≠ 0 →
      ∃ x : Fin n → V, (∀ i, x i ∈ E) ∧ ϖ (PiTensorProduct.tprod F x) = t := by
  obtain ⟨k, hk⟩ := isABNonDegenerate_iff.mp hnd
  obtain ⟨hr', hEA', hk'⟩ := swapLastForm_reduction k hEA hr hk
  have hkLast : IsABNonDegenerateAt (swapLastForm k ϖ)
      (A.map (tensorReindex F V (swapSubPerm k)).toLinearMap) B
      ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by simpa [kLast_def] using hk'
  intro t ht
  have hpos := levelCount_pos_of_generalized_hyp hn hα hEA' hEB hr' hkLast hE ht
  rw [levelCount_def] at hpos
  obtain ⟨⟨z, w⟩, hzw⟩ := Finset.card_pos.mp hpos
  rw [mem_levelSet_iff] at hzw
  obtain ⟨x₀, hx₀E, rfl⟩ := mem_boxtimesFinset_iff.mp hzw.1
  have hmem : ∀ j, insertVec ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ w x₀ j ∈ (E : Set V) :=
    insertVec_mem_of_mem _ hzw.2.1 hx₀E
  have hval : swapLastForm k ϖ (PiTensorProduct.tprod F
      (insertVec ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ w x₀)) = t := by
    rw [← insertSlot_tprod]; exact hzw.2.2
  exact (swapLastForm_exists_tprod_iff k ϖ (E : Set V) t).mp ⟨_, hmem, hval⟩

/-- **Generalized multi-linear geometric estimate on $F^d$**: if $E \subset \mathbb{F}_q^d$
has projective index $\alpha$, $E^{\boxtimes(n-1)} \subset A$ with $\dim A = r$, $E \subset B$,
$\varpi \in \mathrm{Form}(q, d, n)$ ($n \ge 2$) is $(A, B)$-non-degenerate, and
$|E| > q^{(r + n - 1)/n}(1 - \alpha(1 - 2/q))^{1/n}$, then $\mathbb{F}_q^* \subset \varpi(E^n)$.
-/
theorem thm_generalized_result {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d n r : ℕ} (hn : 2 ≤ n) (ϖ : Form F (Fin d → F) n) (E : Finset (Fin d → F))
    {α : ℝ} (hα : HasProjectiveIndex (F := F) E α)
    {A : Submodule F (⨂[F]^(n - 1) (Fin d → F))} {B : Submodule F (Fin d → F)}
    (hEA : boxtimesSet F (E : Set (Fin d → F)) (n - 1) ⊆ (A : Set _))
    (hEB : (E : Set (Fin d → F)) ⊆ (B : Set _)) (hr : Module.finrank F A = r)
    (hnd : IsABNonDegenerate ϖ A B)
    (hE : (Fintype.card F : ℝ) ^ (((r : ℝ) + (n : ℝ) - 1) / (n : ℝ)) *
      (1 - α * (1 - 2 / (Fintype.card F : ℝ))) ^ (1 / (n : ℝ)) < (E.card : ℝ)) :
    ∀ t : F, t ≠ 0 →
      ∃ x : Fin n → (Fin d → F), (∀ i, x i ∈ E) ∧ ϖ (PiTensorProduct.tprod F x) = t :=
  generalized_result hn ϖ E hα hEA hEB hr hnd hE

end MainTheorem

end

end Papers.arxiv_2112_00810
